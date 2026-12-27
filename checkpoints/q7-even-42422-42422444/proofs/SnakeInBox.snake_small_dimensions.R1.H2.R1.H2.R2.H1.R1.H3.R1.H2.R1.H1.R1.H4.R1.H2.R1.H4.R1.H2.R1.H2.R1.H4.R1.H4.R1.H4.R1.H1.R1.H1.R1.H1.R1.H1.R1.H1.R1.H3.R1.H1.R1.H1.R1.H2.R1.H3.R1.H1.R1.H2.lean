import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s36370 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864785690750451723) (lf 828753601907441700) (lf 90117)) (node (lf 1368103) (lf 123151745384500) (lf 1368103) (lf 1368103)) (node (lf 59928820162635) (lf 1130500272620437512) (lf 59928820162635) (lf 59928820162635)) (node (lf 811059) (lf 74772696530952) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 123154631229530) (lf 8560289140584953397286) (lf 1155085)) (node (lf 8707709976289488486540) (lf 102261695660090) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1098995421161226388) (lf 1130511268676403222) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445858999802391134396) (lf 8559955859918876213260) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 12013707411) (lf 1026906483658752028) (lf 999903577189843006) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 8486529204579442917448) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690051153) (lf 1103478676869480486) (lf 53332690051153) (lf 53332690051153)) (node (lf 3178801) (lf 855765297221861396) (lf 3178801) (lf 3178801))) (node (node (lf 846763051944411276) (lf 837764095804915756) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55530505183301) (lf 1117015860944044122) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407277777063) (lf 1130525565012131902) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490145) (lf 8781695096670051434518) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335431) (lf 9328869428) (lf 936849888569327652) (lf 1335431)) (node (lf 7046832165) (lf 737332) (lf 7046832165) (lf 7046832165)) (node (lf 778319) (lf 1130534357481406472) (lf 778319) (lf 778319)) (node (lf 1859763) (lf 8560036922513145774088) (lf 1859763) (lf 1859763))) (node (node (lf 385041) (lf 15033491552) (lf 855785096081817648) (lf 385041)) (node (lf 12819243183) (lf 900825483691229248) (lf 12819243183) (lf 12819243183)) (node (lf 8120901705) (lf 1130507970409906202) (lf 8120901705) (lf 8120901705)) (node (lf 3318163) (lf 101164465258508) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670547) (lf 864776897476165660) (lf 8781695125257353756746) (lf 117108525670547)) (node (lf 12684992669) (lf 125351037190220) (lf 12684992669) (lf 12684992669)) (node (lf 140752589652176) (lf 1130534359494672422) (lf 140752589652176) (lf 140752589652176)) (node (lf 3522875) (lf 936849887495585812) (lf 3522875) (lf 3522875))) (node (node (lf 6375858207) (lf 1026915279751970860) (lf 6375858207) (lf 6375858207)) (node (lf 1026930679425286276) (lf 9150612004428334268512) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121032805) (lf 1103503968455868496) (lf 8121032805) (lf 8121032805)) (node (lf 3285391) (lf 7453250302382673575962) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 1035930178205564986) (lf 8560289139485441769508) (lf 2483200005)) (node (lf 783720904639398026) (lf 8456585268) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085573321) (lf 1130517865075179532) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988130267224) (lf 1071957875511640072) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1695879) (lf 1117019160754192486) (lf 999895880608448560) (lf 1695879)) (node (lf 97318457409680) (lf 954868682575216704) (lf 97318457409680) (lf 97318457409680)) (node (lf 1810525) (lf 138001863180320) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 828755799320117260) (lf 3293453) (lf 3293453))) (node (node (lf 12349243528) (lf 116558702215196) (lf 12349243528) (lf 12349243528)) (node (lf 864796144299262110) (lf 126452293746764) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731139264581) (lf 138001058758704) (lf 57731139264581) (lf 57731139264581)) (node (lf 3342663) (lf 792716001010778134) (lf 3342663) (lf 3342663))) (node (node (lf 1335331) (lf 11543461932) (lf 1335331) (lf 1335331)) (node (lf 5973286921) (lf 15301853284) (lf 5973286921) (lf 5973286921)) (node (lf 61030076801099) (lf 5682227753418909384712) (lf 61030076801099) (lf 61030076801099)) (node (lf 3506553) (lf 792724797103849504) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1122313) (lf 116557561364556) (lf 1071957877524906022) (lf 1122313)) (node (lf 97318390292645) (lf 900822187169611834) (lf 97318390292645) (lf 97318390292645)) (node (lf 116562394103954) (lf 134700107235348) (lf 116562394103954) (lf 116562394103954)) (node (lf 893021) (lf 1044909887320686600) (lf 893021) (lf 893021))) (node (node (lf 9731940489) (lf 774704901304713244) (lf 1071967774337515594) (lf 9731940489)) (node (lf 1387172460461588500) (lf 12885770304) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510338139) (lf 1130500274499485732) (lf 6510338139) (lf 6510338139)) (node (lf 3326235) (lf 999876089399148556) (lf 3326235) (lf 3326235))) (node (node (lf 837756402579759242) (lf 1035913684658733084) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1597507) (lf 9150593983432754987092) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 138002266783818) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424597) (lf 909828289865531414) (lf 3424597) (lf 3424597))) (node (node (lf 1351717) (lf 136350985551916) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 138002668888144) (lf 1663051) (lf 1663051)) (node (lf 15906668716) (lf 6124994647185017716744) (lf 15906668716) (lf 15906668716)) (node (lf 3506559) (lf 104459510726688) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 155659) (lf 94567328989228) (lf 8560036937906308562980) (lf 155659)) (node (lf 95668720124038) (lf 136347495530548) (lf 95668720124038) (lf 95668720124038)) (node (lf 51132458639373) (lf 1130507969201946632) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056437) (lf 6493992579054663139336) (lf 2056437) (lf 2056437))) (node (node (lf 81000833945388945089052676) (lf 7114276875) (lf 792726998811541546) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 123157785346106) (lf 3288719403) (lf 3288719403)) (node (lf 5973368855) (lf 137998776336406) (lf 5973368855) (lf 5973368855)) (node (lf 1720444884831944766) (lf 6051225687487578062860) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 14161207443) (lf 837755297698627612) (lf 8781650082664010203198) (lf 14161207443)) (node (lf 105015911211163) (lf 1035937873914544200) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332689952801) (lf 1130507971215212582) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391797) (lf 6493992585651732906004) (lf 3391797) (lf 3391797))) (node (node (lf 8117414155484147122316) (lf 8412580083304722071596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926090784102505085681668) (lf 125352782102618) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1071984270166999206) (lf 134703328460868) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3424613) (lf 101165404782618) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335443) (lf 425995) (lf 1071957877390688292) (lf 1335443)) (node (lf 1333122667527831560) (lf 123152416636980) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 14966989007) (lf 1130484879725854732) (lf 14966989007) (lf 14966989007)) (node (lf 991349) (lf 7453250292487068925960) (lf 991349) (lf 991349))) (node (node (lf 647215) (lf 123154363039840) (lf 101166881636400) (lf 647215)) (node (lf 16040452267) (lf 954868679756578880) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769417) (lf 1130525562596212762) (lf 66526963769417) (lf 66526963769417)) (node (lf 3449251) (lf 936825693675978764) (lf 3449251) (lf 3449251))) (node (node (lf 117108525670533) (lf 7822320292945868685340) (lf 8560289163674697580624) (lf 117108525670533)) (node (lf 4362592303) (lf 8456454220) (lf 4362592303) (lf 4362592303)) (node (lf 6778806339) (lf 1103489672254357546) (lf 6778806339) (lf 6778806339)) (node (lf 3408193) (lf 7674701299961603538964) (lf 3408193) (lf 3408193))) (node (node (lf 12819095703) (lf 94566456328236) (lf 12819095703) (lf 12819095703)) (node (lf 647241) (lf 15033253984) (lf 647241) (lf 647241)) (node (lf 128108608659657) (lf 1103512764549021776) (lf 128108608659657) (lf 128108608659657)) (node (lf 3359091) (lf 855768597501820954) (lf 3359091) (lf 3359091)))) (node (node (node (lf 10000343173) (lf 12483387450) (lf 8191120071929467584550) (lf 10000343173)) (node (lf 1417261) (lf 7379562422871689527354) (lf 1417261) (lf 1417261)) (node (lf 114912791167120) (lf 1130488178797658132) (lf 114912791167120) (lf 114912791167120)) (node (lf 9445854497302812360888) (lf 855758701897170952) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7600842271574581133446) (lf 868363) (lf 936853188446388286) (lf 7600842271574581133446)) (node (lf 434227) (lf 105560230543424) (lf 434227) (lf 434227)) (node (lf 6241869853) (lf 16442392608) (lf 6241869853) (lf 6241869853)) (node (lf 3244303) (lf 7453277316283856453644) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 85769021243420) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356162593) (lf 1032268) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731139018789) (lf 1103496269726875696) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260747) (lf 6125057705276382412822) (lf 3260747) (lf 3260747))) (node (node (lf 3422904355) (lf 1008900881645305900) (lf 3422904355) (lf 3422904355)) (node (lf 48933703852041) (lf 16643981418) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288176133265261609034) (lf 6272523563778688778248) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375485) (lf 999890383049900064) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13490004101) (lf 7114162187) (lf 8560145025396877279270) (lf 13490004101)) (node (lf 130303739125925) (lf 1008908577555447866) (lf 130303739125925) (lf 130303739125925)) (node (lf 51133264076869) (lf 1130488178931875862) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056413) (lf 666609712812425228) (lf 2056413) (lf 2056413))) (node (node (lf 14026940553) (lf 774704903854850076) (lf 122058139484248) (lf 14026940553)) (node (lf 4228177943) (lf 1008916274136842312) (lf 4228177943) (lf 4228177943)) (node (lf 69825498701903) (lf 1103489671851704356) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211553) (lf 7674521155976508391444) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236565) (lf 10470015004) (lf 18143888236565) (lf 18143888236565)) (node (lf 614467) (lf 1026937271729553492) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 12349038680) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424599) (lf 7674701301061115166742) (lf 3424599) (lf 3424599))) (node (node (lf 6778363941) (lf 900825483422728244) (lf 6778363941) (lf 6778363941)) (node (lf 58829979639883) (lf 1103464381204840456) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503516619794991923246) (lf 7453160220494521352200) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 954848892238331932) (lf 107758045659168) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 9518817198302440800260) (lf 1116987274916986924) (lf 828759099465662500) (lf 9518817198302440800260)) (node (lf 1035923583015338118) (lf 1026937269984591924) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 1130517864806744072) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 738665111585325064) (lf 2056439) (lf 2056439))) (node (node (lf 95118293049477) (lf 1138778) (lf 999900283755282474) (lf 95118293049477)) (node (lf 3154468903) (lf 1026922978078392378) (lf 3154468903) (lf 3154468903)) (node (lf 778323) (lf 1130531059885998102) (lf 778323) (lf 778323)) (node (lf 141303889002688) (lf 828747003226963980) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 29139004465171) (lf 102265050841116) (lf 999906875724726340) (lf 29139004465171)) (node (lf 9224227824150619963546) (lf 116554273030220) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12986944727638820388896) (lf 1103496269055787046) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522869) (lf 828753600833699860) (lf 3522869) (lf 3522869))) (node (node (lf 2214846487) (lf 900814488574951468) (lf 2214846487) (lf 2214846487)) (node (lf 125907571876035) (lf 868442) (lf 125907571876035) (lf 125907571876035)) (node (lf 1908841) (lf 1130534361507938372) (lf 1908841) (lf 1908841)) (node (lf 3359079) (lf 84668301180954) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1089541) (lf 8456142859) (lf 8560145024297365651492) (lf 1089541)) (node (lf 58827831861283) (lf 125351439925300) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040845519) (lf 1103472078054785036) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 792708307113869320) (lf 2040053) (lf 2040053))) (node (node (lf 1302673) (lf 15301927012) (lf 855780692129726512) (lf 1302673)) (node (lf 8781505959783715651750) (lf 1035933474257207360) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232909905947) (lf 137999715434528) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211529) (lf 738667310608580620) (lf 3211529) (lf 3211529))) (node (node (lf 86871553228934) (lf 85767947386908) (lf 8781695136252470034526) (lf 86871553228934)) (node (lf 8523341883) (lf 15033172044) (lf 8523341883) (lf 8523341883)) (node (lf 7181459491) (lf 1130517867088445482) (lf 7181459491) (lf 7181459491)) (node (lf 3547567) (lf 8191291198819703324692) (lf 3547567) (lf 3547567))) (node (node (lf 53328528777233) (lf 954857686116761644) (lf 53328528777233) (lf 53328528777233)) (node (lf 5436416069) (lf 15033417824) (lf 5436416069) (lf 5436416069)) (node (lf 128108541542600) (lf 134705744511064) (lf 128108541542600) (lf 128108541542600)) (node (lf 3506547) (lf 936833390794637338) (lf 3506547) (lf 3506547)))) (node (node (node (lf 11074117765) (lf 1035933476740448320) (lf 8560081975002093977638) (lf 11074117765)) (node (lf 59926403964965) (lf 8265006138411358617658) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 1130496974890811412) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 7674728314962298044424) (lf 2056315) (lf 2056315))) (node (node (lf 3288473613) (lf 9329164394) (lf 909834889216999492) (lf 3288473613)) (node (lf 417827) (lf 8486511185782886891584) (lf 417827) (lf 417827)) (node (lf 6241820749) (lf 138004279394336) (lf 6241820749) (lf 6241820749)) (node (lf 3195157) (lf 882806691430170636) (lf 3195157) (lf 3195157))) (node (node (lf 85232590831888008332066826) (lf 1008892085552283676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691389105) (lf 1035944469373599828) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076771388835266596) (lf 1130525564072607792) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490125) (lf 828753600967917590) (lf 3490125) (lf 3490125))) (node (node (lf 12013838499) (lf 1026915280154820652) (lf 12013838499) (lf 12013838499)) (node (lf 114912455598217) (lf 137998105485324) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 8559919828922833928200) (lf 1941613) (lf 1941613)) (node (lf 3473789) (lf 882802288551657504) (lf 3473789) (lf 3473789)))) (node (node (node (lf 106507) (lf 1138764) (lf 8781559997477323096102) (lf 106507)) (node (lf 130304007577765) (lf 102263037722682) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726246480931749908) (lf 1103473178237517846) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105565) (lf 6493920523659648335884) (lf 2105565) (lf 2105565))) (node (node (lf 1543675923) (lf 774704904928591900) (lf 1071978769453793374) (lf 1543675923)) (node (lf 16644571321) (lf 8486457146985404858440) (lf 16644571321) (lf 16644571321)) (node (lf 105785658228184424664121374) (lf 134701180977188) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522857) (lf 6272586620770541846548) (lf 3522857) (lf 3522857))) (node (node (lf 18143888187405) (lf 94564040212524) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 1117009263874359380) (lf 13624713411) (lf 13624713411)) (node (lf 7047274535) (lf 134705745166440) (lf 7047274535) (lf 7047274535)) (node (lf 3473755) (lf 8560172038198548529174) (lf 3473755) (lf 3473755))) (node (node (lf 125905692565667) (lf 105560230330420) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385855918090) (lf 137997836353544) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407076245678) (lf 8559964864919107715080) (lf 131407076245678) (lf 131407076245678)) (node (lf 85771235967004) (lf 114355115524128) (lf 85771235967004) (lf 85771235967004))))) (node (node (node (node (lf 1335429) (lf 9328754740) (lf 8191147092427720228900) (lf 1335429)) (node (lf 3288653833) (lf 116556688949300) (lf 3288653833) (lf 3288653833)) (node (lf 7449747535) (lf 1130525561388253192) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 828753600028393480) (lf 2056419) (lf 2056419))) (node (node (lf 774704907479523466) (lf 8456454155) (lf 909820589123387434) (lf 774704907479523466)) (node (lf 7449468967) (lf 12483117114) (lf 7449468967) (lf 7449468967)) (node (lf 5973385289) (lf 1130494776270176282) (lf 5973385289) (lf 5973385289)) (node (lf 3219847) (lf 693631314334793740) (lf 3219847) (lf 3219847))) (node (node (lf 10182836931262867980292) (lf 7822284264148849655836) (lf 8191291228506517274698) (lf 10182836931262867980292)) (node (lf 12685107373) (lf 116555346772044) (lf 12685107373) (lf 12685107373)) (node (lf 123709958095056) (lf 1130525563401519142) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522871) (lf 7453250299084138692628) (lf 3522871) (lf 3522871))) (node (node (lf 4228112411) (lf 900814491930394668) (lf 4228112411) (lf 4228112411)) (node (lf 125907571875973) (lf 1032282) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755017) (lf 1130534361910591562) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391851) (lf 828753601236353050) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630585349) (lf 954865381221548043) (lf 936838888352776228) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 15435874356) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750395921) (lf 1103478675124649996) (lf 53331750395921) (lf 53331750395921)) (node (lf 2039929) (lf 936849886690279432) (lf 2039929) (lf 2039929))) (node (node (lf 1433739) (lf 126453166194790) (lf 7674755358550294872112) (lf 1433739)) (node (lf 106114751783085) (lf 954868680159297600) (lf 106114751783085) (lf 106114751783085)) (node (lf 104576584825608357357961242) (lf 138000520839200) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178765) (lf 7453232280287582666764) (lf 3178765) (lf 3178765))) (node (node (lf 12416360585) (lf 10469605404) (lf 12416360585) (lf 12416360585)) (node (lf 106115691405471) (lf 15301640268) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007363) (lf 1130531061228175402) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 693636808134836246) (lf 3162439) (lf 3162439))) (node (node (lf 10625756967207516225564) (lf 1008900880974168108) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 5973352521) (lf 15301689444) (lf 5973352521) (lf 5973352521)) (node (lf 61030211084363) (lf 1130534363252768862) (lf 61030211084363) (lf 61030211084363)) (node (lf 3408249) (lf 101166075904032) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221798021) (lf 1116998270033264704) (lf 936849888703545382) (lf 13221798021)) (node (lf 59926403915789) (lf 105565599039546) (lf 59926403915789) (lf 59926403915789)) (node (lf 680003) (lf 138001058529300) (lf 680003) (lf 680003)) (node (lf 1007675) (lf 936823495189987336) (lf 1007675) (lf 1007675))) (node (node (lf 5435957257) (lf 1106046) (lf 1071964475802632260) (lf 5435957257)) (node (lf 102266595197074) (lf 1026926276613275712) (lf 102266595197074) (lf 102266595197074)) (node (lf 15101305045) (lf 1130494776941264932) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 7453367388276404027404) (lf 3195163) (lf 3195163))) (node (node (lf 102814874558611) (lf 125354795368476) (lf 102814874558611) (lf 102814874558611)) (node (lf 1153027620231151800) (lf 8412724220483030745172) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130307766132933) (lf 1130534360165761072) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244369) (lf 7674638250666331865110) (lf 3244369) (lf 3244369))) (node (node (lf 15235080355) (lf 126455380754476) (lf 15235080355) (lf 15235080355)) (node (lf 114362699776136) (lf 137999850315814) (lf 114362699776136) (lf 114362699776136)) (node (lf 7315693645) (lf 6124985639985762959368) (lf 7315693645) (lf 7315693645)) (node (lf 3383707) (lf 1044931877552914464) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155211) (lf 14227767307) (lf 8781587019075087368230) (lf 1155211)) (node (lf 130303739076749) (lf 9150539925943575281722) (lf 130303739076749) (lf 130303739076749)) (node (lf 117112149942421) (lf 1130500273559961622) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007229) (lf 7453151215494289850380) (lf 2007229) (lf 2007229))) (node (node (lf 3422773267) (lf 864776894657495068) (lf 909831584239665214) (lf 3422773267)) (node (lf 34638576050203) (lf 13422510152) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269275294) (lf 1103509463061299236) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309867) (lf 693635712381304852) (lf 3309867) (lf 3309867))) (node (node (lf 10478164980977407000588) (lf 1116987273641361452) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 1026943867054456922) (lf 1613893) (lf 1613893)) (node (lf 13208364209916567371814) (lf 1130514569895690302) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3277151) (lf 8191291199919214952470) (lf 3277151) (lf 3277151))) (node (node (lf 1026915284114751620) (lf 13422362676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13624688778) (lf 1103473177297993736) (lf 13624688778) (lf 13624688778)) (node (lf 1007715) (lf 747672307484590088) (lf 1007715) (lf 1007715)) (node (lf 1116978478823964700) (lf 130849266401312) (lf 1116978478823964700) (lf 1116978478823964700)))))) (node (node (node (node (node (lf 155653) (lf 954857688062918700) (lf 7010510435711887654948) (lf 155653)) (node (lf 319523) (lf 125351037075508) (lf 319523) (lf 319523)) (node (lf 44535388921869) (lf 134702523547656) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 1044909887320227848) (lf 679987) (lf 679987))) (node (node (lf 42333143932933) (lf 125351037190155) (lf 8781650069469870669862) (lf 42333143932933)) (node (lf 8707709974640019669132) (lf 12482986042) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002017000365523092) (lf 1130514567211335702) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438225983) (lf 8781316788803793485836) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161191059) (lf 10469408796) (lf 1044939574134636606) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 125357748158536) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690051105) (lf 1130500274633703462) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260721) (lf 936830091722489876) (lf 3260721) (lf 3260721))) (node (node (lf 990878240020267148) (lf 102266124582956) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042054213) (lf 123153758814298) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805324288167) (lf 1130531062570352702) (lf 135805324288167) (lf 135805324288167)) (node (lf 3514795) (lf 738675003700281370) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 123154631229492) (lf 101166076330020) (lf 1597575)) (node (lf 7046733833) (lf 136347495645236) (lf 7046733833) (lf 7046733833)) (node (lf 909391) (lf 666609718516678668) (lf 909391) (lf 909391)) (node (lf 1728691) (lf 8781397851398063046664) (lf 1728691) (lf 1728691))) (node (node (lf 647185) (lf 15033171979) (lf 882806693846089776) (lf 647185)) (node (lf 16040468655) (lf 8265042170506912530496) (lf 16040468655) (lf 16040468655)) (node (lf 53332287332425) (lf 1130511268944838682) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326211) (lf 855760899175350284) (lf 3326211) (lf 3326211))) (node (node (lf 10537312389) (lf 105563585773596) (lf 999913472794493008) (lf 10537312389)) (node (lf 1564735) (lf 7114276940) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 1130500274902138922) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 101165002588180) (lf 3277119) (lf 3277119))) (node (node (lf 10671579287) (lf 94565114150956) (lf 10671579287) (lf 10671579287)) (node (lf 8412670170696942895236) (lf 1026943868799320160) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258185) (lf 1130525566220091472) (lf 7047258185) (lf 7047258185)) (node (lf 3309935) (lf 855785094605422618) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630683653) (lf 102263641948218) (lf 828755801064947750) (lf 4630683653)) (node (lf 837765199746654346) (lf 16643981364) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 123709085524113) (lf 1130525561656688652) (lf 123709085524113) (lf 123709085524113)) (node (lf 136905775456441) (lf 7231979435594699227144) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1433759) (lf 126452897923174) (lf 1044931877553242160) (lf 1433759)) (node (lf 105564995960976) (lf 1008911876090445888) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510321755) (lf 138002265882656) (lf 6510321755) (lf 6510321755)) (node (lf 3326221) (lf 7453250294686092181516) (lf 3326221) (lf 3326221))) (node (node (lf 1269787) (lf 9150539909450900865052) (lf 1269787) (lf 1269787)) (node (lf 105565935485086) (lf 868428) (lf 105565935485086) (lf 105565935485086)) (node (lf 59930162520133) (lf 1130507971886301232) (lf 59930162520133) (lf 59930162520133)) (node (lf 3457353) (lf 101165136347158) (lf 3457353) (lf 3457353))) (node (node (lf 2617548835) (lf 1116987273641672748) (lf 2617548835) (lf 2617548835)) (node (lf 7047028745) (lf 15435907174) (lf 7047028745) (lf 7047028745)) (node (lf 61030076801067) (lf 630578716770140168) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539321) (lf 101166210138144) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4899020805) (lf 6040420363) (lf 7674701309857208188966) (lf 4899020805)) (node (lf 97318390292621) (lf 109963645616186) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 1103509461987557396) (lf 1744981) (lf 1744981)) (node (lf 1711434936395595868) (lf 8781695088973470040072) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 11879456909) (lf 7084324429206577840156) (lf 114361558040656) (lf 11879456909)) (node (lf 4228276263) (lf 105561572851776) (lf 4228276263) (lf 4228276263)) (node (lf 69825498701915) (lf 134702523777060) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375389) (lf 1044912086343942156) (lf 3375389) (lf 3375389))) (node (node (lf 837755303000948874) (lf 10469851164) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 565315) (lf 1008922873220038740) (lf 565315) (lf 565315)) (node (lf 9003074085041039229092) (lf 134704134553680) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490133) (lf 936849887629803542) (lf 3490133) (lf 3490133))) (node (node (lf 29140078338083) (lf 11543756844) (lf 29140078338083) (lf 29140078338083)) (node (lf 50032947060803) (lf 138003608412254) (lf 50032947060803) (lf 50032947060803)) (node (lf 1957999) (lf 6493929528659879837704) (lf 1957999) (lf 1957999)) (node (lf 3539327) (lf 999903577189629984) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 286739) (lf 11543085067) (lf 8781397866791225835556) (lf 286739)) (node (lf 1035923583015338118) (lf 8456339508) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114947140) (lf 1103489669972656136) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007267) (lf 828752500516749320) (lf 2007267) (lf 2007267))) (node (node (lf 81000834017446539126980612) (lf 9329000538) (lf 8560081977201117233194) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 9150593969139103825978) (lf 3288719399) (lf 3288719399)) (node (lf 778329) (lf 1103503964563554326) (lf 778329) (lf 778329)) (node (lf 17249018081) (lf 6125012663782550487052) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161240211) (lf 837755298638151708) (lf 8781695118660283990078) (lf 14161240211)) (node (lf 102816351084699) (lf 13422641224) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287299617) (lf 1103489671985922086) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424565) (lf 7674584206371291693076) (lf 3424565) (lf 3424565))) (node (node (lf 990895282651824268) (lf 864785693569187884) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 97926681079912863791333380) (lf 126450951569498) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108013067185963174) (lf 1130525565414785092) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3457381) (lf 855768595756744730) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597587) (lf 1138740) (lf 7674701308757696561188) (lf 1597587)) (node (lf 1400875) (lf 15033172020) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 1130485979237498892) (lf 16040730831) (lf 16040730831)) (node (lf 958565) (lf 828759097586614280) (lf 958565) (lf 958565))) (node (node (lf 9961593105864873607178) (lf 123153758814219) (lf 999900284157935664) (lf 9961593105864873607178)) (node (lf 12819226791) (lf 105559156686912) (lf 12819226791) (lf 12819226791)) (node (lf 52233044189267) (lf 1130531060154433562) (lf 52233044189267) (lf 52233044189267)) (node (lf 3547567) (lf 76971719786508) (lf 3547567) (lf 3547567))) (node (node (lf 954848892909928580) (lf 8265042150715703230492) (lf 8781695128555888640080) (lf 954848892909928580)) (node (lf 4362592287) (lf 1026943867054456908) (lf 4362592287) (lf 4362592287)) (node (lf 6778806307) (lf 1130511270018580522) (lf 6778806307) (lf 6778806307)) (node (lf 3440961) (lf 7674728321559367811092) (lf 3440961) (lf 3440961))) (node (node (lf 14966579351) (lf 954857685043019820) (lf 14966579351) (lf 14966579351)) (node (lf 843849) (lf 1117015860944126048) (lf 843849) (lf 843849)) (node (lf 136904835915977) (lf 1130534362313244752) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391859) (lf 8191210137324945391642) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074084997) (lf 1116994971498381370) (lf 828759099599880230) (lf 11074084997)) (node (lf 26941055131685) (lf 864793388137316410) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159329751184) (lf 137998641659924) (lf 123159329751184) (lf 123159329751184)) (node (lf 1153058410315284664) (lf 8560145008904202862600) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1187857) (lf 1138794) (lf 104465953390654) (lf 1187857)) (node (lf 3959857203) (lf 12885639232) (lf 3959857203) (lf 3959857203)) (node (lf 6510321749) (lf 16845045792) (lf 6510321749) (lf 6510321749)) (node (lf 3260687) (lf 792710506137124876) (lf 3260687) (lf 3260687))) (node (node (lf 50031738740763) (lf 10469720092) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926223028272) (lf 136347898544204) (lf 175926223028272) (lf 175926223028272)) (node (lf 107598678076773038304280644) (lf 1130517867491098672) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342667) (lf 6493992586751244533782) (lf 3342667) (lf 3342667))) (node (node (lf 6644129827) (lf 123156845821996) (lf 6644129827) (lf 6644129827)) (node (lf 57730333745161) (lf 1032298) (lf 57730333745161) (lf 57730333745161)) (node (lf 109412288176133265261609002) (lf 6493884492663606050824) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391869) (lf 1044926379994693664) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13490069641) (lf 9329000524) (lf 8781505954281794551846) (lf 13490069641)) (node (lf 103915460059277) (lf 1035930175722324026) (lf 103915460059277) (lf 103915460059277)) (node (lf 48933972254741) (lf 137998775877654) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056381) (lf 6051198665889813790732) (lf 2056381) (lf 2056381))) (node (node (lf 14027202705) (lf 8264916049926136627228) (lf 127555697705048) (lf 14027202705)) (node (lf 170428463464486) (lf 13422395464) (lf 170428463464486) (lf 170428463464486)) (node (lf 69825498701855) (lf 1103492970386636836) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244321) (lf 675621313871790100) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236557) (lf 864785690750517292) (lf 18143888236557) (lf 18143888236557)) (node (lf 680003) (lf 126458065109076) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 16845832280) (lf 1892455) (lf 1892455)) (node (lf 3359067) (lf 855766398478565398) (lf 3359067) (lf 3359067))) (node (node (lf 6778429477) (lf 105559156588596) (lf 6778429477) (lf 6778429477)) (node (lf 58829979607107) (lf 1130485978969063432) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503584176538181550126) (lf 7674521149379438624776) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 85771235835932) (lf 1044942872669356064) (lf 85771235835932) (lf 85771235835932))))) (node (node (node (node (lf 1106053) (lf 94566456066059) (lf 7010555471708161441828) (lf 1106053)) (node (lf 3288653861) (lf 116555346772020) (lf 3288653861) (lf 3288653861)) (node (lf 5436465227) (lf 134699301928968) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 8560027915313891016712) (lf 2023651) (lf 2023651))) (node (node (lf 6346382602072256233604) (lf 136348502523994) (lf 855777393594843178) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 1035930175990972474) (lf 4228243499) (lf 4228243499)) (node (lf 778263) (lf 1130534358420930582) (lf 778263) (lf 778263)) (node (lf 3162371) (lf 7010456379322219577356) (lf 3162371) (lf 3162371))) (node (node (lf 46732801122323) (lf 837755301054070812) (lf 1044942872669519940) (lf 46732801122323)) (node (lf 9224218816401005428890) (lf 1008922871206674508) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025212113) (lf 1130517866820010022) (lf 123710025212113) (lf 123710025212113)) (node (lf 3359031) (lf 7674593213570546450452) (lf 3359031) (lf 3359031))) (node (node (lf 4228128799) (lf 900814489514475564) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 136347495776346) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755045) (lf 1130517869235929162) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424615) (lf 6272631660065350516762) (lf 3424615) (lf 3424615)))) (node (node (node (lf 872488965) (lf 9329164340) (lf 7453367401470543560740) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 15301640244) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1071978771065200842) (lf 1130493675819008012) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2007269) (lf 8560081958509419560968) (lf 2007269) (lf 2007269))) (node (node (lf 1433745) (lf 15301640203) (lf 8560145030894435418160) (lf 1433745)) (node (lf 1450033) (lf 105560230428736) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 137999849668640) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 8560027917512914272268) (lf 3227913) (lf 3227913))) (node (node (lf 10134659209) (lf 1008892084881031196) (lf 10134659209) (lf 10134659209)) (node (lf 69823216705583) (lf 1117015860944044108) (lf 69823216705583) (lf 69823216705583)) (node (lf 15504023779) (lf 138000118513706) (lf 15504023779) (lf 15504023779)) (node (lf 3178821) (lf 8560226080294565445652) (lf 3178821) (lf 3178821))) (node (node (lf 53330676293661) (lf 116559775957036) (lf 53330676293661) (lf 53330676293661)) (node (lf 5973286981) (lf 1117015861346893920) (lf 5973286981) (lf 5973286981)) (node (lf 1117020816129425608) (lf 138004682096728) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539315) (lf 999883785980543002) (lf 3539315) (lf 3539315)))) (node (node (node (lf 13221601413) (lf 12886007872) (lf 855785095410728998) (lf 13221601413)) (node (lf 59926403964941) (lf 8412580091001303466042) (lf 59926403964941) (lf 59926403964941)) (node (lf 696403) (lf 1103478675661520916) (lf 696403) (lf 696403)) (node (lf 1040507) (lf 882780299661443080) (lf 1040507) (lf 1040507))) (node (node (lf 5435957261) (lf 16644104312) (lf 936856486981271620) (lf 5435957261)) (node (lf 417811) (lf 123158187999296) (lf 417811) (lf 417811)) (node (lf 6241820701) (lf 138004682096672) (lf 6241820701) (lf 6241820701)) (node (lf 3227925) (lf 909828289194442764) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897477251082) (lf 123155772080156) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 141300197695665) (lf 116555346821204) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678076773038304034852) (lf 1103509463866605616) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3539277) (lf 7010510428015306260502) (lf 3539277) (lf 3539277))) (node (node (lf 15235063971) (lf 125355869110316) (lf 15235063971) (lf 15235063971)) (node (lf 128106595131529) (lf 137998776573974) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742821) (lf 5682263782215928414216) (lf 7315742821) (lf 7315742821)) (node (lf 3506557) (lf 936845484885409824) (lf 3506557) (lf 3506557)))) (node (node (node (lf 221195) (lf 1026937272333533268) (lf 936839987864404006) (lf 221195)) (node (lf 103915728511117) (lf 8265096210403906191418) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762974726248130400518164) (lf 1130494776001740822) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105533) (lf 828743704692031500) (lf 2105533) (lf 2105533))) (node (node (lf 1812111379) (lf 94568469331996) (lf 1071984267011932264) (lf 1812111379)) (node (lf 1531963) (lf 116561655005256) (lf 1531963) (lf 1531963)) (node (lf 15034212558) (lf 999889285082234916) (lf 15034212558) (lf 15034212558)) (node (lf 3162411) (lf 828747003763834900) (lf 3162411) (lf 3162411))) (node (node (lf 51129505521685) (lf 1008900880973856812) (lf 51129505521685) (lf 51129505521685)) (node (lf 14161584323) (lf 116556689129556) (lf 14161584323) (lf 14161584323)) (node (lf 7449927779) (lf 134706147819630) (lf 7449927779) (lf 7449927779)) (node (lf 3490139) (lf 909809594007109654) (lf 3490139) (lf 3490139))) (node (node (lf 125905692565637) (lf 12885426228) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385788735498) (lf 1103472077786349576) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040706222) (lf 693629111553441800) (lf 16040706222) (lf 16040706222)) (node (lf 10470088732) (lf 1044949469739221024) (lf 10470088732) (lf 10470088732))))) (node (node (node (node (lf 1597573) (lf 116557292929076) (lf 8560081973902582349860) (lf 1597573)) (node (lf 7046832167) (lf 123151745499188) (lf 7046832167) (lf 7046832167)) (node (lf 647243) (lf 1103509461182251016) (lf 647243) (lf 647243)) (node (lf 2056403) (lf 7010510420318724866056) (lf 2056403) (lf 2056403))) (node (node (lf 774704907278172292) (lf 9329164378) (lf 936842186887659562) (lf 774704907278172292)) (node (lf 7449600047) (lf 1116994970223198266) (lf 7449600047) (lf 7449600047)) (node (lf 8120901717) (lf 1130496975293464602) (lf 8120901717) (lf 8120901717)) (node (lf 3227907) (lf 8781343810401557757964) (lf 3227907) (lf 3227907))) (node (node (lf 10182981046450943836164) (lf 864776896402423836) (lf 999910174259609674) (lf 10182981046450943836164)) (node (lf 12685107357) (lf 14227767372) (lf 12685107357) (lf 12685107357)) (node (lf 140752589668572) (lf 1103509463195516966) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359035) (lf 7674638249566820237332) (lf 3359035) (lf 3359035))) (node (node (lf 6375596059) (lf 954857684640301100) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 136347898544218) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121032807) (lf 114357061746768) (lf 8121032807) (lf 8121032807)) (node (lf 3457387) (lf 8191102050933888303130) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1409392645) (lf 102263641817146) (lf 8191291207615796346916) (lf 1409392645)) (node (lf 102816082665643) (lf 126452293746740) (lf 102816082665643) (lf 102816082665643)) (node (lf 101553310987325458780586000) (lf 1130500272888872972) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1693419988130267224) (lf 101164197281800) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1695883) (lf 15436144742) (lf 936845485422542896) (lf 1695883)) (node (lf 106114751766673) (lf 8265096213702441074752) (lf 106114751766673) (lf 106114751766673)) (node (lf 104576584825608357357895706) (lf 16443179040) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195149) (lf 747674509863337996) (lf 3195149) (lf 3195149))) (node (node (lf 10067542152) (lf 85770363306012) (lf 10067542152) (lf 10067542152)) (node (lf 864796144299262110) (lf 1117018059967332428) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504007331) (lf 1103512761998884906) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 6125012669280108625942) (lf 3211591) (lf 3211591))) (node (node (lf 87046201075363972919820304) (lf 1026915279752085548) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7047094345) (lf 1117018059967381604) (lf 7047094345) (lf 7047094345)) (node (lf 61030211084331) (lf 1103512766159634536) (lf 61030211084331) (lf 61030211084331)) (node (lf 3424633) (lf 855774093314916384) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122439) (lf 105561572507659) (lf 101166210547750) (lf 1122439)) (node (lf 11068262641749675245580) (lf 864793391492759610) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 679955) (lf 1130507970007253012) (lf 679955) (lf 679955)) (node (lf 2056379) (lf 8191291192222633558024) (lf 2056379) (lf 2056379))) (node (node (lf 3288604689) (lf 1032203) (lf 936859785516154954) (lf 3288604689)) (node (lf 1387172460461703204) (lf 1035933474525855808) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101304989) (lf 1130496975964553252) (lf 15101304989) (lf 15101304989)) (node (lf 3244315) (lf 882782498684698636) (lf 3244315) (lf 3244315))) (node (node (lf 102815008776339) (lf 1026906485403975708) (lf 102815008776339) (lf 102815008776339)) (node (lf 1153027620231151792) (lf 8486511196778003169364) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 130307766132901) (lf 104465953628222) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260753) (lf 792716003695263766) (lf 3260753) (lf 3260753))) (node (node (lf 12013887651) (lf 11543593004) (lf 12013887651) (lf 12013887651)) (node (lf 1044949476249731208) (lf 138000118751274) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315693613) (lf 6493920521460625080328) (lf 7315693613) (lf 7315693613)) (node (lf 3408255) (lf 12348751904) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1269899) (lf 14228217940) (lf 999890383050309670) (lf 1269899)) (node (lf 6936768500368374268044) (lf 954865384040333370) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510330671253) (lf 134702523662358) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941725) (lf 7674512144379207122956) (lf 1941725) (lf 1941725))) (node (node (lf 5570256915) (lf 85767007666204) (lf 8781560010671462629438) (lf 5570256915)) (node (lf 32439015923739) (lf 1008916274808094792) (lf 32439015923739) (lf 32439015923739)) (node (lf 123160269275294) (lf 1103512761596231716) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391789) (lf 738671705165398036) (lf 3391789) (lf 3391789))) (node (node (lf 86322065875085) (lf 94566456131628) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505150531) (lf 1035951066443415642) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407277777123) (lf 1130517868430622782) (lf 131407277777123) (lf 131407277777123)) (node (lf 3318163) (lf 8560226081394077073430) (lf 3318163) (lf 3318163))) (node (node (lf 125355399856260) (lf 1117002666804314164) (lf 125355399856260) (lf 125355399856260)) (node (lf 113263322349706) (lf 1130494775062216712) (lf 113263322349706) (lf 113263322349706)) (node (lf 1007699) (lf 792708304429383688) (lf 1007699) (lf 1007699)) (node (lf 85770362912779) (lf 1044957166320730144) (lf 85770362912779) (lf 85770362912779)))))) (node (node (node (node (node (lf 286725) (lf 1035922481624170540) (lf 7674593222366639472676) (lf 286725)) (node (lf 385063) (lf 7114162228) (lf 385063) (lf 385063)) (node (lf 42336231399437) (lf 138001058430984) (lf 42336231399437) (lf 42336231399437)) (node (lf 13651140117477859147826) (lf 6125057697579801018376) (lf 13651140117477859147826) (lf 13651140117477859147826))) (node (node (lf 42334217805837) (lf 126452897726554) (lf 8781695105466144456742) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 102263037837370) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1098999269653250196) (lf 1130517865746268182) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1720444884832075870) (lf 5682272791614206427148) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 10403111059) (lf 85770363109404) (lf 1071961172301512766) (lf 10403111059)) (node (lf 105016045559979) (lf 9150611991234194735176) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690018385) (lf 134702523793446) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309873) (lf 81369766297620) (lf 3309873) (lf 3309873))) (node (node (lf 990895282651873428) (lf 837764097147093036) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 55531042086981) (lf 125351439925338) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365787996386) (lf 1130534361105285182) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3375461) (lf 747682203089240090) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1204363) (lf 126453166161972) (lf 999900283352629284) (lf 1204363)) (node (lf 7046832137) (lf 8456454196) (lf 7046832137) (lf 7046832137)) (node (lf 7449862223) (lf 1103463281961631756) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 6494019600652427411464) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 253963) (lf 15033524320) (lf 909828291610361904) (lf 253963)) (node (lf 11745452199) (lf 109964048269376) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769429) (lf 1130514567479771162) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 882782497342226444) (lf 3350935) (lf 3350935))) (node (node (lf 14295474325) (lf 864776898818342940) (lf 1044949469739286608) (lf 14295474325)) (node (lf 4362592315) (lf 737356) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 138001058709546) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 999900282278887444) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 11543347244) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276495052932) (lf 126458870415456) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121032777) (lf 1103509466014089296) (lf 8121032777) (lf 8121032777)) (node (lf 3342703) (lf 936849887898239002) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4630814725) (lf 102263910383674) (lf 7010528451209908797478) (lf 4630814725)) (node (lf 837764100167843978) (lf 1032244) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 123159329751240) (lf 1130534357749841932) (lf 123159329751240) (lf 123159329751240)) (node (lf 141303956185273) (lf 7453340364479616499720) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1695903) (lf 126452293746699) (lf 882809992917844030) (lf 1695903)) (node (lf 105564995944592) (lf 1026926274868363328) (lf 105564995944592) (lf 105564995944592)) (node (lf 6241869909) (lf 134704133701664) (lf 6241869909) (lf 6241869909)) (node (lf 3162383) (lf 765688908372852748) (lf 3162383) (lf 3162383))) (node (node (lf 32437539397651) (lf 1008892084881145884) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015844126878) (lf 136347495776332) (lf 105015844126878) (lf 105015844126878)) (node (lf 55531981545509) (lf 1103489672657010736) (lf 55531981545509) (lf 55531981545509)) (node (lf 3195211) (lf 82469277925398) (lf 3195211) (lf 3195211))) (node (node (lf 2885984291) (lf 94566456442924) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874309) (lf 136354877866086) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030076604459) (lf 6051162634893771505672) (lf 61030076604459) (lf 61030076604459)) (node (lf 3187075) (lf 936839987327189024) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4899086345) (lf 9328869452) (lf 855775194571587622) (lf 4899086345)) (node (lf 130304007577771) (lf 900822188511789114) (lf 130304007577771) (lf 130304007577771)) (node (lf 51132995625029) (lf 1130531059751780372) (lf 51132995625029) (lf 51132995625029)) (node (lf 2105595) (lf 5534689831825006821388) (lf 2105595) (lf 2105595))) (node (node (lf 14026940557) (lf 774704902915325980) (lf 1044949475108126800) (lf 14026940557)) (node (lf 4228276247) (lf 136352327729216) (lf 4228276247) (lf 4228276247)) (node (lf 6510338127) (lf 101166076616740) (lf 6510338127) (lf 6510338127)) (node (lf 3522845) (lf 8781695091172493295628) (lf 3522845) (lf 3522845))) (node (node (lf 837756402512576650) (lf 85770363551772) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5033730115) (lf 125358553464916) (lf 5033730115) (lf 5033730115)) (node (lf 9003056068993060733092) (lf 138002669437008) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3539285) (lf 999900282413105174) (lf 3539285) (lf 3539285))) (node (node (lf 55528894275619) (lf 102261695397940) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829040083011) (lf 138004682154094) (lf 58829040083011) (lf 58829040083011)) (node (lf 69826438324327) (lf 828744803935240200) (lf 69826438324327) (lf 69826438324327)) (node (lf 85771235524636) (lf 1044939574134423584) (lf 85771235524636) (lf 85771235524636))))) (node (node (node (node (lf 548883) (lf 11543863340) (lf 765702102512386084) (lf 548883)) (node (lf 126455045701766) (lf 116554273030196) (lf 126455045701766) (lf 126455045701766)) (node (lf 100344827939109294114947084) (lf 1130511267736879112) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2007251) (lf 7010501413119470108680) (lf 2007251) (lf 2007251))) (node (node (lf 81000834017453136398098442) (lf 1106010) (lf 855785095679164458) (lf 81000834017453136398098442)) (node (lf 4228259887) (lf 1008908579568877626) (lf 4228259887) (lf 4228259887)) (node (lf 6376071191) (lf 1130525562327777302) (lf 6376071191) (lf 6376071191)) (node (lf 17249018049) (lf 6272586616372495335436) (lf 17249018049) (lf 17249018049))) (node (node (lf 7748434236364146507923) (lf 8412553052910864777244) (lf 936856480538820676) (lf 7748434236364146507923)) (node (lf 9224227824150620029098) (lf 136352864600136) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12986944728738600517712) (lf 1130511269750145062) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473717) (lf 8560027921910960783380) (lf 3473717) (lf 3473717))) (node (node (lf 1302559) (lf 105564659515436) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 15435874394) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365787996326) (lf 1103509465208782916) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3506533) (lf 909811792090497050) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597603) (lf 136348502523956) (lf 855774095059959844) (lf 1597603)) (node (lf 58827831877675) (lf 1117015860944044084) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 1130488178260787212) (lf 14966972619) (lf 14966972619)) (node (lf 958549) (lf 7010555456314998652936) (lf 958549) (lf 958549))) (node (node (lf 1187979) (lf 123154631475296) (lf 1044936280431722544) (lf 1187979)) (node (lf 16040452263) (lf 1008911876090331200) (lf 16040452263) (lf 16040452263)) (node (lf 52233044189211) (lf 1130534358689366042) (lf 52233044189211) (lf 52233044189211)) (node (lf 3383707) (lf 1044912086343483404) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 109961632350236) (lf 1044957166320730200) (lf 1237015)) (node (lf 8523358271) (lf 1035951066443415628) (lf 8523358271) (lf 8523358271)) (node (lf 7181492323) (lf 1103492970789290026) (lf 7181492323) (lf 7181492323)) (node (lf 3473729) (lf 882786896731209748) (lf 3473729) (lf 3473729))) (node (node (lf 14966841503) (lf 8412670155297269645356) (lf 14966841503) (lf 14966841503)) (node (lf 1468229558850879554) (lf 123153758896224) (lf 1468229558850879554) (lf 1468229558850879554)) (node (lf 136904835899593) (lf 134705073340504) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424627) (lf 7674755346455666966554) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221568645) (lf 102263910547514) (lf 7010555472807673069606) (lf 13221568645)) (node (lf 26941055131661) (lf 7822284280641524072506) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229322158224) (lf 1103472078591655956) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1121531563521933496) (lf 8781505937789120135176) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1140957193) (lf 136348502524010) (lf 999903583229689918) (lf 1140957193)) (node (lf 3557187603) (lf 105561572720704) (lf 3557187603) (lf 3557187603)) (node (lf 6510321741) (lf 134705073340448) (lf 6510321741) (lf 6510321741)) (node (lf 3293455) (lf 8560081960708442816524) (lf 3293455) (lf 3293455))) (node (node (lf 50031738707987) (lf 85770363420700) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926223028256) (lf 1008922871206723668) (lf 175926223028256) (lf 175926223028256)) (node (lf 107598678076773038304280612) (lf 134701986283568) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391821) (lf 828752501456273430) (lf 3391821) (lf 3391821))) (node (node (lf 11208532131) (lf 9150593961442522431532) (lf 11208532131) (lf 11208532131)) (node (lf 99135754527527676485861384) (lf 136347898544234) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 109412288167125515646877738) (lf 7010393326728413020168) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3416479) (lf 1071947978161569824) (lf 3416479) (lf 3416479)))) (node (node (node (lf 900799099506311300) (lf 1105996) (lf 7674728331454972461094) (lf 900799099506311300)) (node (lf 130303739125901) (lf 102261695545402) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400632900) (lf 1103472078725873686) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105589) (lf 6124985642184786214924) (lf 2105589) (lf 2105589))) (node (node (lf 936845489248239752) (lf 8412490002516081475612) (lf 130854232637528) (lf 936845489248239752)) (node (lf 170428463464470) (lf 1117002666804346952) (lf 170428463464470) (lf 170428463464470)) (node (lf 8523604059) (lf 1130514568150859812) (lf 8523604059) (lf 8523604059)) (node (lf 3277089) (lf 6051225691885624573972) (lf 3277089) (lf 3277089))) (node (node (lf 51129505521691) (lf 94563100688428) (lf 51129505521691) (lf 51129505521691)) (node (lf 5570650179) (lf 1035944470984310868) (lf 5570650179) (lf 5570650179)) (node (lf 7449944167) (lf 134705074077790) (lf 7449944167) (lf 7449944167)) (node (lf 3391835) (lf 8191210135125922136086) (lf 3391835) (lf 3391835))) (node (node (lf 29140078338053) (lf 1026926274868150324) (lf 29140078338053) (lf 29140078338053)) (node (lf 99739700883462732043010058) (lf 1130488177992351752) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040902862) (lf 675614716802023432) (lf 16040902862) (lf 16040902862)) (node (lf 1026906486276390940) (lf 111056580591648) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 1138821) (lf 94567329153068) (lf 7674638258362913259556) (lf 1138821)) (node (lf 2617548809) (lf 14227767348) (lf 2617548809) (lf 2617548809)) (node (lf 663631) (lf 137997836812296) (lf 663631) (lf 663631)) (node (lf 2023635) (lf 6272640657369000624136) (lf 2023635) (lf 2023635))) (node (node (lf 702640716170477700) (lf 136348770959450) (lf 8781505956480817807402) (lf 702640716170477700)) (node (lf 7449468971) (lf 126456320278586) (lf 7449468971) (lf 7449468971)) (node (lf 1540282755513466902) (lf 137999044313114) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 3187075) (lf 7453178237092054122508) (lf 3187075) (lf 3187075))) (node (node (lf 46732801187861) (lf 7379562406379015110684) (lf 8781695121958818873412) (lf 46732801187861)) (node (lf 9224227823600260169882) (lf 1026937269984591948) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345490641) (lf 134701315194918) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408183) (lf 747678907909849108) (lf 3408183) (lf 3408183))) (node (node (lf 6375612447) (lf 900814490588217388) (lf 6375612447) (lf 6375612447)) (node (lf 125908377215173) (lf 8456585306) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273498697) (lf 138002265997386) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457383) (lf 6493992588950267789338) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1409359877) (lf 864793392365174842) (lf 7674728330355460833316) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 1117018059967332404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 1130494775330652172) (lf 1712209) (lf 1712209)) (node (lf 2007253) (lf 855785093397463048) (lf 2007253) (lf 2007253))) (node (node (lf 1695889) (lf 15301959780) (lf 882802289893998640) (lf 1695889)) (node (lf 4362477613) (lf 12885524544) (lf 4362477613) (lf 4362477613)) (node (lf 50033349713947) (lf 138000118136864) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260681) (lf 6494001588452941152268) (lf 3260681) (lf 3260681))) (node (node (lf 12416376981) (lf 1026906483658948636) (lf 12416376981) (lf 12416376981)) (node (lf 96114251527134608856825886) (lf 123153758814284) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15369789635) (lf 1103503965905731626) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 8781587009179482718228) (lf 3227973) (lf 3227973))) (node (node (lf 10625612834976808796176) (lf 9150539918246993887276) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7047028805) (lf 126459138850916) (lf 7047028805) (lf 7047028805)) (node (lf 136355080093896) (lf 1103509466953613406) (lf 136355080093896) (lf 136355080093896)) (node (lf 3252619) (lf 747687700647411744) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 12885426187) (lf 882806693175001126) (lf 11074183301)) (node (lf 26941055082509) (lf 8486367067296275890234) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 1130500273425743892) (lf 6107603027) (lf 6107603027)) (node (lf 1007723) (lf 8560172030501967134728) (lf 1007723) (lf 1007723))) (node (node (lf 2214731785) (lf 16643981323) (lf 107764488273988) (lf 2214731785)) (node (lf 12550824099) (lf 1008911878103760960) (lf 12550824099) (lf 12550824099)) (node (lf 6241755165) (lf 1103473179177041956) (lf 6241755165) (lf 6241755165)) (node (lf 3277077) (lf 936849886958714892) (lf 3277077) (lf 3277077))) (node (node (lf 85232590957989897410068490) (lf 8486529180390187106332) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 869299194305118384) (lf 14227816532) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 128108474425541) (lf 1130531061630828592) (lf 128108474425541) (lf 128108474425541)) (node (lf 3178833) (lf 7674593214670058078230) (lf 3178833) (lf 3178833))) (node (node (lf 11476983971) (lf 9150611975841031946284) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035209) (lf 137999045009434) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742797) (lf 666607513789169672) (lf 7315742797) (lf 7315742797)) (node (lf 3539325) (lf 96762929217568) (lf 3539325) (lf 3539325)))) (node (node (node (lf 352267) (lf 1035944471588290644) (lf 8191291208715307974694) (lf 352267)) (node (lf 130304007577741) (lf 954865382698156090) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330785989) (lf 1130496975025029142) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007277) (lf 7010429357724455305228) (lf 2007277) (lf 2007277))) (node (node (lf 5570207763) (lf 9150359765465805717532) (lf 7674728344649111994430) (lf 5570207763)) (node (lf 34638576115755) (lf 9150539933640156676168) (lf 34638576115755) (lf 34638576115755)) (node (lf 123160269275294) (lf 1103503965503078436) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195179) (lf 7010456383720266088468) (lf 3195179) (lf 3195179))) (node (node (lf 51129505521677) (lf 94565113954348) (lf 51129505521677) (lf 51129505521677)) (node (lf 15235326147) (lf 136353669906516) (lf 15235326147) (lf 15235326147)) (node (lf 6913024039) (lf 138004682702958) (lf 6913024039) (lf 6913024039)) (node (lf 3539291) (lf 8560199059796312801302) (lf 3539291) (lf 3539291))) (node (node (lf 94569074278532) (lf 105561572507700) (lf 94569074278532) (lf 94569074278532)) (node (lf 113263322349706) (lf 1130493675550572552) (lf 113263322349706) (lf 113263322349706)) (node (lf 131407076245678) (lf 7010456377123196321800) (lf 131407076245678) (lf 131407076245678)) (node (lf 10469212171) (lf 122052099637280) (lf 10469212171) (lf 10469212171))))) (node (node (node (node (lf 1138823) (lf 116557561364532) (lf 8781442902787499622436) (lf 1138823)) (node (lf 7046750217) (lf 125351037190196) (lf 7046750217) (lf 7046750217)) (node (lf 6375989323) (lf 1130531058946473992) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 7453232278088559411208) (lf 2056371) (lf 2056371))) (node (node (lf 139275) (lf 123154362876000) (lf 1044928579018358826) (lf 139275)) (node (lf 11879702699) (lf 102263037968442) (lf 11879702699) (lf 11879702699)) (node (lf 6510288969) (lf 1130500273828397082) (lf 6510288969) (lf 6510288969)) (node (lf 3260675) (lf 738667307118886924) (lf 3260675) (lf 3260675))) (node (node (lf 10537312403) (lf 8265006121918684200988) (lf 1071967769371279434) (lf 10537312403)) (node (lf 12953559213) (lf 1117009263874179148) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942032) (lf 1130531060959739942) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391803) (lf 8560081965106489327636) (lf 3391803) (lf 3391803))) (node (node (lf 4228112407) (lf 94564040409132) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276696404162) (lf 1026943867457142880) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274569) (lf 134704133767248) (lf 7047274569) (lf 7047274569)) (node (lf 3506539) (lf 6494019610548032061466) (lf 3506539) (lf 3506539)))) (node (node (node (lf 2483134469) (lf 102263910252602) (lf 8560226089090658467876) (lf 2483134469)) (node (lf 102815948431523) (lf 868404) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396576851988690042896) (lf 1130507969470382092) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 206716307144808) (lf 999900281473581064) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1302663) (lf 15435874315) (lf 8191291214212866113584) (lf 1302663)) (node (lf 864788446912544912) (lf 8412670166292385923136) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584816600607743361050) (lf 16845832224) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244301) (lf 8560036924712169029644) (lf 3244301) (lf 3244301))) (node (node (lf 12349259924) (lf 8265096193911231774748) (lf 12349259924) (lf 12349259924)) (node (lf 105565935583406) (lf 125352782102604) (lf 105565935583406) (lf 105565935583406)) (node (lf 1035953273856082082) (lf 1130534359763107882) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227975) (lf 828747003898052630) (lf 3227975) (lf 3227975))) (node (node (lf 10625756967207516225552) (lf 1035922479141044268) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5436416009) (lf 125352782151780) (lf 5436416009) (lf 5436416009)) (node (lf 59930565173323) (lf 1130534363923857512) (lf 59930565173323) (lf 59930565173323)) (node (lf 3449251) (lf 882795691481792544) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1237127) (lf 1008916276754251848) (lf 999900283486847014) (lf 1237127)) (node (lf 11068532857727317475340) (lf 900822186095870010) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916739) (lf 1130514567077117972) (lf 14295916739) (lf 14295916739)) (node (lf 1007725) (lf 8560226073697495678984) (lf 1007725) (lf 1007725))) (node (node (lf 5436088337) (lf 1138814) (lf 111063023157322) (lf 5436088337)) (node (lf 1387172460461703188) (lf 126456722931776) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14832803997) (lf 792723702222815268) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 8560172032700990390284) (lf 3277083) (lf 3277083))) (node (node (lf 6862900449933387776138) (lf 1035913683316555804) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1153027620231119024) (lf 1008922871877861460) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 128108474179749) (lf 138001461477438) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342673) (lf 8191147084731138834454) (lf 3342673) (lf 3342673))) (node (node (lf 15235113123) (lf 1116987273641803820) (lf 15235113123) (lf 15235113123)) (node (lf 127556839309448) (lf 138001460928574) (lf 127556839309448) (lf 127556839309448)) (node (lf 7315497005) (lf 7674512142180183867400) (lf 7315497005) (lf 7315497005)) (node (lf 3441023) (lf 122058139484192) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1400971) (lf 1117009264881107028) (lf 1044926379995103270) (lf 1400971)) (node (lf 8707709976289488486564) (lf 1008908577555562554) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1098999269653364932) (lf 138001058545686) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1941693) (lf 666609716570521612) (lf 1941693) (lf 1941693))) (node (node (lf 10134659219) (lf 954848888547082268) (lf 936853182003937342) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 123158724870216) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14966964382) (lf 1130534359360454692) (lf 14966964382) (lf 14966964382)) (node (lf 3457325) (lf 765693303332274196) (lf 3457325) (lf 3457325))) (node (node (lf 121506572230805) (lf 7084387488397454164012) (lf 121506572230805) (lf 121506572230805)) (node (lf 55531042021443) (lf 123152416637018) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608643239) (lf 134702925807678) (lf 128108608643239) (lf 128108608643239)) (node (lf 3408225) (lf 1044917583902081046) (lf 3408225) (lf 3408225))) (node (node (lf 1026915284114751620) (lf 116553870311476) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 1130496974085505032) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007667) (lf 882780298318970888) (lf 1007667) (lf 1007667)) (node (lf 85771236130844) (lf 1071984262045827104) (lf 85771236130844) (lf 85771236130844)))))) (node (node (node (node (node (lf 548869) (lf 94565113888779) (lf 747687704002871332) (lf 548869)) (node (lf 843815) (lf 622644) (lf 843815) (lf 843815)) (node (lf 44535388872717) (lf 1103486371437723656) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 6272631650169745866760) (lf 2023669) (lf 2023669))) (node (node (lf 80999653353768227677749252) (lf 126453166162010) (lf 7010555475006696325162) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 1008908578226700346) (lf 1433647) (lf 1433647)) (node (lf 729171) (lf 134700241453078) (lf 729171) (lf 729171)) (node (lf 1720444884832075838) (lf 675616915825278988) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 12013723795) (lf 7084387479601361141788) (lf 8560289153779092930622) (lf 12013723795)) (node (lf 105015911276715) (lf 126457259802696) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690018337) (lf 138001058676774) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375413) (lf 6125057704176870785044) (lf 3375413) (lf 3375413))) (node (node (lf 990895282651873420) (lf 864785691555921964) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 55531042021381) (lf 15301640282) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870068535266394278) (lf 1103496271069052996) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391845) (lf 765696601867157530) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335435) (lf 1105972) (lf 1044936279626416164) (lf 1335435)) (node (lf 1333122667527847972) (lf 1026943867054456884) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 14027448523) (lf 666609718919331852) (lf 14027448523) (lf 14027448523)) (node (lf 2007157) (lf 7010528434717234380808) (lf 2007157) (lf 2007157))) (node (node (lf 385035) (lf 1117015860944044043) (lf 936849889374634032) (lf 385035)) (node (lf 12819226795) (lf 900825487046672448) (lf 12819226795) (lf 12819226795)) (node (lf 66526426865737) (lf 1130517866014703642) (lf 66526426865737) (lf 66526426865737)) (node (lf 3416479) (lf 909804095509102604) (lf 3416479) (lf 3416479))) (node (node (lf 14295408773) (lf 900805692481929244) (lf 1071971067906162768) (lf 14295408773)) (node (lf 69823350956091) (lf 136347495645260) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181475939) (lf 1130507971483648042) (lf 7181475939) (lf 7181475939)) (node (lf 3375425) (lf 1071957876316946452) (lf 3375425) (lf 3375425))) (node (node (lf 14966579355) (lf 1116987273641558060) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276696404100) (lf 1035951068054077536) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 136904835916005) (lf 1130531063778312272) (lf 136904835916005) (lf 136904835916005)) (node (lf 3482023) (lf 999900282681540634) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 12482723851) (lf 7453250308979743342630) (lf 9463472261)) (node (lf 837765199679471754) (lf 136347898544180) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1008921229322158224) (lf 1130485979774369812) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153058410315284712) (lf 7674701293364533772296) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1695919) (lf 126453166358630) (lf 909831590682116158) (lf 1695919)) (node (lf 1466419) (lf 1035933474257322048) (lf 1466419) (lf 1466419)) (node (lf 6241869901) (lf 138002668584992) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 8560054939110678544396) (lf 3211535) (lf 3211535))) (node (node (lf 50029725442067) (lf 1035913683048022044) (lf 50029725442067) (lf 50029725442067)) (node (lf 1581121) (lf 16643981388) (lf 1581121) (lf 1581121)) (node (lf 59930430971941) (lf 1130514568956166192) (lf 59930430971941) (lf 59930430971941)) (node (lf 3244363) (lf 1044917583901622294) (lf 3244363) (lf 3244363))) (node (node (lf 2886000675) (lf 8412724198492798189612) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 15436071014) (lf 48933166948361) (lf 48933166948361)) (node (lf 58830516477995) (lf 6124949611188743929864) (lf 58830516477995) (lf 58830516477995)) (node (lf 3219847) (lf 91265370996768) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1188989885118226436) (lf 123154631229516) (lf 8191210143922015158310) (lf 1188989885118226436)) (node (lf 95119232770189) (lf 102260621803578) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 1130534358286712852) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056429) (lf 5682263784414951669772) (lf 2056429) (lf 2056429))) (node (node (lf 11879456905) (lf 7822194192156302082076) (lf 1071971072872398928) (lf 11879456905)) (node (lf 3422871575) (lf 12885934144) (lf 3422871575) (lf 3422871575)) (node (lf 8523620447) (lf 1130507971080994852) (lf 8523620447) (lf 8523620447)) (node (lf 3178785) (lf 5682272796012252938260) (lf 3178785) (lf 3178785))) (node (node (lf 1286173) (lf 136349911810076) (lf 1286173) (lf 1286173)) (node (lf 5570601027) (lf 9150611997831264501844) (lf 5570601027) (lf 5570601027)) (node (lf 9003074083391570215076) (lf 16443179096) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359063) (lf 1071957876451164182) (lf 3359063) (lf 3359063))) (node (node (lf 3557138469) (lf 12482723892) (lf 3557138469) (lf 3557138469)) (node (lf 58829979623499) (lf 1130480481410842632) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324303) (lf 7010438362724686807048) (lf 69826438324303) (lf 69826438324303)) (node (lf 85771235721244) (lf 936856480001851424) (lf 85771235721244) (lf 85771235721244))))) (node (node (node (node (lf 548899) (lf 1116987274648551468) (lf 8560054952304818077732) (lf 548899)) (node (lf 126455515504774) (lf 1008922871206674484) (lf 126455515504774) (lf 126455515504774)) (node (lf 100344827939109294114897932) (lf 1130514566271811592) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007219) (lf 7231862342004387381256) (lf 2007219) (lf 2007219))) (node (node (lf 95118293082253) (lf 737291) (lf 936849888971980842) (lf 95118293082253)) (node (lf 7449485359) (lf 125356808634426) (lf 7449485359) (lf 7449485359)) (node (lf 729111) (lf 1103509462121775126) (lf 729111) (lf 729111)) (node (lf 17248821441) (lf 6493947545257412608012) (lf 17248821441) (lf 17248821441))) (node (node (lf 1220629) (lf 837755299711893532) (lf 8560226106682844512324) (lf 1220629)) (node (lf 9224227824150620029082) (lf 13422805064) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12986944728738600517664) (lf 1130514568285077542) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3506485) (lf 6494001592850987663380) (lf 3506485) (lf 3506485))) (node (node (lf 2214846491) (lf 864785694911365164) (lf 2214846491) (lf 2214846491)) (node (lf 117111478853827) (lf 126452293746778) (lf 117111478853827) (lf 117111478853827)) (node (lf 1108016365720846502) (lf 1130531062973005892) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539301) (lf 936833390257373210) (lf 3539301) (lf 3539301)))) (node (node (node (lf 7158066364012550996100) (lf 136348770959412) (lf 8191210142822503530532) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 123153758814260) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 137998104789004) (lf 16040714443) (lf 16040714443)) (node (lf 958517) (lf 7231916385199915925512) (lf 958517) (lf 958517))) (node (node (lf 1187975) (lf 1035953267949748324) (lf 1071957878195994672) (lf 1187975)) (node (lf 16040583343) (lf 1026926274868248640) (lf 16040583343) (lf 16040583343)) (node (lf 51133398212635) (lf 134701180551200) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178761) (lf 7453223273088327909388) (lf 3178761) (lf 3178761))) (node (node (lf 253975) (lf 954848888547278876) (lf 1071984262045827160) (lf 253975)) (node (lf 69823350956063) (lf 123152416637004) (lf 69823350956063) (lf 69823350956063)) (node (lf 7181459523) (lf 1130514568553513002) (lf 7181459523) (lf 7181459523)) (node (lf 3522881) (lf 936830092259754004) (lf 3522881) (lf 3522881))) (node (node (lf 999903581552459926) (lf 8486457131592242069548) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1646665) (lf 136354475212896) (lf 1646665) (lf 1646665)) (node (lf 136355080093924) (lf 138003608223832) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473779) (lf 909811793030365210) (lf 3473779) (lf 3473779)))) (node (node (node (lf 10000375941) (lf 105562445135936) (lf 792724799788285990) (lf 10000375941)) (node (lf 24741897609229) (lf 864793389076840506) (lf 24741897609229) (lf 24741897609229)) (node (lf 123159329702032) (lf 1130494775867523092) (lf 123159329702032) (lf 123159329702032)) (node (lf 1153058410180968632) (lf 7453367386077380771848) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 2214731789) (lf 136348770959466) (lf 1071961177267748926) (lf 2214731789)) (node (lf 483379) (lf 8412724209487914467392) (lf 483379) (lf 483379)) (node (lf 6510321693) (lf 138003608223776) (lf 6510321693) (lf 6510321693)) (node (lf 3326223) (lf 855785093665898508) (lf 3326223) (lf 3326223))) (node (node (lf 85231410240267290920763402) (lf 8412724189696705167388) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926222913568) (lf 1026937269984641108) (lf 175926222913568) (lf 175926222913568)) (node (lf 107598678058756990325784612) (lf 138000521166896) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3457357) (lf 6494001593950499291158) (lf 3457357) (lf 3457357))) (node (node (lf 11476967587) (lf 1008900882987483180) (lf 11476967587) (lf 11476967587)) (node (lf 128107132035269) (lf 16644030584) (lf 128107132035269) (lf 128107132035269)) (node (lf 109412288176132714901618730) (lf 7453115184498247565320) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3441021) (lf 909820588183601184) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1138699) (lf 622603) (lf 8560199068592405823526) (lf 1138699)) (node (lf 97318390243469) (lf 12482871354) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400632852) (lf 1130493676490096662) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105581) (lf 6272559594774731063308) (lf 2105581) (lf 2105581))) (node (node (lf 1204243) (lf 8486276978811053899804) (lf 1044957171689521246) (lf 1204243)) (node (lf 16711688377) (lf 8265096218100487585864) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451359) (lf 1130517866685792292) (lf 69825364451359) (lf 69825364451359)) (node (lf 3457321) (lf 6125012668180596998164) (lf 3457321) (lf 3457321))) (node (node (lf 15944730714125) (lf 954857684640104492) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644392003) (lf 14227947604) (lf 6644392003) (lf 6644392003)) (node (lf 61029942616103) (lf 138003608961118) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440987) (lf 8560145016600784257046) (lf 3440987) (lf 3440987))) (node (node (lf 55528894341157) (lf 1035933474257109044) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 134699301470216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040902830) (lf 8191029983444245594120) (lf 16040902830) (lf 16040902830)) (node (lf 1035913685531148316) (lf 999910174259494944) (lf 1035913685531148316) (lf 1035913685531148316))))) (node (node (node (node (lf 1204357) (lf 105562444922932) (lf 792723700276658212) (lf 1204357)) (node (lf 7046750245) (lf 1117009263874179124) (lf 7046750245) (lf 7046750245)) (node (lf 6376005711) (lf 1103503963624030216) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 6494001586253917896712) (lf 2023603) (lf 2023603))) (node (node (lf 774698310208405636) (lf 9060728922) (lf 7453367404769078444074) (lf 774698310208405636)) (node (lf 4228243495) (lf 1035930177333149754) (lf 4228243495) (lf 4228243495)) (node (lf 6510288981) (lf 1130493676758532122) (lf 6510288981) (lf 6510288981)) (node (lf 3195139) (lf 7674539165976971395084) (lf 3195139) (lf 3195139))) (node (node (lf 46732801122309) (lf 864776895462899740) (lf 936859779073704010) (lf 46732801122309)) (node (lf 12953559227) (lf 1035944469373550668) (lf 12953559227) (lf 12953559227)) (node (lf 1153045214564942032) (lf 137999850078246) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424567) (lf 8560036929110215540756) (lf 3424567) (lf 3424567))) (node (node (lf 2080595991) (lf 109962706092076) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853765) (lf 16643981402) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274597) (lf 1130525565817438282) (lf 7047274597) (lf 7047274597)) (node (lf 3359083) (lf 6272640667264605274138) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483101701) (lf 900822184887795723) (lf 8560172045895129923620) (lf 2483101701)) (node (lf 90068884532267570048622602) (lf 125352782102580) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 53331750395977) (lf 1130496974353940492) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130791) (lf 882806691161735176) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302667) (lf 1117018060974129252) (lf 8560172052492199690288) (lf 1302667)) (node (lf 11215908654132681342992) (lf 105561572606016) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 104576584825608357357961290) (lf 134701985955872) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326217) (lf 828753600296828940) (lf 3326217) (lf 3326217))) (node (node (lf 12416376969) (lf 85769021128732) (lf 12416376969) (lf 12416376969)) (node (lf 106115691405487) (lf 125351439925324) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789603) (lf 1130525563669954602) (lf 15369789603) (lf 15369789603)) (node (lf 3342661) (lf 8781695095570539806740) (lf 3342661) (lf 3342661))) (node (node (lf 10625756950164884652048) (lf 954857687458938924) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 4899512329) (lf 1035953267077333092) (lf 4899512329) (lf 4899512329)) (node (lf 136355080077512) (lf 1130531064717836382) (lf 136355080077512) (lf 136355080077512)) (node (lf 3375481) (lf 792723697592205344) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221666949) (lf 12886040640) (lf 909828290939273254) (lf 13221666949)) (node (lf 59926672416805) (lf 864793390150582330) (lf 59926672416805) (lf 59926672416805)) (node (lf 745555) (lf 134702523645972) (lf 745555) (lf 745555)) (node (lf 1007707) (lf 8560199052099731406856) (lf 1007707) (lf 1007707))) (node (node (lf 3288473609) (lf 16644137080) (lf 999906881764573252) (lf 3288473609)) (node (lf 12550824083) (lf 125357211287616) (lf 12550824083) (lf 12550824083)) (node (lf 105180088500219139439820828) (lf 747687706351681572) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3162395) (lf 999900281742016524) (lf 3162395) (lf 3162395))) (node (node (lf 102815008792731) (lf 1026906484061798428) (lf 102815008792731) (lf 102815008792731)) (node (lf 9445602264933595545776) (lf 116556688998484) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 125909316706469) (lf 1103512762401538096) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211601) (lf 828759098526138390) (lf 3211601) (lf 3211601))) (node (node (lf 12013854883) (lf 1026915281496997932) (lf 12013854883) (lf 12013854883)) (node (lf 127557309112516) (lf 137999716098084) (lf 127557309112516) (lf 127557309112516)) (node (lf 7315742765) (lf 6051198663690790535176) (lf 7315742765) (lf 7315742765)) (node (lf 3359103) (lf 999895880608120864) (lf 3359103) (lf 3359103)))) (node (node (node (lf 614411) (lf 14228185172) (lf 8560226090190170095654) (lf 614411)) (node (lf 103915460010125) (lf 116560715481146) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510330785941) (lf 1103478675795738646) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007261) (lf 7231790286609372577804) (lf 2007261) (lf 2007261))) (node (node (lf 1812127763) (lf 774704906270769180) (lf 882809986475393086) (lf 1812127763)) (node (lf 34638576115739) (lf 1008916274136957000) (lf 34638576115739) (lf 34638576115739)) (node (lf 15034212510) (lf 1130525563267301412) (lf 15034212510) (lf 15034212510)) (node (lf 3244331) (lf 7674539170375017906196) (lf 3244331) (lf 3244331))) (node (node (lf 10478164982626875817996) (lf 11543150636) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14161633475) (lf 14228111444) (lf 14161633475) (lf 14161633475)) (node (lf 7449927719) (lf 1130511271360757822) (lf 7449927719) (lf 7449927719)) (node (lf 3178845) (lf 936831191771381782) (lf 3178845) (lf 3178845))) (node (node (lf 125355869642914) (lf 1008916274136809524) (lf 125355869642914) (lf 125355869642914)) (node (lf 13826089098) (lf 747672312786239496) (lf 13826089098) (lf 13826089098)) (node (lf 131407076245678) (lf 738665108095631368) (lf 131407076245678) (lf 131407076245678)) (node (lf 10470121500) (lf 127550328864800) (lf 10470121500) (lf 10470121500))))) (node (node (node (node (lf 1204359) (lf 9060433972) (lf 855785095276511268) (lf 1204359)) (node (lf 3288637449) (lf 7114276916) (lf 3288637449) (lf 3288637449)) (node (lf 7449731147) (lf 1103512759717183496) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 747672310840082440) (lf 1859795) (lf 1859795))) (node (node (lf 253969) (lf 123154631311456) (lf 1071950177185234986) (lf 253969)) (node (lf 11879702695) (lf 12483280954) (lf 11879702695) (lf 11879702695)) (node (lf 8120967257) (lf 138001058578458) (lf 8120967257) (lf 8120967257)) (node (lf 3293443) (lf 765688905285763084) (lf 3293443) (lf 3293443))) (node (node (lf 14295408787) (lf 8412580074508629049372) (lf 8781650089261079969866) (lf 14295408787)) (node (lf 12953559197) (lf 123151745499212) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668560) (lf 1103512761730449446) (lf 140752589668560) (lf 140752589668560)) (node (lf 3440955) (lf 855785094202769428) (lf 3440955) (lf 3440955))) (node (node (lf 6375596055) (lf 1008900880974053420) (lf 6375596055) (lf 6375596055)) (node (lf 954873085387358340) (lf 125359358771296) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500738633) (lf 114357464399952) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539307) (lf 828755800259641370) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4630618117) (lf 1026922976333217803) (lf 999889283538681892) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 136347495776308) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12396644407632502259728) (lf 1130514566540247052) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 206716307144792) (lf 1044936277747367944) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1433735) (lf 15436177510) (lf 8781587024572645507120) (lf 1433735)) (node (lf 105564995961004) (lf 116561118134336) (lf 105564995961004) (lf 105564995961004)) (node (lf 104576584825607806998102042) (lf 138001460477984) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260685) (lf 8781397853597086302220) (lf 3260685) (lf 3260685))) (node (node (lf 12349259912) (lf 954848890023739420) (lf 12349259912) (lf 12349259912)) (node (lf 105565935583390) (lf 15435874380) (lf 105565935583390) (lf 105565935583390)) (node (lf 1876069) (lf 134702523875376) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 747680004065984534) (lf 3293511) (lf 3293511))) (node (node (lf 10625756967207516209168) (lf 94565114265644) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 7047159881) (lf 136354743648356) (lf 7047159881) (lf 7047159881)) (node (lf 59930564976683) (lf 5460866824533992112136) (lf 59930564976683) (lf 59930564976683)) (node (lf 3473785) (lf 1044925280483049504) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1368199) (lf 13422878792) (lf 1044936279760633894) (lf 1368199)) (node (lf 11068532859376786243596) (lf 8486403096093294919738) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916691) (lf 1130517865612050452) (lf 14295916691) (lf 14295916691)) (node (lf 1007709) (lf 999873890375893000) (lf 1007709) (lf 1007709))) (node (node (lf 5436219409) (lf 136348771008632) (lf 999910180299456586) (lf 5436219409)) (node (lf 11363716796102272647188) (lf 1035933475868033088) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1826911) (lf 1103478676735262756) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 936825694213242892) (lf 3293467) (lf 3293467))) (node (node (lf 711654513434574986) (lf 126454307012636) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1153027620096901296) (lf 123159530176596) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 130307497435301) (lf 134703329247300) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391829) (lf 855785094336987158) (lf 3391829) (lf 3391829))) (node (node (lf 8338730055520019054755) (lf 94566456573996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127557309112456) (lf 138002266234954) (lf 127557309112456) (lf 127557309112456)) (node (lf 15906676909) (lf 6051207670890045292552) (lf 15906676909) (lf 15906676909)) (node (lf 3473791) (lf 936853181466918944) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1663115) (lf 116556688949259) (lf 1071947978161979430) (lf 1663115)) (node (lf 8707655931444491223180) (lf 1035930175722438714) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1098999269653364884) (lf 1130507970141470742) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1810621) (lf 8191020978444014092300) (lf 1810621) (lf 1810621))) (node (node (lf 10403094675) (lf 1008892084880834588) (lf 8191291221909447508030) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 9150593976835685220424) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843297) (lf 1130496976098770982) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 101165002129428) (lf 3522861) (lf 3522861))) (node (node (lf 103914386137229) (lf 837764094731173932) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412161093) (lf 15033172058) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726957799) (lf 138001460691006) (lf 135805726957799) (lf 135805726957799)) (node (lf 3440993) (lf 1071939182068957206) (lf 3440993) (lf 3440993))) (node (node (lf 125355869642884) (lf 6040420404) (lf 125355869642884) (lf 125355869642884)) (node (lf 51132727140427) (lf 1103478674856214536) (lf 51132727140427) (lf 51132727140427)) (node (lf 811091) (lf 936823494652723208) (lf 811091) (lf 811091)) (node (lf 837764092583575563) (lf 6494001601647080685604) (lf 837764092583575563) (lf 837764092583575563)))))))
set_option maxRecDepth 524288 in
private def p36370 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x326a922c05103e9490e0f58976a48302ac8f8d1f10d5d480e901923f855648f602f82088dbb1e8436e4699852a01d420f85c5137e08d437a86990d8e02ac06d8c950966333a91dc2ab2425489e014920f005a03140d681a907f631e46378c691906323412585c5096626fa901c0190cd6199c15580791b6609f48f480969b67196c91d4d758cd6199c32d8db3244e01e46ba833f0556480c13e923b83aa091a91cc347036948c632d835106790cfe6ba8cfd1a42085419f52038cb6480c19e51f58542484a6bad2271b66099c1378d3d1ab201d414491f5031a06b40d481a51b72324c6568cd30842036c05591e51aea348290ac347067935d606d8219184235d49189214a46f0aac1a251f5a44e47d40b3805123d248d603c8094a46304e4669816918cd47d68fa8cd2a3f316a40fd51f5a426031c9138db304de356406d91f904ce34f414480750cb60cf41a381b50dce1a5436280ab084247d2913d227016e48d2913cc451b6648bc66980cf054201c49188d3d244e48d405e81ad035206946dc8c93195a05ac21091f9242a02ac14882091a4148d66d9922f0542196c91a52279b6648bc150865b244e48d69018340a44f31146d98cd30052483c656816b246234f43358667050607346908291005a033c8fc8071018a06b40d483fb1b72324c6cc842101ee12cc91352338f8e1b62918cc451b6648bc66980cf23f20a8403882490cb609841238cfd005200b401e920f195a05ac04386b90d2a1b5c9188341018a06b40d483fb1b72324c6cc80f709660542918cdb3240648be33586670cb60a04142807d054e48aa916c2852457073c1235229885a13f239cc7c50e71489e0a880ab0db248963e386c69b6736cc6ba52238dce06da90ac0f7242948860da921f815648768f886e6a437196c90cc07b02c147be8f7816b00f23112906c66b0cca196c19e834505420d7a6d9c65b241a36cc6ac8351068202c415e4db3a40234f46d9824b19fa0934622805100f24834669921902ce47a4049521981b647e41448075242606b40d481a51b72324c6568421242f03dc05592158d8a1b1c34a86990dce1b640db84e102a1484e32d8344a423014403c866b0cd203840fa8093005204e40c2920f834a474a906cdb3240234f43358669016602e406182ab054234846ac824b049a33f462280510126086461081f5027200a48e98184a4171ba4904c7c70da1481e6dc8493192548163ec87a8a4070d446ba52018cb607fe03e81fea3ff03746d5517d80fe45f28fdc4b323f547f63ed87998f9a1e628fdc3f71b3147ce32d91f283ff0a9c12141f783ee00640ff51f9831a196c0c78191195a324c8fbc07b23e547d627e8db89b6747ac6d951f3820a05928f8c7c50d8947be0b3816902d6319c62291ed809e024a8f5c65b017a02fc1a24db39b660aac1508d211ab2086419fcc211aea04dc19f4db38cb60cf41a281ad034a36cc6108d7506a2356410c821f1a42478467e4db39aea334c6568db90cd619a433281391b66146c63381850a0e05a447551e98cb6479e05880b30689479602f91e3855647860e68208a3bf199c30c8609009601342b351dda29218ea8edc01b005a07d28ecc04d22c5475e34386ad8fae1ab48eac7c90cc5474e32d871980f6059219fcc93091e36ca19ec33f01860cf2355c6ab0e311a9e17f871b0e3a1ab435387070f6e1c5416d863d042e0baa8dad1b50e3547460eb81d90c49473e31885ab0c8d46b68d6871aa39b1ee48e5c7cd0e111aa63dd86a90e560d2a8e4c0c709f5471e8bf802ea38b1ab439351c3869a0bb48e0c7270e271f6438951bf8a1a1d7c3e6877ca37b06cc1a651bb824a06128dcc6530d111c2e385834d0d521caa8dbc7d7236b1f6438351b385ba460633191810e1546c6164820705d51eb63d686048ec31ef43b0476b8ed61f6437151af8fb21daa8d6c7d90f6d46ae33e835aa3531aa438b82ec8ecf1f643b351a78cb60c3c18882d5048146963de870a8a7b00a4015853ca34707741548240a3430c7c340519f854e08fa8cec63b23371434227c7bb0f7a1dfa222c445016a113a8ccc6330ac219ec23e5197865a0baa8cac01700560e7a8c9c1d1039e46328c8c30f231a01f40e782a70481463e8c783bb1cb1193e345864ea31f0ee41df8e5c8627196c18c8312a31b196c189518b816202d427a5189863a1a028c3c1ab0261461631585532307198c3c491818f7a1f3a8bfc1d103a618928bec42d07f545ee21880c8a2f3040c23051778d1a193a8bac6370c9945ce02d83d500d945c6318864ea2df196c54e516d8b6e16c431b864b0cca18928b5c05b01ce01b28b4c05b07a601b28b3c7c50ea9459615185f489ef303c2598c1887eb01fc1b883f489e713dc06284f2a2c7016c074916187a201b21fac42707e9457e331834b0f961f34394515d8f961a9c3dc863ea2b7131c32b83e70baa12dc8acc6630ed6455e3ec87c8a2ab075411f51538c5218f42a691518f721e1e3e68786a29f195c26383e70979453626184b8a297110422180c8a2931edc8a3c7d90fad4516085815ea2870ab41045141893e44fe24d8b5e8c8318a42d284a90c8144f6314863ea277117422f802ea2731964167832505f94426884857720cd44de0ea82a5042144d6261865709c2115c25b4aa3893e12845515133840e089a31dc6290c75) (ReplayFast.packedGroup 6 0x81c54985870b22196c540916f05de1a9c54d4db38cb619ac33486090c3631240c2890f022a350623f8a7499a319ac33392a3193e48c464e8cd1192e079c1099201193209f41558db299a34a8c9188c9d23c6326410c813917d9287e3358669018602c497082bc8d4f18f43db87d90fae13b48dc4689a38a194432d82cf0d120784353833d17ba4a1c4f846a78d4e3574380d20d034a327a353c6891a82471432d8a1f23d20d4435383450172031c14382a705560abc96f8d7504064a04901920f0052005c01581f503f60fec12487011972330c10c8cd117e215749178cc1198e0ff45a14701a5be35d493f91f324fa08645fe8beb03221c028f9d25323e6348c2118c01046a035494f527fa5be35d493f8c791a9e123427e8d50a4ff19a4332821b01b64b6c0c8819524fe3234917852109f14b6e3808d391a5e48bc03b92271a614a066ba866b0cd2325464e8c9b01b608645f6928100961c0409c8249049a06140498c2c8d4f287c6a081a5035a32a432886a6943f1a246a0865119424b8c6a192e5034e3604353c2ef25b61a9c50f52e580f6196c0b281610cd619a4014801701fe4b840fa52e38cd61994159835aa5c309bc0c552df8d2a340a96ec7db0e371f343b646899a820b3c32892dd25be18bc17f871b0e3e1c843ec87bd0e621c1c38b87e305b60bac0f5820725c24b6c34452e18ca21a2430486190cce4b8c97084ed17154b8e2768b84a5c3169c2b152df9a82194450f868925be1f6a50fc4ed143d4b7632886290d4e4b7431e87b925bf1f3438e92b8a5bb182430c86670b2216842b18a308d4f18a416786a69a830b3c3288d41179a18a43538a409a830b3c520862f238a2b8c328865b05fe1c6c3ec870705de357464f81a5068a0aac1508a411a0e350410982daa38b196c1a3833d1796194416782ff0e3e1ef438b871b0fb21c1c5ee91c5232e084c16d8a3ca5b72f342768b92a5b318f4175821b06951eee3de87baa5af32849018c7ea5ab31f49018c9e8ebf1f343af52d38c5e0b2c16e52d187f635e2967c2471a4d4b2e1a392cb065a45ba966c65b14ae4b2e192833115c5471695c834b238a1c6a964c4e70d114b1e16582daa58b4a0c6bc52c39af2107c6c252bf80f6196c95f52c1834a0d1295fc245048600a406191d2a2bb457433152038346480a95dc07b0cb64aea95ec07b0cb600cc01a8c3d18b64aee07f817b02c54ae6167833105fd4ade21585f2a56b1f643eb91b88da31b443e386b0a567326c2e28ca489ef13dc5f652b1886217ca957d2010566492a956c42b01914aae1b48010a553038493152a7855e17ca951c0ff241d4806159920125461a52952c1cd03e947b605880b723d9312e62592a5185205a461652a582e205ac6244c4b989632540b78c2ea52f18bc94b5201a4024a8e157865b253b0d141579251818a17ca900d2011aea080430c861113c617942c789d8a4034944900818d0cb626fc4c0821302964a74940c13725014a7632d8981064619448e98029002e07d45eb8975252f0b2c9435251a4020634928928123a600a400b81f525314a069408c69031e31aa928d201031a196c9018345018e49440cd818f09fa333a908c18d196a063c0c88c9b240631d2900c9e31aea196c19e834723d20a2c90082130432086c10192970e022ff466d8d39242248bc61b929d1a614a8611a929f8156489437a470180ea0a2c35082b70bce1c0411a86f38f8a1bca94bc0d124fa036c6179211196149ee94b927b186d4a760389226a53706b427e5299842608645fa529784aa093466d5295842632c2949c6eb0d671ed4359525184322fb234acd75051e1a6432d84232522494434a81a92406326419e8cb3068e063c09a8c4f02d2488234ac69924a24a446398695032232ca928c65b00de01cc03a8c9919fe0694928529181b632ca34ac69918e635d4211828f01561b1434a86e71966196c19e8347037a13fc279928f89263462946c5c51a1d4a2e24984fd1a314a2606f80aaa50f0b6c8da82fea50b03141a2528380fe0fda93ec0db01ae2fc2668c6190c22161c93e8cd0a50306440cb8c94a4ff18643088587192249f62b78bc2a4f7092c61952798aee343a93bc7c70d7549d62bb8c98a2af181433191570f5149ce31486ad8d5a46e2938c54d240b18149028784a4df0394936c051012549ae9309262a4d31f1c37a5267831e05ac055808924cb1b143e286b8a4c701e40238092a4c319ac334925f8266061292ec66b0cd2011c0248188a4ab109c92a46a58e8202ac35286cea4b71b24055525981560eb436492578f6a1cf292ac07907ed494e32d807300ea32746919251a3a60a9c927c029048d47ce0c78191193a47cc63c524d8b8a0da425983f2a40701ec8f946999aea480c34c522f809645ca913c0df08321a8290bc07f084e032234cd22f24020aac02f866b0cd2196c1a28209016e03140c681ad034a00b40e081cd030e0fec91386991972327461d8ce11a4635446a3816b0966093c4744699a48e493490b8699049609346195217851e330c61f8ca51b2e036c0b58425242d49363358669030e30dc66d8c9b196a34bc69b825502d612cc4745227835202dc900922718e9480e155805f23c2480a925c66b0cca196c1af833c8e0b2b9c57085e515b91a8605586cd056e1a8438252498b8a320a923c07300ea)) (q (ReplayFast.packedGroup 6 0x163a995c0c3016e196c0e081c7048e31d2925c5c51a4d080e101924b26564cbe0d68cbea657080c993c493199d4c7e3e687ab0c09492e174820319651a5632d8325065a2a12102c65b159a0cc45274203a63e4c9c10182052462341a102d327263e080c06280c31a06492c2f98694840706b406a8211031a031405b932b265e1bac37687b50f421a6c3659337043208141018c9d1aa201cc07b80ab002210741b092fea66f03540c680c5000208641028d51015610749418d46a663124c6a8532f831a03540de932b035a08646a885071a9d4cae0d692312653124c6b75327825a08440d7931f01aa030c9938c991a124cac61a933102ce05a462791ed265e4ca41088c991a1233fc149824900e6063468193351a42108c3505335818a4cce06185f2a65f4be4133932ea6634cac61a8211193203540c680c3016e196c99182f919fe091c97c81cf265f340c996c21f19b14cae1088c9900e64c7c06a818d018602dc32d816b036a4c8c37682f90f4233fc35f8243049200cc043532980e6063406280c325f2471467f8cd905260be40e2932302d2313c8f68249046617cc37a8d210f8e108c979532381ee01cc991814ea63f196c1a3833d264e4c7a967c0c3016e196c0e081c7259d4c9e1749325891e35fa991c6d90f8e1ba4990c63f036d4c7e1a3865b067a0354108818d0cd619a464c8d0900e603dc192832d263e059c0c2814f024a1b6453d8d170f8e1ba424b81b6a63f084464c80b1016e196c489816902d6313c61a931d809e025298cc03326314c6e2b585f6a63305ac04353179a7a4bb467e53158bee3562989c49319510f9614982891a85084610881a707ca34643448cf725de34dc0a18161018a030c05e80b7044608246db802d25760fec6dc93118b8a365a987c29b1a791a2606180bd23c1084624983e5028605840d381a5240606346398c6b18fe323497780d5084231d403a829301561b243da873d0422320c2e28c9325763244344822518f1084606280c3017a02dc1fd802d06c20dc41088c810ad64c361db83aca61715ac10553098a1210fa983c34705854aee06280c30b0217da344d20307ca31cc9778c750286058406280c3017a02dc3448db3041e31bc016822307f6324464185810b8a324a90eccb525da32c21f2d30707c9287e055921d03790f960d2920307ca086491c43e5a406287c6158033034e323421081a518fe0a5c63580d5031a030c98480ab0d8e1f1c34b86c50f8a1b9c35c814302c202c405b865b04060f940b18167036a021c1a3824905790f969018c6b018a02dc01580ef01fe0fec0088c4719060f940b88088943f480c0d38c8d0842069463f829718d603540c680c3261202ac36287c50dce4aec10a8c6f143e4712984c07500e231d497c8c2aa60f0ba40d281a7260b124c6c05303883a02aa91ccd4305d231e250fc167240606346378c6b2472287a915c65b05424b02912c0110156489434b46f98ef61be2670c65b19c2348c03e922aa6034c0465652ed839e4bb28b3c509082e459a980c2f91a794bfe1fd8d468e6b1ed439a52fd839e0a0297dc29d19fd1d063928740a5f301e432d826304854bde15185f2a4cb499405552f58f8e4bce36380aaa2cf02ac21f91670d894bc669182f91a854bbe03e8c48a5db196c03e826104894bae02a92a4a5d31864308858aa5cf0334043806725c71acc35e52e185f208ca96dc4c308ae138425c52d580be1a22951c2a106814a1e2f98d58a403030c900528180ea08ca4f2c9e5015518f6314863ca4ff0ad41a7526d856a2b82929c3270695312632d8c48a43f1f6c906c7cd0e39480605882c2a3e719a433284f309fa110429051f18eba1c9436146c18df21dec36051e9853e0b0a8f1c13717d9471603c80e304de49b28b7c7bb0e5531260ea82a5048d18fe27f84f282c30584624863e8d3f1be4008877b0d3d45866468683192536ce14f82089a8318f4668c6630f721f343e54c4986622f2a54dc70d0ddf1e9c3774a87815647c40334a75802e011c0c5816294c3487c0dd49e58f421b2a353c66b0cca04e41ac463f82c24b2c96683230c7e1a9c63489e50cd6199409a835893cb1a9c624865b0cd2182430d8d410cd619a432d8185121e04544f2484385464ada353d2030c7e45bc0b086a701fe474c06180c5034e3234341876d8be6324a353c6690c12186c23f92030c7e311c32d816125964b34334866514ea4b541778a9b19121294253846b02762a1c5308c8107a2148231fc65b22de2a040b092cb259a0c8c32886a710860bbc4f28a9b0c5e334453a8455098a126c31f87b90f9a1db427684b899a319a4304861b08fd210e335866506b11a9e32d816125964b34191866b0cca1a9c54d870985de0d62353c1610cb60ba41728843108a4b2c96683230cd619943148709093629d4092811f0d4e058c3888c9f19321cc409c87c317da0d6c31e86890446325a384c6290c7e1ee43e687090d4f043c32d82dd13c91a2614f91e082c31a2435392d71942196c422812d1b66316c6688165002e0584421866b0cd21824332861b1afe11fc53a846b1aee125c543818b02761484070916099a3196c5408cd122dd36ce32d8a8122de03fc8e98cd1834e13b46c047018426339a353c7010cb61a244f2833d108a210c6688db3034a0d1415082af055618bc30c861125be) (q (ReplayFast.packedGroup 6 0xa5405580c5018602f405b8d7787f64c541b88d76828b051462dcc5b035a47128f6c29526a5471662d81a90d1248c49948c7c98b7059c28192cb266a1a24108820325de491c0c68d271b0a32fc14a816902d602ac62d8c3d0d8e47148f687c719ce092434b86f525a14586923865b26aa2a140aa80f722c14d5617c935398ea4d0e2498d36a6834b2c99a82030422031406180bd016e4d241fd931506e2328a98eccb502d23142980c3bd00cd140e108820325de491c965818d266a4c3c05586cb0f421de436387c70e8a1b6436287c50dce194432d930126924d4c69e8bdb1a5e0da465a9343263a4d0469b868309660fcc2788a8502a217042dc850305ee03ec8ab531d84064bbc05880b702ce05a498e8c50a6a74cd498093490422080c97792472596063498780ab0d8e1f1c37a82f926aa08cc1249352a6ab080c06180bd038208229a9c68926a302c406182c0a69f02ac36487b50e7a0edc1b183ad269b15ac107534b8032082a9a4c20325de08449a3c161256632b29a2c5c507e54d06108820325de326c0c69340a687080c9778cb50422326c0c6866b0cd230dc0c3816b267e34dc9a0c1ab18ea4c8c19281b4a67f1a0c259894ca61f0a4c9875301818a02dc1fd802d26014c5636487b50e7a0d8401683b726160eb2980c203018602f410452ff994600e41db8066a5974cd410192ef042206342118421082a4cf46568d3d1aea36e46d592551b0a06ac62282f919a6324c0b59322a5774cbc66752878c7e10fa660d2311add1a2666086891a8606a40d691fba66231e2344ccc1018a030c3448423250d35560e581c90bba455a1f5c29305f20034007815507d608e2344c21104064bbc9238cc11a460a4c0c680ab0d921ed439e80c5016e1a246aa83c323f60eb41b0836925fd47ee06280c30ad615b498a46898422330464e820325de348c17c818d018a030c05e80b70cd6199c95d8d59197247ec6a881ab18f24c8c0b3816902d6315461d868904fa47b28fdd2ef1a460be432d8683150a12cc6a383fb005a0822660c0c5018617cc8fd82030d3232fc965820325de1a643b691fb0422491c0c6866b0cca196c669842301561b2464a8cb506b61ed417c8a5b14ae1cf42e28cc0a59747ec6698211040647ec34c92ef0eda32fc923818d259632d42e2842301561b243da873d19824c0464a4cc18846031405b85e519860fec1b08371075a0edc660530185f247ec10192ef0cd6199c32d8689196209f41258984a5a3080c9778d270422491c06280b7006e0714008823506c2171496851fb8cca19ac10180c5018617cc34c835b25de196c8fd82b515ce2964570822d0662349a8fdc20325de031406185f30d321db4332866b06b608440c691fb248e196c3508ae714b22b842f393011b0947ee1a48203043e47ea99ec4230836366299ccd81035631fa995c6c501554c6692a8d78a61b0d2417c897ca3f71a24673476d87ca0a346934203818a030c2f9820285c70be453e4203840606a417184ad895a0a6414d8d08895b348414b8d8485c71db410181a92672030c05b865b05c634846698d851b7212b469e8247039e085467e44ad842232b4039818d084202ac36387c70dea1b6406280b1016e0be40e38233049247bc8fd815285c71db410181a9267208441718d191b0232a42568d3705f2108c2568d37038e08446548073031a031405b80ab0d8e1b243e387b50dea1cf411c85c51b2e0fec1b083710aee4c346c544ad818602dc32d824706db073c10a8cf685c71db410181a9031a19ac3328425095a0d6c171931900e602ac36487b50e7a0db499e8cb31a12343c681868326554cf6061821926770854670532b869212cc566531984224872171c4ad04220b8c90ecc9904323272256c4250eda08440c680c5016e12b40b08c99243a491c95980ab07f61b2493a836106e21ed4651873d261948761088bd3a5da085464b44ad85c612b46598215243912b6212876d031a01cc05586c90f6a1cf4171836d0d961e843bc86c70f8e1d1410181a90c321844328865b0b1e12b45ec8d091a1e1a0c259836907e62a142788b8f0a5a16e417b84910a06455a256c425031a01cc05586c50f8a1ae406180b70cb615dc1f8824325f24bb41248215263230ca1f8cd271a5e1a0c2598b8e86db031406180b70cb60fec016836106e2091c695836d19fd0b8e212876d031a01cc05586c70f8e1d1437a86d9040606a406280b707ee0b8a1b6c57726190b8e0398425031a194432d836f05c634249678bdd1af212cc2e28a81046a0fc41f982fb06d90b8e328865b0d060be45428a9d096612c425685c30b76343c5ef82e322ad0dbe32d836f197d1db610181a926720844061865b01aa035c06680d9192a32fc6678cd3197230bc66392f924aa32d41b7ccc305f217142598a808407080c06180b70cb631cc1b78c75048e073c10a8c6e86df080c06280c30eda080c639829126723234210932b042231a40398bd3031a194432d933b190612cc2e28a8105f631ac06a80ab0d8e1f1c36c86f50e8a08d41f883f306db1774006836d06de455c0b68150a67708446348073031a031405b83fb06c20dc42bb8c81076e0eb439e87b50d9202ac06a8c6aa673080c0d58c73040e06ac1018c73043231e499a821118d206b463f821518de4bb463a82f90cb62a5499bc6190c22) (ReplayFast.packedGroup 6 0x107c0398199053602ac36387c70dea34641b78d370b8a0be40e3823886df080c68c80991b72107c0398199053602ac1b78d2b843235421f1c5c122ad0dbe03e86c70f8e1a5c36287c50d72080c039865b053a4be41218247188609240e0821180664dc404383e3028f051c00842038132028410882031a564d249bc80d5019a03641b782ab26d21a629bcc2030132084469593491b0a0a5403f8421033601cc05586c50f8a1d549bc869926824ddc6bd537981321084039819b0406084469593491b0a0a5405586c50f8a1d54050829f26e64d049bc536b80fe4daa9bccd7b246235929a4c2f926914dae98a9360a693196c2768a9e9a570844983821101424d2406a80d701b234ac9b4d373198d4d26101809926d2084403f934926d64dde21383f6a6931084039819b1b0a0a5405586c50f8a1d549a452dfa5be341a9bad30919654dce03f9372a6d7028432d83451af54da604c82030cb60be49b48d210c2218642c784ed26d54dce21380eb26434c841fd536b8cb6081c54b531586c20fe2101c0a10cb6080c98a92ef246e349a98ac203262a4dac153829d26df34249b6c2191a854dae98a821100fe196c9b54d859aea361298ac2031a4e4d74108930780fe4c1a101c21100fe080c983c0c707ed34ae9ab92551a951b3669084b184323562101c21100fe0264210819b00e6080c9b6805f25de4c3c05584b107ea109c695931507f512c625884b30bd74bbc69e86830cb617ac54f4335a5de4c3c98383348bd74bbc69883bd084201cc0cd930f01561b343bd87a30d8a1f143aa8d3d0d062f6c32882f70bd615cc30287af0f4e1e6c5e5843d0baa1732101c07f0142196c06580d7019a03641018247004203242138d4b25f231029b6c099042201fc32d936d26d64dba9b8c03301154dbe3418099084201cc0cd8323095a02ac366877b0f4633fc2bb85eaa6db01fc32d8d3d26d7091c01683f8a6b71b2c3d087231b320a540cd82f90d060cd41a393291a8e0d246615329816a0b0a922cd990c32184432d9328842302642598211248a34bc9ad8d7905560a8499753298b1e49e454b52458172312414e932e842312cc04c80a10cb60844697932924894da63418a9ea6cb364c33486650cb6147466185091519084632d807d04214d6e25993299b320be4341865b153d08466248210813302649ad936526514d9e35986f6a6b702649b292b701324d6c9b2c2a3055a354410c8d18a6b74d6c2f9536388260da49b0c3bd07594d6e04c8d971b464d6c9ae8d80a6bf0d446b7535d8142484a9adc099077a0da405d841301b201cc0cc836d1a6e0a4c9acc0ab0d921ed439e83ad26ab15ac2f7436d8cb63124123836d1a31026604c80c7017212cc1fb9354a6af035c0668c3aa6ab0ab4151932f9a8e4c6610c8d0e813317cc04c84b30142196c2179245868a35e204cd2b726524c64149932f0966066c92280730d12364c07b80d9082e02ac36286c70d921f143e387b50eaa1b6437a873d029e17cc6c9841701b202ec06080b5077a4aac04c8232a65f4adc9975353849a4c32997d24526320a4c994932f0be54d2620b80d926830ef4270843ea65f01cc2598d9301b2066c20b80ab0d921ed439e86c70f8e1bd436c86c50f8a1d54357805d017602d41de92ab046602640a7930b8006019a955c1c1001e071c1d6930b1a1d02660b382490132364c20b865b187e021453884e3087549160a5814d248a4cbc15792ab1b014cbe050865b25560d146c0532180460322922d24526414abe12592aea6434c8425980a10cb635e41578344a55701cc32d82f91a6e01f462482a92646091c68c8d970382073c14b8cf7006e4aac95b8da2a557036420980ab0d8e1f1c34b92aaa65310bc2f953238cb601f41548247005a10bc1fd532185f24c66259924525a3196c697807d18920aa410852cb8856493615485f2a48b01fc21783f68423091c68781cf028b085467640a1818603141088145019a03640508c2d194e49542f99348a42b36048f6c49318fd1a7e62192551b450dbe6c08d7b187a12cc98c42039a6e30dc69884b324aa34ba050c14501ae035465c80a1246232f2050c14501aa033461780d9198e4954661820325de32d499a8cd30b8a196c65f80a105f22a041f18a6c8143051406a80cd185e036466392551986080c9778cb5266a334c2e280d7197202841089247197e0dbc17c8ccf035631ac07b869f1962073413792448d3f00dc0e2869f0471001e0038066a38b48c46924d5599a636148f782f90492055400582328d9f1b3c0554c5b89920be432885c5096612d41f5823704720fbc5f18d548d1332342598c828a071ed434d41afa61e47b20a2c21104064bbc923818d266a4b2c0a28cad19364d0414a80aa828b051432d8a83028a4714281818d18b606bc0d6932f264631fa0d7d1c525964cd4108820325de491c0c68689035e02aa344c68918b7051c62d4145828a471428192cb266a084410192ef248e063490a80ab035e06b48f6cd27052a36120d7c20325de08440d791ed1ae94856281818d0d8a1f14373868926424cba344c6c50f8a1b9c8e286890422063432d81af246232f490a81b4a38b140c96593350422080c9779247031a04b40d493391a4e361414a80ab0d8e1f1c3a291c5249a35e28e2c21104064bbc92392cb031a140c99a8d851a4e)))) (q (q (ReplayFast.packedGroup 6 0x30f497c8d2686db10540398199242212b405586c70f8e1b641b680c1013202841b7436d80e6066405586c70f8e1b6406380bb0132050c8b0836d25da124c637821518e548462178199082a10d404c80730cd2199428e921101560a4c14b92d11a3233fc65992f90a1230d42018b1ea42310bc06384150d8e1b243e387b50db21cf40a3935526c147ae060836f8262066406380bb00e6196c01480ef01fa091c0aa815105f24c720a3c199013201cc006836902aa0be49684099814202641b781470196035406b80cd01b232fc65c8c2f054201e46638429080147169538d84828f0264050814709f9362e32d818f068a32fa6b2c0e32721349603f83fa880347ac064414786de02642188429028e35ec2008d4b0d32330610c8d1288030284063865b06de026421481471af60d041a88d64828f0dbc04c84311b0a10b420884df00e6194432d83bd028e0a546608d250d3235e45ee84af0b8a2a645e5814b01561b143e28755087a10043564d25813210c4660836f1b0a051c14a842d082201cc32d932f0b8a2a54055814b153133061b78099085a33046bc92311ac13306660836f013210c46c281470cb62f7a660c41100e60dbc04c84311b0a051c14a814b01562a5636287c50eaa4a1a0a3c09908620dbc0a38a9525de1a646934a95813210c40a3836f1b0a10b420886190c22163c5358c330296362c32d8a94986730cc536c28f0532340a535cd2307ef086467f414786de051c97791c51a4d051e1b7809908623614216841100e61864308858f07ee29ac35d814725f233fc14c8cc124221a920a3c147031e30ba35dc4030d7529ae32d93808d77196c5368a710bca29aa1fbc36f0132104406380730142196c0a581490d760fdc0a392f91a4e0d041a88d24828f0dbc04c84311b0a10b42088c37028e30d235dc36f013210c46c2842d082234bc68781478532051a1fbc0330806022435d87c70eae12c21b7c36f01aa0334617807901ae32e49c682f9019602849a5939107ee4e3a9c8c05f053e03229a5c099085a4d2a9c7c6190c22196c97b858f1986334c65985c526912f666c98dab0b8a2f629c6ccb525f230ba9c5cc4125f234c29c4cd3d25f231129a5c36f01b2033406b80990cb610a49968d931a96310497c8d3125570be45efc5c51531072636c86f50e8a07225ecc6190c22196c9af8d1286df02640509229013202841b7841109f92f5e1a48a5697a30a7c2f9436f813202841b784fc87df0f046ca436f86de0a4c039819901561b1c3e386d90dea1d149a581c917be2f6402f86c90f6a1cf436287c50eaa0be404c84df018e10a46c983bd255608e46c583ad087a0dac8ad41cb816a031c16041c985f20a4c0cc80730ca2196c25a84af07d617141f78239108a08dc2ee800b038a072c0e48249029e059c042915717a22f5c028809a97b34d2c2f1836f052601cc0cc80ab0d8e1f1c3a286f50db20be430c86110cb6163c5ec9381a4f22a525ecc2f9052606640398651096a12bc1f585c507de08e411b85dd038e072c0e48bd922ad4d2e04c9381269636649c3c43127070ab42f9534b8132028498a934aa7034e049c1932ea70302649c3829f26964ac46cc534b80be0dbc1498073033202ac36487b50e7a1b1c3e386f50d8a1f143aa82f90132028432d938126c612c42b583e708064d2c422823709fa092405a8431012e31129c3c099270636649c2c43125ed4e0e1b7829300e6066405586c70f8e1bd436287c50eaa0be404c9381014212c41f3823909fa071c2188d20a703028427e932d885210c46d544b1877a18fc21d436f81320dbc050922886df02641b7933d09620a6c0cc809900e602ac36287c50eaa4cb49bed2ef26fa4dfe05084fca6fb10a46989287877a4a1a996c4b10536066404c8d2b028e0a6c0cc8c33a65e01cc0508c331a0636dc98ac0c709f936de03e865b048e073c9964c3381561b243da873d014215dc9b184fd0852084610c8d4a828f01f432d829d25da4be412182470492070403980ab0d8e1f1c34b86c50f8a1ae41088037042a343c61a8369028d084636387c70d2e1b143e286b900e633b41088c32828f051c0434d2b853601cc0cc80ab0d921ed439e8d2f19fe3306050857726c634c4624c42909f912c604c836f1a7a01f46248d210962316e69e807d1892348410a93168d3f0a3414b8d0286df0284101c43109f9026604c820306de34ac0078d8118b63302007c69f00e6066417c800e8d3f033406c869e801f36e414a937d084602ac36286c90f8a1ed4357873d26fe4c546a8800f1b17196c54f85e51531003e05586c90f6a1cf436387c70dea0eb4112821f001e0d8c6db8cf70466362c0e6855d00b209240fc5315a6fa36e4211829501561b143e286af0d921ed439e937f00be028414f93731b464c549a6d34d26c14c5603f9314a6ff36e42118d190aee4dee00383ac9a57080c1b78d3700fe312468c937b1a554df61db83bd1b160fd46d1537b80fe0a741b6436f84060dbc06a8ccea6f315b454953719a3236e49b4c6190c22196c9afc58f269315dc54952f9853a4be21b7c0990406365c1b78d812692330668c8cc10d314d261018c5b9a56028432d82a126be0d021b7c099040636e420f807303320a6c05586c70f8e1b6437a874506de4bbc69b85c505f2316c11c800b029d0dbe04c82031b72) (ReplayFast.packedGroup 6 0x2f9406380a10cb60d1421780c7001a01cc171842f14da4bbc063800d00e6349c691828d028929b604c86190c222f842c78a6d0332361454acb99172217945c64a6d818e028432d8345001a2f845368c33045601cc055809918b6364410c8a951a31364630886190b1e196c68192f11ab215dc53f4c5b801a026462d82191a12003c6904c5b9a86003c6ac4a6d895a29b419f4c33801a031c05d865b086a2f845358247005a316c1fc84331866362e10c8d2098b74cec6814be1818e028432d843117c22f961a2939897c3031c050865b068a10bc063800d26de17ae00680730d3e0512171c3e5028b4e3c055400d828a0a7c00684110be64e5a07cd2831b2500360a2829f0142362c006400f8cb60be43418a84801b051414f80a10cb60d141718145053e4bbc04c8073014200342f981af01561b1c3e3874501f217ac039814525de0a7c171800d0be606bc055805f0132028432d8c5b05f22a1441e8683019203ac6d5400d85c605149778073001a03ec0d780ab001e35ec2148d80801f1b1c3e3874505c603ec0a292ef013201cc9a5800f085210b499693451b2503ee218842b1b4500361718145053e4bbc04c807301422f840d780ab0d8e1f1c3a2800d01f3349c6bd8d8526e64d146bc400d80e602ac36387c70e8a1bd436c82e3028a0a7c02f80990ca2196c62d82f915022a149a7815502a61a0c6c8800d001603ec07c8be51b560fd4119935b0bae171c9ba83ec98b71b2c3d087790d8e1f1c3a282e3028a0a7c977809900e60284328865b18b634c45ed868326e62a145ca84f1092234bc17b85c10b720da41f684cd22ad2f8603986510cb610bc2158d931af62f84698836905260be40558a810d8e16fc2e387c70db21d140aa92d102a50b8e0a2829f01420b8c6c5c1991b15484e27e93988667142444042e385c60514050829f24250b8e199814525de026403982e3269a06bc05586c70f8e1d142f58d779a4e36149a292c48bd71b1c3e38745028a4bbc05084fd001f02640398db91a6e003c9a28d9685c70ccc0a2829f25de017c04c807326fa06bc05586c70f8e1d141718d271b0a4d146bc807f1aed0b8e36587a10ef2137c0a292ef0132196c2f582e2a6fb0ccc9a6cbd102890cce0a2829f0142196c1a28332a68b0da49a252118cb62a142738a7c8bd71a0c54284f105f2142465a4333828a02841998199032e4e6c63f4333828a4bbc19981af013201cc05585eb0d8e1f1c3a2934d1b0236142168d7906d248429a6c14525de0ccc0d7807301561b243da873d0d8e1f1c36c85eb053e017c04c934b05f20554006934ca6974bbc69b86c50f8a1d549be45eb8666051405085eb273647b22f5c07301561b1c3e386d90d8a1f14357843509be10cc1de809926960f8421a8145092217aa9cdc05f1b6600a4098433388624e6419952d1a5a20fb29ccc19903363602199c42f08620514977807306664e640558cbf052632d2199c435028a4bbc04c80730cd2199428e939901560ccc2848d81052634da199c65b14fa2e0c5be822f0666349a9ccc145053e4e3e9aa81478d921ed439e86c70f8e1b649b19361028e35e28fac50916fd0d0605082a10cb60d041a88cbc828b05141b6c0a123e905161b68099028a4bdc97d537589aa455a925c07d2496222a97dcd851a12186430892fa828b05141b68d7b1a12026430c86110856163c9c78d8486db02841b6841109fa4dd29cbc41125064cf29bad3750842108c6dc537588224bda1b6c36d028a4dfc04c86190c2210a4218932d1a264bee2c7938e86db051404c80a10cb60db497b93751a32344c690868301d62a1444b889b01920be497d5375833201cc1b692f7095a4dd405553959b4634dc9c9c0eb09614cfe0b5933ea6eb12b40a280990c3218442c79375271f15dc5c653758d8e1f1c37a86d9033202640398dab18b603ac17c8d559aaa054a1b6c14506da12b430c86110b1e4dd49c0cd190916345a9bac0990cb64dd42bb8a7f06622e3a9bac19900e602ac36387c70e8a1bd436c80c70132194432d8db917ca36ac62d842726b60be41f58a8102a605541f685bf0b8e4b4626a80fb01f2455a1b6c199028a026403980a10856368c689829701561b1c3e386d9092647ac642414586da0514208937e828b0514684836d014213f404c8073086210b46c28d790aee0da49b192110e7634ae3e38744828b10541b680a1028a13f2258c07d053a03220a2c19906da02640398431085a12b405586c50d8e1f143e387550e8a05146878d2106d24b442584145877a10c42168073033202ac36387c70db21b143e286af01324d2c039819901561b243da873d18b634ac2bb92ed26c605129a5c2f926174c2c0aa531d87fe455a908d34507da349c20192f9187945863418b9886db026403986190c2210541de836d25ee12b42c791611b0234246c2819b242145861b692f7095a1054039819922c202aa968d34508064a1e67f92f91869458697b86c90f6a1cf436287c50eaa1abc17183bd082a001c9b0857726ea3462171c4350cca19a428e80990cb636e46698c5b0a120b8a1b6c3bd082a026403986190c220db46c08d09033645846c284ad0b1e48462bb80ab171e1b143e2875509ce10fa8b0c0c7082a0264039842f1af20da48b0935526c5458639d873d0f8e1ed43a286c907da02ac201829106df)) (q (ReplayFast.packedGroup 6 0x4dcc65384011b452f4e1a080c70176028432d8bd3240605940148c41848e31025e9c00d02c232b464c8bd3256531060068161187b0cd45f285c515092f966498a6d85d234820d0c3bd01b2104406380bb00ca068462e8075006a2a1a17ac34105ea0dac06085c38cb602ec0508a6c86d7196c06380bb014205940148247240600340b085c3085a0dac5f0c19d1926320c5eac5c518e90dae987800d02c22f54280836b0aee0ba46494bd581b210440328a859a1e1c8e1748c828b87196c05d80a102ca00ac21a83f9086516ee68c82e91919140669e857719fd0cd667f82e918e90bd606c8411016a031c00681610ca22f54656829b150a4bbc9238c9b2566170c2dd842d01f232a405586830d8a1b2c3e287a10eaa1c8c3bc9341066a13c417a8501171712448ab4a85801a32b40b08c9917164acc2168a84971700345e94a85801a32b464c85770c2218642c7829b01b210d420880f9086632a434188c501561b243da873d26d526f614b8cfe86830a8c00680a10cd619a432d8341194201ec90d8165003e03fc4de800d25ae10c49824a5d80f6486c0b2801f01fe26f64de80c886830a8c4218695068217ca34ac0d501b2331a1a0c00d086203e4217841106820a4c42182a314ba1a52536c165005236ca52ec00d013232946cb9203110b124c641434190860034050866b0cd2196c1a092ef193601ec90d816501fe22149c889bd81c6062a442c00d1936480c63a843126851a6639c86ae828b0034050865b1942349c03d814486834bdc44282a3001a02ec21784310682068407c82970d31221606680d927151a6620882a3001a026434acca701f61006901849319090d0600680a10cb632640a28cfe83430034050865b194a34bc0a2d24f02c903e60ce81a1191a480c6544099a6aa019603b86a526c500360508099001a032c06b80d900ca03e49ab8d4b00f226f4157842b080103e6032800d01aa0d02032c00d01ae035465c800d00ca035465f40658142026400680d7019a03640a280f90d320a7c9b986950196196c17c8a81107a4e442148065001e4c42032c0a10132003406b80cd01b2051407c80cb0d32196c41e9391085236e400680990cb6019452e844124211a6634a8099001a035c06680d9028a03e434c8c3d1b0a49546bc85c5107734246c286190c22163c2bb8b8a8d33196c04c869505f2051430c86110b1e29fc0a280990cb62a0454285e5040e348234ac00d01ae035465c800d019a03549c643f78c3218442bb858f110a2e3c341939481f3196c6a58d7b1b564e2c17c800f1502368c2e28d93085a03e20a2c14508564bdc00682e381ae035465c4145801a036406680d701960264050865b1a9635ec620938b05460be403c883b019210c407d80990cd2199428b9210801b0514171800d08224a9a19fc349149d0b8e0068411014229b421084fd1b01081634a8204828f0d241024145a72e0032049c4231ab1003600682e30126051434c8146828b024c157935c81272f94049814507ee01cc171800d067e4bbc3b680ab0d8e1f1c3a2809917c235ec6c293451af230ce03f937697c32f845f2c33f25de349c536c00d01321b3633586650d2a0d6c1024093828a0fdc03982e3001a0cfc977876d01561b1c3e386f50db20ab436680931af610ac2fb8581044a360a049c2ad028a0264039865b05f220f40aa8153001603cc0b382330492093412592b718be3104677938300aa02d404946cd855a4bbc698842b0bee16041128d3886d74a34690433f867e0b8c536836b0c2218642c7800d0132196c5408a8514fe17943664a6d85c629b467f8be526fe4e025f2c0c71b6d29b610c82e2867f0cfc1fbc199031e32fa19fc3f7067e00341f282e3013201cc32d80ab0d8e1f1c36c86f50432342417c883d02aa054c005816704660924126824b186a49bc66c43f785c60cfc96583f6867f0b8c0a28cc085c7051400680991a960b8c19f89bd8d32340c6ac866b0c321844333865b0aee163c5c58a7f042a29b411585c5045a351c4de9255050129b669182a719c10cfe1718323028a00346a585e308564712171c00d1a86066419f8145013229b497782e294db352c536842926fd0cfe0068d43033205146a592cb05c7348c17183c11a9d051620a8144828f086496f4145801a026430c8611028e051434c833f0b1e2a520a2c1450142484c0a38be525de06bc04c814500e602ac36387c70e8a35dc0a38be525de06bc03980ab0d8a1f143aa8099028a0ef40508c3317c30be45f04c339a7a2e6421f868309fe13e469b4be5801a051c0a280990c2218642c780a109fa29b454a8d8a94db184430c858f1a86340c6ac8d510bd71a0c2bb8b8e828f051495381452706028490983bd028e0b8c5f0836b85f2086468442e380e600341f280ab0d8e1f1c36c86c50f8a1abc115809925e24c2a0a3c00d05c6051c34f828b1a11051e171814500e602ac1fb932305524c6c0a342e3801a350c6919323055217aa0a2c00d013229b497781450d320b8c0cc93991b0a349c2168d790b8a2e42171c099001a29b497781450d3206bc1de80730ca202ac36286c90f8a1ed43aa873d05c62f8417c82fb1b0a2f745cc8b91087e10f42e185bb0bca13349b0836b22ad2f8604c865b15050b8e6938d3d17322e4434185e51a6e4d8c2168d2e828b031c050865b0862) (q (ReplayFast.packedGroup 6 0xfee6c08cbf0cd2199428e8d7b0a122df20d0cdb90cd219941fd40fb8c2218642c780fb0cd619a432d81a11af234246c292fb0aee1714549814924be25720d0c2f90d2a3664922868303411a5602e84fd07e30be432d83f10b8a2a74341937087e3184430c858f01ce19a43328db909660fc41f783fb8a3a0fec6d543f78132028407d83f7026e35821fbc61101421864923805d013203ec1fb858f0852051432d86951a1236142bb85c510762a4c0a4926112b91a5620880b50cb60be45ec86951502171466980dd01561b1c3e386d90dea355234ac2f90c2218642c784110cb61a542e281c915261f1c36380ab01ba15dc6594695882202d46908cd3038e037405586c70f8e1b6437a8233049247bc0a780f30266319a280c0dd08034bd40e443fb8cb60be40078a7d0a12334a1fbc0b50c3218442c7843307de0fdc6bc8d971b320be4341924487ef0fdc6c08db905f217149b843f78c2218642c784b307e220ec2e28d8487e3196c17c800f14fe34842b88dbc87df0f542d891df00d903ee00686190c22196c5fd8c09181e308417c85c526bd0286421814501f6329c64a80dd01424bda07dd2f7108602640a2843101420db41f883ef199e037407d43f19b26037466143ef85f21994334851d096648421b6cd7b01ba32fa199c00d17e2037460842119a7a1864308858f0a020fc204ccd2f042234f420f800d17fa039c64d8145248e19ac3348cb501320ccc05580cf186e01e4023925f01290cce27e86cb0f421de465a8d3d083e33fc6938d370d0612cc278850907ed026665a8d2f1a7a107c0a286190c22026405580dd1a6210a42808d370b1e0fc204ccd3d083e1b243da873d013234dc21483690a0234c41d683b91a65026636387c70db202646934211908634c4151800d17fa039c64d8d2f00ba05143348665196a037405082030192147469b84b3066505160a28293052234220a2c9bd1a4d02862188411248e02ac050814504210b8e2598d6e842302d415182c2828b210c332866908621474006866b06b2478c0068145026e30620a2c00d028a04dc6044145801a0be409b84f72421028636387c70db2349c6978c9b1a6e026625991ea80cb1e8436a400d80ca0034050923a801b003403f80a10cb605140b2802b07f6031c108400d80ca028432d9237001a058404c806504220a9c15783e51aea29ac2e293188423196c050834500c905160a2809986da019600680a10cb60264650807b02ca00ac03283f91af1019600680991942196c03d80a102ca007c014816100ca34249778d270b8a450c6c2406580ca4db404cc065001a028404c821125de0bd41b582e300fe028432d840107de059401583f887df00340508c9d18d2491c65680d7084602ac36287c50eaa0fbc24984fd195110060069203193a491c65680d7084602ac36287c50d5e1d541f78d2506e24bfa1f7c00d195a108c64e80d7084e10b46538ca9268245821b5c42f27050b8e91480f88423019404c821100fe028432d81452406059401583fb06d6109c2168c850926368a108c00d014210bc692802b23a648720d0c4fd1b2d026604c8065001a05840d092ef0802480c17183e517c2100432d807b0142059407f930f267a1a541088d2f18ba01d401a80ab0d8a1f1435783ef00cd084605084fd261e01dc05586c50f8a1b9c357800d02c2196c03d80a102ca03fc90d8167085208442e28cd30edb0d240da46958802480c0068161110a170c9a185c5240d170e5ea8c9287cb351c69185c51ab106860328099028a196c03d80a102ca00a490181a109fa0264032814500f6480c32d80a102ca00a40d083e500ca0514901821923f50d062498d968343196c0638c40813302649c180990342170c03282e30be60aa41a0932e8b87003405084fd01f10d061b4841b00ee1a7c050920301561b1c3e3869714d60d041f2d28b18e50d0632d807b0142059407f80ef038e004401a821918a9068604c938300ca0516006921c8133019432d80c7017602840a281650052091c17a80ff001a10c407c842b01820264105856b0b02068217ac3e50eda348a0d0c1a11b4e08946a542118d2a3144698803526010266032842b0422026499742118422344a04cc41100ca1a7c006843101f210ac34a80c701310516006843101f210ac34a8411018e32746528ca7051a0262032c00d02c2028432d834100ca328496b8d8500f6059495e802b028a01d414a85c51af20fec2088427085a1a546bd8d81077a067c543414580ca051414e8d2680cb0d0405082f500ca4bbc14f85c325061002032c2f5014213f403248c38b8a34c2032c611068218642c784ad05ea003405080f900ca01fc1fd802b06c20dc48e98ca3195a32a493a83b708461a0c1d688c50e7a1ed436480ab019a1a5492a8c2c80cb0d0417a800d02c202840328a5d118522164428d969187184430c858f001a02846538cad193232a420080eb0d0615dc03e829d11860322032c341001a03e425682f502c202840328a5da406170c14e83350b762f94249924880cb036499e800d195a3264652857700c9170e33586690cb62972200c00d268d0bd617a8401018e03041a092ef0b8600340b080a1194e32b49b992b288030bd420080c7017600340b080a10cb610a4996842d194e364c0b285c50052091c698440185ea031c00680a117a6) (ReplayFast.packedGroup 6 0x2b0c53e83271705028699a80a0840732cc9a98c34814302640508d2f05f2351c335866506b6330c1a482030cb6293c52d84ed1b2d0286050842b09fa0fda0ddc19900e6348c61b8cb502d603441a481bb1242246c37683e913c91a5636580aa87ef1994335809906b6054c36684b307ee04dc6b746899aa213de2598204867f19ac33486670cb60a040c3833f05f213dc28184b3199e4d4c62145038cb6293c4bf8349049a30ba27bc65b197230ec6a8816b0966242a19fcd23186e32d469b816b069212cc48d4153801a196c5fe8c0117e213dc17c833e8143028467f82f90132340c33586650cb60d6c6598349149e12cc1018d1881f3104c94440a18132028434f866b0cca0d6c07c820301c20664039850105f2071c2f586c70f8e1b6437a82330492498c281816702a6053c07b86888bd716ec6a58cc71b46036c98145bb882602ac06f80dd1971140e070926a8a031994334851d1a4632d469b8d3107df0d242598509158503e6332866b01320d6c3348187040619ac33382810cd2199432d851d01f20be41f784b31216299c53e8a4f12fe02140d98c2e81f31994334851d1a4630dc65a8d371a62100c1a48509155902860068bfd05f2080c1b740998cb6026405b80c3031a03e46508ca5193201dc14b9335268e32b497692f90486091c20f8c97185a092400c803d0a0202840678c948a0300345f684050806328c8b18ca6801f00343358669184213dc60c8bf1001e2ff497c8187267e2f9a256c35905850686259800f03411006341850917050fc629084f287df196c6218ccf1b4605ac201890886df1994334851d001a196c27b8c1918222fc4108c50914f903e60398099031a031497b933d095a03e46bc8d091b0a4b3c1b4821118fe03dc1f785c51a4e0dbc9768ce7007a004434b87c70d8e02ac24980cf25750fbe3088d09018a4bdc6c28577001a302430c858f0cd619a432d883b152605244ae8d5d066b04e40c242119a12031497b8d850aee184430c858f0cd619a40969339197e12cc41d85c51a4e0dbc97c816b030e251a07cc09901f2343c39180c525ee366493c86110c32163c33586690356365c3419245171e0be40a48d2f12c24be40c340f981f2026406292f70c2218642c780730162030c05e80b70cb608445f2833504564bb41218247049207041f78c7319664a1c66c836901ee05ac01e80cf0022140404343ef801a0ba45f58c6f07de085c64843358c2218642c7865b06820fbc19a8cff1a3a0be42e293788423026406292f70cd619940d585eb026e0d64171820481f3184404c80c525ee18642c780f91a1e366493c87231b2619a433281ab198614746cb85090d062e9a07cc099018a4bdc25686110c32163c99e8073031a196c07c821101024be45f28335250e344c65982f90b8a03742008a80866b0ba434a82f918e9084630886190b1e19ac334818717ca16ec6898c351966100c35d816b066224ea07cc099018a4bdc256933d00e602f43358665035617ac1f8821125da04dc1ac8205096633dc6d18ccf25f203e46214211842234da07cc40301a600f493340998132326465088c505d231a204cc099045603e41b792ed19ce00f419a92c31af201cc256865b00fa0a7412381c106d2231463f80f7032e004434b87c70d8e02ac0678cbe81f30cd4256865b013201f414e82470042231407c89bd150a4be403e92ed053a196c1218249048e01cc30886190b1e4cf40e0822b0a0616ec9438d1319b2100c069803d24ce32ca2ddc2e9190a30ac20186bb0aee0cc45a0450380e6324c6d59389262e03dc28140f9918a2a1432d809900fa0a74123802125da4be41218249066a01cc0cc80f901ce184430c858f019210cc1f7861b118a006433586690c12194433283f7040a01b48b186a7229611f40c485bb0c8e0bdc1988b95171e2e0c5948b9b129a2d5c29684cf0baa18a422991568b7317042dc82f722ad03e699e800d181e03e42f589bd81d610a406448c58cb6026403e829d01f6091a2f5c6110c32163c0068bfb184213dc2f58c18866b196c04c807d053a091c4628431066a32a407d849318d10cd604c88c50862196c03e829d048e0cd46c080fb23d9231614e85f2866b026403e829d0cb6091c9c280fb110a4e1403992f91086196c03e829d048e0704121824925da0cd407b84931b4633dc621850386d200f420180d301160044280c5030d790cd632d8689190a30ac2018a6706622ca207dc029004204c207cc00d17f630445fa8be7052e00f420180d30143499404540998c32184432d809901424d1c0cc8d791a12349c6c285c50b1e20ec2bb814b152502860508ca1270a03e2050d3852731026619a80a1268e184400686190cb6163c04c8c091af234246c2805b01ce15dc2e2883b152612cc0a48d8112ba49748f9806c81330264542833501424d1c04c8145248e03ec27e84290a011b5619689068d2b196c1748c930b864d22280c2f90cb6140454085c50d2a3482280c2f9267a1a546908d130a0232ca34ac2e91926170c9b44341801a2fec1748bea81f703ec02d83f0866b026419a8d26814302640508c69270a4c4a050c09901424e1490a938510860be433486650a3a16ec34483f7068116ee90885ba87ef12cc34482e91a3103ee0068bfb17d60ba460440a198ea4e149a14099813202849a383f701f5))))) (q (q (q (ReplayFast.packedGroup 6 0x66492380ab0d8a1f1437382b109e5080e2598202848b104c20f8daa8343024c00781530341072605880b509f9068697786650cd60d6c0d0866907e1068628081a105f2354466783490391054e04982ad256e054a108c65b0092011c92e8c4b1216243c1f3890882a7024c156800f0cca19ac1ad809903324bbc17a9247270602d4218833f0a02011c2f586c70d921f1c3da86d90dea1cf41f585ef00be15ac05083af00d9028620d83ac81334bbc0068c0102a64e1c1f7400f8126003404c80a1001e3022050c099012600340508c0f001f0844122800e81430264007809301420914108c0e7053e4bbc335866705824b54108828285ef47fc66942458cd219941f840a1801a308400692ef014102660078093053e4ac204ac00d17fa0ccc6088c1d0526104c1b483bb24b1003e0078d81091635fa007c09325de003c6cb8d2f05f202546cc868326ca024c9778d2f19860034607866b0cd2199c10892d5187e061c1418ced02d6093c47b40959b2e330c33486650cb6210c28e8d9326ca14242768a7c801f024c04a800f01ce4e6414f92ef248e19ac33392d501320844119c28305810846073829f00be1864308804700da0f542c2820e813308cc04c8ccf01ba104c10842339b46068469842118cca19a428e930f042202646dc8d3705f217140e2929f0471026633286690a3a12cc0d08d3d080232d204ac093053e4bbc421809901ce025416142118cb6336c67b8cb105f212cc10840958cd64b54073829f25de19a433385f3058202ec14180470d4e061404a4099801a2ff417c836e8127024c04c8ca1193a19ac332835b192a0d241198ca08127024c04c8d7900e632fc0c782f7258609146a18cbf1a123614332866b06b6196c1f1807d096a091c0e78700896b030c98a43e381b60a2c05586c70f8e1bd469381c70b8a49b411a42459b0a35e40068c091b0212cc92583e3096a09146c286190c22161c54a424581d2016c33586670cb60f54917806d0032011c1428244896b35e46c084b31b0a32fc0c780731a86036c684828b258602ac36387c70e8a4d1469343e39b0232fc33486651af614748fa42f79a120f8c17b43f7855217da1f2c05b009601b21f1c431266613f217bcd8109660bdc9658d27001a30240748d430cd6199c32d8a83172208b44e0827d043648bc6c142f7997e063c0398d4301b60a2c6c0841d01561b143e287770966178c3328bdd0cd2194432d8d7b0a3a0fec2848a7d17061a1c3eb87db0fb21f343e4871d0f560bdc17e82cb14350bde2df85c705f6198c302816d07fe114c26b42338cb606ee52c833115cd051e25a84af22ad028632d92ab17f9024e05080990d3e19ac332835b0126051c6878d4719860d2406d82331b2e06ac39141478126030c05b86650cd602641ad80a10cb6051c0d582f7048606ec13383e319664a5465c43e38492081434f819900e60f8c1a480db259a0fa435043e3a472340a17bc6650cd60d6c1f282f719660ba463542f786924b342e18a6d0b8a0ba467f41478cca19ac04c835b028e1a220e4c65b149e295c25985c51b71024e332866b01320d6c050869f033201cc0498d0f1a8e3664661834901b607241198d9705ee351c66180db00e619ac3348c3f030e06ec0b580c7124a248427c85e709fe2982119ccc31b320664039865b08421a0c0558acd14b61b140a487c50dce06d20e4cd4719860d24332866b06b6196c69780f985f22962049c6650cd602641ad80a101f2024c0a381c9046632cc27e807d0cb6031c1218267252908ce34f83490466348430c86110b1e1c12119c349033201cc11982f789fa01f432d80c70852090c1248267244e084c6774233846613f2158c4ff037908ce03e865b018e090c133821319f9051e332866b01320d6c0508233028e13dc68c42338cca19ac1ad84f7199d051e332866b06b60d240a38acb0cca19ac1ad84f7069212bc25a8be30c321844328865b0b1e15dc52a85b915b5051e6dc84b3028d080e3418acc81271994335835b0d3e0664039800d1802340c0498d5909ee35440e4804701c213f40068c0100b610a46a585bb06d215dc36487b50e7a01b41d783ac83934c540ddc07d0cd6199c32d922d048503e6332866b01320d6c050869f033201cc30c861105620f941fb83ef00b606ec03c80e101921044214858f04060be45ec80f90d8e1f1c36c86f50466002c0e3815503923482119c65b04721714669834914b1080e69e8cb506921c120ddc09901421994335835b07ca19a4333865b0502061c0dd820307ee312404c80a10cca19ac1ad83e50cd2061c0dd82f90cce0a0428183f709fa071c17c869f033201cc20882330f8e1b1c2dd8bd884670be403986f5039208cc1268c44837719ac33382810d3e194432d8d3d17b632d461b834902d606ec48d88e3120e248426184b50bae0bdc1f143ef801a196c6108bfd17e2171417c8bd687cb196c1f292f1153a0cb452b40a18142196c154807d048e073c04c83ef1a1e351c1098cec87df026405082a924a2199c335807d0552196c1218247039e0a14010800d07de10c406480e10d7630021f7c6650cd60d6c33486970d760384064842b0a3a1b346898cb307de3462366c6650cd60d6c10284b3042633da35dc00d25322fea34bc00d0cd2199432d8c011972354407084b3019210ac28e8d4b0a12) (ReplayFast.packedGroup 6 0x91e03e8246847f01f411f424180fa0902121c07d0485159e03e9154861f196c18745658c62191a23fc63508fd04c602e81308ac318cc2b045038c6615a2280c6330ac913de3198566890b18d424244818c6a120223ec63508f9120e31a848280db016c03644b58c621922256c6310c991226318864a862b196c18a43118cb60c42186c65b0619100603d914482bf01ec0af415d80f605720a2c3e102890ffe025916a87f703a491743f180be44da1f7c00d18410fae0068c1887d3003460a43e3801a30421b7c00d181d0db60068c0c86bb00346004355801a2ff21a0c00d17f50cd60068bf485ef00345f842f5801a2faa173c00d17cd0b8e0068bec848b00346044211801a3072102c2af255906f603980f302d2053a0d7c70d03071e9c37e4181830619fc0c0416386ba19cc1aa4161a0ae0ba47b04145801e48ac00782a10cb60d1406285f3266e35d454a800f0542196c1a281ad24620b8c64f40958e4a1d2a049c7c50dad003e0498d61001e025404992031aba08440a292ef05e9051600780950126050c90181610cca19ac1ab820507d208440d791d30186069c0a28163197906be90180ff027902ae03880d104aa00f40434093812635fc0078143091e4b5a049c09300be003c901800d0156303c64181391b2a06f40d381ae837b36549018c83001a303c19a866b0cd2486c0c580e100da12348f98d968157025404992ef05ea1994335835b001e02ac09c8145037a030c0d3841b264e058e0ce933101b60d2403b807b0cb608240b181672441082602f8029041106f600780950cca19ac1ad92ef05ea02ac0a2833500be01ec334921b031603840368245037a332c24691f3199d091602f841101920ab499e41bd801e486c0b380950cca19ac1ad92ef05ea02ac0a2819d00ee06f406d8349244106f602f800f066a19ac334921b0316038403680951a9e12348f98d50828b01dc04a92ef05ea003c20d8144815701dc901800d180249f45f58bf1033a0d2412281a71832107405586c50f8a1b9c0de84e10409091600680772436059c0da86ed0f421b2c0558411083a13f460c4093801e050c049932525ad024e0079203150a003c332866b012a0d6c102869f0286058403b83e9028a067404980b1019609140554093801e025430886650cd60d6c102814302c20fa4049833500b6182403682e707aa191c17842e78d3e01dc0a2819d05ce09140d382e9251d091690d816704890b9e03b85bb0156352c06d8cc6848b067436287c50dce0ba46818cb325221db20a2d20318d631e40c980db069202ac36287c50dce06f40da8c890a0e059c64681a7243502560a2800f012a35e40a1805f25de349c0b08db30b8a00a46c291d3018a4e0a119c28302cb038c1614095828a0a7c02f800f0286186430881611b66083c00c802923a602c404a806d02ca210c1ea858482cb003c0a2805f1b6600a48e981a72406050c0b080b1031a031432d807b02c6059444241af891a365a0b2c167053e4bbc5e881af05860d1c119824500ee05949104095828a4bbc007800d181e2ff404a85c5184108ce65a85c519a5059617b80dd1185026601583a4812b00345f8819300ee0a7c977805f00f6196c4218099012a15ac2fb820b018a00a40b241a1801a30120a2c00f034235e40068c0900f619ac334865b028a4be414e82470052058c0c581391ab905160068c09066a016c073806d075e01dc65f814325ae06446848161028a349c2e285bf0b8e36144218d7b06da104c05586c50f8a1d542098bdd0ca235fc285843b05ce122498e41a1801e024c073807b0cd619a432d81a125f20a74123802902c6062c35382c28343003c0d08232866b012403d866b0cd2196c53a4233828605849018c3c83430a8c0079203012601ec33586690cb6068497c82470052058c0c58139042308cc63e41a18546003c04980e70cd619940d08211095908ce1748d068423480c54280930422039c02d804700da04e442182a3240617bc97483d304660cd41748d1307fa343219ac6650cd21484304861b08fe0ba46898c4f1a2e34342358b130a1632ca199c1eb22a508ce33286690a42182430d847f190a31ac6238c891902142c23583fd1625084604980e7054619ac33382328343003c97280c525ed024e9018340801f024c977800f268e0684156805f23c232741568c970bde08842c08caa8407017c8f041a1801e329404992ef268e0da420d82ad1942326c1499247108602646538cab077632540c980dd26b1054e0e682ad247903e601683a481330a7c2c085ee801f02646bc809325de349c923800f01f236142e2800d181219ac334865b15322e440a48d5d066a258a07cc2ad256e106c65f818f1a86036c97782f501561b1c3e3874506d2349c5ee86650cd2194432d8d7b270610c428e8d81096614241fd83ed14fa16fc2e383ff05f62e2a04cc6650cd6003c1ad809325de196c04c8d47198634bc1a480f88133024c00786650cd60d6c04c81530342080c17c8211066601e404c82f9042203a4977805f0cd6182430c866722c601b41ea8561067e09f404b433f839a07ea199c66b25de199c14082f901d2017c30486190cb6458c03683d50ac20ac45ef866b0cce0a0432d8d5919a649ec98642b1839a07e2101c6650cd60d6c97782f51a7a4bbc6918cb50692080c69b80db083e)) (q (ReplayFast.packedGroup 6 0xffc1af4cf7804a00540954cef859646ca676c025002a18d40954ce789c612e2670c867094a218266dc07900f6136c0c34cd982e205a474b4cd3817202b41604be7894a11545f38696999f30842364ccb8f8618f2663cef502e23a4a661c16902d639d2660c16f1d5532fe14f8cb4997b014c04b4cb98ca6175c2f291d683bb076c0ee8624996b07341054cb38f220c8491a4cb189f632ae058844a995303ac2254ca7994e446c2848fec994f14142858fee9947038c13180969943073c11f4c9f8b3e2c1a64ec5990b262c0a64bd2b50f6d32568a8863c9927149c2a84c919906032403d918c991b4b7425c4c8989660fb2360c24d010e1b049404c858e461a7a3d4c0430f51320e03e82a701911b461e3846b00ce1b4408d4c8180b200ba63fc0b5016617ca63ec289038a092c11a4c79884615b41d64c738346041409845c38612170a162c5cb064608ac18642bf858a02cc15f472ba34a1caa637ca4318d716845194c6798ce0d7a634c3fd0a190e9e26c83a698cf1f5c2904c5d8a4a153262dc453092e11ba627c453189d3156292927098a31c8c3f04c4f892e17ac2378c4b8ec21f72623c4db0a35311626c847c988703fc0ae4c4188fa30fe30f8560987b0a9c1a14c3b886217d261ac68d05de12221d3c5210a360d7c3eb8358873b0e7400d83a6985f0dc41cf4c2d8aca184c2b14c2b85921c4416d4c218e0a1a7a60ec4e31833130c2874c158ba62e2a608c75f0f0e152c2ff846c897f13b425f4c0f864e0c02606c4a5227930261ca8484980b0b2419682ec98031a6c37e85cc97fb1c7c8d292d297f7126c5f5846e97eb0c8c1874bf18efa14325f6c395233112ee27184ba97d71c143e0913c97cf1d842374be58f7244f25f1c5370a6a00ba5a0c4cf16812f8618c8680952b131454a4bdfa2de0d325eec12508fd2f6e08a817897b3126c8ae4bd78dfa1a6a5eaccd10c752f4e376877086070b2c1814bd1839e09025c5c07700ea2b0a5a0c07300e206cc0bb4adb8c121dbe3b787bb22792b0e29385cc952b115425e4a93854e0c249604a8780ee107c3974a85802e07d23e6c1b50f9a021a540c053246929fe02a81fa8e7749dc39d4a7582e2021a536c63303f529ae26d818a94c300e41db83ad0d32019a2f8c2a30a3f10ac2f845198a3e19c428c4a5d81ce296e026916894af034c01f84070115293e0638448943703ac16049e5885213ea4bfc421082a44624aec4dd0d0105860b090c6929b0dd41cf4947818e112a3cdc0e30f3524ee07582c29243105c397490f80ba06a4064490ba5c60222484c6c7087d1e6e137879a920f47041a548e3809e025a462c1a905420d4419d48c385460af2442c29524b5210e91986e9036920ee15082c28fb30ce406447d7854206b44de47d5835a1f223e9c50b08751f4607e8130840b06a402e82048f9f06dc04487cda4ee1ba23e5c4d10cc51f26157917a8f8f1b4c35e47c58c8e46d417e47bd880e02223dac0e922e51ece16d91cb0e520d2a13cc50b036d09de13c82770d011ec601683a08f5f1d4408c47ad8e5e488a3d5c2af0be91ea6235811a8f4f06b427a47a582360196032864e8f47194438347a186c60eb213fc047246909ee13f867d04f51e6e02880968f2f460c2a8479580a21e4e07292348d7303dc0c786b90d7e024c351814f036a0bcc1a3833a8f23039404b437586ea0dcc312478b82ce48d23c4c2eb0e261c1a3c1c69f0e461432356c6530d591e0603a92e08ef7105c984477980ee4d123bbc65324e51dce03892e68ed316448c747638cb646423aec41526c11d4632c92968e9f196495c474d80ba461a2e7c6550b9d173632a85cc8b9719542e545c98caa172225fc657097d12ee32b84ba896f195c25b454f8c56153a2a8c62b0aa1053e039814e811701c4045423580ea08d20a8c07302a105560398154810f01c404343ed80ee0fb2044c07101110236038808c85bf18bc16f42dd8c5e0b72170c62f05c111ce316847288e318b4238446f8c5a11ba16dc62f05b508e603a823887e701dc1f946858ca61a1217ec65905f912f632b84bc8973195c25c474b8cae4532181c65906050c0632c830085ff196417f446d8c5a11b2343c6530d0d08de03a82368aa718ac2a9454b8c56152a2a6c62b0a991d163de87ac8e871ef43c9473d8f7a1da238bc7bd0e2d1cde3de87888d3b1f3434e47318f9a1d3237dc7cd0df519363da864c8da71ed4369472f8f8a4caa325c7c50c951c96398872e8e431cc439047118e621c4237fc7310dfd1bc639886f08dcb1cc437247238f061e0238ec7830ee51c163c187628e031e0c3a846fd8f4e1e6a37ac7a70f291bb63d3874e8db31e9c3a146d78f4e1e2a328c7d90ca11b363ec87968d971f643c846c98e4a1e92363c7250eb91b1639287368d771dec3d146a78f421de2351c7a10dd9198e3ea86628d3f1f4c331469d8f96198a34dc7d10cc51a5e3e786628c0b1ecc30246938f621812344c7af0c0919463d4860489af1ddc26b40118d460042327c69d0021193634d80108c971a4c00841bd831e06f2324c05f1b65191e31792c68c13195c96d45eb8ca64b222f3c637239d171e03e91a28b8701f48cf45bb8c62193a2dcc63122e915a63189176813701e404d409780f2025a2b1c6330ac50fe603f83f8841b017c106420b80be082a107c05f041d) (q (ReplayFast.packedGroup 6 0x370c0b78df29b8305c40b48dc09de307bc2ed85528f8f02243e3811a9d4710dc43648198bb6206239dc73b01113a5e2ef868090bb3a5c42e4e9f88a611b242ec85d00be016c00980211cbe41ec10a821d207e44b477e81fa90bb017442e82ef1d2e3a7a42ecea3086a016c42e8f0107be16ac77847b385921eca780cea30772217a77ec5a71de129861b18a6090bb3a8c21a80bf015e017c02e805b0026008442e83df0b5a07ec1618efd1bc3123c6f04efd80be017477e8eff891e3d2277ec05f00ba087c77ac48f1e9d217675183b910ba142c02f805d091e3cfa751ce971d453bce0f58ffe8f471e8c16d4ef1840e22ea777c213042a38c2760cd4f05b521d610388749d473a8c1778ec100be41ec8918def017e0864773c93b21813b0602e848f1ef20304057844a9bdf017402d8e5f091e37ba755c5ad03f53a8e74b90e900ba3a7e2478f649d2f030405e84fa9d273a4c840856d21053a4e2b8857722613a3e2bb90f09d0b030405f805f0c6e38ce2f9858c9b7b0c5c1ac4db9865a46e46dbc34b1b671c943f14dab842638ca6d3c0bf015e0b0a6d1c31706b5366610c82152021365e299858a9b2b004c01081fa9b270304057844c94db19e45364d91832e06648e14d8b8c3e188c0ef4d8586320c3a6c1c49f129d1be626e847c8dbf02d405985f68d7f0dc46924005a3a248f2001c2f9049a00140a7800300161b02002c6df0dba1be435f8781000a021a0aac4b302a91b0614486c09b0304240984d7f81c201b26bdcbdf0c751dc637e87708a8318ac38387110ca21f0c2a0863a8ed7017402d813a82ef1dac0bb4d798cb60c5c3404d778d1e46226b7c60105bd3586293854a8a3b136c28e44678bfe119c2a84c4f8996313a471c67d0cf6061c4718184915b14cc4564d5d8bba02146acc69b0dda103a68bc4c309c612da67bc391073200ba04cc01701313216196834c9117014c04d48238c5e208a40ed04320ae171483041619092207469380b9016e0d1405c8027247a02ec03f807d11ba0584198908d119617cc2e290ce90131a3425a47f18d2e469416d47e9872a0f72128c25110911d9e3b3849484a320743f4868f04a21fc42448809017602e405b8637100a17dc1a288150bca0cc486747f1903a34cc05c80b700fa222c3f8822d068a1ff4198908c9117207405d80b700f6222c0a484fd1f4e321411684ed11a1321603e807b1f3d222e40e8d17190a08b44454ced8c2a1222642c0b9016e01f41a2908c84a3094446b48ad8b521582410c52d22ad1fa612887e911ad20660f485528fd3206418f881d0d1a1fa240cc81d017602e405b807b09ea0d1440c8fa7219a0cc468b81490ff9206640c888109ce226a40cc4e109da22b23fbc0b904b3009c91e4253990a143a128cd27103a203412882590fee224431480b900f201f4013807b0992052416786591f3e3a4479e82530cc61c8417f82e9247a3e623f4c0b9016e0d141ac46938d261c1423647e789a2457212ccd3311490946406807900f633b41288259063e33da12cc80d19da1fac26186290cb209648ea91af0fe21f9c3f2c3e7226909662eb87f084a313fc40c881d0c52196403c807d0fd2132c25287e5227a1ee48e5869d0c8e09641288ec090330b3c314865900f201ec18f818703021304087881905ba1c4441086629a3301e403d8cf789ba061a676c80d099e18a432c8821198f1a743dc8c0d893e44f2410c5dd104121ee77f8ef302d639ca40ec86b1a4e0bbc46b881d109221ec40648b58f8644f243dcd590172009c91e835106a60c7403c807d198e22d42ef88cb05060784415864719da18cc34087110fee137426d87c310f630344524ced817602b40b38ced19ee22440a4868109b2112c452887107ce346245ac351198e0c7403c807d004e22d453f8d5d0505331e03c807b03021fdc430cbe7198e0be44304d5d8ba2232c6ae81eb1055357629385a122a5356618e8d5580f201f4140827b0bbe34326a8c54d1a9f1b5c3864d4b85920b7240ec81d109134ce18f8cda8313043c0c44d239df605ac735486180f201ec6918cc690474604323481d85de235c40e8823049202e40568d31058221843f3814910c934763dc91cb0c8d208e1248015004e352c4118d1d03ea34ca6a5c0b9049202b403c807d00f63a346988f9304aa0b047ce4d1d80f201ec127824b1d1d3386293854c97cf01f468e8be702d605bc77e4be79a3a01e403e8e6f02d23a7a435c0b9016e01fc1a2800e90c322443fb807900fa01ec0a480851a663a3c1258e8c9047092466948218bae21aa40ec31f00f201ec66d8181030e043c09284c110324b4c38787110e0a207467088611a86219240ec6590c52352a40cc6590c52208c40c881d104217745f34d4b8bba198a6a3c3e7096d350e22a846e9a7b133434b4d398e221d92699c07900fa01ec7448f93049a3e52698c015004e07d2691cd2305d23b9c79c81711d09349e05b8025026115ee2bd86249a4701e403d8f851dde05c47454a6d94da0a0a690c69b0dae152a68ec07900fa01ec7468f8702e23bc268cc07f00f63ebc7c6850b1f59345e198889a9a270a04687c0b9015a0b0a686c015004e07ea684c8cb0bae2032663c07900f6330e6638cc31e0205bc7514d07a41a1c52681d1a90fb9331e6638f8a99971c446654cff85da44f435587c299fb) (ReplayFast.packedGroup 6 0x198a962d2c50bb617644d152c593a2177459b52c38bae17544d052c1894a4aee08a9248925f4aec95e892f099a24f295ec4cf09aa2c4a95dc4d10996134c49952b980a248d248ccaa909aa246295ac2c9252d4aae3c6878f0e221c1495582dea5670acc13e52af894a1954316915ca557180c23852a58baa174c59d51cda39a18ea94fc71305d54a5e0f082da8bf71c3c38887050cc617ec23852958c5e4572948c49717414a3e2d08a30a51b031c1a1528b8ba61a72944c2c908ae455a943c32d16ad493e22a924ea4f7195429385d324f3460c2a651f5905247d44594be18cb62f8293ac6370b1d49ce2c6913ca4e30484017526f89da12da936cc510a1949ae06283429dfb3bf428152678c5218bc4164bf18e362fc2932c0e900d9498e08782dca4c3114c3a2525f86460baa92ec6310d161a02561c5d31585496630182daa4a30cb4343524f8caa14b498f91fe99df19643178cee993b1c143c6476f894a1dbc64e5211a4221f72925c4a715f9492689e91e18f72472c3af91e0a48f34e4237524583c20de427b523b8ca635028accbcd1726194c8ac52398b4e14cc9195237822a257a610cc2108e145668ac8c9ca46718dc2c2522f8bca2c1a916c5e5174948ae2f28b6aa44f179451c458d8b1a1ee264ec4551a2d1da63b48c9ca447138c7c3521d89ce36e28b7c4ed21990cce2d08332869f0d3c8b7863c97f7114c5fd521b803607ea90ad169027d46d615d828486070c0c8da8646992f325c89e45cf8a5a17942e75213839e13da5fdc11517f53cf679e913c9e4f1d943888d4a97bf2f7c89e4f2583e613da78fcf1f1e4e1a0c79252118f7618f2903c6290c5a285a8ffc7b90c7947ee3dc863a980318ac60051f58c5e30028f7c58f0b5d47168e285050a1633328f6c5d316c947ae191835a980319542e98c00a3c728e42f28a44a3c311bc8efc60305b930062938c00a3bb194c8ae51c5999214246d651c38ca6195452051a388a620828cfca33211b174c51e4003851a000a6aec4d51ab93e7606d8f9c8f9f033c3e74a6d8cea29b2360c0d10d813e5606a81b6996310a465845c78c42171a3e4c0790f91022e01e808a82ab066c0aa4c9f8b26327a3dec0d30f7929d601d8a74897f115c25f44bb898612ea3c0c2930f011dee06e877a8ef3106c3bc477380661dca7b0c1d7041932ce209908c89f3069c27c4cad834e057a652c03b1f29324e2e98c9299370cb48dc4c5b8996316a64cc0e519652f5e0398077194a01d464d92ef19324c8c65686190c222f5a1f5c0bd00b603047b084fd07d5042e0d3810a9aff011c6bf5199834e10022b3c2a50acd21ae32d886aa32302cc05a8241005a34925c5c8c9171620a28c7c431055203225ebc5770b1e22f25c5c62f171619542e8880b0d3601c403a818303ce09725c5c6550ba2177c4598bd717151bb634d86ed081933b633d866f19da11f28c4c6150ac9461e2cb81e90bb631728bdc29f041d45de014801703f5171e18783150632171a8bac1cd041945ce310858aa2d7012c95251698fa205028b1c42f07ed1e9e21887a6a2c301540954931898a24c27c8ce99177217645a14e998baa174c59c493189a613444984cc19d3233047c8515589b211fa6c9c0eb0a311da66c98768a29b039c1614e5da31a09843b14c9d9b2639741dc8e6096032c1464e8b008217042c38c47c980b603843e45145808e0f546bf427f81c209fa0fcc1cf03f1450e3128375226f14ec01750dfa3ba1a12846c36507fa0fb2841c34506860c5c8c644f9885a13e2840d08111c207ac476508183ce07a448045ef83520d0a2f6c5ed018e17ba7f7c2c922ad3e760b88f9c9f5f131422a846c9f5b1a148a4913c8f9f00ec3e747cd819e1f3274cc17102d23a6228ac515021e1daa7cfd0f121be17148484f9d84aa021a7cac171019e02223e7c1710f9d1f1e01d80cf0f8d3e4e30f84829ec3017402d849305e9022e12a808a9d471c441704ded87820ecc71b45158a2a017402d8ea31ec2122c6f64f8d8c7a473416e4f8b876e0f0c1e091129b270f046c94ded892637b27b0c05d077a0f042498f769b270ef41e191248a2b0ebc3b58d931f160ef41db83c10a2a3d848888513221914566c985151f153b9e2ed81ef05c2369e6a785528a2b145475185208a2b3e3434780bf077a0f0477385151b4e42ea773cee722453e3602f83bd0782086483d851520e53e2e6c9876b1d46016c3b483af00423e2c72c8e610762394c7b08f011c22148402f805b1c3e1a3c6d382131c613e2e02d805d0772123c6f54f87992e18f2751c3af1d453e161d98e549ef3332c6a54f618046004c23d839e9e934abc1aa4f3f817e02bc1604145828a0dba6a1c4c51a85364e6c988a09e7b1ee48e58d4a9d47030405784489b2713fc24e8d9300b6030405783af1d46113472c4f398a4e174c2a64f2b8a66158a6d5cdab1c413bf62db85b50a6613da6c9c3c1076e3bf46c98ea3075e0304057805f00421134839910d1e02085481c4f018aba29fa77ec3c107863a8c1d780c1015e11348924d939d460ebc06080af1b260f0c2268f328b1b472c17045898b1a184c2c44d939d460ebc1db8d931e563bf442e85b69dfb017c789855d042a3c2a6f9c05d00b604fa3e3c1710f8d37563dc8dd3a3960b6a6e1c1eb0c8d37066e08dd51b7e05ac6e94dc19b82)))) (q (q (ReplayFast.packedGroup 6 0xdac58d452f8cae456c3a2914f033614bc079814e97070dac5af4b1f963e2e0a327c5d10c9d13ae27587cca71b128c9c64b4b8c5e2d145a585cd09c60b240a392458b821a12327c4550c5e0b2489e87b923961d7c98f82db1f5e148c922414f829e1b74327519ba33644f29bcd34325294b1e963937912e94e361bf92eea717339c54a8b4b07ce2f329c4c455229d484e9098241270f0064016839ea70b195c32a8b7c97072e0c588c4cd09862c425c1cb13098e2d323b1cb830ec6158a9a5c3e70edd4d0e32a9342a49722d438882db0bfa4572673c45519cd47f69a58b2f0bba2722896cb6f0bae26ca6acc2c905d52e0e3108537170527ee15a834a8e9727ec24b849f0e952fc68928ff70a1244b2577d36b061927ee577924b13f52bbe5b084a115dd2bfe2618bf093f7126457f474b893a2bd21b5d35b072a27ec2228d090e9613cc1b58a2a93f74d6c1ca874b1456356424e849f13f5446624f8a229ab327fc5038a21147a27e41f384371ab12fc630484e117e10dae9c191fd223218dc1b55119940e288451e89f907ce44629c1c4e709c228928feca07144228f45228a3909c247f29c0ca0714421f9451e537f8b4a27e29bec59b1471447e27185e507ce447a9bcc5dd140927fe26684c313fd4dde187831100fa4daa9b9d34d26e30b248d9485f80f601f418845158a2a217a9b7d36f21fe142c7f1536f8a0e14147ef536d9fc243f42849100a6d70b5416b802ea6d3062c070813aa36718bc8d953658cae4d868ea91af0c114d3632b865517254cf6270915aa62b046c90581b696530f9c2e6474b8e962ca48ddcbcb0bae278a594c74b269a2ca45cc831b0c5e195c8ea91af09ba18240a191baa3bf07841704d5989c22fc489a474b8e96342699e85d50bae26923a5c74b269a18bc6848d5923be0e5498a849d15f14c5659284cd0ca61a7c391839524e2139c2865271886e2be28efc62f0986194c18d91d50b9a451c1f384e325e22d1c59f86850bc648e26acc74b269a4ce45c8839506f2194c31784dd0636138c33191d50e2246bc5a191dd1ab202040c3818b0286043c8ef84b8a3bb10dc5854d098e960e549a68d09164a1334329862f0d3e1c8c2738af9086e12a42864d09898618bc8ee474ba69a1d2c98a935f26ba13742e8831b090a04a4684866109c6217493884f703ea11f416a9193039e11440a1830d09720c8c38e87e10bd54d7e9af85d50bae269a9afc9dd0bba2d1298ad3150e964d34329862f164a2e445cb84cd0cc64754388914709ce4bc45c685330b4e4ad42805315a69a130c329862f23aa46bc8a39314a6af169c256531589ba0c6c30485eb02860c8c9ab474ba69a1d2c98a935da67a175459253158ba24c523a5d34d0e9618bc59284cd23bb127c8ee5119886e44629adc4dd266d1d2e27184c30ca618bc26e831b0cc647543bb8711235e1d2a9acc12503154c5626e831b09c64c543dc87b723961c6c8a391b90e970c8c931874b02864d5e187862308f9498e228860324c547f61f391fca6ab128494a534da69a2ec29a9c2c705b54d369a68b7e9b6f36dc343527189ba187c29b853524e2120a9a7c1e705b54d365d4934b0c5e194c59883e7098e47548d7926ea697175c4e553158c7a16446204d178be60ab42c546fda4a20cb46db436b8a66169c1b545cd898619548ea91af0d361bf427184bb1a2e050c2ff85cd0d5a08ac98a5349a26a2e629a3c4cd09862c92931d26309054d168bf81f486d748e41b5858aa4df115c93753438ca6195c5ca41898c5e1a5c34d91a503060b7c12e808103114d060f392cca5df195c97746ed810a1bb299fc4c316a54cf65a185dd13b54cee26784cd126d374e31e91530f7218046e95339899a130c5915337824a1212999cd4f18b94cc62ed932a964313342618b20a65f0cb42f54b27964e131c2618b32964f2e042668b26a65b138c978532b83de4c3a5c1d18d061e0a9c1204b299706130c2668b28a64f18a48ae4b83966a131c5c15325886e1432991d059043238e298ecb2b098e2de25eac62917a94c6e0a1931586460c421a7c1b3069d1cde8d2873705be4c542a85319a2a218ea98bc10f1a954c561bc810f090524d698a84cd099e24d248ed317155a135448e5317899a133c48b5315965613544a7531383663212988d3111402135447f5311899a133c47d4bf5a372050c5fa530f8c5e30aa986c32d22bd4c2e15a915ea427484c12053098c2e162a97ac5d325e94c16317869ca607130c94446a98d5218f23d9c32d0f654b262e98c951ac147f696491fd25e14c062ed869ca5ff19fc26d815f2319460e26284d116411cfe8c18d608d771aec39f52138a6e484a97dc4a522b94be626284cb16f94bde2ec8385199d40ee271903aa5eb149c0f5854ca5e3179434252ef88aa333a976c2c917cb4c7c5f252e9870a3042973c1e922a5119e2339156963f131426884cb163d402e103900aa5cb181c3058584a5c719ec337851aa5c3006432452df89ce1a1296ec2c90ca14b6e24f8b589e4f3c9c62d5247a48e352a667c62d199d4b5e29386550c5a0b24966870d0e0e1b5c328846519254b460f78dd58592375489e49af8caa266c4d785d525954b3e0f792cd85920b6a751cea30cc53afe1038ebea5971a6c37e92c8a587174c96152c98a5a17942e452c78bae17544b64c2b9856) (q (ReplayFast.packedGroup 6 0x115c26185d70c5e0b244108bb70c6e30d2129c7630ec2078c3b189ff04a62c443b08843258a194c315868d06361a743ed87090bd51826329869d0fb617ac19191d5235e1a343048acd028601f48d3829d05de0d5a421c62b0ca6174c34b85270636210c0a385cc9087149c3158653144a2d520c4c1ef05920622129c9ff0ec6078c129876189ba288a129c2f316524d0c315834702ce27348ea91af0ec22e545b9860909c2094a3b0c62b16521a5c2938b5715c5094e34b87610d3a1df424b8c5b04a614340de818f01ba210a5abc45705921d12594c4cb09862d5a571cb57144b0b2493049ff8ec6078c512938313fe18ac346831b139a2906356870986461c22512c62b148228949c1845722b6282a511cc350c2a2f724f8c1eb12f51d8e0f18763164227349a18ad713e2288c2738b290c5e28ca511cb3d177a28dc22b84e10c5e456a4f8cb8909ce2874317832d0d591d8e0f18ae3098618ac4e6934313e2288c3b184e316511d8e261862b268647548d787630fca277a3b1c4c30c564d0c8ea91af0cc61c443b192cf1481288e4e689f10986288c271862b26862734594c69d0fb6326a0a3c4c323aa46bc34e87db0bd618245c181469447130c31593430cc61c4450592cf135127c631593430636288c5e689f11652262a4f8c4c30c560c6c594869d0cc647544f887db0e2246bc0f785eb0c120c8c0a19353061d2f3627184c30c562acc29384570d5a4d948ab8b838646050c163830e95c72b2c5c18b98959b182498d85ea94472adc5668a2315c52e0e27389c1144207bc5b8cc9b16c346dc96645cb8a4e172a5a8c5e513b11cfe32a873e84bb07bc778825d0dfe1e3a588c4cb16212d3626584c3169d2d2e32b8655137d2cce0f78ac79d82338255cc6570caa2e123b8c2070af117263b885c8956311c464e8d608fe307bc3f84a3f87ce102a511c4572679273696192c4938b18ac93d49af855a00124d3d13d22921a1a1b5c0c5088d078e1b581e314562c7c50a862d238634248ea91af2701229e2169282901346bc25c42c58c2e128a0f6d1bf1f5d078e0f182c503da15a6177856889470bbc40441ed83c607b41b58b1f0b5a169c18d8d090c5e4d0c34e87db114e269c31789c509462be45948b0e8947128c4d749c596ee2ca45aa49af886e18bc33187110d3a1df428689af06fe4bbc66789c10c064d3a4d7c4e716ed269e5b78b0b271a2e42453cb4316922c949968b3e8d9b4d044cb452f886e2bca162d343058a07b431781e306d6229c36685330c6e342458f86630e2214bc4d393411389269e29986370a5e18bc9a18d090d3e1c745a4876387ce4d22297d3431a1214bc4e0853183ce4c3a297c62f1a121a7c38e869d0fb60c6c29881430a5d1b36453934303da0dac58f86cd16ee2e646848455178e18bc16488208d9b18bc9a18d0906d62c7c8ea86cd0d3a1f6c18d89a7171a179429686870b960c8c115831102861d8a4d5ccf70ac1269e2e684e307ce4bc464d8ab08ec718bc34f871d0d3a1f6c298876305924cbc8d18ac68ec726ac5a88ab9250e32e2298c5cd19ce138c1f38c9b155114be31786630e220c6c297866f0ac914be3b18563058e4a5a162c1e31a12229c32a85a70b5a07b4317836b02ce0bcc58f86630e220b1416389a700e614bc9a789e28a5f19543178d090d3a1f6c297862f0caa198c38891b3269e26944e084550a61269e32a862f1a121a7c38e89a7135e2dda4d3c62f0caa1a7c38e86630e221a743ed85a70a5e4d3c4e6452fa456494455f42c586360b140a1852f141a02c447142c58caa342434f871d058a269c4d7cb4927122e624d3c9a7136d0b1632a869f0e3a26bc16289cc935f269c4d7899b07ce26aa506d18d187a0c3a4e6c4cb19ce2702162c65509964754366869f0e3a0b146738b8c934f2ddc32a91d50d9a0b145b548a79a1207b4317836b26862c7c34e8bcb0fb6229c64d8ae0914f138c5c841eda3fa18bc1b58ba90caa07b433187112682272a327c4cd099627f2297d18d061e0a9c90941ed96be134459841e386d62c7c0f19207258e14bc511836b03da2832297c36b03c614bc50b8a09145a481c22a933d147d14be0f1836b240e14bc8e1836b163e193c45391c3258e4bea453d2c713fa0f9c34f871d2269193e96391c306d62c7c97d8a128a5f0dac58f8a0f258e07b68e18bd883c7193c5cb934d26be18bc1b58b1f0d3e1c045a6845516962d840f181ed07ce456c282840b08d64dca0f6c62f26be1a5c8d29341134d078e1b58b1f269a2d345a58b6108aa18bc9af8697234a1a7c38e816705e62ccc45389cd259a0b240f681e30a5e46ca5b0c49717552d2e5a6836b163e18bc9a6935f0d3e47548a3871d06362d845d7938b0fca2d2a5b0d2ef269a1a7c3918bab179a2d148ac84e318d12d361b58b1f269a18bc9af869f0e3a2d845b887e51639193e327836b163e4d745a68b83094a453c32a9294a29f26fc45ac2c9116a1c449a7512d8cde140a5c1c36b16a92d369c2836b169a18bc5ec464f970644b4252865706d62c7c94a86570c9d44b68fe86570c5e0dac58f8bd8858b32e42f2852d058914c631786570d2e4694966804105921a7c38e8fef0a6214ba5c1d14f17060dac89686570c5e2c7c9cb83e7271e4e544db53978cae18bc4d8939585921a5c8d2934ea71f18bc18d85cca29f) (ReplayFast.packedGroup 6 0x1334233508988be1c62806c53703e2158a219c4f308653fbe30c85609fb74a0c0074f49805e05649bb478389ce1e0a778c1250a360604085847e9d97137c28d4ec580da04ea54ed20b023529f632c8655153929a61c9845d0905299e5338a7d098e29a2533c4c3099a299a760c5dd0bae2aca758c683203d38fe03d807d2319382e86290d70d0643626d3c07f1b4d1ef60d6830e866b0cd48448ecb049e405a19ac3350496095476243359d62093480641ff86ba003c0ff833486d702c41b5403f807e1ef2542c0291509369e1b8802e9b330fe429a837109ed34e6153824683ff07fc7a442358b8a08d2670c02d00521c6490780c5199f34940074cc78c3e13da5c0c4ed09ce2e02385c70b05b532e671d90a90432416a646c2ab041531a673090c3043241f262dc327069930f686590e90d0643b25fac15903092f9630a858a97bb177412f48a99152382c6cc900097a7079c1134bad83ce191a5d5c629249d2ca60298790915322a45944b93a166392c10c90689713133421b851086030c9c8dc921f060122a610f82131c31225e45484e1112d2e0e71f90ad0432417a5b0c11d03012d7626e913b005e048423f4b57a19642a41a48fda9653412c6cc8e2a949b0cc45264b27961e10dc5a44b118e2e1f72081c4db24b9040608081030c49287650e904b043a38aa576cd1d0c7929065b092509463081c8cb4a29864a2a7a50ec21b044a38623f3c62909361f9a509ca07086e27e23ecd2110d090cde19b87d88047004c011805b074a0f724efc4a113f1270e24d8b6e937731cc09d49759b4e0b6a2c9c593147125c60f78dd2913f02cc05883428b9b10bc2e645958b2a2f1244ec4c509a22c8a421c4df193520261508342900f2d542638b1a8c0b0cb41a5414f870a053a255c1ef0c564c3c9678b7105921c4425586048edf1c4492c41e3901247520c4c6370d16473a0a7c38315d9051e0a78b29029e051c0f181891776127c0f18147029e06245dd89d1116a28c20c4c97103c6201c4e686230d26053c0f1880703122274273849f10860b1c32a889f08a618a432a913d0ede1ee43db931f228e4912403c80712e3053c0f18b20900f078c0c4814f093e0c6c42184e108ae2fd4403489fa52a2842421c6551376175c421489d96d212944034843a52a2872403c65513ae175c99347378592270a233c629198d06260f18b11029f051c0c48623058e0b5416b814f08ce28a45d589c903de0b6c38887c30e6e137444f889d0c7a167c23f847d12e22bea39bc14f08ce28a44e485db16ba2eb432992f92655119e0c486230d261cdc5c184668e6f119c0a78b9312e5053e0c48623029e1a4e26e8bdc829f1cdc233814f094a284c4218b731362194c99f932a829f119c39b862b02ce0bcc3498975268628144df89df100e26c422a84e325da44f4294852b0f721edc3af871b228e3ebc2378ce723720e1c089814e940b4d0c998497589964b444d8414f8332053a349c7371426132c23389750bb6078c9478a050d2644f24e1cc3d08fd25c6094838f005d1cde4b88b830e6d25c60c487370a4e1954163862b138625c424f845717c9270e4e18737028e0c6c5e991191481270e39b8655093e193c5ab4737828e2e2429385d30caa18ac39b930313851cde0a38b8908ce137429385d30caa062416386230c5607bc39b8b270d2d18262638b2e831306243048ba8987b043c8d946098a4e19540c48608979b14e489b4a0989da12e20c4c189093e28245e6818903c6130c32b89cd25292fd689e84b98f721edc38d914717ea12e25e9c4dd024a06140a18ada9727149c2e98b929413062424f8bcd031218ac50489750bb6130c32b915c94132f340c485d30986195c5044bcd8312078c4e68a21093e288c96889be9707174c511c52706651d9e3b387b693bb127c94a4189979a051c5c489dd028606224eec4c30cae2e0c3159289170617fc5114189828e2f345c484c30cae119c26e8b830c560c6c8c6822b0312149c9444189970606244ee4bcd828e2e5a410c5d310412b6e24f8ada972716849734b578c52174c8ae4a4786860abc155858888cf051c0f18467177d1fc696b930e88cf051c5d7814713c22d5c23382c70996051c5c1862b269a1fc45c4446796ae132c0a38b830c564d3418d8a4708ce2e4c271869d23aa1f6c8d78bf519cd119e29381471706132c315934d171207bc331869b0e221b5c164846705bd2e260a38a42948f132c315934d148e07bc6154b838bb6174c4ee4b57828e2dd2594c1e3173d2c460a38bbe95c747c421d4acd894a132c315924b0d3a4bbc2a491fa8d274ba43dc45418c560b2432886930a821edc16d85490c7529062e981e90b422082512c41f07d9288e9a6862b1fde149c9b08b92940313445004a098c5645724ffc3851411210e2ed85d31361208631d915119c11e8e69c84708e130e141c18aea8c1318244e5440b97a6102a0a3c14703c62e7c0a3870917511d8619187608ec70b243d1476188ae13b464691b88e13051c4e585270caa18263158b7f145607bc16484570f45173603f932084a748b45d841478ec6078c18d82530e1228cc3178147170a130c9628608828f078c3b182530e1228cc9a18761258618bc273831b169a208418d85cd0d3a1f6c34285c1028d2086317868d1376175c5204709a6862e245de89d7146e))) (q (ReplayFast.packedGroup 6 0x21022fbc0bb017202dc00e80ad00f2005403e802700f6164412c856906860b0c9e385f70c2e18dc3fb8315027206040fd8e0717ce1fbc2cb87ec8bef16449e392671c6617da3fbc6370b2216ec2fbc5ed117e21c403f88dd114a232c88f88908957179484a44a38fee02e405b8591108a21342b888af1182231c45c85d30a4e17dc25584a3068512ae41286532792389440288510956221a2fbc0b9016e0d142fb484d817202ec2fa8de8906b0be441a832d109937a605c8027041601fc70e807d1c2a388c2b688b8908b185c05c8027041602dc03e807b21060c542fb88b911a221142b883311c3517de69380b9004e082c05d807d0bee37a47268e150ae2231c19888409c2b38542e28e229c9b389c2e28e4c9bd302e4013820b00fe39146f482e91c3938ce05d80b91c651fde3fb88d6a79b495c1d653cb8e8242b23fbc5910c6e02ec05c87f71c65389603e807b1c494f2603e807b06320c42712c3170621381e03c807d04f6203640688cb045a21226e4cdc91c0e095471253c7817602dc27e53c5858609ea9e1c0bb017217ca2c6c5a103d6163431e53c18caa175426a869ca51b4a3427d5319a63235829cbc661267316849cb4609a67218245be4f258bbe0e6c79242cd8506038c91a4111859a044416e53bf899e1a729decc1b077a36924ffc9ff142d38fe30786790cea01f403c8e3f050209422c9c59314654eee2ec8dd2a773036406b8d48a7234e442c353b783d62d9a9dac23b0619332e66592cc9213019c48486b6a767289c0f48972a76307ac0f389c6a75f180416d53ad80ce4a4c0df53ab86b60bc29d4c6330c6216da9d3c633009607ec0e781f70cf219d46bf83ff05014e96319863516b207ac507531b81ca4c6a902d2050a95368693b8ca4998b471466285070a16368239fc5d30e7d4e8e0d6851aa743039407083de912f010c44b539f83d62bb25e9ca9b17a51b2e1648207269e15e43658706a5670c9489c834b04564aca9cec4d323654e6e31a832112b91f1616587c486ef0ddc6924c11982247ea9ccc23d06251ec600c87b0a72f07ac6e94e138bbe158a3dec1a70f79325e1038c969b5741446d58e12a0a3414410c821520354146804821f20a107fe335866704fa07fa7e9c0d901aa3f4a9c7c02d004e008400c831b15dd4e360e68a7e92e3176c4b8519d89c2467298ac0f103224c529c5c4db02bd4e2633d867f050145460239150a707333c1b8800ea54f015c23e42fd86620b3c17e524b88ae351a7c4c431254d3a469258f891d214e0626e8482a49705c47484adf8ae2414a52acadf06622952856c19301ba1b3a838c2a9048d41be103924aa04f41bc81390ad0426417a837d06f0442085c825506fa022086c8004c859b663212782c62d09a61a7277ccef920de15dc8904ef98ae215b48384ea19cfa3be40b58f049d233a840b48e90a6db06ac692802b026124a61d9846b12513e260b78f88a6cb4db49b24a3583ce07a451a53738662330a9b6c59b0b422ed29a2c04b26894d965df859717894d862d18bbe84b30964064535f84323af29aec42908914d4e26c868f0a364d24290534d8066021a9a4c4290392112299fd17f14fd4cf618f8186a663077411f532d885a1afa995c0ff02bd4c8609f81ab22d14c6e2138448943f0a3450f457d8afa1892487c90f027d02861b480a0a62f00cc03353038162031422453018d1e136428d813b08fe4bee0d58d80a5f31a3c978c4d90a414bbe00b92ee85ff0b3c17f41fd80b200bc1c981fca5df00ac1d052eda3b21482973c04b03f607d496cc5df0ac14b5e345852084f3037413c52d1a6de4db2962c5330b4e158a152c1d5054a48f28f4c0e723d14b0e151932922c91f4e1dc87d28d771aec2f452bd884a106428652a5855a083a924c11509a6492260cc4e118314a5e31792ec83fb01640fe528f821e45523efc6f50fbd49ce31484d52475499e34585649faf126c922913c9a0701749bb8105005d2eee68191b8968b4a945dd85d916893d061b4841b00ee065c36792f3012a49a493b83ed250205240464defa3a20832656c07d054a032246cc1051959233600d8d248da300d4368489786c60ecc235838891273f5c2498f40903f07ac2a94767872a177c45645c19a0617aa05ec0bd0ed503062498f5a817b236444b885d24ce030405e84fb0ece207c449845711422174329810f0592352c3839147235e194434291350b82233240fc7671bde2284087805f093e41ec10a92728ecf2174450805f105a207c24f84570ece41ea944c05d00b60bc409f50cf8aee433a943c1151a9549ee98b8480a4c30b2c17f4c97859e0baa3b3cc9705d21d9c89e48979142139c44b5259817a016c1779214a49f49445889196a4970b3c19282eaa48b1ee4916c75f1d3d3e4e2ef8f9309ed487e1ca88ac9f3b00ec7ce45cb8ba6172a909c4d3257935862e98d608f9306b43e4408b81a2022a908c68b188d29d60678a74a01b177c8064a7d8ca629f2670c65b19c1483e31492d89b23063c6c843a78d1e0e9a903c62b2601473e2868c5123710aee15d82b9019146fe2638696a36f015c1cf51b58366133c28751a3979217545a3515d89c646e28acc08f236939867c58e53076a39828abc6150c2e04328a8c0e1012d453e29a83930ac1000e0688002a2930c7c535513788aa11c288cc5d521b3) (q (ReplayFast.packedGroup 6 0x39c44c78dbe852317d40514241814609040828e67033201cc0538695082a028c0828e67033201cc05382091cda090434a8025003e295420880c9084239fc73d89bd01d239c410c8dbe8483007c0128a5501962b64064842b1cf5028e0828e6703320c8c08380ef003e00940148a551d0609040658ad9019239ec21484271cfe39e434184b301461d243bc81b1838639ba051cad91cf610a473f84271cf212cc05186dd0d4e054427881b11cd1090674184231ce608247368577020a399c03980a70332496c3599257026e226c9bd8dbe8387091c6c2824081530bcc12340a7850e00a491e82871cda0a6474185f31cda0a5c73a828714aa0d1414c8e83085e39e41b484311cfe007c4be8e7b052239bc1458e71052e39d405480a701de00ac00b802505e64dac18483051cce12cc0aa86db0dc2495c04a8cb31cee397473581c30c9a00dc6df8a5d11ae23424bec2991d062954215897c97cf06548b34ba185464ab25c1c0d700cd2b7e06a8066846b0a5411a4ac19cfa39cc09b8ac095b303747344ac1891e399254bc8911b7d29ee06a8e6894ab294c0d58e7f091639f2529ce65091e39f2528c1a9026128761b483ac931f016c07380c8930b01d4149925a92fb0a2c1488e71272639ba484c3751901237e0ce86a491bb0c6c53548d7877239f2468c3ad0ae23a02467c3511ce5231e06f843e91834b840364377885a0dda457c21b042608647408e6b1b7e22bc1fd8e7a915f15dc21180df1cfa39a442483b90eb2495c1d6836106d2122c45748b987aa11220cbce67032e225473248af9cf245f473f489b826e36fc1e08e7c912b39a40c78c731ccd224609b8e728aff2ff4930457b8afe15ea443c9fb0e564d3a440c47f0d26310a43dc87b1ca60ef4886487b87620edc72c48718bb617644d4486b9d2221ea433ca55064a2a5a432cad9064a2a42430c32d0662294a42cc32d14a9215e42b897d0662263a42bc32d064a2612428c33114a1205618c8814909f33c42478c6c909b0d8c63c484b8c660cfa424c4150a160ee421f48459b7615dc68d4007800e1d72420c059074920f602b812a81f318cc31a801901f120d606c83c9121120963188635106a209424b849f142d209641a8631104a4e9241ac6330c6220d49d2849b03d62e8241ac6330c6218d424b849f276d20ce247848b191520be2b8856d1a3d209624d8a2c887b47c421e4815862606941864811902220546e5821b1b8d205610e82251d692046766935f1ba1201650e8b828ffb36ac40280d10ffa36ac40280d11c11203653d8325158120166d582210446085c70b47fd843638123fcc0e70fef013403645f7803200b41d1401d8b2217dc00e859b117d1fbe266865508cd1fb626892948fd7114c24d846e8ea304549ce45c9a27a46b489c45c799823a822b4c395187e311225bc4d9181112ae255886709862192255c4c7099a2202251cc8519350b161f385d50b9212da12cc07900fa19bc33982828463185c310858480df0214207401d80de007446b422f9a463bb20b0ce9d1f0605bc77d401d803a02dc05d80ad017209640b08015004e0d0c11793c9057a07d4068422fa78e058400e80b7017602b405c8259043a08bc1a1807f00fa01ec1188f97208e4114259883d064a213a118c161003a02dc05d80ad0172096410e822f1a4e01ec11884931e7508c66938161017202dc1a1821d003a02ec0568259106a124c7a9422f817202dc1a1807d00f6412483388351f3505860b080b70172164403e807b1c4a0b1484140d1843a08941118ffe80df01bc05c80ad058616442b488d680df128c2c8806f01a208bc11880b9016e0d0c013801503ea02e410580bb0ad21eac467882f1022237c46081e70bca402a118c07900fa177c3fb422f817202dc0b0833a81a301bc05c80270b2248f405c80b700fa01ec3f79082810737240418dc50496372a041c24d049e3822037c4a300fe01e4037807d00f6164441284ab0fd6233c42c87ed0b8e349c42583251bea389c6e68e451c5a379c117822d0462034420d8369032e03dc7a08695244a0f9c36e808302a1171e05c807d00f60c442e3867d0ea11fb625188cf0caa216405c807d004e01ec2c888c104161fb43fe884b062a0c449e4882f0c4219f418d88110ac61fe42eb889503c2132461547fd864a15c470d47ed8ae22fda3f5c4a309561fb43f588be8fdb02ec05c85f324711fae2b8884c8ea3080c79544ab900a21142c88849108212ac3a883271a4e02ec05c80b7003a02b403c807b04b215948b893c3278e18dc09c818110c21fb43f584ed22111d4603c807d064a203440a85df04f60a0441981e106421ff43a881491135203619288d100fa08b415a9086895702ec05c807900fa19bc33982810be648e446e832700fa203445f84ab119521262c88849108301f403d8311279219f43398840908b209442b4841802a009c0fa8c2c900b20944028858904b01e403e8e2504a2177c18e8280900b18cc2c88347104a212c1928804904b007405b80bb015a02e412c886b00fa01ec18a93c905e2188c30b9345204d20161a3801d016e02ec05680b904b216442fb88c105e22b7a2fbc0ad003a02dc05d80b904b217cc2c444a38bee128a3fbc319050117de2fb88d68fdf185c8b945c78b1201f403d83150b8e4c223f6c07900f606043f788c726e6) (ReplayFast.packedGroup 6 0x12c02d93c906322bbc0fd802b0a6a177c4d582389cdf3ff42bb8fca8aeb15d40074e6d88f245e2735d161107a13da734c05103f5399e8a08baf092e2dd2732cb9f09ce2f026e6c62f09a60454751425384a62ea2492cdcd1272133c598442f885e3492489c07d231d1b5636a892512252e8e2768ba29a3b347431d4e5d862e0c32729c195033e3d1a726ce4d1fe614145f84cc390c2330a11cc23900d939362838bf093e307a44f84e45809a0e92719d0f30aee417a612c4d51849389e2118a609c4b01d4144925a9c3b19ec70bc66f0a412a5e54b8bce95372a6c11440a9834e10b405491d29c2b185c31085869b8707ac6e18597266525f64be834c920f0c94483906e9a0f0bfc683906e8e7f18ac39f4e09827601b407380e9217529961968a648b5316a47954e0796de175458d4e05a04642a4109905a9bf70bc409e4df99a96210e383851b228e210a6fbc5d5140d37d654c8de98baa29ba4d5d00d1355379e31c82f08dab1b54492c325066224926e8d1951079373626684d512a50bfe19282fe91ff132c47f4ac783d62b1a6e5ca27120206cc4f64c439886326a6e4ca77122204544f34dc79796174c5e04293852e0a4c821486592b228cc5b292bb177d218643088649b7f041c5284b9b866246e25c0cb81173536ce08f8127005d36ae42f91a6977b17645de484981ba21226bcc4c7249535d62d0939e81a3034482841ff8cb607fa5edc31f22b106662698bda800706640014d6f81d611326b2c68f15b1311e3478c46918703ac4614d4f80f235926a0c0d71fa5349e0669316995b017c65641a3834647da691c0e51501347e26c84848fe3194c3f84bd98c5a2f62673c31b1e912b1e2e98ac6959b195c56645fb8c5a17ea660c4db1de12cce2eb8b3284bb176c12e4cbf898a339a659c4d3258132ae0fb81fb039e4e2264fc055238d3226126934c85530aa45e8484d876a213243dc87b07820ee41d98e50990b13643458516990304a40908bcc98cf0aac1074c11899a0e142528c1098a3139c8e747178e2e0baa613c4e7184d310e62891b4987f14fc2d7420b841632fc29b8562985318dc91c8d9702a63caa2e0c331059e1702613c1b30945309631586ac98470c9c9298db323712ff626c87d19b021f4423f457d8d1e136c18f8c670af92fde1c7847c97bf136c2904bbd89a24ba25d9c62924752e861bc88ac96f718cc74b4b01864a0bfc0b48bde95b3136428d4ac1840e4182558c4d11fad2a9e2d585b8952f2f142f28bc8889b10ac2264a7b83ce07a45194a558bba4efa529c0752541282626a918093f70a9410782ab06190be682182f920a526f62ac85b092fb470417549758c5235024aec1eb0a991a6e3a187708a9b18bc34d86630dae1c442a641ef8bb607bc3c391cb0a9b4ebc2a64345892e0d12490c4dd0316060418d90889213133499248d7832206da468c2cb12e9233e2c092a48e77034c019873b26c523163478d7891830c941988aa6915f09e490587a88da303cc368441d883a32222fcc0c51955152e34b85f90a95226e1c28ab087ef0fdc3d5830c912b17642ea8bbc8f27013c3c948918b1e162c2f1859121bd16669388b248b2b2e045d94241848216542cf8599176916562ca8bbe857b07ac15e82e08f4312945ea47798ef21e846fd82151f811e8610f82131bf11de67db8df704323ed23a4c787239635bc2a646e18bf2454a2a7c32103090af66a7854e84970af47668eb304963b1a36ecb250bb22e1a353c4e716f51a0e5bf84e7173116fe5d284e3178d15f6347831f06b115d67c48d748817131c2ea83e70816492a104c05f041106be12d81af05b513c62ef84f68923115c5044159864205648c6826703011086176848d23710fce19689fa87db126c1a2c453070a134423643058636196c31a895c8337036c0cd42fb863e0d6a15ec2bd2116093c80d42bd84aa0934807429181ba2482120cb01193e2c3204ac09514a508e6059923c841307344844095812a29540984205854a4b5414141b186d24f320cdc28f24b5065e07388c082ab10541d887a0821303ac5d040a7825a04ea04ac09514a5028e27f84fa812b02540518e83054639c41568e6d04322a5a051c109020a399c0518073014e108c9798891048104260828e67012a042473882a11cea0a7473782f9053e39b40e380c7014e00ac93482390b8a1082084c8af1cda22446df8029020e04246148c25044a3a0410685830af9028e0828196812b02540518e79015300ac69240a382aa3a0c20f8025003e295404a80c90196028c73a81051cce029c07780a909fa39fa0aac0950be502a6039819b0d2a1b741a282f302a902560518e75041239b40828e6700e6041c05380ef004a308c61380b508220a440548e6f057a3a0c1028431085e39ec73f8e79033612cc1b4869524b61b3c36e9257012a05540a881b107e60fb417d857506090af64578e711ce623141a8831305790c1624885bf26e90a46560824194f636fa054c895082202d40518e75041239b40828e6700e6029c34a86dd01523a0c4578e71119e0b0a0d8c41111ae0eb2054c0ef005210c42178e7f1cf202a40aa40a3820a399c08380ef00520c8c05182410dba0a44218842f1cfe39e40aa82f903610a4605182091cda0424083802518523094148857b060a3a02210cd251cf10c1652a821b043a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f8e24f89f6846708cc13e4bcd89ba330434981251cfe148428d8053021602ba489d39712b91bc60f49187056a1e3c3788e888027004c4894419802610625dec013193d2d760098db29357004c4d54b05802632022bec0130af92bd60098bcc95df004c90b410980260422469c01317c507f600981fc9177004c57742bb80260aea45bc01319cd22c60098da6866f004c19b488d80262d7243ec01326d521de009937690eb004c8a14873802633da258c013096121b60098c8290bb004c64843a780260e9a3eac0130fa91f5e00987d68193004c06448538026452a017c013005d135e009913a85ff17543f3416da60614720a8c2cf05fe0c9467f8d91069a03dc0b681510126135a416cbbd23f51d8e0f585250ec5209e0728448829f194c587402195ea053c582401380424964009481b8d1e0d62407d05b0aee43b2401c5d90045145626f8c468027004c28a476b882a29821f5d03f1cbe085483d41bf822a3c9a0dccfb9204a142481040bd84262fe204fc4392449004e00980bc80b73c3c6ed82151e11007e0df809f0371004e3b5810f0026234c00f87b92396352c413401f8c7a16442d0805b1161004e00987b911a644f424d8876802700843b58013003e04ac26d831f021e1a3c1f591cb100620b416482df268207ac4078b7b116d200e3af876b021e21dc43684d10fd51fce10a8f4e8fd3499c30a9154812f025c0c0424d8bbe4e6a05fd10b0ae241aa057c18519320602010c0210a29008e32b91be8043008443b80231be61fcc02d40239b2a008a02fc24d1ed9016e02d87e8804702fc05782c30046017c02d87fc8047008c6f987f38b5a0bc2011c0bf015e017c02d82c310ba008c45887f310da209c44684d50bb2195c4ae405d8a4a0af2011c8530042017c0118f3f251222ec02e881b100621d40f38ffe8047379c4298021017e02bc02f805d103621f401188bb058621cc43a8ef280bb017402d89ae90a737cc178802110ee13740928c091176214c45848bb8b563a12429c2b30042017c02d885310bb16443fe48538c56017c43b8827117621b49ad869303d6081c16485250bb20de42288cd72409008e1f588a10179008642e82b310a6017c02e805b0026008401192890b5616b409d81fb021e209c45d82c91a961de4103870706924a7a011c85d05663a5423183eb00be016c0098021251202f401188a103ea1ff2450c3210bbe040a42ecdf3017e02bc02f805d05860bc442e8189114222ec1038ef49143017c02d8013004238c48278215043a405c75590c290bb0174450885d092e030274ac46300ba016c00f8013025604ea608c5d918212fae24d8beb09a63a526f3cde71be53a7631b84889d2f40042bb90289d2b126c74f4e9189263dfa70fc21f1c3d30861268f6a935f049409d430b8c4a0c2c998461d8c42185c30e86230b1626bc11845fd94c610dc53745fb8bf60b742fe8603184131062d683950aca19bc3388c409d13165c8994e838b5a44b42d68e818aca184c2804e7f89ba12125f6c6130c2a2fb273ec04900d908be9d893b282c305841174e7b9cf605bc0b58f029cf702540b48ea882c305840b881691d11000e0b580029cf338946b84991932213b46bc4e259c4a39de2d085a5160538969b08b0c97cf3fec285912896af444c1d891248147073402580a3047106760c8819d1fbd2ac603880771d2928767ee8ed702d63e9a4c2c9e3056a2b9a46fc31906191c0e5dc8b871af22ce2352c2b513c114d603a807100ee3b0a0d8c1b1128110fe4a984e712d10936249848f2201028e8ba824d014510666d98480849b09348ba438d88d6010c1c642b781ba2f9a126c04b0499028e05181cd009607ec29992e6849b07348fc40a3814645d20d8c93109aa2c6a082c9630baa24e2051c1cd1ce20adc0e683d300b648f41568287018e030c8f292d5054a15ac126801d075e155c67b86bf0b0a04140d880a2867f123c7ab41b1a4720e548ec8ab08147028c7fc8fed1fc23f547a2841900ee287406f88de81470cfc20c80a31ee639dc7b540a38832064406e80a3216243e484981b11c49028e0518e772131028e0c880dd00ea26145f390ad24ae1b1c50e843f0146446a19fc0dd220a427c88e819300ea10543528a1c820b0adc08281390e0504161e9810522ad0ade1e991d9039a012c8f28137056e4b5491e81630186031c19f83950a6a2d5c558ce6709fa146229ac379072a2b9455a8ab1157d0ade2dc9174820b073402581fb072a157c15b916b020a476429a4703a3b21a867b1848f21c514d67f891e525aa45d46148dfb063a0d6c3478e66856f45ac08291d9039a0a9496a923d23ca14d406182871cf21a841a4819301b6092415b87030d4606d40b392189cf33d6424790ba9ce72b5c2d08ae48d433da424790fc820b093400e81cd0096016c082424da3b209343508e791ef504160828e729cf3476409b90e48d431a841d7824d039a48f48ba80c3018e39e42dc91d9009607ec1ca84fd0a32399c8754e79a2ea15ac0e6923d050e479420a81371e8e3dd47b78e7780ee4f2c50e46a1839a48f406386be849b09342478ff6849b39e406e8191039a0a9496a923d23ca02cc1438e77091e4274881841500ea0d243508249049a32f47714e79a3b2123c8924e77891e430a73ac48f220539ce67b81fa9ce3012c0fd4535839a) (ReplayFast.packedGroup 6 0x31bc1648231139a1dde2d08736883323cc4c689e32626272a118c483046210642c885df0ad23e5c3bb8483149a2854481937d17422faa526d343090618a49938663149a1c4495a85a88eef120c3308f4d1c0e22b41bc8fd68e6f2d943a88958846310645fa8483088208c431c8c6f0d3318e49b2899309b216442d0869909be359234ccf91167225645e084d50eee1cdc19183310c461a6472e8a8e97ef13544ac4bf59f22264c5fa85a1148d2fd60d893268833120c5fa85df08322fd42c88947256e369c7b54bf59a8e2d8e2d08a64956f2e7c4ac8bb9099e19547c8932694ef127c5154a65893e2e7a526c59b09362daa523c49b16c926ae51584a5142924be32a8b6f1ef628f2118c231090618e449793650bbe1062497c2310c7216449b2937d0bbe26ac0f0892f0a0526ae7a6859b12be4d0c6e68b6a925f0de40d88f08901b29dc4068327149908c6241892f0ece08c234cc61f0c2a49345324231925e18e41788483003a164411884d90a7226ac19e8bf50882110c2b58eab246a3b3c34c83d1188a18545fb4699875e2adc71a90c71a4e1a6405049ab8882110c70a4231925e18e431a82f10b2232c4118833d17ea43342d08e648463251c95b865b16c608c42c48a47054a237a497c4830c720bc400e8591125e14cc2ef89ab0ac2476407ec14101fa04fa5fbcd170b0924be4978099107a47646ed492f83622fdc7c889930c7231bc241892f0882110c17886291c2a0cf45fa8dc90d2e43148d2854916ca11ac6a54e158b22187470a93350461385618c801d0b22291c9da80c89bb718e41788140925f16444a3892f22824adc5fb8da7a01a48f42c44d479f22264c492932697ef3e444c993268a8f151c6ea4ba39fba124c7a14b638c46185c0028e14969f135c45dc47f17ee2d7243bc4e71745219e24d8b6282b70c640158017117621dc11d815b0191216642c88668c3b183c30e4231846216241528814962b460c58a84c7169d33de24d92da8d4f13b43534ce588aa351a66bcb4d1d9a2caa55bc3f507b9283e0928140940326a426689ce8c9f193c5008a0e94e32adc1928a709233246426984d1122d2fd62d0886095ef0c5c6d34af3a67625424eed34103ce1c4467286629333126c50849938b422ae2241c4831df526461908bf4911b053c94a4281850209f23a5c6390e95120e4c885a515e618e400e8591132613746ed85df201a120c8a7888c93272bcc2c889911cee403400e85331e4a135c2ef914f0b4a3b8c49385a5132239dc2c885331c2607840a7862926fe4b343888f490cc526464c985a50c722bcc4c88f7f1bb5264e2d28999132526462d28cd7132126669a38cf715ed264e2d28f75029e27e44ee8afc932318a42d28f75029e47548d78fa7132626444cc4fa78b4a27e42d2814f0c523dd49ca4f9b8e224d024c8c99113293dfe29984d9003a16447bf8693229e3cac2418615111a07342c54f979f2e24e4263894a9f2f13542648b249eff04947c18e7e95e716945798e771efe16449bf85331c26078424d8dd49eff3dfc2d28af29eff126c7bf4f838cfa38745948a6a9eff4dfc2d288b5132d08b60a38ba915a6272c1168a889ef74a5479e8655022a258a7bacb0b0bae265a2e4c7070e26465a116c22d0b911fb632a8b391d321fb27b9c6590caa26027b6c32116f537263148697104646946e482e09ed74df47b4c59b16d638c44af41b1926206c27abcdf714793d4e028805503153d3e32a8bd891ff23fc47e84cf141d3d362cd8f469e932c2c2ea8aea9e8f2f0c2ea8b3e8a0307842804f45956a17744c64f4189b61a3c8d04f3f8bbe35da79dca07147a0f9c5104f2789ae3b8a787c4d11649379652483590a361f5c29045018a02140c30f8de49e13166c7eb8b6a928f02cc4a34efb8b4a166c5834ef5979617545a44ee396ba4552241c01707363b8c2c8914f0c6600742b0861f0c32184c2414ef39dc23ecc0b58ff496b700742c8887311a61582596c39526b503b6596859b01d92cb65ad84d10b362cb220cc39508313bc624d849f16b7166c5ad4a73893e29ca776c0a31b2d2d8e24f8b62927b126c49e4281a5720a0220cc591229e00742b0861f0a6e1062771c01d0b22140c2b1839b11a53b5e32a87e6962f17541f392ca81db132c2668b168137026c0764ed3899a4c9a768c31f26b12e8e5d18b789d9b13445ac4ecb827a04fc763c04924c92bee24f8afa9d87014c0c54eb58c6a1894334847e9d5701a41cb83dc8a7748b43ed45398a7614e2582c4dd0c3e2c1423f45398c3e14e45ae847e9d5309f473482809d434a9c23f4bbd8986138c8cd4483977a120a74ac05907b523fe26988fe9d1306b40644e858bb2135494a4e3189a62fea56dcadb170d37ce32991d69bcf139c24f8fac9bb738946ed4de58cf611f26edc63d0f72472c58189f91b670b240f582da9b4f0cdc45d4d95821e352c51e4d919d961ab2251c4e30945348634782fa94cb0a942c34a498d1e0d7a2becd330afa311a28ac5151f0d230653288c1149129961928a6499ff18ac6904cf7898e2ba2673c451251d05de0bb84bc99af24b426a8aea9257135c23f4927924e13542678ae8924f24ac26689269983330466b840307fa3b4266bd0d1080e3b4a660ced521b610148694c9f9eae3d3410f8de499231c6499e4c83a4c64a5a640c4c32339)) (q (ReplayFast.packedGroup 6 0x2f522ebc4d9072a3024622810f024e187c32a863d0f72472c40b85d712ea352c4f588f8902f0e5427881e103e20b8440b8b4e923313544ba491593d224545d08aa081eb03d417f80970c7a1ee48e5891913da247c9438abc9233174c32a891912e903d648e82ff012e136407a810f090a0de49648ad681eb18f43dc91cb0caa18a407a8d4b0ba623e434e89eb899227aa55dc9f30c7a1ee48e58923250e2afa48ec2ff012e195448e8be512e92abe32a862925152ab60d3922885ff0bfc04b86390fca18f408787b92396352c4f946c58d8a2aa6339831b17992a8e31c87e589b637ec6398185030219cc28d85210356326400b81308d8b136c0928c09030a39fc639839b26d23b1217fc6c50fca2aec556865505fd1f9604b86c50caa1f945f287a08fcb195488c8aa88d8b025c3f28aa30d8a47fa3f2cad317ca195499384cd15691b169ad83790f0e1c6c6b08b2d155e2b3c3f28ac486cf19544ba40f59a9627b2008c63d0f72472c6a58ccb00820b243cc86550c52174c2938c152592079407a8f05263e04445d0836700221b14250838881eb010431e87b90f3219543148527182a4b240f2931f01ea0d9c03287a8985317540114c1d89ae188c3f7823d0402497c46f4981812e1aa49a0898093a34d044e84bfb92062fb451546a9a59a1aa41098d58905b28544168a0697ef04a409088d297eb08648504bed899e2f524b5c1eb03d225aa5f5c9c91712268a5bec09716fa2e146088b228baf175c4c64be58baa2ad2232c5d3227a1edc32a82c908ca4a525ecc9012782280a5a9cb1900462d4a0adc9750982056a3f7c4d7047a362a2a2cdf70fdd056e6ea83790a8a320a012c02502b52e8631793c096f703346444b63893e32023e9c0dd0fa52cce3478bde960b136c96b4ab78b5a2fb2558c3731cd929de0398ab08cd719ac33480470092062a2a5c62b0a951fc62e987f09137176444d47a189961e8216bc5a71851082e14f820a82b30b5c0ac46e18cba1b8239dc4030e750a460ca8290910342244404a4d835a4a32162c4c7058928fe216936c940b18bc96e47d3882a1f4a42fc85f1a05208e32c882293030c944c049fd85922cca49ec49f127925964b2932f12a10dd61ba80570749270e312837508f246da328c09712e91196314852725921194328499396ca3c144ac492f8fda252426389368fdb132426a8b228ecf4cec57984d5165d166e26d914901fe4cf22b4c693160a2f922a3c56926b5140609284dd0a9d08c66a18c1d037a32fa076cbb916ca1fb4519409781da025c28086551f22151c86c876681db03b49a1859a81db120c0768231165a025c2c885d1125e3cac0f08dd51ead166e04b848304622cb458f86290d3a1ee489e8097090608c4596914081db120c1188b2d012e166c32a8f4d01da3bc499348fb8cde19cc13e4701898a3c3a057c701229202042074097890618e411884db012e4d6c09283970ad237ec63987d1015e06ac28c4569824a1a3c5ef91d92601025e04b88fb0ad1025e1188483165a18e44c9823109b6120c17887770592025c0878f3d05ba1c1c38891cb0e261f0c394849b05922afc907832d16ed025e6fd814118e601a4035854f012d264e11884830d1e311c4c984df021e04943bb82c91e7a0b7438391af09362dbc58d8d7916a91dde3bb8a1493270c7c26d851b2292061463981a7027647cc5bd91508fdf28f451587ef140d25064648c15116523f68f18a3c91f7140432a8f910fce1d9a3bbca3d1bee3b5c503459b8b362f0a3b3c5a1167115a62d08b6481fb04fc07e8a508a8f16845cf45018b422ee2118c5470a0208c424186390b2231bc2b48547083228f450a8df71e9d151e7cb863904621404241854709b2197c2c885691ce60b249a186291f22168434e87150e521ee4907832d178115a626c8e170ad1151e2a38f688d332c942ea8b908a8f06c42a385330b221a649a1849b0c52381c3318711259a4d040f08e1313651a6624188fb0a8d197e34785208a8f151c16486610cbe1dda2a3c5a116ca2fec4ac45418936114c2a045018c5224942808a3d0caa37dc6688a77227914064928547090623f41ca86991e9a16442804699890624942a388fd0ece342434c48fd91fa28ac4928a3d1bee4abc50a492f9c0e12945d485d5166123f68a08f6b124a151c24188fb8c52375489e81e10f7216a42e8892f0d39151e31c8c6f16c6264c2a393788a034d0c28046ed8caa270c49742319f2e08c220cc41911fa134447d441989a613544fe440d881a24fc2688936881b134c26a8b188463103420c93430462342421a86290d3225dc50389031e761bb234cd34309060e542c885018c52198c16487110a020b6a20cc2312686342420c8bd91429106668486292686198c38892950832126c4a04419a50e4d044d9440d890618e420c8a4d18de103449284410d31264e5328ab6881b08c44c989cd086a18a434f8701140a25dc5038903010a3cec2064a058462273431489930cc61c4434f8701149a10d494a9371259a043c50283790a92347c5324a05939a18a45d08a0513b6269451f89c097432ce45d08958949b264c5264419883216844eecbf7167110664c9863918de293411881f705e2273421a86290cc64dc43928711021e4b348408beb13ba10625f5c6291a3e16841bc8b39174335744e94a4d8c72) (q (ReplayFast.packedGroup 6 0x1ee43c387bb0c5204bc3f68f91012e04444ba412f926e255c4018948813f025c0088a3d0c7a1ee48e5812f06f6027c9438e0685a735fc142409f825e004403280970c7a1ee451e837b0cc2197404f85df199607843af8951127e1294169437b813e177c19580970c7a1ee48e58011147a352c0878ccb03c201940f28b4312c62ea404b863d0f821c8c0d9849f17122c2a097c0650022025c097840d06531bb44ba412f80222d0c1958097002228f466581e10c7a1ee48e58d4b021e027c2ef81e500ca1f0439187b7228e259426a8975175206cc09741e5872a13dc30f8480825f127c5c4814e8223152c55c409f80ca00441958f91012e18f43e08723013e24dc59781b3093e3064591409f813e1354579409f812e18f43dd8629004628f44a480970c7a1ee48e5811112ea1eec31480231a96332c02087b70e260b243e187250f821c8c3c39385170a222424f812f036646f48da854b03ca144419484e506f6027a1bec5ff08e1019619580970c7a019400884ff0f861c943db914702ce23245e5832d24a2326c3028b91069a109406d828f09de1eb208cc0970c7a1ee400891cb1b2a2a8a032c0110872019408c8b2f09960df432b8b228233019421c801109a2046432e8ba906fb177c04b863d0f721d7c2528a3d19960784169c45305a63a7a08cc43909a2004408c849b147a4e1494a411989a2004431c84a5147a4a541788d6880cb10e404b863d0f721d7c0b380110c520fb44348b2f166e126c26584531d3e0e1c1be84590cba150c2a0811900ca4c7a22cca3d165e2cdc5668b7c87db10e404b863d0f721d7c00883ed18222ae47c887e687db0fb45ce4439802210e45b78b2d1686025c5d491dd16c62e4221cc01116860cac00880970c7a1edc8a387bb0c52182421c802317662e5221cc5d9112a4cbc5ce432b80222b82182c43924410b4e94b83790a4613da168c52d0bca1dc20adc4cd12e90546684897481db03b40c2406585a60b4403240eda2a226ea008c0ed02a2004404b815b060a126c50a415b812e19544d584a117c62cb4988832a81db03b404b863d0f72472c0ad84590baa381c943893888b3025c32a83f9836225d20adc09700220544076815b0c7a1ee48e58d4b021e195425b83f91f2e25d21fcc5d509422baa0adc63d0f72472c6a5810f19960784314815b127a4f04943849f1625056e0ad80f5072a3024240867b198d056e31e87bb0f72195431485d52782008c4ba84cd128903d6250849f15d103b607a80970c7a1ee48e58d4b021e054400886390fca025c32a815b1a12051c4ba863d0f72472c3db871301da299a0adc097228218f43dc920d199607842ef87c30e4a0c8495991cb1a96043c16487b70e2619543498e7f1a320e6c60e8a671bd225d20a8c151012e19540ad83f908320caa1fcc15b02a206c41fc415b82a21ddc0ad80970c7218f43dc91cb1a96043c3f243f98caa4a542ea8e07249224e20adc151012e19540ad864f065737dc4ba41198ebe18a422987eb263e0b4c08c415b963e056a116cd7f14ba0a120a8c011012e054411683058d8a0bfe31e87b90c52240c9e08a06845b15140a8c011012e18f43dc91cb0caa18e46a5810f02a21364362881714d20fe41168f97252908b62de82f121b9054607a8151124a025c31e87c10e46195494a85d512722cc48da84e1164905ce22b8a0482a3004407a809702a2056c330865502e6051c53790d9045905ce04b815102b618e42ef8a670d220c120adc0970c7a1ee438d8655252a17545988b2508ae44d42de929682a318f43dc91cb0f6e1c4c076c3250d51004604b815b01da00444cc86550ba64b2450a846912e9004631e87b9239618e40088d4b19ee043c3f2849b0c7a1ee432a91ed132503b60ad80f5012e18f43dc865505fe03b40a88173120228448cf8f0482e718f43dc86550ba62854782890282a313fc04b863902a205cc330886482e7195404b84ff02a20b2439b41518c7a1ee48e58d4b199601043e187250f32483432a85d30a4e305419589fd03ca119494a92971d0a0444264817308b205446bd864d06521bdc3a392810b96289456140ed81da28cc076815b012e20b2076c16702b6025c19580ec85ff056c04b865508b6175c47f82ff1202289c8cf8bec8baf056c04b80ed0c7a1ee41959213155d116e0ad80970caa116c2eb919f144e1e8450845d79f22116c0ad8655252a2d345ac87e71655116e0b3815b012e19542e9832b0c9e25d2195c8212632011431e87b90f32305429391cb0caa352c0f2929708ca116422d87a482b7056c2eb89150656025c32a89dd122f3e444ba432b812e056c2eb89150caa174c008832a922b18e448b45d7812e175c04b812509ba12141bc92c914c9056e48a815b0c72245c519865513ba3e4494a4917824a1f9248ac15b09b2025c31e87b9239619542e985272632205c1bc8485024a0cae4ba82ed92061324510415b812e056c519809702b62452097c32b025e0bb248ac6551d324a545908b9e82b718f43dc91cb0caa174c98c815b17f64c6447cc37926b5205e6a58ce7252d175e31e87b90bae004498882fe8baf18a46c18bd91742127c59542ff8caa174c4ba40f585fe025c55d80f5123a0bfc04b85d70c7a1ee448a84a10c7a1eec3dc862917ca205c47c93c109922aaa47cc9170046246a40bcbe50caa) (ReplayFast.packedGroup 6 0x18cc0f28d9917b6025c31d87b70e261b647a0834702ce4d0c04b863b0f72177c12482c90c52103c04b863b0f721d7c08b8118881f0de427885230a664c7c04b863b0f7e1bd4207845516ee14bc58d440f97322e441688b8c823322745924117812e18ec3dc875f0a9e1a6458f87c10e461efc37a87310a5e11cc7d7811716fe2e441688b8d0b522be42cc8909023213ac207452f812e18ec3df86f516de2d7c5aa82d1177a2dac2d4852e8d33381c7d786988db3186400784f11c260c8c52d8d5903424a64918835c8a9f2e647d78b768a2b29f47bc9295021e153c0a18df50e9e3bd21e6c1e5012e14541e6914111d50f3628a83cd1a12025c7b989b30f42272a28ac1e5012e24cc0318011079a025c4c189e3066214521e6c1e5012e24cc03181470022311c26f80970c7a1ee438d89db134a26cc4e0834f19c90bf625288ea83cb1ddc03181e505fa2cb449f42fd940e1ddc0f28a3d1bee28f432a8ed31455079636280628363281c50a84d112e90546198915c829f04548f0863a80c7018c0d88097029e2dbc7038366829f025c0a7863d0f72472c08292871ead053e0a78063036224f20a7c063036238c44b1809706cd03d608a87a3250d018e031839502a2025c31e87b92396255c07a863d0f72472c9a08d0903ca2d2c4ba40f589e2187c93d406380c6054407a80970c7a1ee4031896502a2127c4c3406380c6053c008815112ca0bf449292950caa2d0a17ec0970c761ee4330920d0bbe0c7431c8efd07360b3403e822b07262d2417e8a6f10fa12445924063812e18e40a785df1dfa0de44b28011049205441a389811316133444684cd0c761f0439187bf0db21ee43988119086e24241e6840f032a018c49387cc931705444b280970c761ee44c3c95317422ea24c0c0970c761f0439181510baa2ea4585840d121125960a88957a6223d5c49ec09717662912493c63d0f821c8c3dc91cb1a9624f40b88b8891d747349a0414f82a2025c684895712ca24cc47584a9029e249c4ba48eb91d6267c26a89750cae26e24b2c4450c761ee48e59341124a272c4cb89a517aa10dc6cf4957927e18a404b863b0f72255c98891c317a9255e32e8a2b120625dc52a8a0682a3025c4ab8395188a3e5c30f934309e205424abd353002125469a48d649293408c71d821f215124be31e87b9239624bc4ba493f893e24fa4a2cd7f14ba09ea4a1c67f050924fe25089f6927b053c4938bd4926f407c8298213214124ce0f38cca925f352c176491d847a0b3248dc65313ba27344ba491580fa01e405680b9278924064a3893a8d4b1a9457248ff9516125c53c42fba2f60bea478c21305d523a615c88e790a61482465d29116cd2306098813a8e8f135c8aa40218e8e00823cbc62b0f2d1a9e3538b46913b3ebc58d4895973e1764598482190e22082432c49b16e515e6292857890a3126c53944e9a57a13a47d6482d8bb2198a38bc717065a2142410cb3d0bba275a40bc5d90bb6261a403c4d125ed0c361868343034b0c340d2918c900712644a147ed8bb6272a3f5c3cf0a411f9e198832d14951f9646083ab10b11e96063926a8f332ddc9158b6e8e2f2a341928ad48d231a1c38b87dc8d071a4434143bb87760efc1d983b9221d0eee5ab83b507764432166c2cd04f91d1e3a38b6706fe0e0c59d474787020e0c58e4737a1f2424c2e291048ddb18ac93c46a989e6103487446a7870a2dd2348c6a709c22e3a341c6a7174d16562ca84e117010bd60c7819105c6480c17a4641853e0012302c08517b911a673083bf08d1175e6eb82131bb1172e01583a28b7b11f433d84f68b071354903445988b22c2a2a5c68d1d39151626c8d7686f737b41bd45438ae215b483045418ae215b471145118c9248fc1ad44ef89de3bbc7088219202d13be8278e1f200d139602b83a2849f400475b824f208503f607e835889974b548f28356896f0abc94e44699f163e12232c4290a35116e1f183b106d910e63ef8686881b103421c437b86f6435222cd22f161d113e7c492b70a3110e65d884ed0d051036270868287db031c942437b876e38ea1a7c701100d0cae65e87910653072428c425791ce13544cd41e583ca135426388e883cb2394264899c825f13242638932823312a45c4844f0c81019680681f1047a160c0ef40118022025c032863d0f7607940978629125e1b14330889d16a501960088a3d012e332c0f38011147a0b2404b80651f1a043c08c81e5025e23c408a89b109b230244ca8b4b1a124d5208cc11903cb07940088065147a025c31e87b923961edc38989812682262a0f2c01100ca051c3b3801100ca04bc51e80970c7a1eec1648f8d021e1ee48e592cd03c2051c19487c10e460cac0f285dd04ae025c8fe834f126d07962e889c911e232cc0d989b103ca3dd42548bea865700440328a3d012e18f43dc91cb12ea4d045a543298c52262c5598ec100462b22097c065002228f404b863d0f72472c3dd89d1012e18a44b889a3137e2734011411180fa01e4689409f89be1462032c0970c7a1ee48e58065002228f404f840d02224a1c703809706510446008806512c5027e04f832b012e18f43dc91cb002228f46a5810f00ca13648aa848506f2044425b839b12c6025c66581e10c7a1ee48e58d4b05921edc389920d11962c2c60e84a116022a62088c0970c7a)))) (q (q (ReplayFast.packedGroup 6 0x12023d1cab107b112d62d384b48f430ad44e947838a6e1d3c62247779cf63e3c73d8cd91ded1d8e23e839316b914de2ef853703e213da3a7c61f1e4a135a327d17f0c9d1d2e26c8f2709ae0e4c23e473192b61cc451b47498c5a18bc50a4731822a2da2391c62d0c5e284238dc2bf1c4a16dc80d4703936a045447a46f5856a25da36cc1e9248504a6094839727011b1632987828a7714ec96f4699945a125c50b464f83ba0b3230ccaa919b517fe3158c548b6b489c51e459b84e212922ccc23d271d160e4e28a3c874701341d1452f812e03b40f08ccb01da078484691530a4e28f2295c02d243505b60d3816c8a530f3c23e451583ee03b2287c5771d7913ae2bb906883df14fc2d081ef094a078466541ef940e13ac28a850f09aa176425281e10c5207bc3298c2a8a2b31ac287c4eb09aa176425281e1023113ae2d08903094a07849dd4421a28e1c4c21044e9872e1212089c4ed022512e61c28470894b03b4008449b84fe2a041ec425784ae134426988e4825f130c0974473956e3102233c6650cd213cc2908c33001e110494d43878caa2c5a0bbc4c902ed0c2e95f830a86670f4c77643058c5e1d8a17ec4df1c990b16268889a8463081c5d2414f894e053a089c457058903b604b811301da0bf499c81518bb22d22089c0ed00c62f02076c11305fa03b428a823102a2126a118c2fd022603b42cc8d75151103b6118846708e603b4031850102862b6a118c59900c62e7a089c59908ce18f43dc878705fa03b418e80631f22044c1188583144618f43dc8787175213340f583330aa61d242ff8379021e4e04206862309722e42118c63d0f721c6c43b87028227018c233859905fa0c147c882f30c7a1f0439187b90e361d7c3c384a503d60ccc79c85530e9214a42958b2f163221a41c3846b0226193429786db046112967c88a230c7a1ee432984eb16dd0c160318b3900c6335c1a38b6502ce18f43e08723173e22cc73284a51f0e1f64287919b09d20a6c0c983048b33119c2a384728b0707ac79c8b4288e711cc0318f910ca62c544ba44eb89a213aa297d2f5164514562ec849a89d71764982449b9aea29ba233c46708e70bf40318f912671119e03189dd0ca6245a17ec2fd14890bfe3de84fa85fb018c31c8c6f05fa018c17f8467147a467c239863d0f721e1c47c8d6088e7193c5d9446785fe18f43dc871b0d1e136c5038a3d0a36137c6bc8a20866f0cc44f342ff85fe28f217ec06314650466370897481db018c08c80ed03df16845e040ed82b6168423381ef09ba0c7c09280ed066d07be0f7865319ae33dc17e932688cf07bc3298629126a0bf4331871108ce11ca17ec5dd14062cac24f88b483df18e44e68c6f03de151c0f38a471ba907be31c8c6f0ca618a44ac8b3914124d020adc5a113a5046603181ef05fa046441089f102b625c4522415b8dc228042a6897a8233018c0f7811902b60bf431e87b90f0e20641bc89710ca64d6c988920682b7018c0f782fd0c7a1ee48e5849b0ca6056c489896c82b7018c0f782fd0c7a1ee48e5849b0ca6056c1178dd312e50bf6362863d0f72472c17e859913410bf631e87b92396194c17e85dd02b611ce11792cd144d0bf64e384cd0b3504660f7806302321b1423985b509d62cd417e8a0a89d70e146088819145e3e6c3c74473939e26a460889b68233018c0f784eb0c7a1ee48e585150c7a1ee48e584eb13a604642cc41ef8a5e1b644f8869900c611cc37a86190dc247fc0f7858312091bd623989f10dc2208447b891913511b6629780630d8b28dc49989d68d3314bc0318bc113c6325440c85b5070a18664b88a0a8b6b25c450c452f8b6a11cc297863d0f72472c3c380631236126c40c837909b2194c242810f125d14be239863d0f72472c0318619093614ba30cc9a1139a11cc93988ec8b6b018c31e87b90f0e16d430c8971103228541c28a068c3318f43dc91cb0b3217745d9859909a24d0450845b58c7a1ee48e585b509361862312c3850aa5186699c8bb312de13444b645b5935a2684268859b939a2eca2ccd341140515ee8ec854f82721212297d3391766238426a896c88e704942be84732601145624d8bb289d7335c9cb864e8937176c2ec8db312d911ce8a881392291119663387fc88ab079c808412382463b0a219c4650a41103e2508afa879b13dc1e985628733126c703433789ba3b4212cc1011cd509366b28c4925f108466cc800e83cb136c2cd8c9082a313345d9412187320e4445b41198bba2eca08bd2c71442008c50340638232018c032c0970c7a1eec24f840e80c704640318011022e079416480970c7218ec3db87130422177c5ed8d990db2093412c812100ca025c31d87b7228e1eec26e840f079a2c945a4815114dd048626e84f117ee3e4a032c24d04b2177c5ed8633072a0e4c1cd844510fa307409085550b6a18942bd806508660cdc45b412184b2137470988d302422642207c62917522dfc6148b30879b18ec3dc920d099a1452108c63b0f7623ac0a38f731a1218a44e58d3d1349046603186c5022f045c1e685df00c60044319811909e218647a0914082334d0c1a78117079a177c031801117b6079416480970c6604643a585a90422381c4ba4211894a2ea45bf8bab1749046626d868f1e82311c59992ed085211241e78210822f018c00883cd0bbe) (q (ReplayFast.packedGroup 6 0x1d2a046c09320b2101c0559054807f024c82c81c920ba3f0c28484170e46032c01d8171007e41540558ae3011100fe2038ae3007d022e82d808b0162123c8b48f508117038475b905b0116024c82c816b20aa023404990591f86038475b905b0fa61d5c93b8ca51e2209ae24781331ea105ae7e180e11d6e024c82c84070fa61d6439a848f112e3d440998f10811b100c99690568117024c82c905d011614247e1408ba0ba09ac75b8fc300e2024c82c8723056e0a440499059082e0fdc70c80e720960a34144905320861c9c3ab8d2b24ee022c82b8369080610742498f991ea20c240d1408b8126416406580b3085e022c80081cf17a241c4124830902d60232217c407085d0fde148809320b2105c39180cb07ee1d6421d8403080e415c217d05506e210ba1fbc72307ed0a4683082912096039c70c8fc30e46024c82c877b0eb20fde3598d26852301c404990590e460a3c15b8fc284d74174135905d20ae01dc7e180e32096024c82c87230522410c1b0c289056d0a4607180e1016622a41338bd084d7038c825809320b2105c39188c71f86038470c809320b21c8c065875924ae0a44071904b01c238640499059016a0a3c1449061208634948c8802d06c209ac838875d0ad60fda0b5c16b1f310a463ac87550d660a4400080668e4f1c8c04988c720b11c8e04985c3a0b20aa61dc905a8157024c82c80b508061afc82b4093819603ac07280e91d6e3864019809300ce0f0465c40939f861c8c35a86a30d6249dc357809301d238647e180e51d6e03ac82580cb016602ac78881711f3a29d40da8b7b200209241a490431942073c82982f30b8606f47cc40ab8d6249dc393906101d238640728eb700663f0c075904b019602c43a5808701560aa23a5c16702d64cac7cc42a996f6400412482a920851c9e075904b051e03a470c80e51d6e00cc0388fc30196108c82d83c115be1abc397872383223d4407480b122d11c0e6328c630d011b3629b900d0b5a4e1a2fdc1ab13c917360fb82bf2035170631b8564896f043c20fc62d0bf50b7e16f92ab0e1e15441bec70506f90fbe329930c87d343c42498f6686df03549d640af8f1a043c057435d8aba0e721aac581055a32d217bc7f309dd017e02f8c2085eb16dc73c42e789ce49b496f42e388523a2214cc62b0e45091603a888483ff46ec4ba41c78e0625e20a2c1f719f2003e0078a3503d625e2015c87b0045003e51a89d48007008c00d84590cb600ac0168145096e41c499a8c7f048a003c1aa91d30b9a22c417182a308b60d7498d82e700060bda0a2c5c10046006c22c802b005a071c1f48144838f006c22c85c106820fbc14c80230cb600b41ae86cd001e0dbc69c841f06aa07fc17b927d038e17148ed82f50492294a366c01b005600b41f4c8b106da0ecc1f445c1805a48fc91e84b5a60e003a22cc65b00da02d48f38fda88431a2c2444023804627e21abc1f103e61d2a011c023161a12940f08ccb0046025c586412d85de15f2011c12d160627e46d991a50c562bac2ec802315f104b64fc835714c61164552833d161e0cc416787e32196108438387271a96316c087813d025a31cc2e08bbb1f462bf426f8169242224b222ccb0f06ae298c3f1868d13f212d45838c3522e2184c4b7871523964b346a58bad03c2043c4cb81410bbe0c744b643578fc611641ab84cb8c6e4d5a1abc2b306ae2a944fc8b0709962c3c2768af889972c3c19682c909950d5e4fc82c90fc62c3c346831706ae292425a832315fa2c1c27384cb840e0baa22cc9f90fc61b343468317096a132c22c8986899727e426589970fc61b3434684b5160e079c103901122f640024c3c68d0fc62c3c0f092cd0e0e451c96f8afd14920ffc07e44cb8fc61b3434684b5062e262426584590bda261a25ac6370969261e3f19239130e41824c4c5df0fc64b1458384590bda42bc8bd8ac08d9b27e45878aa5065a1ecc6db834b03c21ca48e586cd0bbe4b1422c4987840e2c1a175c2eb162246e24c1c1e70f651f8e4c18b07161e27e416482ef154a28c419686ab0fc6116434349838c6e169c2b289f9161e19bc346868b258a2a9457e81e109ce2dc24c0c20712e74d0415a8bd292df0cc464b496d845a13c24b5c097199520ee44f883a92cb122c2498f7c8f431e8456b47cd856a2702104c6150c3e169c2c5845f0c46186c31a85650f9a19bc10492c492af07cc0f8802e927f139c611431590fa0c5249acb9307170e2c112821d20990e2e716821b1c35055620383b10d7a1cd492b836302aa0e2c2b58c3e925f25ac4f681e71311249e33f867b115b0a0c142829d22990cce19988ac923719cc33782bf240212c414149198b4e384a48bcad712b206cc5cf4243828e090a489c52f002124262ca852f1cc924163de84fc870f131c1c344098c5617743c386fb0d3a2064204825e91f30cf400748f78c5e3a8a47ac125155229aa477c26103ed23b63498615095923ae86088e1891e122c7ae47f38fe6238447582131bc123ae2478dde91c3087c10c8efe916b40fc860821320f51fce2478f4b0fe6378a02fc48b00bd227644e90312166087c725489d913a38b41119012913b08841128e0c913724ec0758a4e911b031c9944877840e23ba434c2a522f609ea2e5c0170b9520862ce85a317691f3624084850c2a19c42b247c189ae) (ReplayFast.packedGroup 6 0x3e5c49e411b940e288432b84c70236045c41589df072a1e0c04b92c712e9046e50384c70cae18e48cf811b12e9045e5108a070cae131c08b919f264d045e89e87bb00c618a44158357022d05ae2978a3282b7081c005411b8b26290a08cca51027904267208219215d03c608480f10232274c4998a328233042407886d90232332c4bb411981e2042436c86e103ee176c08d89f30dea046438d83af0c7a176c3dc87bf0f861e1c37d84090dde1c9440c825f045249fc01c8175047d046e0788971021303c40fb815b18de0bc42d082bf0f421152078c2bf0d4a07dc00782f1202103762a6858281574914606409385fa2f9c5f8408da0ee15dc895408b8ae241e201fcf3722423e0488a91311ffa3b94897819f0a0e00fa044c0b305464e42005c00b1f8502061848d38807f10143e7400b8126002a01ac03500272b7c9498f948017020482b841b0016170c82d800b0782386400991d920a9004e82d83b30017002c830808d20a6064c82d905d0102415c03b816b1e2200fc0458e19006a035456f811b0d621ad4146829324ee1a8c825801301120a440d38eb70a163e64131905902d21b4459490548117002c830808d20a641740b5803f01ba022c14980ab0025037682e816b01ba033c06d90591d6e412c03c8109015706ac09e408b8016418404690530326416c040905700ee00fc979872f24ee1b9c0448eb7008e1e2c0c9808120ae01dc97992770e5e1b9c0448eb724b61cd43d682b704f213fc82590591ade45141e8905f01e24152044c19302d63c440b8808914ea0adc0da824920960d1c461400b811a414c0c9808120ae01dc0b58f110536002c82a80ab1d6e00ec06780890116046c135408ba0b6022c1e08e18811702ac75b808902d63c44067808d20a60a6c0c9905b0102415c03b83bf25e6417c93b83fb011629d2055d05d007e02ac1d782a926ba4162055c08d20a60a6c0c9808120ae01dc0b58f110156386401a80d50237490456f40ab8016415404690530536416c82e803f0156416421483d1089102ae0c9808120ae01dc01f80dd0a161eb40b38a808017020482b807720b602348298193053602ac70c816b1e22002c08d8eb7019e10146d092f282370ebc6bf400b8102415c03b905b011a414c0c9829b0156386400580dd019e036c82c8eb72096451482f80f10e661ce442640f18102415c1b2816b1e220e342a4879b2001002e040905700ee064c14d80ab1c320d940b58f1108d6010c92d92f3150e1b4c39a92690dce0e242028eb7008e09fc8a8816704920adc3d4904b0016328c11a904281570f1c06a924104cd02360b5814102d63c4482d80ab20aa11ac82e808120ae00fc04690610f921f5475b807b080a1f1c0798f98811b02ac82e81ad007e0234214886d007e22e482182950102415c2e2905520be21342b686ba81570234135905b078203540b58f11006a41740d6803f011a10a4436904315be1ac493b80ab1d6e05c40438b7b0492412c1508a1a81571ac490486af0de61acc06a816b1e2200d40d6803f085221b482183230102415c03c8b291a461f5417187d70492059c830881d050e412c11a8245046e31f4005818f0f5d023682d816b1e224164285808d1c3200d441a408da0b64164040905702d63c44046905507fa068c078408da0b6416401f905d01123adc03c87d520c20aa4040905706d202ac82f83d3011903c61fe8896815702ac63c408d81120232055d2570eb22122046cd7f1d6d02260b58f1102e20222040c0ab085a2334996905501023adc01f923502ce3f0c0b58f1120b6046c7cc80f30f521b4c0c788af20b203c40d5808c83471cd43ac87d28237024c556905c8103416c0b58f11007e020401d8fc3019e05c4049808920ba046c7cc81a707ea2bbc82a846b03463d4498a84ff09f1068e46c81a3063629ac4a3411b9f86024c82e816b1e2205c4044905b011a06ac07886d305f103c637581bc81a70e743d8874681170924800825520960204127829d007e0b02044c16b1e2202240788f5101e60a22044d059060e416c044837101163f0a044d05b060e4164069816b1e2200ec01f90570806022435e86d302360fdc70c8407075e1fda203c16b1e2200ec82c905b20ae100c06980890d861b1c209849708750fde1e4823e86c310dc011430b88061f3a183d05920aa05ac788803b060d022e20a816b1e2200ec1dc808b0806415c069850b10921d6c35181b7032a45f482e4307882a101c1d8808a85f305ac788816901e6416c3d48306837b00fc577842702d63c4436d81bd0616412c25882a105f10c2e0c7803f15de0c2c830818f00e6108c0cd430b85460abc82582b720a50c1e1fa9054856f036c3b6429182d63c440d581a71ea23f0c7cc816911ad0a266398f9884cf00e456f416ba0b6099c0b5426ba3b23862133c26b20b508fe69380cd1215076e4d5869882d7122c990905c81c70b242e48d4a81574174049c48b20b502362478f508117034c21e8088807f00fc75b80e101c6412c0e4905d1f86024c82c8723011a410c04582671151023603a8360811700fc75b80e32096072482e8fc3032a024c82c8509082e022c31086170c46032c0598d0503b608fc18583071f32414c0398349143d00fe0e4905d1f86065404990590a12105c39180cb011a10ec3ad86a3036e00fc7888fc30162))) (q (ReplayFast.packedGroup 6 0x84c75c84330a4232b410f80e91b9d02a61908081114e30cc642841e81032f5c670865b0152020425a824681532f5c901807700ea31d46978493015234da000c68b00ee01c403a800117ae4afc61b8d2f24aa02a428e4001883a0002009c4db0d164b5c219882680032c140bf825d0886136c34584ff02ce146c471830102f600041ea813922e100061d78aad0002029403b80711d4e004c6e743018886238c33e8a6b22a21e4400b84db0d16146c0d388c082ff097426d868b02062c14220851b02fe069c27e417f89b61a2c28d831b03120c040bf91510f22005c3a6813a860322f4039807100ea3a3453b856722c63a2c2bb8e9a84bb20a412e8103171621bc263888e84bb1a2c038807506362f3490884df06020c0c41c8837075618dc1358565107e16441c1825c860301cc03a88010ffe0c0440943ab863620dc1d588bc860701cc03a81e70605107e0818b8b10f21344437441d81a62352207c41f1455101632d88f8874f4bf41424399805e21f49cc42db85b60d5a1bdc6d913a50dc62028a2a86cf085481a435f8b32051a1a7c05900960f621a0cc5718b21a02177c485009a24aa0aac15514ad034e17780d286730734734432b8ed2008a015c44500550c7622b8304862f155475a42fb88d2008a176c2a522f609f216fc1e703d6274a0b9c65702e50b161038a3885370fc47b08c6711bd09462ad85b0849b13440f585d9070a0b7a122cc6705f50726142804b195505d61a0866b08b104661d5802281a7046406941638932008a08dd1270aee41ca069c54b02c62e9434691710a96034c0b1811b039216b45e3817509ce127479190e9231639f41bd41758d1a45c42a580d302ea046c0e485ad178e12243098615048a0c8c1988dbd14bd09162f58c4f0fb62bc48e591df0b7908d6260847d163d07260ba81c903d6034c170870d0dae1a348b8859102ea07ac79c854b178507262a58bb48237046c1bc817501a61a348b885910a9607242d689d91dce2ed20e4c1630a962e9434691710a9616c42ae811b02ea2764011849d03ce408a08dc31d0d1a45c408d868d01f9058e0b1868d09121854176917082c7152c5b5857d0d1a152c8b881c9063a22fc59f81631036292407e82f9035a144c15c8a5d131e09fc2168cc0839315f4069868d22e2152c4af89d902c64c849548b3f010a02540248b3f08a616445e182c5176a07242d6806c83ff2db44b08b0908a6134c24c92468353366c36241758a9628e20b1c68d0912184c2a5917125c6146c28c867f01fa0f5408d83fb0839034e2a5811901a628e2093c961022a2db2069c10f01a604642a592370a9604645b581190a9628e4317810f0d1a122430a81190a9645543418b3f171a115c8ad8bc2823729741af41198a96081c0058c6722f6058a069c31f0d1a122430b829b06be04f406982a118e606a400b8b611946420a069c68d02320d6205bc7d506b50196032811b00220934032811b0022359497c84290d1e030c05881ad02ea034c05b82c12355034e347831d06e2166c1ad40b78236019400885471aca049c97c8429035a05d41b880b709b215ec9808a7d021e034c04b84a503c209140ff41758c364e0c6224127823601940088d650d1e136431a8317118a049c0618235034e0ce42cd8daa824f019408d824d002102de08d80650022359497c8127062e0e9c05b8c48824f049c08d806500220c741d380b70499049e08d80650022359497c825126420e9c8ec867d188a347c30f81270f6a12942b081f682370e64069809706ce034c04b8bb310c9034e489834f1f2e046c260817526b623d455486190d26049409184d701a6018c0f8832a82eb0d3c7cb8b2d02ea131c59c4175881e3e5c1a7935b06f24e5c0ba440f869e046c7cb935b11ea1864349845d08be2e1c03189570655046e492840f093e2c7c596935b0c120de408d931c883f4b4c544440f924a103458f84c1081e1a4c092845108ba117c242849f06f2046c04b86290956107c03181e112ae28ac0a38aed1511107e5bc915b1655016e02d85d7043e0864783441d89ee16c220bc2b513950bae1648b71065a36e410982ea8813198c3cb84078e224eba202c6471511100e16487891a950fde2928db303d6165c6a8437d89a60af608a81eb05c20af41be870e878f0e6c2d8438d89b63db2149c68b05250ade0c982b686670ccc2d44389a2ea21a21bfc4d1097101be26a806e86e318d42a243698a6624621b2c4c5226d0d5e08b8a4286a70d4c474432b80a60caa116c3d304590c26157844e860f04e467e42fd87a6251207ac4d301e901be2ee806e85f316ec96b851b26420f543da8ecb002e1d32176c4d925f2359475087b526410b8e1bf802285370bbc14d42d183c2018a154cba7065a2b420a7cb1f029e2d7a14dc68d06b10a5654d864685271a3438b42918a1e3b92144c3b71b1909ae2d385c084cf0a948f2827c84c739d47b741f5804e00546aa81f484bf045420f424f8bca0b443ef9250848b18f43dc91cb05c20bb49638bb2847f3ac481242358672368a114cbf51c6906f62a18e32836b27c44eb81e7146d06c6840822f036624ba0d1c827030d063e3198f3e822f28f432a8f57012e06c45228653140e045c51584cd1eae194208bc4d9022e28cc0f7933706f205d651e811b812e4b2208bc11b022e277c90f8b2d0ba2) (q (ReplayFast.packedGroup 6 0x8042c8808101aa0acc31886350c4e0d5c5ba8bc903d60b2422986550a4e089c377868881ab18c43198bbf0103001c96a80ed0289001e0038145015618cc12e4007828a02ac33b860b0c0e001c04083d50b1e197c33c866d06b21e9c25f4081800e19e40a2866d01f9001e05581650cee18cc30586070cda18c4003851b256247ba003c0ab0102063406280b1028a0d442b580d50572001c22583d881b303643b54007875e0f3c6098cc91b3a34546be80d9052e105420183010e821abc00340d5828a0d4405585910c1e04dc52e81db104a035442784b51cb9076e6438d1505d235f206ac061056618c431a860d104a076c22a829511fd02060a281650c16181c0408137131e163c21884bb1b5a123c6454081828a02ac2c8863305720b04297863b0f721d7c06a82bb0101035629786350c16181c2c7856b0c66104421884bb1122333460b8b9916d203545308fae858318cc3188bbf0c16181c2c782b90bc618d458f8631175e2f3c5ba86a70a750ae631886351ccd072e67b88ca82cb051405586330c16181c14f82a30b1e09720a2c145053e18c431986790cea03c40b28204828b051431880ab0c6616bc446860b0c0e17cc2c741458546181c30580ab0c6618c48f740ab89d602aa064c58b26c902ae06480ab0396051415c8353058217cc97243538156051415c86770c620d4c10792e5085610c432f85951b690d4e055860b0c0e162c25c41cb819202ac33b86330c16181c318936518de162c97281cb085610c432f859506a633d40518e9510950d4e31986310c6a36b40f588ca839718c4319936525ca032405581cb057217ca064c0c9015702ac00886350c6619dc30786790cda379428d851506a6069c22787bd267a3e441fc40ab8c66244c5cf80ab06f20f5c31a8633122633dc58f8435097a466a055c6350c66244c67b913d0f721d7c26284f90c6a18cc4898cf7227a1ee43af84c5163e02aa27cc6350c66244c5b48de70bc64b943cc44eb81ce03ac1ef44c58c6a2c7c74f8b5e897f12ec6b642c18c6618c425f41cb8c66182c303863126a2072c160814501124d92064c88d240218cc30586070c62032404484bfa6ca12e225ec6330c6216544898e64897718cc3188908828b18cc3188144897318c42f68a971b7512d631988ee895718c40f5835689532ee42f28bc086ff136c1bf442f885e198a0a3c62b0bb64c2a081c65b0206051a1bfc65b06fd08fe11f9028893f284c515425f89a6097a108c68f071a34843cd821088d30afc808414f9456053c4a7441d894e10720f1c3050cba0fda046c65703c5022e045808c88b335fc1ff938888ab0acc31c8061027212040ed829510a101de03280770c750fe653e809707f101de3dc91cb0c7201da227c26f01d910f68bb80ec822f08bc1b840818102045a03bc077022d05e62a08178884f122c74840bf884e02fa21dc4e705d5022e2b6808a886f17bc42f442f865a0b2439287110d560d2c9668213232d07fe9a0872b24fd049e09381fe884f15b4275437f8636497215bd1070a0e3f92146c193051a0adc351837e883f0ffc3fc850287830f0401142598c66096220ec4a916bd000600087ac833700040cd4403800242b21f9c0010c950eae00086ce86ff000434a430380024bca180c0010e5d0bb6000864c85b7434c2ae902085a317f454442a7815a1fda136ca2b0f8a2a22126c38503d6176412686010c06154464e837e84d345d417642658e9e1d8c23f425d81a616ba108c5df0421096e3e68aca848f0d7c45b41f9822a100a081c31b020507960618130836f0ee401141af8766008a0ccc3a71ce105fe410802282f717b40de41799c4215dc731416d854e01f448740a984d207e204ec87b07b2008a040cb9f13a6127c53d8dd480ef0b2416d40758ae243ba039d10320ca086c858407189b61a3c99e816d03c900d631687ca8013177c7f7818e800300040048347002100260008009012e18f2004c8550012000429788b280131ee48e5882900020b449664001883a215400480011015002600481e71051002600482b500e201d412d81830e5a0fcc4184009859201c403a82b503ce06ba000c00100e601dc038808111321fec004887f152a1dd437280a88013235401a808111561a2c00087fb11321324039807700e2115c25e87750dca05e40878008810300d4451809d00ee01d40bd879d0e3a05fc0408199099247d20ccc07700ea220c60084d510c5020644785df11aa1a2c0bd879d0e3a1e7c3908631083a01cc03b8a9510f213645f0808082ff01cc03b84bf111105ee4a088c911aa01dc03a85cf117a05de31b85a724cd00d604e841d00e601dc03880351132216c0d9845702ed00d60398077006a2d0437191af0976223a054c19910610296315882c813b00043fa408180e601d44238c0f10a900d620e8854801313649788d1f22aa348c1fa851b233229da000c8d5083a000400440138762008a004c07300ee228c42a88db111e12ec271871d0fc2326a000c167013a0024052807300ee01d427f868b09b600041908081020602a4136817f1f4205ec78c8fcf0026426429083af006a06dc71486eb07a21b4c3d4909682ff1a2c26d817e8153136c05485350d1605fe4538c330a2d02a634584db0a3601c403b80a90642020408182691d5e0994764868b14ee069c038807709b6) (ReplayFast.packedGroup 6 0x16dc38140ab8c6618d42cf8b6480ff00e405e807d002a001c33c866d0c6204dc035807f003a1f541ad8dfa80ff00e405e8c6100fa137c31a85e3002a19dc33c866d0cea1c0c3ec83d50a42219a03ec03900fa01fc31a80150c6618c409c8c61039616344d5407f80fe19dc33c810f030a01f43198635122631cc67b8081990e124c6d6407f80fa00e400a807f017a02041ea80ab007202f431a85e3002a001c31986790cda18c40f7813719ee1cc46fd91eb134d02ae33b86330cf219b431886350cea318438185a10395020603e8081198a02aa05ec139002902ae31a913e810318cc6ce91c512262e7a03fc07d0c6a18cc011841d00fe36b46ce8081238a36245af8a2b0b9620f46308115087d020631a841d0c6636748e283c516be0e0c0a7407f80fe005203ec6770cda146a01cc0390102029c6b880071a7e0054319860b0c0e18c49b2807d0b15029e00a83d31abe359c1ea8d630cee19e433686350cea32ec2858b5f08d60d04099848f18f5020601c801500fe358c011818d0762357a03fc0e9089900e601c86770cda148201cc0150c66182c303863100720f546b880c9002a00e41ea8d71000e34fc03ec0a30442338a01cc6330c620bd200ac07f0072005431986310102029c0558bf900fa306c2db80bd06f20f6205ec6330a5618d44208c0a815718cc29582191a2215ac05580d91a1502ae31986351081029e003863300720204295807f002a18d46a48bff2772029c4208d44814f15ac3b540818102029c5f9821919a9029e10f80bc8103001c5ff80f919bd01fe01c80070c6618c42d793651836354c10c8d1a8073001c3198631007216bc9b283f11836354c0cd80070c6619e433a81cd015500e63198631007207dc03f8bf305be0d5a03fc039014e0054318863301e207dc10f8cf10cee18c431a865f1ccd00e603f80150c6618c401c8c1b0b6e0f640408bf3182612ac0328bbe8073029c03f8015007216049de802307b602040cd40398ad6005401c80d5082a001c00a93b90ad6035c5308d5e81af001c33c866d0c6219d4178826706b5035600393b91b52389c6c34039800e19e433a80810071029e03f8015000e19e433a8d531a92035401c8007002a01fc6a98d4901aa029c66f40d5800e18cc318808110960ce40fb8d45006230e4124815480ff001c31986790cea035c003807f17fe088c66f408180b2212a03fc225000e18cc33c86750442035c5f94039854a09f200ac039002a0ab495b4015802a1644319860b0c0e18c4022c58526c900e600a85910c66182c3038631019100560b280150c6200e42148441008a01942ca882519e9011600a80448073005401c8045832e33c201cc0d502ca054c00a804501fa0f3c01c807f075e03bc35787390102001c10f80f9842a340203fc01502ca054c06a804501fa0f3c01c807f03aa48fa077c00715be32dc10f8cae80ff0ebc00386790cea09f403f86af0326029e3198631001e03b4078407f85560f3c1d787390102029c694848b06c6028469a83ad1a5a06b4211807f10a61e9c69d4081875e33a41b180a109160eb46758cf5084601fc0408cfa814f001c0e2821f1a8a0d8c1f9848f01de294463b404582ca01141ee856b02a603e464687ab014d01162b5804481ab00545f9800717fe02f400a8bf3000e18cc33c86310cea300c152827d01aa0bc20b2c015000e18cc31881650b6e354c0cdc21f19f1063631986350739059631986310b6e306a0a9c1650ad600540c683af02a62fcc67c8cf1079e00e42458cf503261abc39c80a119d6123c51f8c6c8327001c5c18cde82a706341d781650ad6001c0a98bff1836301c1e78c0b06c6084c5fc8581183e108c1d69257000e2ffc0c9819b17dd064e0c98bee82a706340ed83cf02a5076e0b2818d000e0f740ed821f1a89076e01b83af0ad6001c1b1821f042a34042c08d5708460eb43a086b715be32da0cbc0071826087c6a6418d8c6618c40c685b71b61063601186330c6a0f041d9839d18150596022816481fb03f467c40458c6618c42d740398072302c0228bf282cb005467c8153983603f6003821f1aa5029e417884480fb001c10e821b17fd005600a86330c624d9403e8014810319dc33682af035a239c3d3407d8b22020200ac07d002a029a06bc1cd054a02ae75481f6814f020405391751a35029e00382191aa50206305860725ca054c2c540158c6618c42d78081002a029c31981f71a1a001c33b860b0c0e19e433686310cea4e3453f858f074e10ac072844b0a361f549d540818c6600540038081271a04d4638821918ed020600a813b0c6645dc00386790cda18c41788a5106b501f631991771826123c5f4848b0e9a305a00ac0151abe016431986350a560e9200ac0070c6618c469f8c03002a35c42d7856b00fa0864005407d800e34fc06b83551c4e35ca00ac007044a34fa003c07d000e18cc31885b7000e00540558197183500563058607002a02042c5401581fa001c31986310b6617c400a40fd8156001c01186330c6203f42d9824118361fe40a2cd8d076636c207ec08125c9035628a800e8157001c01186330c6a4ea41ce806101560a2201cc039006e33a2055c3b50786302a040c007275101f600386330c62389200ac0230c6618d46d283b1073a3632003c007002a01f4013807914da334a003c0ab000e))))) (q (q (q (ReplayFast.packedGroup 6 0xefc01142278b3a008a111c5a3004508461e4802284030f2c01141db893a008a05cc67d01710226061808883470dcc0ed40b98cf6068a044c0b9011107be06784d5015d074e213856d12c906660d981fe83270e04011418f840e25520bcc3d70776008a0aaca2b151208bc411414587ba0bea096c53f03d631ba094c27f039100460088bbe824700445e240ed80221a92068c0111689033e0088b46815f00444b340a980222f22050c011175d025e0088bce812b00448d1409180222782043c4a9176901fe06d828f012901de06d828c80e335fc1ff819880cb276415a8adc80c70cc454740118022018c0f0809700ed00464898bb90022025c31e87b90c720d5c489895917422ce2008c01100ca000c28a4065802214544898bb90072244c5cf891300fe025c043863d0022130c911832300e22a3c1af80ed167201940fd934b0c4604a45b2408792262f02038c9130c7a1edc8a38e65173501961908490807b343448a40318fce29c2010c5d90c49007e65391168013106c4bf4003825a151c0048003003e01fc010401f800600242a3839d0d1e04b426d84ff04920c7c0b383471c4a16dc7f58d8f003e055437492770062452476e80cf010e00f40199037060e3952018cd8f1afe051413a8e55206e087c85b40038012008c2a384db0bbe063c0c980710422023c0488d7f00060fb41cf844908b5002626d8c4700ca04b426d865f0a8e00c404b8009234610d46378b75177e2f245a384d103d609340578c92801316441bc8009014100c662384db00620196233818e806300c462384df09b6197c22084430a8e04b4699831f01a20284489843d01da14ac7a9917d005e074c0e68065199e15d43088323061212a48f785871f0e2eda032c31f09b63d4c26f8d3302aa02a41388af71a420c8c7c380651522347451b40d183c203b45df81eb13fd02863538bbe80631a3c26d865f075e151c27f8249063e059c1a38123003e1bac92b817900c200343b9836f02aa063c018803701421fac1d2802d0a561444759827501a102861d78347044609742b580a1186640cc0a28ed882f3059c27f83470246007c37592570afa136c32f83af0d1e05e40f782010446063c12e856b014230cc7274179875e1a3c26d91d907ea1fac72b80a10ad609142f68178824715f426d865f0d1e048c11391d90fd6380a113c2011bf9048e34783af0a8e136c124831f02ce00343b98155031e048c752814504ea3ef410f8fd08247059c12483af0ee6136c09187eb074a3ab429582751f7e087c7ec422384923fac72a877306de3b7401b8145206d080603481370f6a3dc4247911283df0db46c780690f6907761968d9083b711e427241d58d164bc20e5c97b13ea1bc451d41c790ee0ad449141c58cf6250a003c0070c9d06b600383748337001c4e14197800e19020c9c00711890636003933e830b001c6f7416b800e2532080c007020105a60038be082cb001c43a4155800e35da0a9c00723a100160038004829f001c0ee4145800e09da07ec00722fd03e6003916c81df001c34040d9867a017c38b885909c23a4a06bc71704d902ae276898480ff01fc0084095884a000203fc16b094a07842418cca8073025401c8a20808b17ac62583448073011401c8b990156035c345807e81af130403f88431b6502ae5cc80d5015600e206ac6530c5e10ba064c6930c4613743458aa9179a484405bc433120900e60648b9900fe01141a38039242202dc26f825b1b7103260648b791732139c1758b9881932e640228039242202f626f82ea816f2c144508c330809029e164832d0e1502062ec86530f2e101c052407d892e314201cc039172e2e643298a21059201f44a5875116aa020434580950c5e0cb426c8f971b2101f6053807d04b62b2c5cc8a2113062702053c0390102029c3458b96814f00e45cb86dd000e020405380950ba22f8426c826b16aa2e64510894b171a045410380e2814f01f45658039172e029c36e40ab8ba62e42053c26b173228844a58a8305922e341928d07040e038c0b4897c812b01f45654081973201f45658a2100ff1034175407d81a601165cb8039944212940f0896a802b18ac2ec80a522be33fc8c286ab0c0223c2007c6c90755001e33b866d001e148415c8006801f011401c8007001e0054319863107aa4b949b2848f191d011601c80150cee19b402283d5026e14840534045801e0054319860b0c0e18c409b80451ae100e600a803923b218cc31893a91c4a05140114039801e008c00386330c624ea4972824107723692003c00f000e0054319860b0c0e19e4318867500720d5c2d7858f014633c415281e703d609f44e940398c6236c43199365001e001c6a68db1002a182c303858701460884678400f802a00e409b800f010200e400a81371066003e00a8039027202dc00a80070cf219d403e82d3001d01f69d38014801f00546bf8015007204e4011807d0cee19e43188635031601fc04a800f195e30c467881711005003e03e86330c62003a04ac007189a314c12a809480ff008c3188635136a071c24c8c6080fb01f403f810f015602de00a806b007204dc00386790cda18c46fd8e3f016d02ae01185a50046128400a80070c6618c46a68db10b664e9c2c08cf10426345203fc039002a19dc31986790cda18c433a807f004604e463084a70156) (ReplayFast.packedGroup 6 0x4404584730ce2179c2c880a0803701bc04584730022034c33885e70b22137413f83d50272120400d80a18186031405040cf83ee16440b080cf0a9a240a050c4dd03ee273415f80390cae136426080bf0bea03743d080872039006e037845f0c46022c239801103ee273401c84dd09b2130433f80d302be13cc05f8a0d02aa058419e86d525a10046037808b08e6164401c865709ba1364260867f0cf6034c088801b000e117c23a8477014209fc03481c9124e135c90081e101a2057c7c882b3101203746618010814304ec09885f907b1006e03786710116122430a801b08f60f4c0a0408b80de022c26e84d90cfe19ec069844501f2001c23a80a102e503e603786710912185430b8613014203e20b9c09d04fe01c4493410d9b0204ea050c06f0cf619fc04580d302221374050801b000e11ec2ae822d0281028633d861f08be117423a895709ed024632b8acf063a2b42045c06f0b221364069808b09e60284569803909b213840ed806f01a611140489122814300e426c84f309ba043422280a106c213840ed9122821b136451584d90ce201bc5cf89cb04d608c44b940a19272281c0cc89a481230d8455a408b80de00e426e84d901a6022c2ed87ed10e2205c2ec88e509c6076c621408b80de14fc0fb80d30b2200e432b84d90982022c4f88445057e26142a6849f2029022e037803909b213cc29f81f709ba034c2c886570982111405f854d1456127c81d40178b2e2162003c017003600e426c808b000e01bc33f866901a645dc0fd80fd0f6207340e780d10c6e190c279809127124804961813101b102463ca827f07bd001e0378017003611ec338808b000e0284540827f1a4602c4048813a814301bc00b801b0ce219ec33f84d908f6022c00380d3124e0a1409d89012402024609892ef0bce0f7c321853d1d69001e037867f0cd219c433d80d30c2e001c2b281fb045a04ec08381310162480491a81c4811701bc338867b0cfe005c00d80d3022211ec33483930116185c43e80070aca0b642ae8107045a04ea045c06f0ce219ec33f801b04d609a4239839309b209b4069811108f600e42608267185a0cac27981e107ca255c13f8137016a1b7c44f810d0d7e017c0a1809102e60aa4113808b1d260a4477c8e6f032a0c2a048c4f30126089c2df8f4701220284509426780de190c18b401b80de11f433f867b188a120437c80d300361e4c08f8901074e29fc142411f80de11cc222401b80de11f401c86570ce2311411a84810df2006c0f0826722e213cc2c8811f08e63e4403780d3021e02740998ba301ba23dc6e5411f80de19c424486370c2e13cc0f080d3013a0f9422c80b1113e047c115815f1b0a035c13ac06f01a61f949684267809e12020b9c65714560b8447b87071e8e05cc2968ba8815f04e4195404f8272027200dc6f9003609fc04e401b80de11f433d86f9002e19fc16680d3038a0a748a6809c802f01bc0698ea10cf619fc00b83970902012402a804f038a0a0c14e893b0139005e75084d9002e12040248266802f3a8426c844500de3a8402c8053038a013423d839b0072137426c84c1002e006c069832b0b2209d42b59201111a057c27a8d25015e25a4481865704ee22544ae894e84ef138c0ed801f2246397c39d8ee084eb01341e3832a84e3448c1e08e5a84cf015c015419380de1a2c96b9303012902060c984cd010109168dc821189da00e2100c3a705dd069631181a5080246320f7c45d09ae2d7427441df9c76097486a418f818647220bfd3a30129001608a800482df0b8c1b2412d9c0206dc6ff41239d52073447d40f19bba091479940ed9daa3e940b78f2081a300a416a9193039e06940af40cf857e1e840c78ffe817f24bc11781b50362128a041c3350782020a057c5c71b8208443bb40a9956a175457040a18cae18bc331876f0119025604a851a812f23dc2358122812b10cc27e409183b62bfa037c03906ae18bc0548655012a033c1f384c70d3e1c749378096800b114c23840038b2202fc001863724ce09b42c88003017e18dc9338947000a187c95b8584800b024405f800300de16442f386710c6e499c4a3847f0bce19c433285910c6e00745a785390c3a0634002814f03bd02462c88003017e18dc933844480df164400180bf0c6e499c1cb8444802324344a7895b127e247a001c003072e0e6c712400380060e540088951014100461788003072a226c8ec8393014200742c88f27201a03b485482011c55000e0088e25025a028400883d100de000c068837903de025c329812306ad000e00182f1141d01be06783d10022028421a8379165202440f4806f015e151c078406f8b2201bc04287530dfe1814159822510220ac46e240a1886a0de405080cf0072138420580a8824718ac20440bf817e048c11380bf072a4d9205fc26704da05fc133826d0b220f442fc894701a6147c1a18271176a2b5c5e0832d041e02fa138c0d30bf2251c1a1893b041e165c1c58bc7065a2b72136c3950889099e133839504da28cc2cb8a3884db16449b287e9021e034c34584d904da2b5c6fc8bc084db034c136859715b909b62c887e9021e1a2c26c8d4b1086165c5e3426784ce1a2c0698ad909be089c51c8bc705d62b72133c2270245019e1d7806680470ea4011425d876e008a12dc3bd004509161e180228483)) (q (ReplayFast.packedGroup 6 0x1c4019813500b201bc2d585ad0066190c006917b271a233c0c28c67041e40547ac8d41217e0a1c01b819d00ce1abc1808a87084a42e41bb90bc80e301c403785ab058901f605582bf03ee4052038c06f015616ac038820715b901c60378043042a16ac10387b3178d010e10c8055008601c4037847300664e340068061044a41dc32187a3031901c602a8225043e40f4802806f0b5600cc321800d030a01843d14059811641ca021c05500e2016402b804300de00b4112821f207a16b41d2404380de01c4112821f207a010c802407180aa01bc01982b3001a089402c807d20ee190c78081d100e101f603781cd271a4bac2ef855722ea18dc12c8101064207d4439405980c2027202ac06f019a01f42d6805500b20d3c0fd405980de015403e80330c86034c62f8029005a118407e40559e16022478d805900aa02ac03780cd00fa16ac9618f350b5a021a02cc06f0156033403e85ab0b5a034c02c92c303d6021c79a40899e1600cc797821f011101f6055806f019a03dc0c481ad00fa3ccc0788f1b1e06480427d8f3101e62ec207bc07d1e6603dc79a856d178d03de0d68f3322ca03da0d6c0ab1e66223407b407d80de3ccc066807d031203dc05580cd006648048bd880907be3c4c794813705d23ba203ec0ab01a601640d68f3109ce070c78d807d173e07ac3d98ad2838703c479941ad81563ccc0c7918b058603de0788f1a81e7141c79740f1843608941108f131bba028c78540ed89da13845d840d3800e11fc797848f09163cc497d8ee8819b00cc79783c10113377409b848f1dd101360378a5b0166013411c820f0b4e17da03ec06f00fa18dc6cb80ab011247a40784089815601bc03e85330c6e3ccc15f888d0bbe384c04483331bba08741018f1280fb02ac03e8ddd1e660afc2ef820b043a3c4a03ec0ab00fa3ccc00e914d23d2039c15f888d05460a84789900d1e6a3ca42b783d710e6009442c407d815603c420f85df057d01a6582806e80b302ac037806900fa016424b862d09fe2c7c32980cd09ce0b9c229850d0bc61df43bf875f0e7a11b424a82e50e8a148c2b989ef247248cc4f685ab0e110336196807d80d213fc58f807d1429027e0558a4c80e315740d64069945601bc038868b04d601a458280dd0c5a10648cf809f0d5901c651c80dd0c5a281c51e8387007101a619680f880b302ac1968abe80ab07ac522405183d616d2021c5ab041900ce0198c730d4100ce0378071154e00cc872804322ea002c028821b214d014603780ab00e22a9c019804322ea002c256861721ca0afc96182612402439c18992a30ade2164864404380de01c401990e5154e4084110821701a6429a019c06f0066408403885ad154e17b4873808703d623f2019c06f00e216b4686852b22ee07dc0288399005e07040e781cd211e00cc055806f00e216b468691770a56014401781cf211e07040fb839904923e941e990d306c6015402182ed0dee1e0419e90c88087438c0218f210266123c7b1405581ee03cc7b181331e4100ce055824900e23e9471c9323214e480413792a31daa432406680330f024d9c033405180e2438c7d2806900b2014402a8e3921a63b540768f21019a1b42038c06f0156070c31b84cb091219bc33981c91afe01c4456806f0386132c0e48637091219bc33980712042108487181db045d01c603881f68393438c1e08e388387438c1e08e391afe438c12083c11c7206bc8698ed50fee02ac87290d314ba429c36f85b121ce0b6c2ae82550426002c1f882fd130a2d444ed41b983862ec422284f30371070e0ed8bb083732c9c89184e10071064e05580070632177c0888265003207c40c941b1844e2f1a029c007063211fc242862308ba117c3d883a105de014c0c5813b034a31cc528823b038506a6016819990fa08f446f4193863224720b9c0ab130a11a2086c1ef117502fe05f8a4481f302ac4f940bf821a03e405f4161893e28ac98881db0b6a0b9a086cf5700de03e40b086370b4e499c0864161a33e03e40868155800e064a08fc1d500dd04369888a2b088a127c0ed81a881f302ac4f9806f08e6309c515868b01f2137c56c40f9865a467c5198c25140d03765bb8a1501562afc06cc21105d5034e8bd800a819f07ac04340bf823228e2055c0d300dd0286107820d018603ea046c08d035e0974724408da1ee0f04721408b891e3d5202dce35203e087c850401780de0dfc22240119d2602343158bb4800f01bc338801122e200e426c84f30aca18dc30986170c2a137433f867b01a6001c00b84730ac2047c616832b150a34c41f281fd014604dc36f80d101b1005e15f84f30cae130405f89cd03ee006c00b898519ba198c38892cd039628da00bc2bf098219fc22b84ed203233cc04686ad0f42050c191830f002d006e15f901b01564102008c06f0072195c26e84d9098219c4069808b08e600444e681f700361224279861500b60f541e98481021e02fc9b881b91455016e03786710036004404584730bce164406980a12429006e03784dd0022022c23989cd0ce2179c01c865709b213043348643003611d423d83d31116061403780d303ee0afc09d8c73019e06c43bc401b80de190c0458473002219c42f386690036037407c810f08ee061402d40f9821a120202dc06f03ee034c15f805b026a0bda06ec06f01a6) (q (ReplayFast.packedGroup 6 0x2fe13a8232813b254c1b089388057005c003802b01d2038423f80b11242100402b8267025e009c10480190cae09940dc81610c5e13b4041810503520c5c35640838c5e3424331869d0e221f6c342896326822d4202bc5c7036e1dda015c7b1002e03a400382670162195c07080e7005211f42428615021e04e40448241006619cc24f83a7139a00ac16887190596061c09791b28057039c0708082802f015c0168027003209940cc8017000e02c4015810306be19bc04a402b8032009c1328057005a066400b800701ca02c401581f10129026e0168027003206642f0810280ab07c428d402b888a026a00bc0bf00aa16c40588029004e00644699387013a03ac00b84f70cf60254222401780ae02fc9c3809d01d6156c00b802b04ca00b400c802700ae21f40e7802901624bfc28d80bf0cb60c548cc80ef01f900ae9c3802a81df07bc90a40eb83e21112072c057004e00640788265035102fe05f900d01e2015405982fb01624e1c195844505f6000c5fe820f18d20f042478df081070e9c0168019004e21f405880b300520954158824302bd015e02a80b523ce02c4014813100ae020c27d831700bd015e02b80bf8f620bea02bc057016202d4014808301ca04c427d813b0466007c087817d0a1202fa072c057088a020e05881f10106001c04a4083810602c4059819d01d60bd49c3808d04fa0a2401882e301de0ad40dd40b9866e2912041d3870139015e2d8805584ca015c02a80f7005a009c00c808303321782041c05501ee00b400c83a100ae19bc33d80b5013a111428d8083021602e4014801925f604ec0aa812a8107015407b802d00320e8404e80e501d6099404680570cf6199c0ea8153029e03f423e816b04f603bc3bc816506920a0a02bc05700aa03dc05880830bee068c00387d10275020e05a80b1016600a404e80eb01ca020c1d386730cfe0c8418c815d033a023401c8297012a13f40768ef303b60ae2041c09d01ca03ac02b805501ee02cc132808d025a0a4414481e9010607dc0b2c4ef078206bc7074083854a080c041412d84ca188c013802900322bd4059802d18fe092415282b1062a4e3c339867f2332146c22240ef9c5e0f0485a40bf84b604b203ec0bf1205015e013802900322bd40ea80b5016600b41328ccf02a617cc124405583aa009c014801915ea02d405985f30b09013e149849704f9010e5938bb0803f09c412d81b71cbd00360198055001a04e400f81f100d24bc46e8809c803f0154019800d02720f8c195859103de05f4515804f06f2015c00f85d101de15640d192ef00fa00f40b282c705ba1c3436b881f173d007e02a804f00ae05f4019800d0272010c19581ef07c6007c07b81d903464bbc00381ed00fa00f40b4816505b2072415c815320c6391c10a902a80fb08bc03e841700cd007e006803300aa04e4027805702fa0cac0f7813507c6007c2d885550726066c2798233114a21f2119c1c90572017a027c04f00a90766019800d00aa04e419580f7073905f60be800d03b505f6019800d00aa04e419581ef07c639640ec910d02fa11e40f69039043e085485d819720e507b62ae818c83b301541bc804e82fb0d7481c821f042a42ec839864922f603dc2fb40ef80660154006813907c60cac0f781d902fa03ba0ecc139041a3d840ec819b013903be0198139065609444de80ee82fb0de404e404f809e00ca0b5c27d0e120a42077ce5106ce41b200fc00d073a010c135805500ae0de4006803302722c7c1f1832b03de155412c823301de05f401c816b185e13cc16380dd06ca1d94388831d092e007c7d884b303d90c7616e8a2a84670c6c06e816303920c5c87e4043801a015401981f5015e00ca006c00d00aa010c18e82331bd50c7609a80328467123c72c404380860152055c49b04f5006e055801a812302ac04840a9815602a20e3c0ab0465032605581c6807b02ac01e406581560192018c0ab006101be064806e81af02ac06b431781561f92186c0ab086d0c2e1bf806e8207040c037417782ee01ba0ddc0ab03750c260558d0e84d709ac03743078156261217cc2f900dd0a4e149806e860302ac40442fd86d201ba17ac6cd00dd0826104806e85e302ac48d42ed81561e82173c0ab122d0b9605585cc85c302ac44d42df8156223216dc0ab24010b5e265806e85a73a0403742cd91da01ba161c0ab1e890b060558914822302ac08842bf8156240215dc0ab0f490ae60558716856302ac18642af8fd201ba154c47300dd0a86450806e853b3a0c037429781561b5214ac2d700dd0a460558860851b02ac42c42898156215a142c0ab22990a0e055892e84fb02ac406427781564b0a136d26700dd099e96b806e84cb02ac44f4189831201ba130d18900dd09560558a0c849349d4037424199da01ba11cd21100dd08b6616806e844b179c037421d8b7601ba10bc5b900dd082e8b8806e83fb159403741f58c8a01ba0f8c68b00dd07be321806e83ab18dc03741d181562afa0e6c0ab1569072e0558922839302ac19e41c381562b5a0d6c0ab05850676055833a830b02ac570410181562b7207bc5a700dd03ce2d5806e81e302ac15f40d38b5a01ba045c4ad00dd0226244806e80e302ac4c6406781562b4a030c0ab15cd01660558a58808704e4019400d80c200341ef4037815620ea006c04300aa) (ReplayFast.packedGroup 6 0x8c16d82df09fa039c2588301018e09dc02d804914ba022c00b861711bd0126013802304de0a74011826f018e09dc16d830100da0b7c27e823f07d20144043402b847248d2011c04903e2009c01583d50046012c0e28520809707c4070804717be48d2024c0270056034c2c8805b0016031c0368077004e00ac1e983d500460b0402d800708fa1214279813300921fbc031402b8046016c81340238056022c309802323b203a497381cf00f1008e063802b041619cc6aa8179043a00cc354867100960784013805b00d601e411581cf03f604341c880cd01ae14142f681bd1e8e008a066c21d01da082c33980c700b608ec01c85ed061a13cc0de85bf01be0fa203cc21d0d52022c30b820b0ce619bc063805b00da0a042f682cd037a2c7c7a3848b00460c4c46f81430ec200e2011c21d163e01b401181c91ab61ab2015c04b004e034c1e981fb005619bc33981f1074e038401380d30b22016c00580c700da48d49ad8077963e01da015c04b004e034c0fd81cf07a60f54015807917be033433d867f0501033601383d507a6148403c40cb840e0a3203cc0890c2a08d401380d30b22016c00580c700da01de7c880cc80c71aa40198ba30a1608ca015c06b004f031c0138d7f0056032c0f8821d05f207141f283fb065100ae05f83ff0ff20224105861309e216c2013c02b00660b84063802700c616c42ae805b1151018e10e80ca80b703f4152810900b6075416b8089067223ea02dc0fd02120a9403c806d041a319c8ba92a50142006447d81a90416016c876809d2046432c2da8d7f03d6034c148405b80da042c2da8063203e016c0f580771afd018e1468317090e034c0f180628217123c7b3410985b60b7c6a740fd854a0e240ea82d7011219bc33982050245033616280cd03d603f2066c653058a033407ec0d503850336376895d0a4a28e2013c02703bd02fe16f80be80db03f403680cd22f6002c082c207178d03f607e8d6b00da1aa40f8821d011207548bd80f104ee16c41c6880f1476055409340fd80da06dc170803280db01b4063c1d5042e03cc04481f1019502ce0db81af078200cc85191d91c5501b65e3806d0416022c33786130166158c8ba817a816701b410586730cde03f4134815a80db056c03690a901420cfa036c1050556031c106802d199e075c8ba82ad07e20c1c46f88fb0712028403680d301663d9c24790ec8167021c5228a9f1b8e370a036c019016616c4065806d0a6e0e344a481b71a4600ca082c20f02b5040e0058577021103f60fb81b502e503ee5a18b490bca2cfa06fc5e308260f8406580cd2156037c14780fb00160fc41078f9f2122040c5e58185065e0c9c15a830324d208da07dc5e3043608648778e3d07a63a3c86b83fd167d03b635480cb019a039407680fb0076438421684fb091e06ac7b340fb8bda43c2076c6a90196033407280ed01f603f4005820f0207063c15590cc81fb15dc1098101178e2dc451c40fb81960334354848f01f604041968bc681f715dc00580ef81960334107818f01423d92076d0a5215610b427d81ab067d039624586a8819b03cc10b40cb8d5206dc2228032817f039c1ff8d7f05e1027665c9175129101de069808680af2ec424b8b76809f0cb4033404d85764a6a01dc18f187500ae0db825b1c75009e0d783c11c6d007e076801e8047082c149828d04fa125c876856d21d5005e0e4809c802700ac00b80e90026008c7f881af270e3f9a011c01701d200ac027804d0026033403b803b003202cc05880fb005200b4013887d01ca0bcc06581c1004605c402b90fd1c123ddc360909b039e2a4c81c8fb10d723e7202bc01701d200ac0278019016200a4016802710fa039402b4077802e03a400980e1009e00ac01480b1005a0064013887d01ca015c76f4013816203ec009404d805202c400b80e9005a0064013887d01ca04ac132835e8027004c00b80e9009a099405f404d80564e1a009c04d036e00ac00993871fd10136014802b0032005c0278323016203a4016802710fa03941af812b01de06dc07380e1002603a407e804d00ed0396133867f2716095203bc0771dd63a1c0728f5a80ef0ba48278f1501ca3aea011c01701d2033400c817100ae3824011807680af058c0ed8b5e809f02c4059819d01de00ac00b80e101ce03a4016804f0272015c07b83a3017e09f40b5816301fb443479690b51fd23b6c072c41502e201da05fc0bf21fa004c87b40bf836e06bc87a4057802e0064027813701de00a40158139016202cc0ce80e101d202d401680270bea16c446980bf04ce38740349387271613dc02b8d25039e0a5c07281b7019a24a487a40e58e6e258a05fc0b3016a02c40ce84fb017d013e00b8019009e00ac07480b5016200a4044813103aa04f4095806909f60392027c0ef0056005c07080e701d219bc33981f103ea0e9c58f8033009e0b5c14c89cd05a219643318711022e0d840e689a50062051c59c404f802e03a407781f5006600ac0f88b1f01ce19cc070866f074e02c4059819d0b62083c07e835d1c0a013c49b40fd8032009c01488d303e219bc27b81e1093e0b44684882281df00ac00b80e9270e05e2015c02b0071027602f828d03a63a4a015c02b024a00ac08780b5002e03840748029000e099c05884f502be04e4006809d037213b450e40e5a3ce)))) (q (q (ReplayFast.packedGroup 6 0x6a411e8a51135e03440d2852904ca00dc055400d82aa001c0098033007a000c0048053024a043c0b485d1088a06e400f800d0056127c49280d4803f001c0098033007a000c0048053024a043c0b485d10b2206e45158653173e4dc41648ac70ecd004e001865b001200cc7b68192802300ac033400b800e01b4177848500261fda001c0110c7e00e40058009044a0aa400881c900060a44146845703c602e2001c00709fe4b4400183cf090a01dc02f4003a5a2001c00481fd003e1854001847c802f42cc818821320d1002e0048007002e07f430a847f0016002400b81fd03aa001c30a847d002213fc0e4806f00060c5c00fc2b72205005e01c8011002e001c27f84f309c200c400f87f7015a004c177401f8022138427f84f3002e00c4003813b0fa202c40628447003d00c600881db1b5e019403b806d08f2397c0f683eb207e065c10f8062802f001c00884ff090a00e403684f303b6138472f825d2221004600882b902aa004415c811f00120aa41128291051a005c0fe82af0c2a043c62283790006017405c401780220aa414880310bb20024112828d0572136408f80550b2214a41ea845100724bec32b809501860b6c10782f703c217fc16480b8802307240048011002e0104003805f00ee121423f83cf04c1017e658805e80830104008406f86d62792020c445002f072400b800300820f3c0aa4041855e01dc131401789b2072402a80091a3e311401c80950186005c02082a906ee147c087806f00fa3e4432b81c9011a24442649370811b33bc2bf84c7095e03ec87d40419d8e023200bcd1f00120894036808c8023047c515811f1512072423182c909e600e400880170292052c0a68bb109da09148808fe321fe1f6c8e58371081e010454e8278802f3ea47d59261091a46a438f401198e6017a004c0330ce2027433786730222043401680190552008c03581f10142002401b82db195206643e884fb07be0a141518589002d00260508671013a19bc3398111021a0064154802300d607c41d393a1246a112c0b385010d2613cc0a18c7308a2188c01c92831f2215a42f68009002e0d7c11e881510ba0a1c05180910022018a048c06303e2086c048809320ea142c83d409383e216fc2848507023502465158bb1012213b4175401181b6024c5988001098e394c00840a380d607c444980a30462086c04940a38bda07c47e68fc71f8a3f242828252814319c404e866f0ce60444086802d003202d406282bb05be06641d388810a0248d204ec0eb0cde19cc01981110ce201ac195800b017e35fc100408b83d6290403c82c91b6607ac1758707014e1ecc2128713032a0a3c06d9197001e086c56385e881131bd407c407980f215ac2da407f88a64c7a03cc5e501b20612005c0af001501de09a800a80eb04dc005406d8272002a035c1f5001501960f7800a80c723ac47080c080b7074415a89b280a307ac4ac404b814e2dc452087b3032a01fa024c1f103b9011e005800707a6153a019c0470072195c037803300e2019c07c84c3058614c2019c04700de00cc02489cb1456079c3d98bb08093011c0198039009213846dc89e28093011c0198039009213846dc8a448093011c01980390986195c0f385310f6646ea023c04700fa012402582b503ce07fc3d981b312d1012e03e862f039601849a084cf0ca646941618696809301f4023804900ce4d040f8870d0dae012c11282a90202461c0e1404b809205540334049808e0ad403e81e726821ecc3868969030618145a4404791e625dc038800713c60bac61384df00aa272a019c2b5006601bc4e5403380720ad437a84e105d6278a015c3610399009e18c8254804719cc33782a502460a7c96a81c68017008c015800b043a034c0fb802707aa00cc063809d115202842478c9e801700ac019802700461aa400580d307aa07dc01d848f0916327c2fd9024807729ec1bd400b8d52031c013820b011619cc30b848b0076002c0248429013e279417f81ab008d012601980c7004601d403290aa80771aa4245848f01dd00ce01180f08057008c07880c7006602cc8544027818e009c01180f1005642a4019c11900c900ae01981b7004f008c03680f1005608742c880d303ee084401386d9202201944e68c5d0f0a451c64d83f701f100ae01180f10d5200ac069820b01160f7c3378613079a122c05185ed037a019427990aa8057039401181f701e201b401386d9204a40440c7803b00ca083c74b402785da36e40e14025800e11fa011c05b004e008c0158025018a0b7c09888a9100a034c8bb4025804a012c024802b0046009c02d80c711522014069805122ee07942fa4051801608a4081828c809701240158c7300460684013805b06320c3c3118617020e022c098814101a60b6c0c688a8809300ac6398023057609946df81c902da0c4a015c023027d009601182db2429008e01380c700b6008c16d82df01ce0c04258802b004a011c46f861705aa022404582f101a639c2023c00b01963d7c24790ca804b00ac01180e705be0b6c18080c704ee016c005813318e604c40c0886b004a0a5c867895e8057008c073802705be0b6c2588301018e09dc184805b00da011c13984fd187a00ac024813318e604c478f83110052012c1ea83d31c161f042358b5f04fa4dba025c06d037a0a348b780388093) (q (ReplayFast.packedGroup 6 0xc00481f70e9200140bb91750016174433d867d0abe17b40a2806d22a2062c06e8931009207340e580710202021403c8ebe8017000c00481f702ee45d4136861309fe03c43a481e1000a15841bc800b01ba24c42298013002a1bd496383ee802b03d402540138006037407c80f50395002e0f884db06164bb40e480131269000600481e1000a002c0b380151466070c96687b3014e472c0004015801200142ef900d03e600a400b801501f228e4162832d00f21a1c34887dd0c020b3c3a1877113ce089c5ad811d02b1005e1368611054100560148003163e1d2400481e1000a194c96687070e221c4c33180150151002e005801703aa09b4014800903c200140e182e7014d005e001800903c2002c96687070e26037449880150396045400481e1259a1c1c3898015000a194c05488f6802b0b2400280d514623d1a005c00301ba24c4002874901f228cc1968029147201e47ab8df28013000c00a8009044600640c48b1f044a14fc00580050ca6005c01b809f003603e450a8a2b028e125c2738977004622d200dc003002a002411180190312005c04f800503d6006c0e88067092e139c81f401b802a022c00240198b2e001451c808b0201005e00180150012088c29f800b000a194c1128189163e006400d81eb202640b400b802300b6025c24b87ec8037000c00c80150012088c0c48b1f044a14fc00580050ca603e450a8a2b028e125c4bb802300e5006600a80090446062400282b305be0b6c27d801901f248745154019802a00241118189001600140f58fbb205a40bc28387b300cd005e809821b2005005600a81d5002e3cac33781fc802f00540ea826d000a28cc0e18e6505d50056001874900160014329801503a203e40808185059246c4296807f0e29005600187490016001400a8a15147a16d45038df709a237ca00ac00500120bac26f801501aa005c37e82211481005e00280791e8d005600184c100aa2c7a005c0150016000c00b80050ca6070c00c810102ee0bf458f80268033061400280790a5a073408980388017000c00a8009002e00143298db30446165c388810103122c7c05281cc80130024005801781f2005619680048017002c004800f04da184c0ea8005147203e451980791b6e384c37a400f84da07540028a39058a01e421c85788013005400980150646003c005826d0c2e07540048d8511be0a6c11d80170032006c3fe8d930359006e13f8285038a015200cc003034e13f4214815f013205e200bc0690472055c6244009801e002c13681d501e2005c036915111ba002200bc0030ffa083400c802d074a0512004c003001e002c4e680f104da185c0ea81f1000a194c036915100120a944fd824b0cfe146c12b80dd26e2137c08a80828013000c078826d03aa002406e81151e2e3c341098f1c8013014400480c920110056007800b04da075400b8015206207ac00e9069042642cc13b801a803b4a9400dc0872215005613681d503e2072401b8319002a05fc33d84db0251005e13681d501e200548a885ed002e01d40368039003a0aec02692830036033c01f401d807640c200bc0031c8a47640168519041a013400b400f801609b430981d503e2384c11682d301e219ec976800f002b119444e400f801607c4169822d04da184c7098005065a000c0e88701000607441bc85d104be072c1bc85d1096e3e0a005c0030016059c0078b1f000a194c00e802b065a00bc50a8a33140e0e1400a402f88760012015c003163e001432980f9038600344ae401d80062c7c0028653003a03e401382fd201a04042f6820d040e01e48424027858614c4038401d8006002c0b3800f0e922c7c002843b147a3d5c12783ef14720bf4044400f800a28ac02780670592012c44381eb13962e7c17e825304621a42005c003000a002c5af8a2b009e019c4a982c9022a221c071800f139608c417e8b9e80170074002843b0015007600280f9184e240a002ca452686000c00e8b1f000a2f040f58151261d00760018b7704da07540028bc71782114c18240058006009c2ef801d03e209b411686110c26078415092d901ba0de4966870f0e0a25a42698004803b2ec4030801d003e06fc4b4401d804e00a4015801f036200745d8900d041a2f1c24b8207005e088496687071f8e1c4c1a491b0805f40341068bc7040e241c8278a9f006e0afc09083d68057000c0138bb1201a00a41068b77092e041483e40298bbe0a52013c9e303ce46ec5a48003259a1c4401a80dc804b01845e3898113c5000606d832d05921c543ed8c05232e494464d8191051610942f58000801f0cb46a580e30e0e472c8a387130e52494464d8c0506960d3403c8425051e067c06d8213001e1fc42f4401f80062dda009c1bb065a28a2006c1cd0bb2070a005c00301ba03e40df81ca80134204172400781ba000e005800704da185c26c800900aa000c0198319016d001e006800700da0092003c00700161114195400780160f7c006800708fa0e3c23f8ea10006004c05d80c50576091c995800b001207f40628617003e000a009c0130012002c0fe8617000617e400fc0270065004e006800708fa0e3c23f8ea10552000c03d80ff005e17e4225815f04ca026a006c00b00120982005c007001a011c036800b054e1212006c0070026000c0068033007a0c6408680190052) (ReplayFast.packedGroup 4 0x64005800f003a000c03c8005040e07442b58027053617b40b1907e804f000c10381d1039606ec0fc401d801e018200dc0130386003e00d801d001e25a200dc0030032006c00785df000a15ac1908269040e05d415084450086015c8394025892e41ca011c00316c90076005800301ba0454103928701c61c1c5e593430a5a114c502401b8036003e0008591001d006e0098bc08033006400580010b2215ac0124019801601e41648207249e00042c880190d9614b40c24019801601e41648207249e01c200bc0031635004e001801303a2005c2cb800e802f004c00f401580d60002009c00b08a6078a007c079040e0cb4009400b8002003c0054013a4a21a443ee86010d35003e52280f70b2203e451c824f1479002e5198a450016000c50a800100d601e451c82250e12164450384d10e7e28f2005ca45147a000c50a8001140e0e142c88d610f0a451c92880f8801303cc000400581a60006005800501f20cb40048001002628ac136800f03aa0062009c0030016001407c832d142a00240008045140d002e001800900020014005808b03a1002e005800900020014329808b00ce09b40ea8453060a0402005c00500120004329808b08a6125c40381cc80133424001800b163e1d2400481e1000a194c34b91a5259a03e437a83ee8017))) (q (ReplayFast.packedGroup 3 0x42c88f9112b9000e00f80230016001c006800309b602f402a400383d6000c04080168007000c5af401380062c7a008c00316d5001e001800701ba002c0b1800312b20374943870f0e0a0454269845308dd001e000859100160034003870906fa022c4b4400d801e003400080f30201003600180150386074400587090022000400681cd0b2213440f582bd049a234401081cb021e01643c784db06361c442908433259e062c224808f00e10046001839d03860744384800303a2019c0088445092e4432007c013001e070c001801900360c8400781d10ad600142ef8269040e05d41508011088a0094033401b8036) (q (ReplayFast.packedGroup 2 0xbac26f823912be0454943870f0e0a00e40b78b3e801b000c00080f7001e00345d28003000203dc00781010876002a006c003000203dc003c00f178d000e9a1800d0016000c0038bc11f220352003c00d00161304009805509be0bac5e040038006002c00085910e1207ac00386610aa61e3c3888db2800f) (ReplayFast.packedGroup 1 0x20024003800f0202002c001808b1769000e00280018016003c001800101ee00340808011178e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36370 : (runProg 6 (evenMask 217) (s36370,get4 s36370 0) p36370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 46] [57] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h35 h43 h56 h64 h76 h80 h84 h90 h91 h99 h102 h107 h108 h109 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have good : Claims4 f s36370 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4203,(R Z7491 u28 28),(R u1 Z4 1)⟩,⟨Z917,(R (R Z5366 u90 90) u102 102),Z917,Z917⟩,⟨Z1927,Z5988,Z1927,Z1927⟩,⟨(R u57 Z2946 57),(R (R Z6789 u80 80) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z247,(R Z4624 u109 109),Z7630,Z247⟩,⟨Z1126,(R (R Z5562 u109 109) u117 117),Z1126,Z1126⟩,⟨(R Z2186 u108 108),Z6204,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3210 126),Z6899,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4946 u90 90),(R Z7791 u108 108),(R u65 Z421 65)⟩,⟨(R Z1471 u30 30),Z5693,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2456,Z6406,Z2456,Z2456⟩,⟨Z3545,(R Z7073 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R Z699 u80 80),(R Z5231 u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1724,(R Z5821 u109 109),Z1724,Z1724⟩,⟨Z2646,Z6592,Z2646,Z2646⟩,⟨Z3762,Z7292,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4284 u90 90) u109 109),(R Z7526 u28 28),(R u65 Z26 65)⟩,⟨(R u20 Z983 20),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u35 (R u7 Z1995 7) 35),Z6028,(R u35 (R u7 Z1995 7) 35),(R u35 (R u7 Z1995 7) 35)⟩,⟨(R u121 Z2962 121),Z6816,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4662 u56 56) u120 120),(R Z7688 u28 28),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),(R Z5587 u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2250 43),Z6260,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3326,(R (R Z6936 u28 28) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z473,(R Z4987 u117 117),Z7842,Z473⟩,⟨(R u126 Z1546 126),(R (R Z5726 u102 102) u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2506 u80 80) u108 108),Z6448,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3596,(R Z7132 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z725 7),(R Z5262 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1761 u102 102),Z5841,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u20 Z2681 20),Z6678,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3823,Z7337,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4404,Z7564,(R u1 Z43 1)⟩,⟨(R Z1072 u117 117),(R (R (R Z5414 u90 90) u117 117) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2061,Z6084,Z2061,Z2061⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6847 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4704,(R Z7727 u108 108),(R u71 Z329 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5616 u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2348,(R Z6320 u80 80),Z2348,Z2348⟩,⟨Z3378,(R Z6972 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),(R (R Z5018 u56 56) u120 120),(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨(R Z1603 u127 127),(R (R Z5746 u102 102) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2563,(R Z6496 u28 28),Z2563,Z2563⟩,⟨Z3651,(R Z7191 u80 80),Z3651,Z3651⟩⟩,⟨⟨Z811,(R (R (R Z5289 u56 56) u109 109) u120 120),Z811,Z811⟩,⟨(R u35 Z1827 35),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨Z2731,Z6715,Z2731,Z2731⟩,⟨Z3863,(R Z7412 u80 80),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z141,(R Z4516 u102 102),(R Z7596 u28 28),Z141⟩,⟨Z1103,(R Z5528 u117 117),Z1103,Z1103⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6154 u108 108),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u62 Z3191 62),(R Z6879 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4921 u90 90),(R Z7758 u28 28),(R u71 Z361 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5647 u56 56) u117 117) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u43 Z2402 43),Z6360,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3449,(R Z7031 u108 108),Z3449,Z3449⟩⟩,⟨⟨(R Z649 u109 109),(R Z5050 u127 127),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1659,Z5772,Z1659,Z1659⟩,⟨Z2607,(R Z6548 u28 28),Z2607,Z2607⟩,⟨Z3710,(R Z7251 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z864,(R (R Z5310 u56 56) u120 120),Z864,Z864⟩,⟨Z1871,Z5934,Z1871,Z1871⟩,⟨(R (R (R Z2821 u102 102) u117 117) u120 120),Z6751,(R (R (R Z2821 u102 102) u117 117) u120 120),(R (R (R Z2821 u102 102) u117 117) u120 120)⟩,⟨Z3885,(R (R Z7457 u80 80) u108 108),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4240 u117 117),Z7499,(R u1 Z12 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5371 u90 90) u102 102),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1942,Z5996,Z1942,Z1942⟩,⟨(R u121 Z2950 121),Z6795,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z269,(R (R Z4635 u109 109) u117 117),(R Z7639 u108 108),Z269⟩,⟨(R u7 Z1132 7),(R (R Z5569 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2193 43),(R Z6220 u108 108),(R u43 Z2193 43),(R u43 Z2193 43)⟩,⟨(R (R Z3234 u59 59) u64 64),Z6918,(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4968 u102 102),Z7795,(R u65 Z428 65)⟩,⟨Z1487,(R Z5701 u127 127),Z1487,Z1487⟩,⟨Z2463,Z6416,Z2463,Z2463⟩,⟨Z3564,Z7084,Z3564,Z3564⟩⟩,⟨⟨Z703,Z5241,Z703,Z703⟩,⟨Z1734,(R (R Z5827 u109 109) u127 127),Z1734,Z1734⟩,⟨(R Z2662 u99 99),(R Z6614 u108 108),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3778,(R (R Z7297 u28 28) u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z7530 u28 28),(R u65 Z31 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z5399 u90 90) u117 117),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u71 Z2012 71),Z6032,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6823,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4670 u127 127),(R (R Z7693 u28 28) u108 108),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R Z5598 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2259,Z6284,Z2259,Z2259⟩,⟨Z3333,(R Z6941 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z484,Z4992,Z7846,Z484⟩,⟨(R u27 Z1558 27),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2515 57),Z6462,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3615,Z7140,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5267 u102 102) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u43 (R u35 Z1770 35) 43),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u43 (R u35 Z1770 35) 43),(R u43 (R u35 Z1770 35) 43)⟩,⟨Z2695,Z6686,Z2695,Z2695⟩,⟨Z3833,(R Z7366 u108 108),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4412 u56 56) u120 120),Z7575,(R u65 Z63 65)⟩,⟨Z1076,Z5509,Z1076,Z1076⟩,⟨(R (R Z2079 u102 102) u120 120),Z6108,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z3119,(R Z6852 u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4711 u56 56) u117 117) u120 120),(R Z7736 u28 28),(R u71 Z333 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5628 u109 109) u117 117),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u62 Z2358 62),(R (R Z6334 u80 80) u108 108),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3385,Z6986,Z3385,Z3385⟩⟩,⟨⟨Z609,(R (R Z5032 u109 109) u117 117),Z609,Z609⟩,⟨Z1614,(R (R (R (R Z5751 u56 56) u102 102) u120 120) u127 127),Z1614,Z1614⟩,⟨Z2576,Z6514,Z2576,Z2576⟩,⟨Z3666,Z7202,Z3666,Z3666⟩⟩,⟨⟨(R u1 Z828 1),(R Z5294 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1836,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1836,Z1836⟩,⟨Z2740,Z6719,Z2740,Z2740⟩,⟨Z3873,(R Z7420 u80 80),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4539 u102 102) u117 117),Z7603,(R u76 Z182 76)⟩,⟨Z1109,(R Z5535 u102 102),Z1109,Z1109⟩,⟨Z2147,Z6172,Z2147,Z2147⟩,⟨(R u126 Z3198 126),(R Z6886 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4929 u109 109),(R (R Z7763 u28 28) u108 108),(R u71 Z367 71)⟩,⟨(R u27 Z1358 27),(R Z5656 u102 102),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2409,Z6370,Z2409,Z2409⟩,⟨Z3470,Z7048,Z3470,Z3470⟩⟩,⟨⟨Z653,(R (R (R Z5055 u56 56) u120 120) u127 127),Z653,Z653⟩,⟨(R u35 (R u1 Z1672 1) 35),(R Z5778 u127 127),(R u35 (R u1 Z1672 1) 35),(R u35 (R u1 Z1672 1) 35)⟩,⟨Z2612,(R (R Z6555 u28 28) u108 108),Z2612,Z2612⟩,⟨Z3719,Z7260,Z3719,Z3719⟩⟩,⟨⟨(R u20 Z877 20),(R Z5340 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1885,Z5962,Z1885,Z1885⟩,⟨(R Z2848 u56 56),Z6758,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z4084,(R (R Z7464 u80 80) u108 108),Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4248,(R Z7512 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z969 u91 91),(R Z5376 u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1977,Z6012,Z1977,Z1977⟩,⟨(R u121 Z2954 121),(R Z6802 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z290,(R (R (R Z4640 u56 56) u109 109) u120 120),(R Z7649 u28 28),Z290⟩,⟨(R u7 Z1141 7),(R Z5576 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 (R u35 Z2200 35) 43),Z6228,(R u43 (R u35 Z2200 35) 43),(R u43 (R u35 Z2200 35) 43)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6922 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z446,(R (R Z4976 u56 56) u120 120),(R Z7812 u108 108),Z446⟩,⟨Z1497,(R (R Z5709 u102 102) u109 109),Z1497,Z1497⟩,⟨(R Z2480 u64 64),Z6430,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3570,(R Z7097 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z710 7),(R Z5247 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1741,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z1741,Z1741⟩,⟨Z2666,Z6628,Z2666,Z2666⟩,⟨Z3784,(R (R Z7303 u80 80) u108 108),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4311 u90 90) u127 127),Z7537,Z35⟩,⟨Z1041,(R (R Z5404 u90 90) u117 117),Z1041,Z1041⟩,⟨(R u71 Z2023 71),Z6046,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6835 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4682 u56 56) u120 120),(R Z7701 u108 108),(R u71 Z320 71)⟩,⟨Z1177,(R Z5603 u102 102),Z1177,Z1177⟩,⟨Z2308,(R Z6296 u80 80),Z2308,Z2308⟩,⟨Z3352,(R Z6955 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z5004 u102 102) u109 109),Z7852,(R (R Z545 u91 91) u107 107)⟩,⟨(R u27 Z1566 27),(R (R (R Z5735 u56 56) u102 102) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2525 57),Z6476,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3620,Z7164,Z3620,Z3620⟩⟩,⟨⟨Z773,(R Z5273 u117 117),Z773,Z773⟩,⟨(R u35 Z1819 35),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6694 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3840,(R Z7388 u108 108),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4452,Z7586,(R u65 Z67 65)⟩,⟨Z1083,Z5514,Z1083,Z1083⟩,⟨Z2083,Z6124,Z2083,Z2083⟩,⟨Z3124,Z6858,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4720 u117 117) u127 127),(R Z7742 u28 28),(R u7 Z337 7)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5633,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u62 Z2365 62),(R Z6344 u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3413,(R Z6993 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z621,(R Z5038 u117 117),Z621,Z621⟩,⟨Z1637,(R Z5763 u109 109),Z1637,Z1637⟩,⟨Z2585,Z6524,Z2585,Z2585⟩,⟨Z3677,(R Z7217 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z845 65),(R Z5299 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1857,Z5878,Z1857,Z1857⟩,⟨Z2772,Z6729,Z2772,Z2772⟩,⟨Z3877,(R Z7436 u80 80),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4544 u56 56) u102 102) u120 120),Z7622,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,(R (R Z5541 u102 102) u127 127),Z1115,Z1115⟩,⟨Z2161,Z6182,Z2161,Z2161⟩,⟨(R u126 Z3202 126),Z6890,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4933 u117 117),(R Z7767 u28 28),(R u1 Z389 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5667,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2425,(R Z6386 u108 108),Z2425,Z2425⟩,⟨Z3515,Z7056,Z3515,Z3515⟩⟩,⟨⟨Z663,(R (R Z5200 u90 90) u109 109),Z663,Z663⟩,⟨(R u65 Z1692 65),(R Z5784 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u35 Z2623 35),(R Z6562 u28 28),(R u35 Z2623 35),(R u35 Z2623 35)⟩,⟨Z3738,Z7270,Z3738,Z3738⟩⟩,⟨⟨Z897,(R (R Z5348 u90 90) u117 117),Z897,Z897⟩,⟨Z1895,(R Z5972 u80 80),Z1895,Z1895⟩,⟨(R (R Z2874 u117 117) u120 120),Z6762,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R Z4108 u117 117),(R (R Z7479 u80 80) u108 108),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4272 u90 90) u102 102),Z7519,(R u65 Z22 65)⟩,⟨(R u20 Z976 20),(R (R Z5381 u90 90) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u7 Z1987 7),Z6020,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2958 121),(R Z6808 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4647 u109 109) u127 127),(R Z7674 u108 108),(R Z297 u102 102)⟩,⟨(R u7 Z1148 7),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2244 43),Z6244,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3320,(R Z6928 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R Z461 u12 12),Z4981,Z7834,(R Z461 u12 12)⟩,⟨(R u126 Z1535 126),(R (R Z5713 u102 102) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6440,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3579,Z7112,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z719 7),(R Z5257 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1754,(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),Z1754,Z1754⟩,⟨Z2674,Z6672,Z2674,Z2674⟩,⟨Z3803,(R Z7322 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4383,(R Z7557 u108 108),(R u1 Z39 1)⟩,⟨Z1049,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1049,Z1049⟩,⟨Z2045,Z6058,Z2045,Z2045⟩,⟨Z3071,(R Z6843 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z325 71),(R Z4696 u117 117),Z7718,(R u71 Z325 71)⟩,⟨Z1210,(R Z5609 u109 109),Z1210,Z1210⟩,⟨Z2318,(R Z6308 u80 80),Z2318,Z2318⟩,⟨Z3372,Z6965,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5009 u56 56) u102 102) u120 120),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1582,(R (R (R Z5740 u56 56) u102 102) u120 120),Z1582,Z1582⟩,⟨(R u121 Z2547 121),Z6488,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,(R Z7173 u80 80),Z3642,Z3642⟩⟩,⟨⟨(R Z781 u12 12),(R Z5285 u109 109),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u35 Z1823 35),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨Z2722,Z6708,Z2722,Z2722⟩,⟨Z3859,(R (R Z7401 u28 28) u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4464,(R Z7592 u28 28),(R u65 Z71 65)⟩,⟨Z1095,(R (R Z5518 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z6132 u28 28),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6874 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4726 u56 56) u120 120) u127 127),(R Z7747 u28 28),(R u7 Z341 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5642 u127 127),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u126 Z2386 126),Z6352,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,Z7010,Z3443,Z3443⟩⟩,⟨⟨Z631,(R (R Z5044 u56 56) u120 120),Z631,Z631⟩,⟨(R Z1655 u80 80),Z5768,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2598,Z6532,Z2598,Z2598⟩,⟨Z3691,Z7243,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5304 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1866 u99 99) u108 108),Z5902,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u62 Z2789 62),Z6735,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3881,(R Z7442 u80 80),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4579 u56 56) u120 120),Z7626,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,Z5549,Z1121,Z1121⟩,⟨Z2171,Z6192,Z2171,Z2171⟩,⟨(R u126 Z3206 126),Z6895,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4939 u90 90),(R Z7783 u108 108),(R u1 Z404 1)⟩,⟨Z1461,(R (R (R Z5684 u56 56) u109 109) u120 120),Z1461,Z1461⟩,⟨(R (R Z2451 u109 109) u127 127),Z6394,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3524,(R Z7064 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R Z677 u30 30),(R Z5206 u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1712,(R Z5817 u109 109),Z1712,Z1712⟩,⟨(R Z2635 u59 59),Z6580,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3754,Z7284,Z3754,Z3754⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5360 u56 56) u90 90) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z5978,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z2942 57),(R Z6780 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z4116,(R (R Z7485 u80 80) u108 108),Z4116,Z4116⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4214,Z7492,(R u1 Z5 1)⟩,⟨(R u27 (R u20 Z919 20) 27),(R (R Z5367 u90 90) u102 102),(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨Z1928,(R Z5990 u28 28),Z1928,Z1928⟩,⟨(R u57 Z2947 57),(R Z6791 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z265,(R Z4627 u109 109),Z7631,Z265⟩,⟨Z1127,(R (R (R Z5563 u56 56) u109 109) u120 120),Z1127,Z1127⟩,⟨Z2187,Z6212,Z2187,Z2187⟩,⟨Z3231,Z6900,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4949 u56 56) u90 90) u120 120),(R Z7792 u108 108),(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),(R (R Z5695 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2458,Z6408,Z2458,Z2458⟩,⟨Z3548,(R Z7077 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z5232 u56 56) u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1726,(R (R Z5822 u109 109) u127 127),Z1726,Z1726⟩,⟨Z2648,Z6596,Z2648,Z2648⟩,⟨Z3763,(R Z7293 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4288 u90 90),(R (R Z7527 u28 28) u108 108),(R u65 Z27 65)⟩,⟨(R u20 Z986 20),(R (R Z5395 u90 90) u109 109),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u35 (R u7 Z1996 7) 35),Z6029,(R u35 (R u7 Z1996 7) 35),(R u35 (R u7 Z1996 7) 35)⟩,⟨(R u121 Z2963 121),Z6817,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4663 u56 56) u120 120),(R Z7689 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),Z5591,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2253,Z6264,Z2253,Z2253⟩,⟨Z3327,(R Z6937 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4988 u56 56) u120 120),(R Z7843 u108 108),(R u76 Z477 76)⟩,⟨Z1553,(R (R (R Z5728 u102 102) u109 109) u117 117),Z1553,Z1553⟩,⟨Z2507,Z6452,Z2507,Z2507⟩,⟨Z3610,(R (R Z7133 u28 28) u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5264 u102 102) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1762,(R Z5842 u127 127),Z1762,Z1762⟩,⟨(R u20 Z2682 20),Z6680,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3824,(R Z7353 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4406 u117 117),(R Z7568 u28 28),(R u1 Z44 1)⟩,⟨(R Z1073 u117 117),(R (R (R Z5415 u56 56) u90 90) u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2074,Z6092,Z2074,Z2074⟩,⟨Z3106,Z6848,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z330 71),(R Z4706 u127 127),(R Z7728 u108 108),(R u71 Z330 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5625 u109 109),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u62 Z2351 62),(R Z6328 u80 80),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3380,Z6976,Z3380,Z3380⟩⟩,⟨⟨Z599,Z5019,Z599,Z599⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R (R Z5747 u56 56) u102 102) u117 117) u120 120),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2566,Z6500,Z2566,Z2566⟩,⟨Z3656,(R (R Z7192 u28 28) u80 80),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z814 1),(R Z5290 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u35 Z1828 35),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2732,(R Z6716 u80 80),Z2732,Z2732⟩,⟨Z3864,(R (R Z7413 u28 28) u80 80),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4523 u102 102) u109 109),Z7600,(R u20 Z157 20)⟩,⟨Z1105,(R (R Z5529 u56 56) u120 120),Z1105,Z1105⟩,⟨Z2136,Z6162,Z2136,Z2136⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6883,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4924,(R (R Z7759 u28 28) u108 108),(R u71 Z363 71)⟩,⟨(R u27 Z1352 27),(R (R Z5649 u117 117) u127 127),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2404,(R Z6362 u28 28),Z2404,Z2404⟩,⟨Z3451,(R Z7032 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R Z5051 u56 56) u117 117) u120 120),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u35 (R u1 Z1663 1) 35),(R Z5773 u127 127),(R u35 (R u1 Z1663 1) 35),(R u35 (R u1 Z1663 1) 35)⟩,⟨Z2608,(R Z6550 u28 28),Z2608,Z2608⟩,⟨Z3713,(R Z7252 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z869,(R (R (R Z5311 u56 56) u120 120) u127 127),Z869,Z869⟩,⟨Z1876,Z5942,Z1876,Z1876⟩,⟨Z2825,Z6753,Z2825,Z2825⟩,⟨Z3886,(R Z7458 u80 80),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4243 u56 56) u120 120),Z7500,(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5372 u90 90) u102 102) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1945,Z5998,Z1945,Z1945⟩,⟨(R u121 Z2951 121),(R Z6796 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z270,(R (R Z4636 u109 109) u117 117),Z7641,Z270⟩,⟨(R u7 Z1135 7),Z5570,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 (R u35 Z2194 35) 43),Z6222,(R u43 (R u35 Z2194 35) 43),(R u43 (R u35 Z2194 35) 43)⟩,⟨(R u126 Z3302 126),Z6919,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4971 u109 109),Z7796,(R u65 Z431 65)⟩,⟨Z1490,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1490,Z1490⟩,⟨Z2472,Z6418,Z2472,Z2472⟩,⟨Z3566,Z7090,Z3566,Z3566⟩⟩,⟨⟨(R Z704 u80 80),(R Z5243 u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1735,(R (R Z5828 u109 109) u117 117),Z1735,Z1735⟩,⟨(R Z2663 u99 99),Z6620,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3780,(R Z7298 u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4304 u56 56) u90 90) u120 120),Z7534,(R u65 Z32 65)⟩,⟨Z1023,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1023,Z1023⟩,⟨(R u71 Z2013 71),Z6036,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6829 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4671 u127 127),(R Z7694 u28 28),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5600 u102 102) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2296,Z6288,Z2296,Z2296⟩,⟨Z3339,(R (R Z6942 u80 80) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R Z491 u90 90),Z4995,Z7848,(R Z491 u90 90)⟩,⟨(R u27 Z1559 27),(R Z5732 u102 102),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u57 Z2516 57),Z6464,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3616,Z7147,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z749 71),(R Z5269 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u43 (R u35 Z1773 35) 43),(R Z5848 u117 117),(R u43 (R u35 Z1773 35) 43),(R u43 (R u35 Z1773 35) 43)⟩,⟨Z2700,Z6688,Z2700,Z2700⟩,⟨Z3835,Z7367,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4416,(R Z7578 u28 28),(R u65 Z64 65)⟩,⟨Z1077,(R Z5510 u102 102),Z1077,Z1077⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z6112 u80 80),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R Z3120 u108 108),Z6854,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z334,(R (R (R Z4712 u56 56) u117 117) u120 120),(R (R Z7737 u28 28) u108 108),Z334⟩,⟨(R u57 Z1242 57),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2360 62),(R (R Z6336 u80 80) u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3386,(R Z6988 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z615,(R (R (R Z5033 u56 56) u109 109) u120 120),Z615,Z615⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5752 u102 102) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2581,Z6516,Z2581,Z2581⟩,⟨Z3670,Z7204,Z3670,Z3670⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5295 u56 56) u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1838,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1838,Z1838⟩,⟨Z2741,Z6720,Z2741,Z2741⟩,⟨Z3874,(R Z7421 u80 80),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4540 u102 102) u117 117),Z7604,(R u76 Z185 76)⟩,⟨Z1110,(R Z5537 u102 102),Z1110,Z1110⟩,⟨Z2151,(R Z6176 u80 80),Z2151,Z2151⟩,⟨(R u126 Z3199 126),Z6887,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4930,(R (R Z7764 u28 28) u108 108),(R u71 Z370 71)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R Z5660 u56 56) u102 102) u120 120),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨Z2411,Z6378,Z2411,Z2411⟩,⟨Z3471,(R Z7049 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z654,(R Z5195 u90 90),Z654,Z654⟩,⟨(R u35 (R u1 Z1674 1) 35),(R (R Z5780 u56 56) u120 120),(R u35 (R u1 Z1674 1) 35),(R u35 (R u1 Z1674 1) 35)⟩,⟨Z2613,(R (R Z6556 u28 28) u108 108),Z2613,Z2613⟩,⟨Z3733,(R Z7261 u108 108),Z3733,Z3733⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z5344 u90 90) u109 109),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1888,Z5964,Z1888,Z1888⟩,⟨(R Z2850 u56 56),Z6759,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R Z4092 u109 109),(R Z7466 u80 80),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4251 u127 127),Z7513,(R u65 Z19 65)⟩,⟨(R u20 Z971 20),(R (R Z5378 u90 90) u117 117),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u7 Z1981 7),(R Z6014 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z6804,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z294,(R Z4642 u109 109),(R Z7656 u108 108),Z294⟩,⟨(R u7 Z1143 7),(R Z5577 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 (R u35 Z2207 35) 43),Z6232,(R u43 (R u35 Z2207 35) 43),(R u43 (R u35 Z2207 35) 43)⟩,⟨Z3317,Z6923,Z3317,Z3317⟩⟩,⟨⟨Z450,(R Z4978 u127 127),(R Z7813 u108 108),Z450⟩,⟨Z1498,(R Z5710 u102 102),Z1498,Z1498⟩,⟨Z2482,Z6432,Z2482,Z2482⟩,⟨Z3572,Z7102,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z713 7),(R Z5250 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,(R (R Z5833 u109 109) u117 117),Z1746,Z1746⟩,⟨Z2668,Z6656,Z2668,Z2668⟩,⟨Z3787,Z7308,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4312 u90 90) u127 127),Z7540,(R u1 Z36 1)⟩,⟨Z1044,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1044,Z1044⟩,⟨(R Z2024 u99 99),Z6048,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6837,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4683 u56 56) u120 120),Z7703,(R u71 Z321 71)⟩,⟨Z1182,(R (R Z5604 u102 102) u117 117),Z1182,Z1182⟩,⟨Z2310,(R Z6300 u80 80),Z2310,Z2310⟩,⟨Z3353,Z6957,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z574 76),(R Z5005 u102 102),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1568,(R Z5736 u102 102),Z1568,Z1568⟩,⟨(R u121 Z2535 121),(R Z6480 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3632,Z7165,Z3632,Z3632⟩⟩,⟨⟨Z774,(R (R Z5274 u56 56) u120 120),Z774,Z774⟩,⟨(R u35 Z1820 35),(R Z5852 u127 127),(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R Z2716 u84 84),(R Z6700 u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3841,(R Z7392 u108 108),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4458 u56 56) u120 120),(R Z7588 u28 28),(R u65 Z68 65)⟩,⟨Z1086,Z5515,Z1086,Z1086⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6126,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6859 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4722 u56 56) u120 120),(R Z7743 u28 28),(R u7 Z338 7)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z5635 u56 56) u120 120),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u62 Z2367 62),(R Z6348 u80 80),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3415,(R Z6995 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z623,(R (R Z5039 u56 56) u120 120),Z623,Z623⟩,⟨Z1650,(R (R Z5764 u109 109) u117 117),Z1650,Z1650⟩,⟨Z2586,Z6526,Z2586,Z2586⟩,⟨Z3679,Z7218,Z3679,Z3679⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5300 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1860,Z5886,Z1860,Z1860⟩,⟨(R u62 Z2777 62),Z6732,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3878,(R Z7439 u80 80),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4566,(R Z7623 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,Z5544,Z1116,Z1116⟩,⟨Z2162,Z6184,Z2162,Z2162⟩,⟨(R u126 Z3203 126),(R Z6891 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4934 u56 56) u120 120),(R Z7768 u28 28),(R u1 Z392 1)⟩,⟨Z1447,(R (R Z5669 u56 56) u120 120),Z1447,Z1447⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6389,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3517,(R Z7058 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z665,(R Z5201 u90 90),Z665,Z665⟩,⟨(R u65 Z1694 65),(R (R Z5785 u117 117) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u35 Z2625 35),(R Z6566 u28 28),(R u35 Z2625 35),(R u35 Z2625 35)⟩,⟨Z3739,(R Z7279 u108 108),Z3739,Z3739⟩⟩,⟨⟨Z909,(R (R (R Z5349 u56 56) u90 90) u120 120),Z909,Z909⟩,⟨Z1897,Z5974,Z1897,Z1897⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6764 u80 80),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R (R Z4110 u56 56) u120 120),(R Z7481 u80 80),(R (R Z4110 u56 56) u120 120),(R (R Z4110 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4274 u90 90),Z7520,(R u65 Z23 65)⟩,⟨(R u20 Z977 20),(R (R Z5390 u90 90) u109 109),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u35 (R u7 Z1990 7) 35),Z6022,(R u35 (R u7 Z1990 7) 35),(R u35 (R u7 Z1990 7) 35)⟩,⟨(R u121 Z2959 121),Z6809,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4648 u109 109) u127 127),(R Z7678 u108 108),(R Z298 u102 102)⟩,⟨(R u7 Z1149 7),(R Z5582 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2245 43),Z6248,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3321,Z6931,Z3321,Z3321⟩⟩,⟨⟨(R Z462 u12 12),(R Z4983 u109 109),(R Z7837 u108 108),(R Z462 u12 12)⟩,⟨(R u126 Z1536 126),(R (R (R Z5714 u56 56) u102 102) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6442,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3589,Z7123,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z720 7),(R Z5258 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,(R (R Z5837 u109 109) u127 127),Z1758,Z1758⟩,⟨(R u20 Z2675 20),(R Z6673 u108 108),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3806,Z7329,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4390 u109 109),Z7558,(R u1 Z40 1)⟩,⟨Z1051,(R (R Z5411 u90 90) u127 127),Z1051,Z1051⟩,⟨Z2052,Z6060,Z2052,Z2052⟩,⟨(R (R Z3092 u59 59) u64 64),(R (R Z6844 u28 28) u108 108),(R (R Z3092 u59 59) u64 64),(R (R Z3092 u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4698 u56 56) u120 120),(R Z7723 u108 108),(R u71 Z326 71)⟩,⟨Z1222,Z5610,Z1222,Z1222⟩,⟨Z2319,(R (R Z6310 u28 28) u80 80),Z2319,Z2319⟩,⟨Z3373,(R Z6967 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),(R (R Z5011 u102 102) u127 127),(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨(R Z1600 u91 91),(R Z5741 u102 102),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 Z2548 121),Z6490,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,Z7175,Z3644,Z3644⟩⟩,⟨⟨Z782,(R Z5286 u109 109),Z782,Z782⟩,⟨(R u35 Z1824 35),(R Z5858 u117 117),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2723,Z6710,Z2723,Z2723⟩,⟨Z3860,(R Z7402 u80 80),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4467 u127 127),(R (R Z7593 u28 28) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1097 u30 30),(R Z5520 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 (R u43 Z2099 43) 57),Z6136,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6875,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4727 u56 56) u120 120) u127 127),(R Z7754 u28 28),(R u7 Z342 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5643 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2390 126),Z6356,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3445,(R Z7012 u108 108),Z3445,Z3445⟩⟩,⟨⟨Z637,(R Z5046 u127 127),Z637,Z637⟩,⟨(R Z1656 u80 80),Z5769,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2599,(R Z6533 u28 28),Z2599,Z2599⟩,⟨Z3692,(R Z7244 u108 108),Z3692,Z3692⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1867 u99 99),Z5906,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u62 Z2790 62),Z6737,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3882,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4580 u56 56) u120 120),(R Z7627 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1123,(R Z5550 u127 127),Z1123,Z1123⟩,⟨Z2180,(R Z6194 u28 28),Z2180,Z2180⟩,⟨(R u126 Z3207 126),Z6896,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4941 u90 90) u102 102),Z7786,(R u1 Z405 1)⟩,⟨Z1464,(R Z5689 u117 117),Z1464,Z1464⟩,⟨(R (R Z2452 u107 107) u127 127),Z6398,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3528,(R Z7068 u80 80),Z3528,Z3528⟩⟩,⟨⟨Z683,(R (R Z5207 u90 90) u127 127),Z683,Z683⟩,⟨Z1718,(R Z5818 u109 109),Z1718,Z1718⟩,⟨Z2640,Z6584,Z2640,Z2640⟩,⟨Z3756,Z7285,Z3756,Z3756⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5361 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5980,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2943 57),(R Z6782 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4119 u127 127),(R Z7486 u80 80),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4236,Z7496,(R u1 Z6 1)⟩,⟨(R u27 (R u20 Z922 20) 27),(R (R (R Z5369 u90 90) u102 102) u117 117),(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨Z1931,(R Z5992 u28 28),Z1931,Z1931⟩,⟨(R (R u57 Z2948 57) u59 59),Z6793,(R (R u57 Z2948 57) u59 59),(R (R u57 Z2948 57) u59 59)⟩⟩,⟨⟨Z267,(R Z4630 u109 109),Z7632,Z267⟩,⟨Z1128,(R (R Z5565 u109 109) u127 127),Z1128,Z1128⟩,⟨(R Z2188 u108 108),Z6216,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3232 u59 59) u64 64),Z6901,(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4951 u90 90) u127 127),(R Z7793 u108 108),(R u65 Z424 65)⟩,⟨Z1475,Z5696,Z1475,Z1475⟩,⟨Z2459,(R Z6410 u28 28),Z2459,Z2459⟩,⟨Z3550,(R (R Z7078 u80 80) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R Z701 u80 80),(R Z5234 u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1729,(R (R Z5824 u109 109) u117 117),Z1729,Z1729⟩,⟨(R Z2660 u99 99),Z6600,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3775,(R Z7294 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4296 u90 90),(R Z7528 u28 28),(R u65 Z28 65)⟩,⟨(R u20 Z989 20),(R (R (R Z5396 u90 90) u109 109) u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1997 7),Z6030,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2964 121),Z6818,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4664 u56 56) u120 120),(R Z7691 u28 28),(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),(R (R Z5595 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2254,Z6272,Z2254,Z2254⟩,⟨Z3328,(R Z6938 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z479 76),(R Z4990 u127 127),(R Z7844 u108 108),(R u76 Z479 76)⟩,⟨(R u27 Z1554 27),(R (R (R (R Z5729 u56 56) u102 102) u109 109) u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2509 57),(R Z6456 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,(R Z7134 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5265 u56 56) u102 102) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1763 u102 102),(R (R Z5844 u56 56) u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u20 Z2686 20),Z6682,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3825,(R Z7357 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4408 u117 117),Z7569,(R u1 Z45 1)⟩,⟨(R Z1074 u117 117),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z2077 u102 102) u120 120),Z6100,(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨Z3115,Z6850,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z331 71),(R Z4707 u127 127),(R Z7733 u28 28),(R u71 Z331 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5626 u109 109),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2354 62),(R Z6330 u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3382,(R Z6978 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z605,(R Z5029 u109 109),Z605,Z605⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5748 u102 102) u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2570,Z6502,Z2570,Z2570⟩,⟨Z3663,(R (R Z7198 u80 80) u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5291 u109 109) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1830,(R (R Z5866 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2735,Z6717,Z2735,Z2735⟩,⟨Z3866,(R Z7418 u80 80),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4524 u102 102) u109 109),(R Z7601 u108 108),(R u20 Z160 20)⟩,⟨Z1106,(R Z5531 u127 127),Z1106,Z1106⟩,⟨Z2141,Z6164,Z2141,Z2141⟩,⟨(R u126 Z3195 126),Z6884,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4926 u102 102),(R Z7761 u28 28),(R u71 Z364 71)⟩,⟨(R u27 Z1353 27),(R (R Z5650 u56 56) u120 120),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u43 Z2406 43),(R Z6363 u28 28),(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3458,Z7036,Z3458,Z3458⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z5053 u117 117) u127 127),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u1 Z1666 1),(R (R Z5776 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2610,(R Z6552 u28 28),Z2610,Z2610⟩,⟨Z3715,(R Z7254 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z873,(R (R Z5336 u90 90) u117 117),Z873,Z873⟩,⟨Z1877,Z5950,Z1877,Z1877⟩,⟨Z2836,(R Z6754 u28 28),Z2836,Z2836⟩,⟨(R Z4060 u90 90),(R Z7459 u80 80),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4244 u56 56) u120 120),(R Z7508 u108 108),(R u1 Z16 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5374 u90 90) u109 109),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1948,Z6000,Z1948,Z1948⟩,⟨(R u121 Z2952 121),Z6797,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z271,(R (R (R Z4638 u56 56) u109 109) u120 120),(R Z7643 u28 28),Z271⟩,⟨(R u7 Z1137 7),(R Z5571 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2196 43),Z6224,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u126 Z3303 126),Z6920,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z436,Z4973,(R Z7808 u108 108),Z436⟩,⟨Z1495,(R (R Z5705 u56 56) u120 120),Z1495,Z1495⟩,⟨(R Z2475 u64 64),Z6420,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3568,Z7093,Z3568,Z3568⟩⟩,⟨⟨Z705,(R (R Z5244 u56 56) u120 120),Z705,Z705⟩,⟨Z1736,(R (R (R Z5829 u56 56) u109 109) u120 120),Z1736,Z1736⟩,⟨(R Z2664 u99 99),Z6622,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3782,(R Z7301 u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4306 u90 90),(R Z7535 u108 108),(R u65 Z33 65)⟩,⟨Z1032,(R Z5401 u90 90),Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z6040,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6830,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4672 u127 127),(R Z7695 u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z5601 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2299,Z6292,Z2299,Z2299⟩,⟨Z3341,(R Z6944 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z493,(R (R Z4999 u56 56) u120 120),(R Z7849 u108 108),Z493⟩,⟨(R u27 Z1560 27),(R Z5733 u102 102),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2518 57),Z6470,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3617,(R Z7148 u108 108),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z751 71),Z5271,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u35 (R Z1788 u3 3) 35),(R (R Z5849 u117 117) u127 127),(R u35 (R Z1788 u3 3) 35),(R u35 (R Z1788 u3 3) 35)⟩,⟨Z2706,(R Z6690 u108 108),Z2706,Z2706⟩,⟨Z3837,Z7383,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4420 u127 127),Z7579,(R u65 Z65 65)⟩,⟨Z1079,Z5511,Z1079,Z1079⟩,⟨(R Z2081 u120 120),Z6114,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3121 u108 108),Z6855,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4714 u117 117),(R Z7738 u28 28),(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),(R (R Z5631 u109 109) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2362 62),(R Z6338 u80 80),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3388,Z6990,Z3388,Z3388⟩⟩,⟨⟨Z618,(R (R Z5035 u109 109) u127 127),Z618,Z618⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5761 u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2582,(R Z6518 u108 108),Z2582,Z2582⟩,⟨Z3672,(R Z7205 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z840 65),Z5296,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1844,(R (R Z5871 u117 117) u127 127),Z1844,Z1844⟩,⟨Z2744,Z6722,Z2744,Z2744⟩,⟨Z3875,(R Z7422 u80 80),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4542 u56 56) u102 102) u120 120),Z7607,(R Z190 u84 84)⟩,⟨Z1112,(R (R Z5538 u102 102) u117 117),Z1112,Z1112⟩,⟨Z2157,Z6178,Z2157,Z2157⟩,⟨(R u126 Z3200 126),Z6888,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z386 u80 80),Z4931,(R (R Z7765 u28 28) u108 108),(R Z386 u80 80)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R Z5661 u102 102),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨(R u43 Z2413 43),Z6380,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3472,Z7054,Z3472,Z3472⟩⟩,⟨⟨Z656,(R (R Z5197 u90 90) u102 102),Z656,Z656⟩,⟨(R u1 Z1677 1),(R Z5782 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u35 Z2619 35),(R Z6558 u28 28),(R u35 Z2619 35),(R u35 Z2619 35)⟩,⟨Z3735,Z7262,Z3735,Z3735⟩⟩,⟨⟨Z881,(R Z5346 u90 90),Z881,Z881⟩,⟨Z1893,Z5968,Z1893,Z1893⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6760 u108 108),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z4100,(R (R Z7475 u80 80) u108 108),Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4252 u127 127),Z7517,(R u65 Z20 65)⟩,⟨(R u20 Z973 20),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u35 (R u7 Z1984 7) 35),(R Z6016 u108 108),(R u35 (R u7 Z1984 7) 35),(R u35 (R u7 Z1984 7) 35)⟩,⟨(R u121 Z2956 121),Z6806,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4644 u109 109),Z7659,(R Z295 u102 102)⟩,⟨(R u7 Z1145 7),(R (R Z5578 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u43 Z2212 43) u59 59),(R Z6236 u80 80),(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨Z3318,Z6926,Z3318,Z3318⟩⟩,⟨⟨Z459,Z4979,Z7817,Z459⟩,⟨Z1499,(R Z5711 u102 102),Z1499,Z1499⟩,⟨Z2488,(R Z6434 u108 108),Z2488,Z2488⟩,⟨Z3574,(R Z7103 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z714 7),(R Z5254 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1752,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1752,Z1752⟩,⟨Z2669,(R Z6660 u108 108),Z2669,Z2669⟩,⟨Z3789,Z7309,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4372,Z7541,(R u1 Z37 1)⟩,⟨Z1046,(R Z5406 u90 90),Z1046,Z1046⟩,⟨Z2030,Z6052,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6839 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4684 u56 56) u120 120),(R Z7708 u108 108),(R u71 Z322 71)⟩,⟨(R u20 Z1193 20),(R (R (R Z5605 u56 56) u102 102) u120 120),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2313,(R Z6304 u80 80),Z2313,Z2313⟩,⟨Z3355,Z6960,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z575 76),(R Z5006 u102 102),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1577,(R (R Z5737 u102 102) u127 127),Z1577,Z1577⟩,⟨(R u121 Z2541 121),Z6482,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,Z7166,Z3635,Z3635⟩⟩,⟨⟨(R Z779 u12 12),Z5275,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u35 Z1821 35),(R (R Z5854 u56 56) u120 120),(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6702,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3854,(R Z7398 u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4459 u56 56) u120 120),(R Z7589 u28 28),(R u65 Z69 65)⟩,⟨Z1088,Z5516,Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z6128,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6861,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4723 u56 56) u120 120),(R (R Z7744 u28 28) u108 108),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),(R Z5637 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2368 62),Z6350,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3417,(R Z6996 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z625,Z5042,Z625,Z625⟩,⟨(R Z1653 u80 80),(R (R (R Z5765 u56 56) u109 109) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2589,Z6528,Z2589,Z2589⟩,⟨Z3689,Z7222,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z849 65),Z5301,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1863,Z5890,Z1863,Z1863⟩,⟨(R u62 Z2780 62),(R Z6733 u80 80),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3879,(R (R Z7440 u80 80) u108 108),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4570,Z7624,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R Z5547 u117 117),Z1118,Z1118⟩,⟨Z2167,Z6188,Z2167,Z2167⟩,⟨(R u126 Z3204 126),Z6892,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4935,Z7771,(R u1 Z396 1)⟩,⟨Z1458,Z5670,Z1458,Z1458⟩,⟨(R (R Z2449 u107 107) u109 109),Z6390,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3519,Z7059,Z3519,Z3519⟩⟩,⟨⟨Z667,(R (R Z5204 u90 90) u117 117),Z667,Z667⟩,⟨(R u65 Z1695 65),(R (R Z5786 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u35 Z2629 35),(R Z6568 u28 28),(R u35 Z2629 35),(R u35 Z2629 35)⟩,⟨Z3741,Z7281,Z3741,Z3741⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5351 u90 90) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1919 u102 102) u109 109),Z5976,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6770,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨(R (R Z4111 u56 56) u120 120),(R (R Z7483 u80 80) u108 108),(R (R Z4111 u56 56) u120 120),(R (R Z4111 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4276 u90 90),Z7521,(R u65 Z24 65)⟩,⟨(R u20 Z980 20),(R (R Z5391 u90 90) u109 109),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u7 Z1992 7),Z6024,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),Z6812,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4658 u117 117),(R Z7683 u108 108),(R u7 Z302 7)⟩,⟨(R u71 Z1158 71),(R (R Z5583 u117 117) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2247 43),Z6252,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3323,(R Z6932 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z467 76),Z4984,(R Z7839 u108 108),(R u76 Z467 76)⟩,⟨(R u126 Z1541 126),(R Z5715 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2504 u80 80),Z6444,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3591,Z7126,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5260 u102 102) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1759 u102 102),(R Z5839 u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u20 Z2676 20),(R Z6674 u108 108),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3808,Z7332,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4392 u109 109),Z7559,(R u1 Z41 1)⟩,⟨Z1054,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1054,Z1054⟩,⟨(R Z2053 u56 56),Z6068,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R Z3093 u28 28) u59 59) u64 64),(R Z6845 u28 28),(R (R (R Z3093 u28 28) u59 59) u64 64),(R (R (R Z3093 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4699 u56 56) u120 120),Z7724,(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),Z5611,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2320,(R (R Z6312 u28 28) u80 80),Z2320,Z2320⟩,⟨Z3375,Z6969,Z3375,Z3375⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),Z5014,(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5742 u102 102) u127 127),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2556 u117 117),Z6492,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3645,(R Z7178 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R Z783 u12 12),(R Z5287 u109 109),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u35 Z1825 35),(R (R Z5859 u117 117) u127 127),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2725,Z6712,Z2725,Z2725⟩,⟨Z3861,(R Z7403 u80 80),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4486,(R Z7594 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5524 u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2117 121),Z6148,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3181 62),Z6876,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4728 u56 56) u120 120) u127 127),(R (R Z7755 u28 28) u108 108),(R u7 Z343 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5644 u56 56) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2393 126),Z6357,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3446,Z7014,Z3446,Z3446⟩⟩,⟨⟨Z646,(R Z5047 u117 117),Z646,Z646⟩,⟨(R Z1657 u80 80),(R Z5770 u117 117),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2602,(R Z6536 u28 28),Z2602,Z2602⟩,⟨Z3696,Z7245,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z856 65),(R Z5308 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5918,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u62 Z2792 62),Z6743,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3883,(R (R Z7450 u28 28) u80 80),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4582,(R Z7628 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1124,(R Z5559 u109 109),Z1124,Z1124⟩,⟨(R Z2183 u108 108),(R Z6196 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3208 126),(R Z6897 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4942 u90 90),(R Z7787 u108 108),(R u65 Z415 65)⟩,⟨(R Z1469 u30 30),(R (R Z5690 u56 56) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6400,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3531,(R Z7070 u80 80),Z3531,Z3531⟩⟩,⟨⟨Z685,Z5222,Z685,Z685⟩,⟨Z1720,(R (R Z5819 u109 109) u117 117),Z1720,Z1720⟩,⟨Z2643,(R Z6586 u108 108),Z2643,Z2643⟩,⟨Z3759,(R Z7288 u108 108),Z3759,Z3759⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5363 u90 90) u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1925,Z5984,Z1925,Z1925⟩,⟨(R u57 Z2944 57),(R Z6785 u80 80),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4120 u127 127),(R Z7488 u80 80),(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4239 u117 117),(R Z7497 u108 108),(R u1 Z7 1)⟩,⟨(R u27 (R u20 Z926 20) 27),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1937,Z5994,Z1937,Z1937⟩,⟨(R u121 Z2949 121),Z6794,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z268,(R Z4632 u109 109),Z7634,Z268⟩,⟨Z1129,(R Z5568 u117 117),Z1129,Z1129⟩,⟨(R u43 (R u35 Z2191 35) 43),(R Z6218 u108 108),(R u43 (R u35 Z2191 35) 43),(R u43 (R u35 Z2191 35) 43)⟩,⟨(R (R Z3233 u59 59) u64 64),(R Z6913 u108 108),(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4966,Z7794,(R u65 Z427 65)⟩,⟨Z1484,(R (R Z5699 u56 56) u120 120),Z1484,Z1484⟩,⟨Z2461,(R Z6412 u28 28),Z2461,Z2461⟩,⟨Z3563,Z7082,Z3563,Z3563⟩⟩,⟨⟨(R Z702 u80 80),(R Z5236 u102 102),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1732,(R (R (R Z5825 u56 56) u109 109) u120 120),Z1732,Z1732⟩,⟨Z2661,Z6610,Z2661,Z2661⟩,⟨Z3776,(R Z7295 u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4302 u56 56) u90 90) u120 120),(R Z7529 u28 28),(R u65 Z29 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5397 u90 90),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u71 Z2007 71),Z6031,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2965,Z6820,Z2965,Z2965⟩⟩,⟨⟨(R u7 Z309 7),Z4667,(R Z7692 u28 28),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),(R Z5597 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2256,Z6276,Z2256,Z2256⟩,⟨Z3331,(R Z6940 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z481 76),(R Z4991 u102 102),(R Z7845 u108 108),(R u76 Z481 76)⟩,⟨Z1557,(R (R Z5730 u102 102) u109 109),Z1557,Z1557⟩,⟨(R u57 Z2512 57),Z6460,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3614,(R Z7136 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z746 71),(R Z5266 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1764 u102 102),(R Z5846 u127 127),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2694,Z6684,Z2694,Z2694⟩,⟨Z3830,(R Z7359 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4411 u56 56) u120 120),Z7572,(R u65 Z62 65)⟩,⟨(R Z1075 u117 117),(R (R Z5417 u90 90) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2078 u102 102),Z6104,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R Z3118 u108 108),Z6851,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4708 u127 127),(R Z7735 u28 28),(R u71 Z332 71)⟩,⟨Z1235,(R Z5627 u109 109),Z1235,Z1235⟩,⟨(R u62 Z2356 62),(R Z6332 u80 80),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3384,Z6980,Z3384,Z3384⟩⟩,⟨⟨Z606,(R Z5031 u109 109),Z606,Z606⟩,⟨Z1606,(R (R (R Z5750 u56 56) u102 102) u120 120),Z1606,Z1606⟩,⟨Z2573,Z6512,Z2573,Z2573⟩,⟨Z3665,(R Z7200 u80 80),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z823 1),Z5292,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1833,Z1833⟩,⟨Z2738,Z6718,Z2738,Z2738⟩,⟨Z3868,(R (R Z7419 u80 80) u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z4528 u102 102),Z7602,(R (R Z163 u3 3) u12 12)⟩,⟨Z1108,(R (R Z5534 u102 102) u109 109),Z1108,Z1108⟩,⟨Z2145,Z6168,Z2145,Z2145⟩,⟨(R u126 Z3197 126),Z6885,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4927,(R Z7762 u28 28),(R u71 Z366 71)⟩,⟨(R u27 Z1355 27),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R u43 Z2407 43),Z6368,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3469,Z7037,Z3469,Z3469⟩⟩,⟨⟨Z652,(R (R Z5054 u56 56) u120 120),Z652,Z652⟩,⟨(R u1 Z1668 1),Z5777,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2611,(R (R Z6554 u28 28) u108 108),Z2611,Z2611⟩,⟨Z3716,(R Z7256 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u20 Z875 20),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1879,Z5956,Z1879,Z1879⟩,⟨Z2839,Z6755,Z2839,Z2839⟩,⟨(R Z4080 u102 102),(R Z7463 u80 80),(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4246,Z7510,(R u1 Z17 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5375 u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1950,Z6008,Z1950,Z1950⟩,⟨(R u121 Z2953 121),Z6798,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z287,(R (R (R Z4639 u56 56) u109 109) u120 120),(R Z7647 u28 28),Z287⟩,⟨(R u7 Z1139 7),(R (R Z5574 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 (R u35 Z2198 35) 43),Z6226,(R u43 (R u35 Z2198 35) 43),(R u43 (R u35 Z2198 35) 43)⟩,⟨(R u126 Z3306 126),Z6921,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z440,(R Z4975 u117 117),Z7810,Z440⟩,⟨Z1496,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1496,Z1496⟩,⟨(R Z2477 u64 64),Z6428,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3569,Z7096,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z707 7),(R Z5246 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1740,(R (R Z5831 u109 109) u127 127),Z1740,Z1740⟩,⟨(R Z2665 u99 99),Z6624,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3783,(R Z7302 u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4308 u90 90),Z7536,(R u65 Z34 65)⟩,⟨Z1038,(R (R Z5402 u90 90) u127 127),Z1038,Z1038⟩,⟨(R u71 Z2019 71),(R Z6044 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6831,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4676,(R Z7696 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R Z5602 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2304,(R Z6294 u80 80),Z2304,Z2304⟩,⟨Z3351,Z6953,Z3351,Z3351⟩⟩,⟨⟨(R u43 (R u27 Z512 27) 43),(R Z5002 u102 102),(R Z7851 u108 108),(R u43 (R u27 Z512 27) 43)⟩,⟨Z1563,(R (R Z5734 u102 102) u117 117),Z1563,Z1563⟩,⟨(R u57 Z2524 57),Z6472,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3619,(R Z7163 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R Z754 u80 80),Z5272,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1818,(R (R Z5850 u56 56) u120 120),Z1818,Z1818⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6692 u108 108),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3839,(R Z7384 u108 108),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4440 u109 109),(R Z7584 u108 108),(R u65 Z66 65)⟩,⟨Z1082,(R Z5513 u109 109),Z1082,Z1082⟩,⟨(R (R Z2082 u102 102) u120 120),Z6120,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R Z3123 u108 108),Z6857,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4716 u117 117),(R Z7740 u28 28),(R u7 Z336 7)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5632,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u62 Z2364 62),(R Z6340 u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3390,(R Z6992 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z620,Z5036,Z620,Z620⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5762 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2584,(R Z6520 u108 108),Z2584,Z2584⟩,⟨Z3675,Z7216,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z843 65),(R Z5297 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1856,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1856,Z1856⟩,⟨Z2745,Z6725,Z2745,Z2745⟩,⟨Z3876,(R Z7428 u80 80),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4543 u56 56) u102 102) u120 120),Z7621,Z194⟩,⟨Z1114,(R (R (R Z5539 u56 56) u102 102) u120 120),Z1114,Z1114⟩,⟨Z2159,Z6180,Z2159,Z2159⟩,⟨(R u126 Z3201 126),Z6889,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z387,Z4932,(R Z7766 u28 28),Z387⟩,⟨(R u76 Z1439 76),Z5665,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2417,Z6384,Z2417,Z2417⟩,⟨Z3512,Z7055,Z3512,Z3512⟩⟩,⟨⟨Z657,(R Z5198 u90 90),Z657,Z657⟩,⟨(R u1 Z1678 1),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2620,(R Z6560 u28 28),Z2620,Z2620⟩,⟨Z3737,Z7263,Z3737,Z3737⟩⟩,⟨⟨Z882,(R Z5347 u90 90),Z882,Z882⟩,⟨Z1894,(R Z5970 u80 80),Z1894,Z1894⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6761,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z4104,(R Z7476 u80 80),Z4104,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4264 u90 90),(R Z7518 u108 108),(R u65 Z21 65)⟩,⟨(R u20 Z974 20),(R Z5380 u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u7 Z1986 7),Z6018,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),Z6807,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4646 u109 109) u127 127),Z7661,(R Z296 u102 102)⟩,⟨(R u7 Z1146 7),(R Z5580 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2243 43),Z6240,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3319,Z6927,Z3319,Z3319⟩⟩,⟨⟨Z460,(R Z4980 u102 102),(R Z7833 u108 108),Z460⟩,⟨(R u126 Z1530 126),(R Z5712 u102 102),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2501 u108 108),(R Z6436 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3575,Z7105,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5255 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1753,(R (R (R Z5835 u56 56) u109 109) u120 120),Z1753,Z1753⟩,⟨(R u20 Z2670 20),Z6664,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3801,Z7320,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4375,Z7544,(R u1 Z38 1)⟩,⟨Z1047,(R (R Z5407 u90 90) u127 127),Z1047,Z1047⟩,⟨Z2041,Z6056,Z2041,Z2041⟩,⟨(R u121 Z3046 121),(R Z6840 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4686,Z7710,(R u71 Z324 71)⟩,⟨(R Z1206 u56 56),(R (R Z5607 u102 102) u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2316,(R Z6306 u80 80),Z2316,Z2316⟩,⟨Z3359,(R Z6961 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5008 u102 102) u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1581,(R (R Z5739 u102 102) u117 117),Z1581,Z1581⟩,⟨(R u121 Z2542 121),Z6484,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3641,Z7172,Z3641,Z3641⟩⟩,⟨⟨(R Z780 u12 12),(R Z5276 u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u35 Z1822 35),(R Z5856 u127 127),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6704,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3858,(R Z7400 u80 80),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4460 u56 56) u120 120),(R Z7591 u28 28),(R u65 Z70 65)⟩,⟨Z1089,(R Z5517 u117 117),Z1089,Z1089⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6130 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6872,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4724 u56 56) u120 120),(R Z7745 u28 28),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),(R (R Z5640 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2370,Z6351,Z2370,Z2370⟩,⟨Z3441,(R Z6998 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z628,(R Z5043 u117 117),Z628,Z628⟩,⟨Z1654,(R (R Z5767 u109 109) u127 127),Z1654,Z1654⟩,⟨Z2596,Z6530,Z2596,Z2596⟩,⟨Z3690,(R Z7238 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z851 65),(R Z5302 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5898,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u62 Z2781 62),Z6734,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3880,(R Z7441 u80 80),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4578 u56 56) u120 120),Z7625,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R (R Z5548 u56 56) u120 120),Z1119,Z1119⟩,⟨Z2169,Z6190,Z2169,Z2169⟩,⟨(R u126 Z3205 126),Z6893,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4936 u127 127),(R Z7772 u108 108),(R u1 Z398 1)⟩,⟨Z1459,(R Z5680 u109 109),Z1459,Z1459⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6392,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3521,Z7063,Z3521,Z3521⟩⟩,⟨⟨(R Z676 u30 30),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1703 65),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u35 Z2632 35),Z6572,(R u35 Z2632 35),(R u35 Z2632 35)⟩,⟨Z3742,(R Z7283 u108 108),Z3742,Z3742⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5356 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z5977,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6779 u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R (R Z4112 u56 56) u120 120),(R (R Z7484 u80 80) u108 108),(R (R Z4112 u56 56) u120 120),(R (R Z4112 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4282 u90 90) u109 109),(R Z7522 u28 28),(R u65 Z25 65)⟩,⟨(R u20 Z982 20),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1993 7),Z6026,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R Z6814 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4660 u117 117),(R Z7684 u108 108),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2248 43),(R Z6256 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3325,(R Z6934 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z470 76),Z4985,Z7841,(R u76 Z470 76)⟩,⟨(R u126 Z1542 126),(R (R Z5725 u102 102) u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6446,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3593,(R Z7128 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z723 7),(R Z5261 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1760 u102 102),(R (R Z5840 u56 56) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2680,(R Z6675 u108 108),Z2680,Z2680⟩,⟨Z3809,(R Z7333 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4399,(R Z7561 u108 108),(R u1 Z42 1)⟩,⟨Z1070,(R (R Z5413 u90 90) u117 117),Z1070,Z1070⟩,⟨(R Z2055 u56 56),Z6080,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R (R Z3094 u28 28) u59 59) u64 64),(R Z6846 u28 28),(R (R (R Z3094 u28 28) u59 59) u64 64),(R (R (R Z3094 u28 28) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4700 u56 56) u120 120),Z7726,(R u71 Z328 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5614 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2321,(R Z6316 u80 80),Z2321,Z2321⟩,⟨Z3376,Z6970,Z3376,Z3376⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),(R Z5017 u117 117),(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R (R Z5744 u56 56) u102 102) u120 120),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2560,(R Z6494 u28 28),Z2560,Z2560⟩,⟨Z3649,(R Z7189 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z5288 u109 109) u117 117),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u35 Z1826 35),(R (R Z5860 u56 56) u120 120),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨Z2729,Z6713,Z2729,Z2729⟩,⟨Z3862,(R Z7409 u80 80),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4502 u56 56) u120 120),(R Z7595 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1102 u30 30),Z5527,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2119 121),Z6152,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3182 62),(R Z6878 u108 108),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4732 u127 127),(R Z7756 u28 28),(R u7 Z344 7)⟩,⟨(R Z1312 u28 28),(R Z5646 u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2401,Z6358,Z2401,Z2401⟩,⟨Z3447,(R Z7027 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5048 u56 56) u120 120),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R Z1658 u80 80),(R (R Z5771 u56 56) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2605,(R Z6538 u28 28),Z2605,Z2605⟩,⟨Z3708,(R Z7248 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z859,(R (R Z5309 u117 117) u127 127),Z859,Z859⟩,⟨(R (R Z1869 u99 99) u108 108),Z5930,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u126 Z2816 126),Z6750,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3884,(R Z7456 u80 80),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4587 u127 127),(R Z7629 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1125,(R Z5561 u109 109),Z1125,Z1125⟩,⟨(R Z2185 u108 108),Z6200,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3209 126),Z6898,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4945 u90 90),Z7788,(R u65 Z418 65)⟩,⟨(R Z1470 u30 30),Z5691,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2454,Z6404,Z2454,Z2454⟩,⟨Z3534,(R (R Z7072 u28 28) u80 80),Z3534,Z3534⟩⟩,⟨⟨Z695,(R Z5227 u109 109),Z695,Z695⟩,⟨Z1723,(R (R (R Z5820 u56 56) u109 109) u120 120),Z1723,Z1723⟩,⟨Z2644,(R Z6588 u108 108),Z2644,Z2644⟩,⟨Z3760,(R Z7289 u108 108),Z3760,Z3760⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5365 u90 90) u102 102) u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1926,Z5986,Z1926,Z1926⟩,⟨(R u57 Z2945 57),(R Z6788 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4199,Z7490,Z4199,Z4199⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36370 ok36370)
