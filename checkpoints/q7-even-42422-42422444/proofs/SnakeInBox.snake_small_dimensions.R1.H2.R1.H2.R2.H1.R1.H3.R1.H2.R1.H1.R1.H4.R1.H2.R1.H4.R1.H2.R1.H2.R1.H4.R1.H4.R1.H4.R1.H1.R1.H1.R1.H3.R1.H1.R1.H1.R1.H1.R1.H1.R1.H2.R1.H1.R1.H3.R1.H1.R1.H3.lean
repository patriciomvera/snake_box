import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s28791 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112159515033676) (lf 90117) (lf 90117)) (node (lf 125905692565637) (lf 8486367063997741006900) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564270279) (lf 6272523563778688778248) (lf 14564270279) (lf 14564270279)) (node (lf 132507192107185) (lf 891813892027105312) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 221195) (lf 105565196386356) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 1117002666804314166) (lf 3288719399) (lf 3288719399)) (node (lf 16174915785) (lf 7010528434717234380808) (lf 16174915785) (lf 16174915785)) (node (lf 3211529) (lf 1071975470918910040) (lf 3211529) (lf 3211529))) (node (node (lf 1319057) (lf 123159932829786) (lf 1319057) (lf 1319057)) (node (lf 1098979476296319124) (lf 8412670166292385923136) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136354476007636) (lf 7010483400919983849484) (lf 136354476007636) (lf 136354476007636)) (lf 3285391)) (node (node (lf 2080595991) (lf 810742498040643628) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 9150566961834990714964) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 7453277320681902964756) (lf 1892455) (lf 1892455)) (lf 918828891312324652))) (node (node (node (lf 1335431) (lf 1035951068658057312) (lf 1335431) (lf 1335431)) (node (lf 12416508041) (lf 9150503893848021368884) (lf 12416508041) (lf 12416508041)) (node (lf 120410416455883) (lf 8191020976244990836744) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023603) (lf 7305676355290286866468) (lf 2023603) (lf 2023603))) (node (node (lf 95118293082253) (lf 14630469686) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 1035947767908483126) (lf 12819226791) (lf 12819226791)) (node (lf 696403) (lf 101164197412872) (lf 696403) (lf 696403)) (lf 3227925)) (node (node (lf 46732801187861) (lf 136354877866086) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 918844282260521032) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034719) (lf 7305676342096147333132) (lf 53332690034719) (lf 53332690034719)) (lf 1138742)) (node (node (lf 10625756967207516225552) (lf 9150449846254446313516) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042021381) (lf 9150593986731289870426) (lf 55531042021381) (lf 55531042021381)) (node (lf 1108016365720846502) (lf 909808495569223700) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1080962875944468532))) (node (node (node (lf 4630618117) (lf 1117024658312331376) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 1008905279691817012) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980237) (lf 101164196773896) (lf 13758980237) (lf 13758980237)) (node (lf 2040055) (lf 101166210678822) (lf 2040055) (lf 2040055))) (node (node (lf 647215) (lf 131953878499386) (lf 647215) (lf 647215)) (node (lf 12953460909) (lf 136347495776310) (lf 12953460909) (lf 12953460909)) (node (lf 119311307530437) (lf 5534689831825006821388) (lf 119311307530437) (lf 119311307530437)) (lf 3211559)) (node (node (lf 954862087519248516) (lf 1026906483658768412) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 96111964126363120197550110) (lf 8486511190180933402696) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510280736) (lf 738671705165348884) (lf 6510280736) (lf 6510280736)) (lf 15435874315)) (node (node (lf 2885984291) (lf 8855392013067104190508) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 9150666047623862812768) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282160193960349040712) (lf 891795196571336726) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 918836583665713163))) (node (node (node (lf 581639) (lf 98967589650476) (lf 581639) (lf 581639)) (node (lf 26391299309580) (lf 1080966172666970166) (lf 26391299309580) (lf 26391299309580)) (node (lf 1695943) (lf 7305649318299359805448) (lf 1695943) (lf 1695943)) (node (lf 16040845503) (lf 1071950177185366058) (lf 16040845503) (lf 16040845503))) (node (node (lf 7600842271574581133446) (lf 13422641224) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550840499) (lf 9150566947541339553850) (lf 12550840499) (lf 12550840499)) (node (lf 6510288981) (lf 675616911664529420) (lf 6510288981) (lf 6510288981)) (lf 3309887)) (node (node (lf 15944730714125) (lf 9150539909450900865052) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362469408) (lf 8486457149184428113996) (lf 4362469408) (lf 4362469408)) (node (lf 15504007331) (lf 7305631310497920057364) (lf 15504007331) (lf 15504007331)) (lf 918820095219302428)) (node (node (lf 10773348923200854310916) (lf 1008905279020384308) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035941177416278150) (lf 1103490769752735756) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129856929839) (lf 792726996127137818) (lf 62129856929839) (lf 62129856929839)) (lf 954873081494143048)))) (node (node (node (node (lf 286731) (lf 1008922873824018516) (lf 286731) (lf 286731)) (node (lf 10846928735012479320070) (lf 7822320306140008218676) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490495625) (lf 7453115184498247565320) (lf 13490495625) (lf 13490495625)) (node (lf 974947) (lf 882793494874718240) (lf 974947) (lf 974947))) (node (node (lf 1400971) (lf 119858847760436) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 1035940071326974006) (lf 4228243499) (lf 4228243499)) (node (lf 16174915729) (lf 8781415865796572561416) (lf 16174915729) (lf 16174915729)) (node (lf 3178765) (lf 8191246189211708604484) (lf 3178765) (lf 3178765))) (node (node (lf 1812111379) (lf 131956025983066) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680295) (lf 9150566950839874437184) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794139) (lf 7969714092754625363980) (lf 1794139) (lf 1794139)) (lf 3187075)) (node (node (lf 6375596055) (lf 918828887084285996) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 8855446078252865290324) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 891813891221798932) (lf 57731273252903) (lf 57731273252903)) (lf 94565113888779))) (node (node (node (lf 1597579) (lf 1117015862219309152) (lf 1597579) (lf 1597579)) (node (lf 12416589961) (lf 8486457135990288580660) (lf 12416589961) (lf 12416589961)) (node (lf 927853687049044106) (lf 6124994647185017716744) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1108019663920054450) (lf 7010555471708161441828) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 112710479093893) (lf 868406) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 1026943867054456886) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 7305793433487435923464) (lf 6107586579) (lf 6107586579)) (lf 3293463)) (node (node (lf 99516339626131) (lf 774704901438930972) (lf 99516339626131) (lf 99516339626131)) (node (lf 32438948806682) (lf 8265096218100487585864) (lf 32438948806682) (lf 32438948806682)) (node (lf 15101321435) (lf 7010555458514021908492) (lf 15101321435) (lf 15101321435)) (lf 13422911560)) (node (node (lf 106113677893777) (lf 8265042159511796252716) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111478853827) (lf 1035947768177016922) (lf 117111478853827) (lf 117111478853827)) (node (lf 9076870067985174806694) (lf 765694402843852822) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 109955995058187))) (node (node (node (lf 11074084997) (lf 102265050841116) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431523) (lf 1026919678201331764) (lf 102815948431523) (lf 102815948431523)) (node (lf 13758931085) (lf 6051252706886319079432) (lf 13758931085) (lf 13758931085)) (node (lf 66528440295513) (lf 7010555475006696325162) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1302673) (lf 119859653066816) (lf 1302673) (lf 1302673)) (node (lf 132504104607917) (lf 7822320309438543102010) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098997070630109380) (lf 6124985642184786214924) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3326247)) (node (node (lf 86871553228934) (lf 837755299711893532) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953575611) (lf 8486529204579442917448) (lf 12953575611) (lf 12953575611)) (node (lf 15101272225) (lf 101165002080276) (lf 15101272225) (lf 15101272225)) (lf 16107233392)) (node (node (lf 12013838499) (lf 9150566939844758159404) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 1080989262411546724) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 60480320978986) (lf 101165807435802) (lf 60480320978986) (lf 60480320978986)) (lf 1026922976333217803))) (node (node (node (lf 1630343) (lf 109962706092076) (lf 1630343) (lf 1630343)) (node (lf 130303739125925) (lf 954868679756480566) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966972619) (lf 6272640657369000624136) (lf 14966972619) (lf 14966972619)) (node (lf 15973728446) (lf 891809490222497840) (lf 15973728446) (lf 15973728446))) (node (node (lf 3288473613) (lf 119860458373196) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 1116994970223198266) (lf 12550824083) (lf 12550824083)) (node (lf 8120967257) (lf 747674506507796492) (lf 8120967257) (lf 8120967257)) (lf 3342661)) (node (node (lf 17594132365324) (lf 8855446047466539712540) (lf 17594132365324) (lf 17594132365324)) (node (lf 106115288670369) (lf 8412724216084984234060) (lf 106115288670369) (lf 106115288670369)) (node (lf 55531981545509) (lf 6272631656766815633428) (lf 55531981545509) (lf 55531981545509)) (lf 1026906486007955484)) (node (node (lf 15369281699) (lf 1080962874132054068) (lf 15369281699) (lf 15369281699)) (node (lf 57729259987013) (lf 134703462531098) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194319) (lf 101166881308698) (lf 16175194319) (lf 16175194319)) (lf 1008916277022687304)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080980466318344203) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 8486403092794760036404) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 666607513386516488) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 8781541979780278698016) (lf 811059) (lf 811059))) (node (node (lf 24740957888517) (lf 12080463924) (lf 24740957888517) (lf 24740957888517)) (node (lf 7449600047) (lf 981901273039798326) (lf 7449600047) (lf 7449600047)) (node (lf 16175079569) (lf 8191147077034557440008) (lf 16175079569) (lf 16175079569)) (node (lf 3293453) (lf 999906876395864132) (lf 3293453) (lf 3293453))) (node (node (lf 14161191059) (lf 15033253984) (lf 14161191059) (lf 14161191059)) (node (lf 531458844581576742) (lf 9150620994035402981440) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 50033282596890) (lf 7305649320498383061004) (lf 50033282596890) (lf 50033282596890)) (lf 136348770959367)) (node (node (lf 14966595743) (lf 1026915279751790636) (lf 14966595743) (lf 14966595743)) (node (lf 55530236715075) (lf 9150611997831264501844) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407143526599) (lf 7305793440084505690132) (lf 131407143526599) (lf 131407143526599)) (lf 98965375074356))) (node (node (node (lf 7158066364012550996100) (lf 1117018060974129252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101166211170440) (lf 8265123228703135580212) (lf 101166211170440) (lf 101166211170440)) (node (lf 1679437) (lf 7231799291609604079624) (lf 1679437) (lf 1679437)) (node (lf 2007221) (lf 882806693040783396) (lf 2007221) (lf 2007221))) (node (node (lf 7526974222789667537028) (lf 109963645616186) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62125695672337) (lf 1117015860944044086) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569923) (lf 7453376393276635529224) (lf 14698569923) (lf 14698569923)) (lf 3277083)) (node (node (lf 117108525670533) (lf 7379508363183486566428) (lf 117108525670533) (lf 117108525670533)) (node (lf 12752216234) (lf 8855392028460266979400) (lf 12752216234) (lf 12752216234)) (node (lf 14967070927) (lf 7305793435686459179020) (lf 14967070927) (lf 14967070927)) (lf 14228217940)) (node (node (lf 864779649745649808) (lf 8855337969871575646252) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125908377182403) (lf 9150666044325327929434) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642343) (lf 6494019608349008805910) (lf 66528037642343) (lf 66528037642343)) (lf 123154631229494))) (node (node (node (lf 13221601413) (lf 116558702215196) (lf 13221601413) (lf 13221601413)) (node (lf 837764100167843978) (lf 1080962874132480052) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1695823) (lf 7305631303900850290696) (lf 1695823) (lf 1695823)) (node (lf 8121024600) (lf 792726999885283370) (lf 8121024600) (lf 8121024600))) (node (node (lf 1433739) (lf 131954281152576) (lf 1433739) (lf 1433739)) (node (lf 8855301943827497320592) (lf 900822187169611834) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1098997070629994644) (lf 7010429357724455305228) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3309867)) (node (node (lf 50031738740763) (lf 8412616103305648078876) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325087) (lf 1035937872572366920) (lf 12819325087) (lf 12819325087)) (node (lf 7181475939) (lf 909808493555564564) (lf 7181475939) (lf 7181475939)) (lf 16643981323)) (node (node (lf 15235080355) (lf 9150593961442522431532) (lf 15235080355) (lf 15235080355)) (node (lf 6912811079) (lf 1117019159479009382) (lf 6912811079) (lf 6912811079)) (node (lf 16175177933) (lf 909815090625380378) (lf 16175177933) (lf 16175177933)) (lf 1080966174479351866))) (node (node (node (lf 9740205138888510980100) (lf 123156845821996) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 918844280247222326) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 7305658325498614562824) (lf 16040845519) (lf 16040845519)) (node (lf 3195139) (lf 972885284000301124) (lf 3195139) (lf 3195139))) (node (node (lf 9731940489) (lf 136353133035596) (lf 9731940489) (lf 9731940489)) (node (lf 3557179412) (lf 8043681241621995257920) (lf 3557179412) (lf 3557179412)) (node (lf 66526426865737) (lf 855760899175301132) (lf 66526426865737) (lf 66526426865737)) (lf 3293511)) (node (node (lf 10738704524) (lf 9150611967044938924060) (lf 10738704524) (lf 10738704524)) (node (lf 106115221553312) (lf 9150611993433217990732) (lf 106115221553312) (lf 106115221553312)) (node (lf 55531914428452) (lf 6272640663966070390804) (lf 55531914428452) (lf 55531914428452)) (lf 1080949681804935196)) (node (node (lf 12148121765) (lf 8412553066105004310580) (lf 12148121765) (lf 12148121765)) (node (lf 57729259986953) (lf 1103500669249847366) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080995317645164718) (lf 118754235842586) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1035937874518523976)))) (node (node (node (node (lf 1335429) (lf 1035947770391609434) (lf 1335429) (lf 1335429)) (node (lf 11879637157) (lf 7822338320538517733428) (lf 11879637157) (lf 11879637157)) (node (lf 58829979639883) (lf 7231790284410349322248) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007251) (lf 1071944679627227168) (lf 2007251) (lf 2007251))) (node (node (lf 81000833945388945089052676) (lf 12885426230) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 116555346772022) (lf 16040468655) (lf 16040468655)) (node (lf 1080987069697327248) (lf 891813890416492552) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3260687) (lf 1071978764487688286) (lf 3260687) (lf 3260687))) (node (node (lf 29139004465171) (lf 15301689444) (lf 29139004465171) (lf 29139004465171)) (node (lf 16711622837) (lf 8043699260418551283784) (lf 16711622837) (lf 16711622837)) (node (lf 122060489244874) (lf 6494019602851450667020) (lf 122060489244874) (lf 122060489244874)) (lf 12080701492)) (node (node (lf 1318945) (lf 1116987273641377836) (lf 1318945) (lf 1318945)) (node (lf 42336097181701) (lf 1117009263874359380) (lf 42336097181701) (lf 42336097181701)) (node (lf 135805726941351) (lf 7969885233938512265236) (lf 135805726941351) (lf 135805726941351)) (lf 981883684142137396))) (node (node (node (lf 2483101701) (lf 1117019159478976519) (lf 2483101701) (lf 2483101701)) (node (lf 32438613270563) (lf 8855419039062914973748) (lf 32438613270563) (lf 32438613270563)) (node (lf 42336164282380) (lf 738665108095582216) (lf 42336164282380) (lf 42336164282380)) (node (lf 8121147447) (lf 891802893152731172) (lf 8121147447) (lf 8121147447))) (node (node (lf 253969) (lf 123157785346106) (lf 253969) (lf 253969)) (node (lf 11879702701) (lf 1117018059967332406) (lf 11879702701) (lf 11879702701)) (node (lf 48384216547396) (lf 8781541966586139164680) (lf 48384216547396) (lf 48384216547396)) (lf 3244321)) (node (node (lf 954848892909928580) (lf 810733701947621404) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356244511) (lf 981894677043822664) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510329944) (lf 5903633724897170210836) (lf 6510329944) (lf 6510329944)) (lf 15033524320)) (node (node (lf 1008911880453079184) (lf 8043735273822407524396) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111478853765) (lf 9150612004428334268512) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129454227529) (lf 7969876227838769135638) (lf 62129454227529) (lf 62129454227529)) (lf 131950724382774))) (node (node (node (lf 1105927) (lf 126454307012636) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 981886979388424246) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 8781370829800298774536) (lf 6375989319) (lf 6375989319)) (node (lf 1121531563521802424) (lf 101166479114282) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1695879) (lf 119860189937736) (lf 1695879) (lf 1695879)) (node (lf 3557187603) (lf 954865382698156090) (lf 3557187603) (lf 3557187603)) (node (lf 5973270551) (lf 7969660049559096819724) (lf 5973270551) (lf 5973270551)) (lf 3244337)) (node (node (lf 85232590957989897410068490) (lf 8412670146501176623132) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362584112) (lf 1117002666804592712) (lf 4362584112) (lf 4362584112)) (node (lf 15504023779) (lf 6272613642368306118676) (lf 15504023779) (lf 15504023779)) (lf 85771235541020)) (node (node (lf 1351717) (lf 900818886352879668) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 1103464381204840456) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906480301) (lf 792723697592205338) (lf 15906480301) (lf 15906480301)) (lf 1026926274868150283))) (node (node (node (lf 13490069641) (lf 131952938975276) (lf 13490069641) (lf 13490069641)) (node (lf 1062944631225090188) (lf 1026930672914726966) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101190345) (lf 747672311913824264) (lf 15101190345) (lf 15101190345)) (node (lf 3260675) (lf 108864000032838) (lf 3260675) (lf 3260675))) (node (node (lf 10805715081) (lf 126458065109076) (lf 10805715081) (lf 10805715081)) (node (lf 101716973740181) (lf 8855337980866691924032) (lf 101716973740181) (lf 101716973740181)) (node (lf 136903762026697) (lf 972854491231764492) (lf 136903762026697) (lf 136903762026697)) (lf 3318163)) (node (node (lf 2214846491) (lf 7822230229749414133804) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 9150666036628746534988) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260004) (lf 7453250299084138692628) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 864785695783780396)) (node (node (lf 15369412773) (lf 7822284277342989189172) (lf 15369412773) (lf 15369412773)) (node (lf 57730333745161) (lf 630578716367486984) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129789796400) (lf 7305676353091263610912) (lf 62129789796400) (lf 62129789796400)) (lf 1117002666804314123))))) (node (node (node (node (node (lf 155653) (lf 1080976068271767563) (lf 155653) (lf 155653)) (node (lf 125906229436549) (lf 864790091615698996) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512009) (lf 6493884492663606050824) (lf 13490512009) (lf 13490512009)) (node (lf 16175194289) (lf 101165808025632) (lf 16175194289) (lf 16175194289))) (node (node (lf 352267) (lf 109963242962996) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 954875276826345526) (lf 4228259887) (lf 4228259887)) (node (lf 13758963857) (lf 7305676339897124077576) (lf 13758963857) (lf 13758963857)) (node (lf 3227913) (lf 122058139566174) (lf 3227913) (lf 3227913))) (node (node (lf 1450129) (lf 125358956118106) (lf 1450129) (lf 1450129)) (node (lf 9002839869819446395028) (lf 954868681233039424) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136354006204616) (lf 7231844329804901122060) (lf 136354006204616) (lf 136354006204616)) (lf 3309935)) (node (node (lf 4228112411) (lf 8855247897879028072492) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 8412724220483030745172) (lf 14161600707) (lf 14161600707)) (node (lf 65428391796839) (lf 8781442893991406600212) (lf 65428391796839) (lf 65428391796839)) (lf 981879286095626284))) (node (node (node (lf 1597575) (lf 1117015860944044039) (lf 1597575) (lf 1597575)) (node (lf 12416589989) (lf 8043735278220454035508) (lf 12416589989) (lf 12416589989)) (node (lf 120410282221763) (lf 666607518621007880) (lf 120410282221763) (lf 120410282221763)) (node (lf 1859795) (lf 7453250307880231714852) (lf 1859795) (lf 1859795))) (node (node (lf 112710479126669) (lf 15033172022) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452263) (lf 119853881704502) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 1071957875511640072) (lf 6107603027) (lf 6107603027)) (lf 3277077)) (node (node (lf 46732801122309) (lf 16107044970) (lf 46732801122309) (lf 46732801122309)) (node (lf 32439015923739) (lf 8855355999663247949896) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510338127) (lf 7453250294686092181516) (lf 6510338127) (lf 6510338127)) (lf 12483387450)) (node (node (lf 106113677910173) (lf 7527172396562072010796) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926681115941660810297348) (lf 8486529214475047567450) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1071983720075411622) (lf 972858890352525332) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1116991672963498036))) (node (node (node (lf 2483200005) (lf 94568469331996) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 8855446060660679245876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 855758700152045576) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130791) (lf 7969876236634862157862) (lf 16712130791) (lf 16712130791))) (node (node (lf 81605370723245044590002182) (lf 136351925076026) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 1117024657037197366) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530389) (lf 666609712409772044) (lf 119311307530389) (lf 119311307530389)) (lf 3227943)) (node (node (lf 3691175955) (lf 1035913683047727132) (lf 3691175955) (lf 3691175955)) (node (lf 11732412989545260630046) (lf 1008916274808094792) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321433) (lf 747678904554307604) (lf 15101321433) (lf 15101321433)) (lf 15436177510)) (node (node (lf 2886000675) (lf 9150539918246993887276) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 1035953265735155812) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282196222757368004680) (lf 999881587628425238) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 918836587893719098))) (node (node (node (lf 1122439) (lf 11543167020) (lf 1122439) (lf 1122439)) (node (lf 24741830492172) (lf 1116994970222805046) (lf 24741830492172) (lf 24741830492172)) (node (lf 1827023) (lf 7453223270889304653832) (lf 1827023) (lf 1827023)) (node (lf 16510730462) (lf 101166881767472) (lf 16510730462) (lf 16510730462))) (node (node (lf 1187857) (lf 131954818023496) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 8486529196882861523002) (lf 12148170915) (lf 12148170915)) (node (lf 5973385289) (lf 6124994649384040972300) (lf 5973385289) (lf 5973385289)) (lf 3350935)) (node (node (lf 18143888187405) (lf 981870487788011548) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 8855392030659290234956) (lf 106115691389105) (lf 106115691389105)) (node (lf 1035953273856082082) (lf 7453205263087864905748) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 954848892238331932)) (node (node (lf 10773348927598900822020) (lf 1026919677798301748) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035941177349128326) (lf 1103469879568367636) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110620845065368920025317422) (lf 101166478606362) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 981894679258415176)))) (node (node (node (node (lf 548875) (lf 1008922871206674443) (lf 548875) (lf 548875)) (node (lf 10847144907794593103878) (lf 8043681235024925491252) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502109321) (lf 8190984947447971807240) (lf 119310502109321) (lf 119310502109321)) (node (lf 974931) (lf 7453376406470775062560) (lf 974931) (lf 974931))) (node (node (lf 1663115) (lf 123157382692916) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 112157300195382) (lf 7449468971) (lf 7449468971)) (node (lf 16175079625) (lf 7010555456314998652936) (lf 16175079625) (lf 16175079625)) (node (lf 3195149) (lf 891820485338775620) (lf 3195149) (lf 3195149))) (node (node (lf 1812127763) (lf 136354072559706) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680279) (lf 9150593972437638709312) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909840411) (lf 720652913172807692) (lf 52232909840411) (lf 52232909840411)) (lf 3219847)) (node (node (lf 6375858207) (lf 954857684640120876) (lf 6375858207) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 9150593983432754987092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 909828289731313684) (lf 61029808136231) (lf 61029808136231)) (lf 94567328989228))) (node (node (node (lf 1335443) (lf 125351439925259) (lf 1335443) (lf 1335443)) (node (lf 828759099600830600) (lf 954862084163272756) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 981897982156300426) (lf 6272568599774962565128) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2040053) (lf 7305703376888051138596) (lf 2040053) (lf 2040053))) (node (node (lf 112711552835717) (lf 16107044918) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416622125) (lf 1035951066443415606) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698586323) (lf 7969876220142187741192) (lf 14698586323) (lf 14698586323)) (lf 3162395)) (node (node (lf 117108525670547) (lf 7379472334386467536924) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911276715) (lf 8412670170690432434248) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025195679) (lf 7305703363693911605260) (lf 123710025195679) (lf 123710025195679)) (lf 13691314252)) (node (node (lf 123705863938193) (lf 8412616112101741101100) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907571876035) (lf 8855473103149164445786) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129454243941) (lf 101165136298006) (lf 62129454243941) (lf 62129454243941)) (lf 112159514787894))) (node (node (node (lf 13221568645) (lf 105563585773596) (lf 13221568645) (lf 13221568645)) (node (lf 102816082649251) (lf 8855464075059188760628) (lf 102816082649251) (lf 102816082649251)) (node (lf 15906480269) (lf 6272613635771236352008) (lf 15906480269) (lf 15906480269)) (node (lf 66528373178456) (lf 7231916403891613597738) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 1433745) (lf 123158187999296) (lf 1433745) (lf 1433745)) (node (lf 12953460881) (lf 8043681238323460374586) (lf 12953460881) (lf 12953460881)) (node (lf 1098997070630109332) (lf 6272559594774731063308) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3162411)) (node (node (lf 10134634630) (lf 9150449837458353291292) (lf 10134634630) (lf 10134634630)) (node (lf 12953575599) (lf 1026930673317609544) (lf 12953575599) (lf 12953575599)) (node (lf 123709958062240) (lf 855765297221812244) (lf 123709958062240) (lf 123709958062240)) (lf 16107266160)) (node (node (lf 15235063971) (lf 8412724198492798189612) (lf 15235063971) (lf 15235063971)) (node (lf 8412670170696942895236) (lf 1117018059967381604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 60480320782378) (lf 855771894291628058) (lf 60480320782378) (lf 60480320782378)) (lf 1026922978950807610))) (node (node (node (lf 1122313) (lf 112161729380396) (lf 1122313) (lf 1122313)) (node (lf 130303739125901) (lf 1008911876090232886) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 6494001586253917896712) (lf 16040714443) (lf 16040714443)) (node (lf 135255903944894) (lf 891817192172601406) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 2214731785) (lf 123158993305676) (lf 2214731785) (lf 2214731785)) (node (lf 837768498751226002) (lf 9150666026733141884986) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8120901705) (lf 765688905285713932) (lf 8120901705) (lf 8120901705)) (lf 3162439)) (node (node (lf 88521223348365) (lf 8486529180390187106332) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624272048) (lf 9150593979034708475980) (lf 106115624272048) (lf 106115624272048)) (node (lf 57731139018789) (lf 6493992585651732906004) (lf 57731139018789) (lf 57731139018789)) (lf 1026906486276390940)) (node (node (lf 99517413499043) (lf 1116991671687888948) (lf 99517413499043) (lf 99517413499043)) (node (lf 40136939708425) (lf 1103490771094913056) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194287) (lf 12348882970) (lf 16175194287) (lf 16175194287)) (lf 1026930672914726919)))) (node (node (node (node (lf 1106053) (lf 1117009263874179079) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 900818888634728500) (lf 15503581351) (lf 15503581351)) (node (lf 50032947060803) (lf 5903624711100845686792) (lf 50032947060803) (lf 50032947060803)) (node (lf 679987) (lf 909815092638990368) (lf 679987) (lf 679987))) (node (node (lf 42333143932933) (lf 131953475846196) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879702699) (lf 1008922871206674486) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069697327304) (lf 792708308187611144) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 3162383) (lf 8191327255104513048646) (lf 3162383) (lf 3162383))) (node (node (lf 14161207443) (lf 131956428636256) (lf 14161207443) (lf 14161207443)) (node (lf 531454995955236886) (lf 1116998268758081600) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 14899962066) (lf 7453223273088327909388) (lf 14899962066) (lf 14899962066)) (lf 10470088732)) (node (node (lf 12819095703) (lf 1035922479140749356) (lf 12819095703) (lf 12819095703)) (node (lf 46734412128323) (lf 1035944469642133588) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407143526567) (lf 7453367392674450538516) (lf 131407143526567) (lf 131407143526567)) (lf 864790093830291508))) (node (node (node (lf 1089541) (lf 1117018059967332363) (lf 1089541) (lf 1089541)) (node (lf 101166882275464) (lf 8412697181293080428596) (lf 101166882275464) (lf 101166882275464)) (node (lf 42336231399437) (lf 7305586267904576503816) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 7305793448880598712356) (lf 2023543) (lf 2023543))) (node (node (lf 7527046280383705464964) (lf 112162668904506) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132681342992) (lf 1035953265466703926) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 7969885227341442498568) (lf 14698569875) (lf 14698569875)) (lf 3293467)) (node (node (lf 117110136348821) (lf 7822230220953321111580) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550815914) (lf 9150539933640156676168) (lf 12550815914) (lf 12550815914)) (node (lf 14967070879) (lf 882782499758440460) (lf 14967070879) (lf 14967070879)) (lf 14630838362)) (node (node (lf 1008894837821505680) (lf 9150485875051465343020) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111747322053) (lf 8486529217773582450784) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129454243913) (lf 792716004769005590) (lf 62129454243913) (lf 62129454243913)) (lf 125353654517814))) (node (node (node (lf 11074183301) (lf 119857237147676) (lf 11074183301) (lf 11074183301)) (node (lf 837765199679471754) (lf 1116991671688314932) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5302214727) (lf 7453205256490795139080) (lf 5302214727) (lf 5302214727)) (node (lf 136905775325369) (lf 8781442906086034505770) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695883) (lf 136352327729216) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 8855337977568157040698) (lf 1466419) (lf 1466419)) (node (lf 6376071239) (lf 7231790286609372577804) (lf 6376071239) (lf 6376071239)) (lf 3326251)) (node (node (lf 50031738707987) (lf 900805694495195164) (lf 50031738707987) (lf 50031738707987)) (node (lf 864796144299262110) (lf 8855473093253559795784) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181492323) (lf 972858889278275604) (lf 7181492323) (lf 7181492323)) (lf 16644137080)) (node (node (lf 12013887651) (lf 8486529189186280128556) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 9150666050922397696102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177901) (lf 972865486348091418) (lf 16175177901) (lf 16175177901)) (lf 1116994971498381370))) (node (node (node (lf 1188989884648439812) (lf 125355869110316) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 792728653582860428) (lf 954873077803057206) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13893214409) (lf 7453232278088559411208) (lf 13893214409) (lf 13893214409)) (node (lf 3219847) (lf 107764488405060) (lf 3219847) (lf 3219847))) (node (node (lf 10805715085) (lf 119860995244116) (lf 10805715085) (lf 10805715085)) (node (lf 29140413874196) (lf 8265042170506912530496) (lf 29140413874196) (lf 29140413874196)) (node (lf 66526963769417) (lf 882782497342177292) (lf 66526963769417) (lf 66526963769417)) (lf 3342663)) (node (node (lf 10537304204) (lf 1116978477548781596) (lf 10537304204) (lf 10537304204)) (node (lf 4765294659) (lf 8855473095452583051340) (lf 4765294659) (lf 4765294659)) (node (lf 57181383196708) (lf 6494019607249497178132) (lf 57181383196708) (lf 57181383196708)) (lf 1116978478823964700)) (node (node (lf 11611185285) (lf 837768493851426868) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745221) (lf 134703462809670) (lf 57730333745221) (lf 57730333745221)) (node (lf 1974385) (lf 7305649331493499338784) (lf 1974385) (lf 1974385)) (lf 1080973870792310856)))) (node (node (node (node (lf 1597573) (lf 1080983766665396314) (lf 1597573) (lf 1597573)) (node (lf 12416508069) (lf 8043699249423435006004) (lf 12416508069) (lf 12416508069)) (node (lf 58829979607107) (lf 7305577260705321746440) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007219) (lf 828753601907441700) (lf 2007219) (lf 2007219))) (node (node (lf 81000834017446539126980612) (lf 13422362678) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 1080980466318344246) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069697294480) (lf 909828288926007304) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 3293455)) (node (node (lf 46731190509587) (lf 131956697071716) (lf 46731190509587) (lf 46731190509587)) (node (lf 16711688377) (lf 8265060189303468556360) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 828755799320117260) (lf 1826911) (lf 1826911)) (lf 12080021515)) (node (node (lf 53330676293661) (lf 7379535393577343860780) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042054213) (lf 9150666041026793046100) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 8191246162823429537812) (lf 131407143297191) (lf 131407143297191)) (lf 1026919680415924276))) (node (node (node (lf 4630585349) (lf 1117019160754192486) (lf 4630585349) (lf 4630585349)) (node (lf 58827831877675) (lf 9150566944242804670516) (lf 58827831877675) (lf 58827831877675)) (node (lf 5167939596) (lf 747672307484540936) (lf 5167939596) (lf 5167939596)) (node (lf 974951) (lf 999889284209819684) (lf 974951) (lf 974951))) (node (node (lf 385041) (lf 125356808634426) (lf 385041) (lf 385041)) (node (lf 106114751783085) (lf 126450951569462) (lf 106114751783085) (lf 106114751783085)) (node (lf 48384216547348) (lf 8191264170624869285896) (lf 48384216547348) (lf 48384216547348)) (lf 3277089)) (node (node (lf 954862087519248530) (lf 8855247889082935050268) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35738356211759) (lf 8855419050058031251528) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332622901280) (lf 6272568606372032331796) (lf 53332622901280) (lf 53332622901280)) (lf 15301927012)) (node (node (lf 1008911880453062800) (lf 8265096202707324796972) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125907571875973) (lf 1035951066711900256) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500738633) (lf 882787997316579350) (lf 66527500738633) (lf 66527500738633)) (lf 136348770959414))) (node (node (node (lf 73735) (lf 10469851164) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 1008908577555300406) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 6272631650169745866760) (lf 7449731143) (lf 7449731143)) (node (lf 1999084) (lf 7969876238833885413418) (lf 1999084) (lf 1999084))) (node (node (lf 1433759) (lf 123158724870216) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 9150539925943575281722) (lf 3959873587) (lf 3959873587)) (node (lf 6375923735) (lf 8191020978444014092300) (lf 6375923735) (lf 6375923735)) (lf 3309873)) (node (node (lf 1286173) (lf 8486457122796149047324) (lf 1286173) (lf 1286173)) (node (lf 4362584096) (lf 9150666034429723279432) (lf 4362584096) (lf 4362584096)) (node (lf 15369789635) (lf 828750302298767380) (lf 15369789635) (lf 15369789635)) (lf 837755301926486044)) (node (node (lf 29140078338083) (lf 918833285130797108) (lf 29140078338083) (lf 29140078338083)) (node (lf 927851487757353094) (lf 1103490769484300296) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1080994217999302828) (lf 101166075904026) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1026926277485690944))) (node (node (node (lf 900799099506311300) (lf 136350985551916) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062946280693858444) (lf 1035937872303685686) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16174932169) (lf 8781397851398063046664) (lf 16174932169) (lf 16174932169)) (node (lf 3318163) (lf 972888582535184458) (lf 3318163) (lf 3318163))) (node (node (lf 11879456905) (lf 14227947604) (lf 11879456905) (lf 11879456905)) (node (lf 99517816152213) (lf 9150485886046581620800) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930377) (lf 76972793479180) (lf 136904298930377) (lf 136904298930377)) (lf 3228009)) (node (node (lf 2214846487) (lf 8043591158634331406380) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 8265123246295321624660) (lf 13624713411) (lf 13624713411)) (node (lf 1099004218327990436) (lf 765693307493105684) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 900814492534374444)) (node (node (lf 15369281669) (lf 8043645206227906461748) (lf 15369281669) (lf 15369281669)) (node (lf 396356904081195016) (lf 5903588682303826657288) (lf 396356904081195016) (lf 396356904081195016)) (node (lf 7584202800) (lf 765699904562872352) (lf 7584202800) (lf 7584202800)) (lf 1117002668079775816))))) (node (node (node (node (node (lf 286725) (lf 1117004867103031372) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 8855301945472603127860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502125705) (lf 7010393326728413020168) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175177905) (lf 7305793446681575456800) (lf 16175177905) (lf 16175177905))) (node (node (lf 614411) (lf 112162266251316) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 981896874993221686) (lf 7449485359) (lf 7449485359)) (node (lf 16175079629) (lf 7453250292487068925960) (lf 16175079629) (lf 16175079629)) (node (lf 3260681) (lf 130854232637544) (lf 3260681) (lf 3260681))) (node (node (lf 1204243) (lf 126458467762266) (lf 1204243) (lf 1204243)) (node (lf 1098977826827436180) (lf 9150539929242110165056) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136354476007624) (lf 7305631306099873546252) (lf 136354476007624) (lf 136354476007624)) (lf 3342703)) (node (node (lf 6375596059) (lf 864785690750533676) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 8486511196778003169364) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616135) (lf 855785094202769428) (lf 61029942616135) (lf 61029942616135)) (lf 1026915279751708683))) (node (node (node (lf 1204363) (lf 1117015861950873696) (lf 1204363) (lf 1204363)) (node (lf 11879620745) (lf 8265096207105371308084) (lf 11879620745) (lf 11879620745)) (node (lf 120410416439491) (lf 675614712641273864) (lf 120410416439491) (lf 120410416439491)) (node (lf 1859763) (lf 765702103586127908) (lf 1859763) (lf 1859763))) (node (node (lf 112711552868493) (lf 15301640246) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 1080983764853276726) (lf 16040583343) (lf 16040583343)) (node (lf 745555) (lf 7305766411889671651336) (lf 745555) (lf 745555)) (lf 3162391)) (node (node (lf 10182836931262867980292) (lf 16643981418) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34088820293674) (lf 9150503904843137646664) (lf 34088820293674) (lf 34088820293674)) (node (lf 6376087631) (lf 765688909446594572) (lf 6376087631) (lf 6376087631)) (lf 12886040640)) (node (node (lf 123705863954589) (lf 7822320301741961707564) (lf 123705863954589) (lf 123705863954589)) (node (lf 97926681115943860034904068) (lf 8855464095949909688410) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1108012517094375590) (lf 999880488116797460) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 105562444922934))) (node (node (node (lf 9463472261) (lf 98966515908636) (lf 9463472261) (lf 9463472261)) (node (lf 96218878664867) (lf 9150593965840568942644) (lf 96218878664867) (lf 96218878664867)) (node (lf 130305886871693) (lf 891787497707880456) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023655) (lf 891803992664358950) (lf 2023655) (lf 2023655))) (node (node (lf 1187979) (lf 109964048269376) (lf 1187979) (lf 1187979)) (node (lf 16174686381) (lf 9150449853951027707962) (lf 16174686381) (lf 16174686381)) (node (lf 117112149942421) (lf 5903624713299868942348) (lf 117112149942421) (lf 117112149942421)) (lf 3260711)) (node (node (lf 10256632915856606773254) (lf 85769020948508) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691405487) (lf 8855446071655795523656) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025179297) (lf 765693303332225044) (lf 123710025179297) (lf 123710025179297)) (lf 1106026)) (node (node (lf 11208532131) (lf 8265123224305089069100) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167502018) (lf 8855473108646722584676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030076604459) (lf 747685501624123418) (lf 61030076604459) (lf 61030076604459)) (lf 981886982677020730))) (node (node (node (lf 1237127) (lf 102266124582956) (lf 1237127) (lf 1237127)) (node (lf 26391299260428) (lf 900825483422728246) (lf 26391299260428) (lf 26391299260428)) (node (lf 1958095) (lf 8191093033839028895752) (lf 1958095) (lf 1958095)) (node (lf 16510730430) (lf 7305793455477668479024) (lf 16510730430) (lf 16510730430))) (node (node (lf 1140957193) (lf 136352864600136) (lf 1140957193) (lf 1140957193)) (node (lf 12148170899) (lf 8855464078357723643962) (lf 12148170899) (lf 12148170899)) (node (lf 8120901717) (lf 6272568601973985820684) (lf 8120901717) (lf 8120901717)) (lf 3178821)) (node (node (lf 17594132414476) (lf 9150566931048665137180) (lf 17594132414476) (lf 17594132414476)) (node (lf 106115691389089) (lf 9150539935839179931724) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 7969714097152671875092) (lf 1876069) (lf 1876069)) (lf 981870490002604060)) (node (node (lf 11611185315) (lf 1035926877187260468) (lf 11611185315) (lf 11611185315)) (node (lf 1646665) (lf 1103489670777962516) (lf 1646665) (lf 1646665)) (node (lf 13503521126143398363182) (lf 855777391849848858) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1008916274136809479)))) (node (node (node (node (lf 286739) (lf 116557293109332) (lf 286739) (lf 286739)) (node (lf 10847144912193109417990) (lf 8265042163909842763828) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14564270217) (lf 8781280757807751200776) (lf 14564270217) (lf 14564270217)) (node (lf 974899) (lf 8191246169420499304480) (lf 974899) (lf 974899))) (node (node (lf 1155085) (lf 125356405981236) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 1080976068271767606) (lf 4228243495) (lf 4228243495)) (node (lf 15101141137) (lf 7305703361494888349704) (lf 15101141137) (lf 15101141137)) (node (lf 3244301) (lf 7969903274725300846660) (lf 3244301) (lf 3244301))) (node (node (lf 10134659219) (lf 125359358771296) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 8855464081656258527296) (lf 34638307581975) (lf 34638307581975)) (node (lf 51683154083914) (lf 828752500785184780) (lf 51683154083914) (lf 51683154083914)) (lf 1105931)) (node (node (lf 10805829783) (lf 981879282806997036) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 8486529211176512684116) (lf 1613893) (lf 1613893)) (node (lf 4353927054535982596166) (lf 999900282278887444) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 1080958477897957420))) (node (node (node (lf 1597587) (lf 1080989262411497483) (lf 1597587) (lf 1597587)) (node (lf 101166882275492) (lf 8855392017465150701620) (lf 101166882275492) (lf 101166882275492)) (node (lf 981896882577490058) (lf 6493929528659879837704) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007269) (lf 7453277329477995986980) (lf 2007269) (lf 2007269))) (node (node (lf 112711552966797) (lf 16643981366) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416605713) (lf 123152416636982) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916739) (lf 8191237149027105013768) (lf 14295916739) (lf 14295916739)) (lf 3195163)) (node (node (lf 117110136283283) (lf 8855211860285916020764) (lf 117110136283283) (lf 117110136283283)) (node (lf 104466155454634) (lf 8486457146985404858440) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101321423) (lf 792710507210866700) (lf 15101321423) (lf 15101321423)) (lf 13691347020)) (node (node (lf 123708011454621) (lf 8486403088396713525292) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747289283) (lf 9150621008329054142554) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755045) (lf 7305631311597431685142) (lf 66527500755045) (lf 66527500755045)) (lf 116557561364534))) (node (node (node (lf 10000375941) (lf 109961632350236) (lf 10000375941) (lf 10000375941)) (node (lf 783720904639398026) (lf 9150611980239078457396) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886822541) (lf 6493974564656153624584) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121139304) (lf 7305703380186586021930) (lf 8121139304) (lf 8121139304))) (node (node (lf 1695889) (lf 125357211287616) (lf 1695889) (lf 1695889)) (node (lf 16174817457) (lf 8412616119798322495546) (lf 16174817457) (lf 16174817457)) (node (lf 9002984002601856041108) (lf 6493920523659648335884) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195179)) (node (node (lf 10604437638) (lf 8043681221830785957916) (lf 10604437638) (lf 10604437638)) (node (lf 12953575583) (lf 8855464086054305038408) (lf 12953575583) (lf 12953575583)) (node (lf 1859683) (lf 882786895388688404) (lf 1859683) (lf 1859683)) (lf 16643981319)) (node (node (lf 11476983971) (lf 1008900881645305900) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 9150666049822886068324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 58830449360938) (lf 882793492458504218) (lf 58830449360938) (lf 58830449360938)) (lf 1035930178205564986))) (node (node (node (lf 1188959098322862084) (lf 116559775957036) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97318390243469) (lf 1026926274868150326) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 7010510420318724866056) (lf 14966972615) (lf 14966972615)) (node (lf 3162371) (lf 104465953521726) (lf 3162371) (lf 3162371))) (node (node (lf 3288473609) (lf 125358016593996) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 7527172407557188288576) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 792710503452590092) (lf 53332287332425) (lf 53332287332425)) (lf 3211591)) (node (node (lf 87971467526284) (lf 1026906484061798428) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115624272032) (lf 8486529206778466173004) (lf 106115624272032) (lf 106115624272032)) (node (lf 57181383442500) (lf 7453223277486374420500) (lf 57181383442500) (lf 57181383442500)) (lf 1035913685531148316)) (node (node (lf 125905692565667) (lf 7379535397975390371892) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745223) (lf 1103490773510832196) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911055) (lf 972885277557686298) (lf 16040911055) (lf 16040911055)) (lf 1026930672914726923)))) (node (node (node (node (lf 1138821) (lf 1117009263874179083) (lf 1138821) (lf 1138821)) (node (lf 127005338427555) (lf 8855337974269622157364) (lf 127005338427555) (lf 127005338427555)) (node (lf 58829040083011) (lf 828743704423596040) (lf 58829040083011) (lf 58829040083011)) (node (lf 64877763379250) (lf 972865487422292000) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 42334217805837) (lf 136351522422836) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 1026937269984591926) (lf 11879702695) (lf 11879702695)) (node (lf 1008919579920498832) (lf 8781442887394336833544) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3211535) (lf 972886378143219782) (lf 3211535) (lf 3211535))) (node (node (lf 945853788350218387) (lf 136354475212896) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12953526453) (lf 9150666030031676768320) (lf 12953526453) (lf 12953526453)) (node (lf 14899962058) (lf 738667311682322444) (lf 14899962058) (lf 14899962058)) (lf 10470121500)) (node (node (lf 14966579351) (lf 94565113970732) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 9150621005030519259220) (lf 46734412161093) (lf 46734412161093)) (node (lf 127008828350631) (lf 8191237155624174780436) (lf 127008828350631) (lf 127008828350631)) (lf 900818890849321012))) (node (node (node (lf 872488965) (lf 1117018061242564708) (lf 872488965) (lf 872488965)) (node (lf 101166882259080) (lf 8486484157588052852788) (lf 101166882259080) (lf 101166882259080)) (node (lf 5167988804) (lf 675614717875765256) (lf 5167988804) (lf 5167988804)) (node (lf 8121147495) (lf 7969876235535350530084) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046286980976582794) (lf 116560715481146) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11216124826914795126800) (lf 125351439925302) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 981901281160872082) (lf 8191246156226359771144) (lf 981901281160872082) (lf 981901281160872082)) (lf 3178785)) (node (node (lf 117110136283269) (lf 8412526031313100505116) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564735) (lf 8265123239698251857992) (lf 1564735) (lf 1564735)) (node (lf 1008928926708908190) (lf 891789699013197836) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 14630871130)) (node (node (lf 1008911880453079196) (lf 8043699245025388494892) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125907840344261) (lf 1026943867457142880) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755017) (lf 972878684648833046) (lf 66527500755017) (lf 66527500755017)) (lf 126452897726518))) (node (node (node (lf 13221666949) (lf 123155772080156) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 9150666023434607001652) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 8191075019440519381000) (lf 6375989323) (lf 6375989323)) (node (lf 136905708437720) (lf 909828291207708714) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1302663) (lf 112163608428616) (lf 1302663) (lf 1302663)) (node (lf 3691421747) (lf 9150485882748046737466) (lf 3691421747) (lf 3691421747)) (node (lf 7986733145) (lf 7305577262904345001996) (lf 7986733145) (lf 7986733145)) (lf 3178801)) (node (node (lf 85231410240267290920763402) (lf 9150485866255372320796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 9150620998433449492552) (lf 1581121) (lf 1581121)) (node (lf 7181459523) (lf 81370839990292) (lf 7181459523) (lf 7181459523)) (lf 774704907143184412)) (node (node (lf 15235113123) (lf 9150611975841031946284) (lf 15235113123) (lf 15235113123)) (node (lf 113812943986883) (lf 1117024657037197418) (lf 113812943986883) (lf 113812943986883)) (node (lf 15906676941) (lf 87967909806106) (lf 15906676941) (lf 15906676941)) (lf 918839882200645643))) (node (node (node (lf 1188989885118226438) (lf 126455380754476) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1062946280693907620) (lf 981894675969933366) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101190349) (lf 7969741112153366380552) (lf 15101190349) (lf 15101190349)) (node (lf 3227907) (lf 972886383511928902) (lf 3227907) (lf 3227907))) (node (node (lf 11879456909) (lf 123159530176596) (lf 11879456909) (lf 11879456909)) (node (lf 3557064724) (lf 8412616123096857378880) (lf 3557064724) (lf 3557064724)) (node (lf 123709622493385) (lf 891789696731136012) (lf 123709622493385) (lf 123709622493385)) (lf 3162443)) (node (node (lf 87971467526284) (lf 9150666010240467468316) (lf 87971467526284) (lf 87971467526284)) (node (lf 5033730115) (lf 9150621000632472748108) (lf 5033730115) (lf 5033730115)) (node (lf 125909316706469) (lf 828755799856988180) (lf 125909316706469) (lf 125909316706469)) (lf 810742500255236140)) (node (node (lf 15369347237) (lf 7379562419573154644020) (lf 15369347237) (lf 15369347237)) (node (lf 48933166948361) (lf 5460866824533992112136) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856913457) (lf 738678306798600224) (lf 62129856913457) (lf 62129856913457)) (lf 1117002666804314119)))) (node (node (node (node (lf 1138823) (lf 1117012563684425818) (lf 1138823) (lf 1138823)) (node (lf 11208532105) (lf 8265060178308352278580) (lf 11208532105) (lf 11208532105)) (node (lf 99739700883462732043010058) (lf 7453151213295266594824) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023651) (lf 828755800930730020) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017453136398098442) (lf 13690830902) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819226795) (lf 1117009263874179126) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069563076752) (lf 972878683709308936) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 3326223)) (node (node (lf 46732801122323) (lf 136354743648356) (lf 46732801122323) (lf 46732801122323)) (node (lf 136352328261812) (lf 8412634141893413404744) (lf 136352328261812) (lf 136352328261812)) (node (lf 6510338139) (lf 7010528436916257636364) (lf 6510338139) (lf 6510338139)) (lf 12080734260)) (node (node (lf 53330676293649) (lf 7379562415175108132908) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042086981) (lf 8412724223781565628506) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 891794097059708948) (lf 135805189808295) (lf 135805189808295)) (lf 1035926879670681652))) (node (node (node (lf 1409392645) (lf 131950724382826) (lf 1409392645) (lf 1409392645)) (node (lf 58827831894059) (lf 8412724202890844700724) (lf 58827831894059) (lf 58827831894059)) (node (lf 13758980293) (lf 765686706262458376) (lf 13758980293) (lf 13758980293)) (node (lf 7986798647) (lf 6494019617145101828134) (lf 7986798647) (lf 7986798647))) (node (node (lf 647185) (lf 126456320278586) (lf 647185) (lf 647185)) (node (lf 12953460911) (lf 1080990361923141686) (lf 12953460911) (lf 12953460911)) (node (lf 46734747664404) (lf 972852293282758664) (lf 46734747664404) (lf 46734747664404)) (lf 3195173)) (node (node (lf 954862087049461892) (lf 918820090991263772) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738356211743) (lf 9150566955237920948296) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510329888) (lf 7010438369321756573716) (lf 6510329888) (lf 6510329888)) (lf 15301959780)) (node (node (lf 1335331) (lf 8486457131592242069548) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 1080987063388291168) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642313) (lf 7969885235038023893014) (lf 66528037642313) (lf 66528037642313)) (lf 864793392365174842))) (node (node (node (lf 188423) (lf 131951865233436) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 1026922976333217846) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 6493992579054663139336) (lf 7449862223) (lf 7449862223)) (node (lf 16577847487) (lf 891806191687614506) (lf 16577847487) (lf 16577847487))) (node (node (lf 1695903) (lf 125357748158536) (lf 1695903) (lf 1695903)) (node (lf 3959840803) (lf 8486484160886587736122) (lf 3959840803) (lf 3959840803)) (node (lf 7986536471) (lf 666609717644263436) (lf 7986536471) (lf 7986536471)) (lf 3244351)) (node (node (lf 18143888236565) (lf 954848890023739420) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738289045536) (lf 8043735291414593568844) (lf 35738289045536) (lf 35738289045536)) (node (lf 15369789603) (lf 7010483405318030360596) (lf 15369789603) (lf 15369789603)) (lf 864776899690758172)) (node (node (lf 29140078338053) (lf 954862082686631988) (lf 29140078338053) (lf 29140078338053)) (node (lf 8486430125394151096454) (lf 1103500665089097736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 765703198936973338) (lf 1957999) (lf 1957999)) (lf 105562445267008))) (node (node (node (lf 1138699) (lf 12080037940) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 109958276907062) (lf 1433647) (lf 1433647)) (node (lf 16175079631) (lf 6494019600652427411464) (lf 16175079631) (lf 16175079631)) (node (lf 3326211) (lf 999917876880851032) (lf 3326211) (lf 3326211))) (node (node (lf 1187977) (lf 131955623329876) (lf 1187977) (lf 1187977)) (node (lf 101716973625493) (lf 9150503900445091135552) (lf 101716973625493) (lf 101716973625493)) (node (lf 1117015867454554312) (lf 6125039685380314759180) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3309929)) (node (node (lf 4228128799) (lf 8264952087519248678956) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 8412697198885266473044) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 828759098391920660) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 900814492802809900)) (node (node (lf 99517413499013) (lf 8265006135112823734324) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512069) (lf 6051162634893771505672) (lf 13490512069) (lf 13490512069)) (node (lf 7584153648) (lf 7305703374689027883040) (lf 7584153648) (lf 7584153648)) (lf 1026932871938015243))))) (node (node (node (node (node (lf 548869) (lf 1008922871206674439) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 7527172400960118521908) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 7305541231908302716936) (lf 14564270277) (lf 14564270277)) (node (lf 132507124990128) (lf 8191237162221244547104) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1155211) (lf 116560312827956) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 1008918473160097846) (lf 3154468903) (lf 3154468903)) (node (lf 15101173905) (lf 8191120055436793167880) (lf 15101173905) (lf 15101173905)) (node (lf 3293449) (lf 7969885260326791331908) (lf 3293449) (lf 3293449))) (node (node (lf 1543675923) (lf 14630600794) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296204436) (lf 981890278997311552) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1117015867454554312) (lf 7453205258689818394636) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3252619)) (node (node (lf 4228112407) (lf 900814488306368556) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 1008922871877861460) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616103) (lf 882806691967041556) (lf 61029942616103) (lf 61029942616103)) (lf 1035922481624170540))) (node (node (node (lf 1335435) (lf 1117015860944044043) (lf 1335435) (lf 1335435)) (node (lf 12416491657) (lf 8412670159695316156468) (lf 12416491657) (lf 12416491657)) (node (lf 8043708269824413548682) (lf 6051207670890045292552) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1728691) (lf 828759099465662500) (lf 1728691) (lf 1728691))) (node (node (lf 95118293049477) (lf 15435874358) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959783715651750) (lf 1117012562409111606) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586627) (lf 7453340364479616499720) (lf 6107586627) (lf 6107586627)) (lf 3277079)) (node (node (lf 10182981046450943836164) (lf 136355548954736) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34088820293658) (lf 8043735289215570313288) (lf 34088820293658) (lf 34088820293658)) (node (lf 123710025195727) (lf 8781415867995595816972) (lf 123710025195727) (lf 123710025195727)) (lf 13422878792)) (node (node (lf 123708011454623) (lf 8043681230626878980140) (lf 123708011454623) (lf 123708011454623)) (node (lf 112713432342723) (lf 9150612001129799385178) (lf 112713432342723) (lf 112713432342723)) (node (lf 1108016365720617126) (lf 1071938082557460500) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 109955995058183))) (node (node (node (lf 10000343173) (lf 10469425180) (lf 10000343173) (lf 10000343173)) (node (lf 102816082665643) (lf 8486529193584326639668) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906480325) (lf 909801896485797896) (lf 15906480325) (lf 15906480325)) (node (lf 2039929) (lf 828759099868315690) (lf 2039929) (lf 2039929))) (node (node (lf 1187975) (lf 116561118134336) (lf 1187975) (lf 1187975)) (node (lf 106114751766673) (lf 7527172404258653405242) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307415701) (lf 6051198665889813790732) (lf 119311307415701) (lf 119311307415701)) (lf 3309863)) (node (node (lf 86871553228934) (lf 1080949679992520732) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691405471) (lf 9150593976835685220424) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321377) (lf 792714901499101204) (lf 15101321377) (lf 15101321377)) (lf 1138794)) (node (node (lf 11476967587) (lf 8486484153190006341676) (lf 11476967587) (lf 11476967587)) (node (lf 7822338331541218279556) (lf 9150621013826612281444) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 60480320979018) (lf 765699900402040858) (lf 60480320979018) (lf 60480320979018)) (lf 1008908580441292858))) (node (node (node (lf 1368199) (lf 105564659515436) (lf 1368199) (lf 1368199)) (node (lf 130304007577771) (lf 918839882200645686) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893198023) (lf 8781388844198808289288) (lf 13893198023) (lf 13893198023)) (node (lf 16510599358) (lf 7969876242132420296752) (lf 16510599358) (lf 16510599358))) (node (node (lf 2214731789) (lf 116561923440716) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 9150611983537613340730) (lf 12550824099) (lf 12550824099)) (node (lf 6510288969) (lf 738667307118837772) (lf 6510288969) (lf 6510288969)) (lf 3195205)) (node (node (lf 15944663597068) (lf 8412724189696705167388) (lf 15944663597068) (lf 15944663597068)) (node (lf 106115691323553) (lf 9150566957436944203852) (lf 106115691323553) (lf 106115691323553)) (node (lf 57731139264581) (lf 720657311219318804) (lf 57731139264581) (lf 57731139264581)) (lf 1008892087766876188)) (node (node (lf 12148056227) (lf 98963160481844) (lf 12148056227) (lf 12148056227)) (node (lf 48933166964805) (lf 1103490770423824406) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194343) (lf 93465468026906) (lf 16175194343) (lf 16175194343)) (lf 1008916274136809483)))) (node (node (node (node (lf 548899) (lf 116557561544788) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 8412616116499787612212) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 972888033719779464) (lf 5534689829625983565832) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 811091) (lf 891800694129475616) (lf 811091) (lf 811091))) (node (node (lf 24740957921293) (lf 126455917625396) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449468967) (lf 1117004865827602486) (lf 7449468967) (lf 7449468967)) (node (lf 16174882961) (lf 7453277314084833198088) (lf 16174882961) (lf 16174882961)) (node (lf 3260685) (lf 972885278631592004) (lf 3260685) (lf 3260685))) (node (node (lf 12013707411) (lf 126458870415456) (lf 12013707411) (lf 12013707411)) (node (lf 65425170161687) (lf 9150611986836148224064) (lf 65425170161687) (lf 65425170161687)) (node (lf 51683154083866) (lf 7010501415318493364236) (lf 51683154083866) (lf 51683154083866)) (lf 9328574471)) (node (node (lf 12819112095) (lf 1008900880973873196) (lf 12819112095) (lf 12819112095)) (node (lf 42336097181763) (lf 8855464092651374805076) (lf 42336097181763) (lf 42336097181763)) (node (lf 4353927053985891008550) (lf 101165002719252) (lf 4353927053985891008550) (lf 4353927053985891008550)) (lf 1116987274916986924))) (node (node (node (lf 1597603) (lf 1117018059967332359) (lf 1597603) (lf 1597603)) (node (lf 96768164659336) (lf 9150539922645040398388) (lf 96768164659336) (lf 96768164659336)) (node (lf 981897982089117834) (lf 7010438362724686807048) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007253) (lf 792723701350400036) (lf 2007253) (lf 2007253))) (node (node (lf 6346382602072256233604) (lf 105565599039546) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446957) (lf 1080987063388209206) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 882780300735184904) (lf 14295916691) (lf 14295916691)) (lf 3244315)) (node (node (lf 99516339626117) (lf 810733698457960476) (lf 99516339626117) (lf 99516339626117)) (node (lf 12752216242) (lf 954873079279550536) (lf 12752216242) (lf 12752216242)) (node (lf 15101321375) (lf 101164465848332) (lf 15101321375) (lf 15101321375)) (lf 14228185172)) (node (node (lf 123708011454609) (lf 900814490588217388) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840311491) (lf 1117012562409242714) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273498697) (lf 720658410730946582) (lf 57731273498697) (lf 57731273498697)) (lf 119856096297014))) (node (node (node (lf 11074117765) (lf 112160655638556) (lf 11074117765) (lf 11074117765)) (node (lf 837765199746654346) (lf 8855473082258443518004) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1062962225558880396) (lf 7231844327605877866504) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121139288) (lf 7453277332776530870314) (lf 8121139288) (lf 8121139288))) (node (node (lf 1302667) (lf 12885770304) (lf 1302667) (lf 1302667)) (node (lf 16174686353) (lf 8486403096093294919738) (lf 16174686353) (lf 16174686353)) (node (lf 1098995421161226388) (lf 828743704692031500) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260715)) (node (node (lf 50031738724379) (lf 8265042150715703230492) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 9150611991234194735176) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 891794094777647124) (lf 6913040483) (lf 6913040483)) (lf 16644104312)) (node (node (lf 12013854883) (lf 8855446056262632734764) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167501956) (lf 1080990361923174502) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16175177957) (lf 891800691847462938) (lf 16175177957) (lf 16175177957)) (lf 102263910383674))) (node (node (node (lf 9740205138888510980100) (lf 119858310889516) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304007577741) (lf 1080969471201902646) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 7231871349203642138632) (lf 16040714439) (lf 16040714439)) (node (lf 3187075) (lf 891820490707484740) (lf 3187075) (lf 3187075))) (node (node (lf 3288604689) (lf 126457528238156) (lf 3288604689) (lf 3288604689)) (node (lf 3557179428) (lf 7822320312737077985344) (lf 3557179428) (lf 3557179428)) (node (lf 66526963769429) (lf 101164465209356) (lf 66526963769429) (lf 66526963769429)) (lf 3227975)) (node (node (lf 10738704532) (lf 8855464061865049227292) (lf 10738704532) (lf 10738704532)) (node (lf 106115624206496) (lf 8855464088253328293964) (lf 106115624206496) (lf 106115624206496)) (node (lf 57181383442468) (lf 738671709728833556) (lf 57181383442468) (lf 57181383442468)) (lf 85771235967004)) (node (node (lf 125906229436579) (lf 8043618184630142189620) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166964745) (lf 1103500669115629636) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911023) (lf 107759119400986) (lf 16040911023) (lf 16040911023)) (lf 1026930675532202056)))) (node (node (node (node (lf 1204357) (lf 1117009265149542484) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 9150485879449511854132) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 7010429355525432049672) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023669) (lf 999887085186564128) (lf 2023669) (lf 2023669))) (node (node (lf 80999653353768227677749252) (lf 12482723894) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 1035944469373550646) (lf 12819243183) (lf 12819243183)) (node (lf 1080977173958426768) (lf 882806691161735176) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 3244303) (lf 999907975907491910) (lf 3244303) (lf 3244303))) (node (node (lf 1220629) (lf 126459138850916) (lf 1220629) (lf 1220629)) (node (lf 136902151184565) (lf 7822338331533634011208) (lf 136902151184565) (lf 136902151184565)) (node (lf 14698561738) (lf 6272640659568023879692) (lf 14698561738) (lf 14698561738)) (lf 11543863340)) (node (node (lf 14966841503) (lf 1080958476085542956) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 1080980466318524500) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941383) (lf 882786897804951572) (lf 135805726941383) (lf 135805726941383)) (lf 918833289358835764))) (node (node (node (lf 1409359877) (lf 126453166194790) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 981883681927544884) (lf 1400875) (lf 1400875)) (node (lf 5167988748) (lf 720650709317664776) (lf 5167988748) (lf 5167988748)) (node (lf 991351) (lf 8191246171619522560036) (lf 991351) (lf 991351))) (node (node (lf 7527046286980775231620) (lf 119859250413626) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11216124835161333678096) (lf 1080989262411497526) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1744981) (lf 891787499989942280) (lf 1744981) (lf 1744981)) (lf 3211553)) (node (node (lf 810733704834072708) (lf 8486313007608072929308) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738356244535) (lf 8412697192288196706376) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 675621309711040532) (lf 1843297) (lf 1843297)) (lf 15033491552)) (node (node (lf 8265006124671624773776) (lf 9150503889449974857772) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377215173) (lf 8855464099248444571744) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642341) (lf 101165136936982) (lf 66528037642341) (lf 66528037642341)) (lf 9329000502))) (node (node (node (lf 13221798021) (lf 125354795368476) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 900822184887795766) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 720650714149552136) (lf 7449731147) (lf 7449731147)) (node (lf 136905708437688) (lf 972878685991010346) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1433735) (lf 116561655005256) (lf 1433735) (lf 1433735)) (node (lf 3959857203) (lf 9150503897146556252218) (lf 3959857203) (lf 3959857203)) (node (lf 6376071191) (lf 7453151215494289850380) (lf 6376071191) (lf 6376071191)) (lf 3211569)) (node (node (lf 85232590831888008332066826) (lf 8265096193911231774748) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 1080973869248757832) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181459491) (lf 6125039689778361270292) (lf 7181459491) (lf 7181459491)) (lf 810733704162213916)) (node (node (lf 8338730055520019054755) (lf 1116987273641803820) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007083520195) (lf 1103463281693196296) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906676909) (lf 765702099425329178) (lf 15906676909) (lf 15906676909)) (lf 981890281211904064))) (node (node (node (lf 13490004101) (lf 11543593004) (lf 13490004101) (lf 13490004101)) (node (lf 1062946280693907596) (lf 1008916274136809526) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16174932173) (lf 8191102041038283653128) (lf 16174932173) (lf 16174932173)) (node (lf 3252619) (lf 999907981276201030) (lf 3252619) (lf 3252619))) (node (node (lf 1187981) (lf 125358553464916) (lf 1187981) (lf 1187981)) (node (lf 101716973740197) (lf 900825485704495168) (lf 101716973740197) (lf 101716973740197)) (node (lf 136904298930389) (lf 909804095509053452) (lf 136904298930389) (lf 136904298930389)) (lf 3342667)) (node (node (lf 1302559) (lf 7379508371979579588652) (lf 1302559) (lf 1302559)) (node (lf 5033746499) (lf 1117004865827848268) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260036) (lf 7010528441314304147476) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 94567328563244)) (node (node (lf 12148056197) (lf 7527136372163099492404) (lf 12148056197) (lf 12148056197)) (node (lf 57729259970569) (lf 5534653800828964536328) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584202856) (lf 7305658338692754096160) (lf 7584202856) (lf 7584202856)) (lf 1117002667811340360)))) (node (node (node (node (lf 1204359) (lf 1026943869403299936) (lf 1204359) (lf 1204359)) (node (lf 12416589991) (lf 8855355988668131672116) (lf 12416589991) (lf 12416589991)) (node (lf 113813212455107) (lf 7969660047360073564168) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023635) (lf 7010528450110397169700) (lf 2023635) (lf 2023635))) (node (node (lf 86321394720901) (lf 14227767350) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040452267) (lf 1008926169741606966) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 999900281473581064) (lf 1728595) (lf 1728595)) (lf 3195157)) (node (node (lf 46731190509573) (lf 131956831289446) (lf 46731190509573) (lf 46731190509573)) (node (lf 1531963) (lf 8486421118188385828936) (lf 1531963) (lf 1531963)) (node (lf 53332690034767) (lf 7231889365801174908940) (lf 53332690034767) (lf 53332690034767)) (lf 1105974)) (node (node (lf 10625756950164884652048) (lf 8855301941074556616748) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 46734412128261) (lf 8855446081551400173658) (lf 46734412128261) (lf 46734412128261)) (node (lf 1108016365720846534) (lf 7969903248337021779988) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 98965375500340))) (node (node (node (lf 2483134469) (lf 136348770959466) (lf 2483134469) (lf 2483134469)) (node (lf 58827831861283) (lf 8486511179185817124916) (lf 58827831861283) (lf 58827831861283)) (node (lf 15906480331) (lf 792708304429334536) (lf 15906480331) (lf 15906480331)) (node (lf 974903) (lf 855785095410728998) (lf 974903) (lf 974903))) (node (node (lf 647199) (lf 12483117114) (lf 647199) (lf 647199)) (node (lf 16174686383) (lf 131948912394294) (lf 16174686383) (lf 16174686383)) (node (lf 48384216432660) (lf 999873891047030792) (lf 48384216432660) (lf 48384216432660)) (lf 3162407)) (node (node (lf 7822230220957683957892) (lf 954848888547098652) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638576148527) (lf 8412724213885960978504) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332622901280) (lf 675621314945531924) (lf 53332622901280) (lf 53332622901280)) (lf 15436144742)) (node (node (lf 2617548835) (lf 954857686116761644) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 1117015860944126048) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282196226605860044900) (lf 8191246163922941165590) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 900822189384204346))) (node (node (node (lf 319495) (lf 136349911810076) (lf 319495) (lf 319495)) (node (lf 26391299309604) (lf 102261695397942) (lf 26391299309604) (lf 26391299309604)) (node (lf 1695947) (lf 7010501413119470108680) (lf 1695947) (lf 1695947)) (node (lf 16577716415) (lf 999892582744703018) (lf 16577716415) (lf 16577716415))) (node (node (lf 1695919) (lf 126457259802696) (lf 1695919) (lf 1695919)) (node (lf 3959840787) (lf 981886980462428218) (lf 3959840787) (lf 3959840787)) (node (lf 1777753) (lf 8781316788803793485836) (lf 1777753) (lf 1777753)) (lf 3277119)) (node (node (lf 18143888236557) (lf 8855392004271011168284) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738289045536) (lf 8265096220299510841420) (lf 35738289045536) (lf 35738289045536)) (node (lf 15504007363) (lf 7231844334202947633172) (lf 15504007363) (lf 15504007363)) (lf 900805696709787676)) (node (node (lf 55528894341157) (lf 981883680853508148) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035937878814244998) (lf 1103463281961631756) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129856929895) (lf 101166210138138) (lf 62129856929895) (lf 62129856929895)) (lf 1116998270033264704))) (node (node (node (lf 106507) (lf 102266661453876) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 1080973869248479286) (lf 3288719403) (lf 3288719403)) (node (lf 15101173961) (lf 828755799051681800) (lf 15101173961) (lf 15101173961)) (node (lf 3178761) (lf 118759604682840) (lf 3178761) (lf 3178761))) (node (node (lf 11879587985) (lf 136353669906516) (lf 11879587985) (lf 11879587985)) (node (lf 1098979476296319140) (lf 8265096213702441074752) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123159866671304) (lf 6272613637970259607564) (lf 123159866671304) (lf 123159866671304)) (lf 3342697)) (node (node (lf 6375612447) (lf 8412526040109193527340) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 981901274113589332) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820014244) (lf 7010555462912068419604) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 918828887084204043)) (node (node (lf 125906229502117) (lf 8412580087702768582708) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502125765) (lf 6124949611188743929864) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194349) (lf 792721502327144480) (lf 16175194349) (lf 16175194349)) (lf 112157300195339))))))
set_option maxRecDepth 524288 in
private def p28791 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42c02e8f349f6f190c32a449d8112127275fc0691d7d3b360808ecc884f022c21340b7810e02da059c087016515e63168578860718c418143058c620c12758c0671d6110a60458428885b022c216421780ce085a129c08904a50936044824c849f0224127425181120942265c62f09950f7603483dc80f7018c03d40b1810e02c2057c087015d02d604380b4829301940a445778c5a15da2bfc62d0afd15ee316857a8afb18b42be44d18c5e1342266c62f0999132631784c8899f18bc26743018c620c02183c631060d0bfe31882fe8cb318ac32c43df80d20f7a1f0c06907c13ed63218f049dbf18c476f4edd87023b720ddc04b03753a860338ea08d971b2c1214fb38baa196a086c10d029701940a54f4d81da3d327d8c44b0cb53ebe32d85d5062a08120a3c065028d3eb62ec82749ac7358c0af815d19ad358e68381611ac51b5e14180ef06ae0aca366c6d70d993dd60c1805f061a3dd2769c5471da501b602d806c9eef14947bb83429f5706442a281b29e4715140da43e380d20f8a370c6f90dc11b0e146818306423c8c1a186c30e0e1b7237bc6e30ded1aae38486aa9dd73c8c11d8eea9f53041c0a24fa7805a0f320a3c18d028d3b0e0c680e09d73022475c469980963b0a105c05f0415030e34c80c29f4b040c7d1c46101c13e862528eba9f3f128430a4f9d82063e6e23180e08d7f1afc04d4f99857a03827cbc2bf01c11a8e38086a29f2b03dc0ba4f938dd619fa7c8c10301c13cee79d80c29f1f0a1c7914f8d82061a4e044829301c110ae045842a80e3016c06186930e1219fc03880051e4910be045842e9f17019c14a80e08d8f0c343634f898c7e18527c3c0ed08a60c3a7c2c0ed08b21624187469d8912038233bc69d01850c3e1f8805b0ced0c2e187830b0c293e0e19186149f031a4c0614f259e4a082a797c30d1e5d3dde7bb80c29db7014c76d4f7d80b63df27bfc6830db101d602d80749efb00e40364f7b81d60a043634f7980b63c7a7b3c05b1ecd3cfe1ab82b69e5f0a34363c05b1e7e1be43638209001a00147974f3f80b61a1c3548f3e9e773cec1064f778d321b7e38086de8d6b004406186b50ce11b4637c86d09e63037c24d46f38dc61bca35fc6bf01851a5634a80c28d3f0c840618f3102a9049601b805b01d60574037869f02493dd6085814484830c841204f73894a14742874f719746105c5b64f6f81060902348c6d10df21a427b6c8911ed723ec090885a8d371a6c0614ee985ae0bc2365c6cb1dd20aca7b4c1ad06dd3d9e1fb803b00e13d962d6864c8d3f1a7c38586809ec71194070467b81e219ea7b0c0650326051a7afc2d705dd3d7638486ca9eb7070c2c5820e9eb31c1c3614f578d721a0e38386829e9b017c7a64f5582023d4e2a481b89ea31b3436b82b49e9f011c7714f4d806e01b2345c70b0d151b5636a82b49e87020c02f81c31e86090c3608f4b8e161b3279dcf3b0d853d260d683709e73017c7a146ef82f2057c06180990d7f1a4c38486888cf7021c02280ae8cdf1afc363866f0cf619fc3788f388d2f1a5c061467781861a4c34b866f0cee19fc3778f399e7201c27a3c7070ddd3d1636386f90de13d0e0e1820a9e83064c0a6c06502993cfe036800302891b5e38586d69e7b022c22f80e09e771c1c34b46db8cf61b6a79cc00707a51a9638486a48ce701743394f3780ba00e40758f1f80da030c78f867e8d631c043584eeb9dd60aca796cf2d0d7d3cd60c081449e671c2435f46ad8e161ab2375c7090dd53cc635686b58e161a52339c10b01861a4c34a866f0ce61ad4356819f0a3a055a353c6a70e021b12797c14500da1a94796c7090cfd1ade35b8f2b8e161a7a794c67b0d8d3c9e2a885c69e4b1b1c061867b0d353c8e0e182089e430acc36ac0c30daa3c7e38486929e3b13ac4344f1b83f23bba78cc5e70cc9074631783b30991073e0e781d10c513c5e32086578c560c6c32b46558c5613e432a4f158c6a16d43254f13891e0382788c101036d3c3e31586569e1b07240184f0b83360d6a784c6410cc93c1e08083709e0b18ac32a4f03865e0cc4173824c9e0300ac01685629dff028c0d58170893b0a6c12644938926033424e4efd8c5a132277dc4e31df3128425c4ef7802e00b41e34ef5865e0ccc04481c7053a0932779c349065d3bc60458467070210ba777c631062a0bfa5b9ceef16e616ac2db8b7496e72de42d68b729ddf2dc45b785b116d93bb615a8eeb8d7e3ba638486d49dcf032406685349dcb033406e81b287b701a41ed4ee380c603e403d4ee18e021a9a76fc2e105fd072e06980d9006107260e481cb0c513b76034846707b53b6e17e81369db3018c080840d00f53b5e23880e09dab044425a4ed388c63b460c88534837703e4031840b00f506d60dd80c903693b3e31586410cb13b362a38ecb88c6126a764c63103f215fa760c08b06f63b02763c46100d20ff41bc83dc9d8b018c230840307b9364e1c083791b253b0e03180fd081201ea760c43d08be109a75fc46108060f6a75ec20303de00c275dc4170a193ae614f824e9d6f186475ac5d90cb53ace20b85109d63166c7504eaf88f212340704ead89d213945c44eab8c72193a754c4ad095e00c2753c64f0c1a0bba752c2af0bf93a8e16d833706493a860e6829b042d3a7e28e8e9d894a143274dc2af04bd) (ReplayFast.packedGroup 6 0x5409b80870112375c0a78e291aee332c12e8d369aef34e46b8cd3b0e6934de69b8d771ad20c3410d8d709baf33ac6d48de11bca0c3412e8ddd0436375a878c715062a009400a813719fe351e11d87469a83021c661825904b6351c1118d4099e33384674830d19e138a604380891a3205846b94d2984b6095c6944ced810e096c12b8cec9a1f343c12c8e28a1df15442b750ed847633fa6acc08b1a8b14a428a4cff8112351467f815f02c2356267fcd45010e0224665815d19fd43ae0d68170a1d313bc82b50e7810e34f608b81729a77022c80f4d379a7634dc1b28d3c9a731c5438e81210e6134de69b8cc102be34e269dcd3b064234da872c025002a04e2871c23b082e388a86cc5510476105c2e64dd9810e05c2673c0870112339c6eb82591bb1407e25585169b97174c13b4dc784760ca26a2c087011233ac6e381631a893576229901e9a9707c413c4d01810e352c86c8d5d02c234026a5cd4b1b9537260438dc919de058c6a450e18c62196a86fc025019e052286ec4ef1d55436e25184ba9a97352c0b18cf0a1b305740af8cd09a13058468450d784760c9286ac1d303aa18a2869c62903aa0cca868c08304fe1a6a867c1030931433604284550dfd432e146818b0d2d432607480ef17f5431e07f90c5831e0382861c0ff03220382860c46f07c142fe0c7829706ce0d4a85ec04900f52d4e2dd85b716a542ee2d885b50b5a2d3285cc4a30a1d42de2db8572a16b15442b850b39d4208ba858d0a1066542be15783589b0736046c185c51ae542b612b8f6ea15717147a850a98a161072852c25921491b4e37186d2a14f014c09e50a5812e1a447b750a38b36085a850c089053a038284fc1070216330a84ec1c104b63dba366c27f05661b347b7509b88b616141e95099812a10ea84bc26f212b03d40595093815a05d2848cfe706e1423e25084e1097542362a7856ea1170c64180508986363b3a0a0c1f105fd04ee0a080170275421e1da8576a10b188c2bb508389560742840c4ab09910f3e27b9076878b0f1400d83cea0ff03dc059507d9e0a18742bc507b85aa0bba83cc6250af941de25584caa0eb0b8419950738956133a838c1ff060941be0568172a0db0b34303506b89de193a834c3b709a1419e0fc8306a0cb0ef42be506389ca12ea830c1ad06d9417e19a832ea0bb0b4c178505b8aba00c282cc2cd06e1415e25d860b8c16193a82ac131099d414e2ae855b006141462558518a09f187c28c504d8cd240b62f585e92059412e2f580e0835706ac0d280e0a09304cc182504789ca193a822c1f905fd410e1db84c8a0830cd41ad503f8c6e40f62db864aa0770b5c1945039810a01fc21b5037810a020c81550358c66193a819c2c106d540c632f832ea05f118c816c49101c140ae2a885cca053128c288502780be1bc47a38f290d2e00241055025810a115c37f5023810e03cc07043ff86f20ffc1ed502180a202c280fc37707e23e4a80ec19102023e6a80dc28306ae0d0280cc03b01da0fdc037501785060d5c34d86e10681405601d83eb1f270f4c7c9806e9a0f405462980e51a0d405607580e71811404e02280b0a0230a64301900f88ca17c2806c5d9089d402e0c3830d02893d4612b81c11ea1402630b865aa00f00e403750058a1214d22cbc5910b2e18a2801c62f0cb53f8e0c28fe2870b0e141c186288d3f020c144869e9eeb3cb410546a7861a3dd43538208a0030dfc1e34fff88020f827dfc26f1f7d3ff62f486629ff7063c1a94ff98a8e06e2761c0651d853fde06d81b09feb037c24a4ff38c0a196a7f8c50902b13fbe0cb83529fdb174432d4feb8642060c0aa4fe98ba609e27f3c297032e3e7276bc1971dad3f9609c8141021e0bfa7f1c4591e493f861bf83ca9fbf0a042c385f50bc53b5e1528ed69fbb11b41f046a18d421a327abcf57033d3f6e23683da9fb30b5c1924fd188c23f427ebc0cb01920d4a7eac46107b53f4e77086789fa30de41ed4fcf805e0f227e6c62b0cb53bb614085870bea3bb41054fc59f8a0d4a351c6a30cf13f2e2a28f049f9316041f14fc7839208127e2c2a50cc53f0e23083e29f83037c1a94fbf889602ca7dec2a51f7711bc0704f5184fe3d441214fa9863e0d541a94fa581ee02ba365c08304ae07043654f878d0601b21bfc37f06fa18a27c2c2710cb53e0608084949ef7128c7bbc39509713d161068f4507a53d6e0c58f769dd7017c7754673830a19ca365c27f0d951afe03f86be9e4b017c7924f3b80be3cea377c0e70ddd3d0e0428f869e7f0a047c2466f80c219ba79bc17b1e6d1b0e02f86c28483020c120470b85063cfa384c0611eb5049608481248e0f05ec7d4470580d23e92381c17b1ef51c061438f4280e7016c039406f80b601ba0aac08102a9082602f8208813701fc04d42438106090a0abc08102ad0566040815887a701841e9409780fe025a107c05f041d083602f820c828b01740a2441d810a107204cc07f0131027603f809c8ceb1c1c33a46fb8e0e1bea350c7070d411bfe3848f808cdb1c2433646f58e121bd2371c6e30e091bf637186fe8dd31b8c37446f98df21c0a373c6f90df91aee38086ba8ce31c2c33846bd8e161b9a33ec70b0d79004633e80108cf319e400846758cea0042338c671002119b633680109f730c840c1828906813e3e02f8f8e9e6b)) (q (ReplayFast.packedGroup 6 0x44044104be587ca307c1f583f107de2f946d18da50a86442a60fc06318420f948969105221a141460f512d80c6019460784d90a86307a2d3c5370b4d44ae2ac8578a253007c00990e102791bbe04086ee8b4f0f9489285a6a24f0f94892c0d9018e440424d45a78b4e44143a785b50e7d169e27391050e7e378c3a745a38b4e18742d1512381aa031c0dc4be58046004c317862d07962f92739ce7307ee0fac73c4e739cde0fc473946a182c61a8267accf51b9e05846824cf582c6057467a511f87ca447a890c4ab0a69447e8828504a23b06fc878511b87ca441427e51198046004c2e885cf079144063229100a22b0364011911497f72fec6098bf502be30425fdd11917f6058461b511982c605745fc511783be15ca350c0990d42049a88ac5d108513e4e00780051f25444e16a876aa223173c2bb510f8bae196a80ac3732029443639b84e70e4d44168828e46a217196c884c0d9018e126c2e88494a20f0c6409e453f833214fa882c4df0a721cda881c2a9045d440603480670bce169a87fd0f5079543f639f90f50e7543ee1a4836ea1f3105c21b50f78e7e0f4439350798bae07fc83c82fea1eb01a403390f38ab216921b1cf090c820d8c787501b82fa406a878c2811e4919be337820aa14b188c31381d6a10f13a44b35025837e3f4e147820a9f5f0114078807a8d6711bc1ee468f81ba03340dc40978642096404b8155000600347d340978d661ac4368868f0482001404b418b83160a441a14fa784fe42927bac3890c513dce06380c506f60154018420f850e083a380c1cd04990ac604285c503863c9410587010d920ac437185e29e3311ac1c484289cab223442b812111ed392e0a7850e9c8f19047824e3d8bce37a632286629bc718d43254de19f86103a6efc61105e537761cd8ddb8aa215b26e4c5b71b6315bc6d5c6090c9936a60c790a09ae305c40b7804d0165347e2ac85769a370b94096830499df177c2a985c699c317640568276902f0eac1dd8030901f005c7d347b180a202da3b0c761011d1eae04380890bae07fc13c4761810e0224160870f83e209ca383c1f1060d08e67ba806e811f1c8c11c808f10021c5419f88010e0e053c7678025002a13dc09c85491b911c1e6ac8734811f08e4390808f0e0e356440e47078f1e20043b982db029e371c41f42398e420b6c047833f0116022411c878f0e0e34ec40e870f100a38f441f470f907e1e3c11d8d3b103a18bc04390d706520cd40a7877302e6196c1b581330baa0aa43d1883503be097a383c08f04721e3c39082db102e1c1c3878761107e08ec86b83350ed620ec32286650bba17242a68551106a175406980c5210e126a3b5c63d0aa618523b0c08f04721c1c414881709021d843fd47678c8a3c623b2c633066a19923b0c4ed0ba21c3c045808709720e34227470f8116127c251851710391c1e04782390f1e1c8406980c5093220fc11d82db067e1c1c38782a904bd1c3e1b5833506491c1e047883f011e201440b878f067e021c0148015011208ec383906d0b9e181441a83cd073a392c12e8d1e8e0f021c04486030e0e097468d47078112391a20dc33521ad104e31e82df8a9e185216ec08b0a2908e619f811f8c823c3a08dc6431e1d024639a851d0e71023e19f90df0e2e36c46f087610eb21ec43b2808f1ab21eba047c7ad0e1e021c03e8089029e128c814850f011e1eac04a841319d633840b381650472047c08d8fd30e0d023e22a814f0e1e021c03e8089090a1ee43db823b083633ac6d48329011e02440c4861105be0b742e486710bc21a523b2cd3b0f5e053c0448ddd1bc51d8638b8db121be0cfc6f0880f0ec20b6c0438765029e0ca46778dab04b2096c1938de91bb60c3410c8dde8ecb35c440747619a761d9c3b290030c720cfc04580890ed61d8471e876e8ed712142ea87710ed616dc326480f8e2e36c419f8de11caa203c11d82db010e009400a80890652346c0b081391ae9203e693880e9cab349c3b14e53873a15b271ec23b082e3952714c39d0971378640087389baf173c32d4db19b6237846eb4de5882e3a7a6f0c715010e05cc08b81331dd21c726ebc72121ba1cc26d8cd411aee1eb469d87af1aff053c7b94d778c7213a43274d4189de34de31b864e8f2307e42bc433f86361d4c19f87230f221c5a693c639208d346608b90e88f230b041648087011209dc13985d70f221d2a68bc4f509911e460ec83151a2e18e47af87909a2f1934678c5b70e7933b60fa82728593021c04482c91b95339e16a82f099cb021c0b9433f867e1c8a400c08721d50cfe18d875321be021c0448315100237641b483651a8e339419f8dd699cb1e448738ee8867f37641b483651a8e0344045808700fa02240138ce719da0cfc678825d19ca0c3468b4cf19b620c3471e433f842e088419f4ced810e0224724825d1a390cfe2c08183067e33c46918ce51a323494600805d1e8603b4690859b1a4e17d46764cf18b02097401f8db118fa3944727805d01ca3574726859b1ca64094676867f0b7a01ba676c4570bca1be434d4ce7862a3d7c38e4801862a095486f8087004a0054013813721e20da41b287151a6e08ec6ee8d771a8233b469c8ce70c5e086c7d78cf1012a20026bbc025002a04dc043814f064235dc66882591afd377611d87b69a6f0d941b48721004a) (ReplayFast.packedGroup 6 0x18c5ee8cab00b102be031839100b236f440f405980b20f9405785a70286035432d405987ca02bc2d380e500b102be02c814300d20f9405780e518350fd6157836081cb39bc32d40d587ca01a46cc40af87ca01a42d38bf307ee2fb202cc14301aa01a41fa8e01015e37f402c806917d62f5a02cc06900ca36b408380671bee00dc1f280590046004c682807f01ca1a8435c868d013210c41118df31efa06fc34086711e560e3c0938e05096e0f1a35cc0691a0a03943b446a180d233d2057c0d500d20fd40a186a119ea03540a183f500d21a840ad80651b5a041c0338df71e9a19fc352900b0d0e1b6c14080ed018e004c057825506b60aca350c06900ca36b408380671bee3d343408f2b0d1603b401b83e5024e12dc3508e0507ee383a350c0690046004c1e3843108920264682426982f603ac13443f587ea05ec032806917ce035408b83e50cb61ccc63781750e250fd60a180d501d600dc1f280d9018e1ae424a910908620fd4350865a8ed300dc7c346a1822e0f9403480650c5a169c5f38bed17c205d408381630d420e6c3b443f581b2031c1f29109092a01a4224865b0c5e18ac5f683f509fa2fc235cc14301aa03ac01b8be51f0e1ae25f2c537028603ac0cf873380d203540a1873302c60f945f28c971a620fdc69a4be580d22f8432d473382ba1cca5ebc3e518f11cce03483e517d231e2395c083038619c21fdc03d02c2049a0a1c14301aa045c399806300d2137c65b8c9907f61d3c32984f70e5612143a485b30b7243f2395c72f07ca01a4031802300261cac1e3839519510fee0348063196e442c1c683fa8e67018c0348cb309d6138c3a7872f1e0a187c265470d8c46133a35fc3bd210a133a0a1c0d507ca01a4031910d19661414882851b09fe045c06c80c7092a1cdc28e87330956146421e84ce81ab0f940a180d522122f5c32d40d5828636f45f2806900c6035435f854918a11afe03186bf0a92313a35fc06307d2152462b40d5828636f4034806301aa207c64c40d58e1a050c6de80d500d2018c5eb8c31195232dc034806307ca1afc6038c7998de196a35fc17f07ca039c020865b01ae01a403180210d7e18142e985ff222a32341268cb919620a04641845d0b0e0ac235fc0d901ae031c034806300b2008424b84310bb210fc1268cb11906115414386bf04b2096c646822318c131be06c80c7089638dc24b4bd780c6007c00986310c5e04f45eb4c3181aa36f40a184db183f01940318c3107d230d2386c1431b7a01a4033806318e231bc1f48c78828701a40338e8f1b220fdc72281431b220fdc74780691b3a307c32d4703861a1c0a134cf5700d9050e6c883f71d1e0e443868143038606fc06b80690042397471c826904991c360348d9c872336f473941e38cfe01b20a1cd9100760fdc7478be501aa0f94034806500b2007c0098dc10312442473785371c1e03ac386806d0d021a1433e86bb033e056c09b82ed05fa38e438f814303c60e443384e9384ba026a737c549221136466de8e8f07ca3644884806917da196a6c8c0691b7a3a3c7378be51b22007c0098e9322161d3c27b9106a21716d42de85bb0e7e1d2439d8f398b9e347a749cdbd1d1e01a47454e7380d239ca747c3f107d603546de806509b636ea73bc23b1d4536f61f28caf8b4e32ba5f2c3e517ca3a545f2806900ca39dc6de83f91b8139de5f280d509ae0f940348e929b33325c60d4be580d2018c5f28cb317ba32ae1f28cbd07d232bc6554be587ca366464b83e517ca36621f6c3ed07e632a260dcc1b1d0e0fe47454c1b87ea306a5edc3eb07e20fbc74740d581aa2f6c79c8e76a13b070c7924fb3850e427279cc3e51d2b0fac1f78e950b4e2fba74ac3ef07e20fac1f2865b192e3a3a73bc0d517b60f940348e771d272fc474a83f7195e3a1a744c2871e7139de5ed83f907ea0f940348e8b17e632be32d8c9781b2031c2239119092d2f6e06a83e501b2031c0348063192e125c73b8caf07da0fcc654911900c601a45ed865a995f39dc0348063196e019403184d918690f9e65b83e7195d39de06383e501b2125c0318bdd00d232cc1f2865b197a44641f48caa9c6f004c83f8dbf8ba6196a64bc0d500d2018c64b8dbf1c0f32cc65583e9197936fe64b8d9980d2018c6cc8ca907e632da6cdc3531949366603183e707da32ba64bc3e5088e2f9632d85a78046004c317862d0795035606a8be507ca01a403180230026169c2a18cb5197e0fa464b8cac983f007c00986310c5e04f22d3c0d50b4e0fac1fb80690a863a5a2d3c0d50b4e2f942a183e50046004c60f8c970a92381a64bc4c7192d307e0348065003e004c0758d991d1239dc6df84c702f604f409c82fd02b6307c71b4d9987ca0fc46cc84c71d21366674880230026325e1e583c70baa44a260fcf571ef920863168fb2903f32841f48c9681ab03542d383d1224e208206ac5a7220a20940348063103e035440484f1223632cc7438c1b87ee3a5206ad11f103e036406a8069183e3a4c89084c8903f169c882882507ca207c40484f109fa0f94882882500d23a5489285b51041207e2d38be5220a209460d8069098e0ef440f85bb183e3a52610c60d05e1307e2d3910509d6209260dc3e501b2031c24a4be597ca169c03180691836366c1f280d9018e36741fc8d990a864414412849b0b6a))) (q (q (ReplayFast.packedGroup 6 0x2d6256fc3bf20a91fde00987f6865318ec30a413f827e432c19449f19d562afa194c9f106512b6624180e09293008c4a44a49822e0bc251bc6390c9927c6056846b13e127ce09e817293e310bc0b98973805a258e00d813c9293036421745cb837205c22d4c10102e10ca632d86170cc504fe865813f12e60ca44a489f31ce63bc411b841113e240ac4b187ff0b9617342ef854d0b522b8c0a7896a92c72e3c4b78b0115c925264f98e731de208dc20889f120562e942e585cd0bbe15342d48ba28653432c09f832912e6258c51b823712920cd47374a37949208dc51b814f207528de56c8ae9094643f24b1d0cb027e0ca456f896316fe289e0908ee892e727cc303829308be25ca4f9c46b053e25ca3ffc7ff0b990ca6865813f13e20ca22d4c6450b5127c60ea825301be10bc4acc38912b124e61498e9283ab075481e4329846e1044513893920560ca44f88a33029e24d249cc9f3146e24e4580c14f205129263208e450cc60a74235897384a600bc217497189de13c45a1496d89de13c45a2413f9d1e04fa4b3c3b51a3d2576080849a92b30dec2bb413f9f9a4464865813f0cb639bc30b83510cc611ac2438df6827f08dc2088e6f066a0d2409f895d12da2c044b3902b1e1625624b6c95d027e08dc20889710c1e17324aed10d027f39bc1a4833512ba39bc1a48411046e29241a88335177611ac32e842f1bee00b400d83870712029409f911b1b9204042418b0709462f8c4b9896d128a18e43684be3a1762f8c5894b07960e2f8c4b14bbb9bd2198c3198bbb20d640e26fbc42f00464282524ca531bee289c4f384ef0c722922894c3b51f25449e2a785ab0ad93d5e1608f56a24b190c2cf511988ee4462890c6411ff9447e090884aa233432c88c511b8c520cac3335119885e008c123808b0912442c070510d88224432885c3512215443611b910c96032c045815115894243f2580d02b160144368158a331d3e28f2885d0090ccd418e250906295c740ac2e58ae50bbe2b8a884c4e91a6d441e0e3857ca1ff0e6c77d50fd8242418a87bc12121d125267ec8948a07b071c2bc4a4994a240f452450cb8a26186432d50c989ca34da4aecb8712ba3c2c5814971a05625c44b384ef21763aac4a04971957225c4863c12119cd42ee27790a3824212ea81ccb131e1625ca81bc1d905e9259e81585cd1706259c30890129b932ed45df8bbd1b920764700501382420bc274ac5b517652eee5da8bbb155a153c74a4fd3824221527dfc54d0b993e9e09082f49f2707d42bf4f8789da13bc5a74f5783ea09ea7a6c5b91bb93cae2738b2a9d2b12840574e93853e181a747c62d0cb52f8e090819b17c539ce0e6829b04a539be33486670c8a2fc272ec4010b45391632086669c73066c58a4e37871a3be2700c2c304f525b6316862b12da254c2dd89729bef28f48158a40944f289c8158a2a865317343088551065227c26e9c4ed09de285a6e0c4ef112936f60cd8540812f0a0c04b469f83061a7a06ac5ad01a934a60748fa69a1f34a46874dad80be432a353c28d0d4d0fee08483fa983700fc749472b80be1caa5edcbdb18352d4e2d68b529b330a5c863424185120902385c0ef0e151c2614587089b2303b48644d358b564232684c2a32145341618a906699f303dc7df4cb385c20cb2657c44504d61f563ea8c97016532b6215842909560dec2674cab885610a41c38512992f006400d882d849a037c214482b8cc6187c28948038b1619ba3ffc60f0a211ff622f84288fb3144c31383328fab032c066824d005e10a23e4c471053e03823e0c5530b991c6e23683fe80ff01fc38d47898c420cb23c2c6370c9501fe81c807e8eff3c3c78285a10b3e11b41ff821b0af501fe042807f01061e142eb85cf0baa1ffc401877f0b9633bc2e685dd0e821844322866504c20cd415787d521ae1f023c2c78900fe020c3fe85d90ba21e14416882b04c20abc3ec8081010a020c2e58cef0b9a17743a086110c8a199419483490f911e2665587890bb2325a655c08300fe32660ef82628f1340dc3c44c97a06e1ffa3e0c3490f81324e321865698f318942d24c6f81da19ba618c2e1065d307e07b80b497e7095c36b4bf188d60a7c2f8466f9f2619ba107c1c3041d2fb62db85b115c52fae1ce90b497d30e7484c40e581ca34246e94be78ea613943984be58b7216cc2de8bc697c323942d888de97bb2e541ce8b7497b316ac2dc85b716a92f5e5a790bb1691207e07890128ed312ac28947338c520dfc389c56100611b46277864a893b073424e4653838a085a1c8c0810216060435a40d58c6a1932057c2d50c2901662c58fd28027004c02c80af07e20fac1f28065195e36ea057c06500c6004c02c8bd90cb60f9464b8c1e8027016406a83e5015e194c02c83f107d6004c06a85430721194e06a805907ca194c057c0af0a09194e00980d500b2018c2a184db195a0fa465f44dd894612e2009c0d507ca004c29b8505002614dc02c80af89b64412009c0d5015e01641f2802300261cdc26e865309ee43fc87b44dd87ca03543a785030da2035426f8059077a137439d85bb0c951b4602c83e50046004c1e490f70c8a43d235cc6c104151a862a190048d1b03bc64945a79ede1b44868439189b63a420a1c4b50c5103960b1815d19f103561f280591d2a035426c805881ab) (ReplayFast.packedGroup 6 0x146c26f853911153a7e410819f1d3e222a905c641069247bc78484710a6a474e06791d29d3f22144448e9f082e2242904c9e71bca277a8fac46908d645322e5c5cb05c204cc8acc1f90609172e8ac84ab1a761da429885330992145c2828821085239bc01780230ab6466c31091f5063a172c1a7866101c215ec2cf865300f23f9c1195159a2b2067c90692091a6e482a906d2031129482e5298a3b1bca2882904cd37148947f606d83511e05448e17081330602133c6728305062e12b425782031d7a031c89191fca40f0f5c902d16d0715036606380d90931035e06b824ca40713a44455201a3f20cbc8ffc18f02dd47f60598174833f479c0cf51f7865e0cc40448b06a3d7022419851ab818a033c0dc8dd8a2bf2c1c8cd4ed189d6236a6fbd1eb17412c1e17382e90061067e8fb819e8b973c0c19880cb0faa172a0cfd15f0a36067c32091051bee47b476884cf026204ac069846908da072c583838a9bef20840cf915f0c4637dc0cb83490a6a391c06684c3037205d4059804f0af5067e8d58821033d4646198832f011218848fa515f9d1e18b48af84cf022e04ac09891910c8239148a691ed069e47f482e8628a32345648af819fa322067a88cd11923dd4646267811723220bc28fdc34906d9464630982d5232244da8afc61f23de457c1a891ab1c8e130c8fc51aba356188c24f819f23f646e489b51fba212067a8fcc16f02e603cc0dc5137954e2a3c5608ae58a3a3aea535cae5089d067e8fb819f14d6133c08b88210a36339c89b4ed19da214d46ec91d2a26f2ab454f8fa1150d29ae6fb834923f1067e0cf91fb099e045c7478a6b1c8a44da535c3350692339c53551fd8ab615640e585f0a3f7457c30f91ef23f3188c19a8e8f237229ae557898f215e29aa8fbc4ab0ed2133c2988517022e2084214802f20ba466a8fac34923e73c0c19886b7853e19920cfd1911d1e37dc1a4819f09be1ada8f8c4710cc9067e7478349033d477e06f85348d6f134408b8ce723bd067e75591de824f049c35b819ea3df0d2433351df955e263c8ef8a6aa3db18b4173855d0c5147ae8ec8b6aa3d3147429c51e7876e0ef48f2ce8f0925478e31b84eb0c9d478677a857aa3bf0abc8c883590c4e417a8eec61f09823c12583c6230aba156c58384cea3b744c42bd51598baa15dc8ac857ea3b3105c21a4e8f8b9e3a3a8ebc5a50b42475623783daa3a7036c0cb8f0292cf17544b351d18baa347a8e7c5d5077a347a69ec2d505e70bcc131808d1a79473616a91cb85e20d8408b819902dd47260b791c7822e423a8e2c5dd0bf5470e2708e36a38316f42fe51bf89e63aaa8dec5b30bf905a604a819b02d146ee2ee85f8a37341ec8dbc1d90af546d615785faa3670cd41ac51b1937e2c0c8d88b92905b15642bd457d8fb220b42ea857c8e6700c41738732a3630abc2d885fca35f0ef41db8492a35b13e4249442d86f610b28d5c5d5210946a68d485b70b7a2d2a8d4cbc90b762d5a551cf751545469e2ea8576a34b27345da91a39eea2ab28d0c37b0ff9465e28284c8827f465c3b4813ea2fb45f44e4519f83be46228cec5610c51465e8cb916ca3370ccc1979199853a09328cbc13f232b1744801519389be193a8c8c4c9099e137c08b8c20a3130bcc8c48570a31f12ac264907706f601541e4518d822e339a8c5c55d03d215e2610cc210c9d1a462ae81ed0af1026e348809aa3130e3408b84cea30f137c2655173895645ae02b915180a6133a885d10b137d25662e78958a217077c83d8a98a20f441c12649498552454234ec5d11f9904fe8b59173027e11dc4a4842f005e1a742f5824d0ba2196c3c4861b22161224858469d9292022c34e8668827f174409f5185873a0e6c59051078aba441a8c1c5670c29460631a864ea2ff0e5427684dca2fb077c83d8aa6a2e3185411b9170a2f713bc8bcc1df1d4d45de1ce84bca2eb077c8775173a2d645b28b8c2d3066545be31086250b3d45b622f842aa2d7432c2e88caaa2d3136c66d5167a2ce2a52655ccab08d620aa8b3c2d51caa0bc28b2c6e70de1458e30982f2a2c30d44289915f8c3e199a8aec4df1c8d456e16a863d0c291a761a783510d39416e2778a3e878315fc2bc83c120b536a6166836a8df71bec34b457da23610843ec85130c46189c77a832f0afa0a7422183c1049a05c44f980211b5145663128ef4a2af2ac47ba89d093e7028c4f9515585ea0bc4309860d097a15ac326515399ce2aa28a8c19906c1279675589e49f2f0b3c7cb514f8336222a8a6c6410cc5452e31e8f64a29319048a3c4fb1e0945162ee85c6a287013c05b4f7583be41ea1c3c3871ee9450604a8436905b20b464b87d513e544fe24f84ba927324e4126513d812a098a416c02b005a20b289dc2d5226144e67858a24a26f339c5584de38b5a378a89ac12105e2184c25e513381ee02c27dfcfbf0af944c60ec82eea25f08d4896c81f04f5446e2598512a2331884779510d873a10d287ec39d2177128425e506b873a12fa82ac4a1097540f60909056a0731394749c4a11c5139be1c08467085137de313832e9b9307d413a47898f12199a5f1c2d51777129430a4ba3831e0cc2220c61b066504fe09f8441058a09da5bfc19b12192d16160807b045d2c1e0958030960316dc2dd8a1495cb117c217485b8336216a571c5b70b72)) (q (ReplayFast.packedGroup 6 0x46d23f9c0130fe52a6620b88f094d30b8418c904494cf07e42bd41d585c217540ea49dd9dea0bfa4edc5cb0a71202e0978203060917f609e922c83970bb40e585fd1016487432b831b2112188477a919b066615ec0e6840b0461202e0cf882113b91f5618d90588bfb04240cf86410bfa391c27f87ff0a261f5428d91048bfb04244058e4709be17f44ed88c9121221bc157853913cf0d6428d83351c89277690e922f05a60bc4177811703b215ec028d22d00a205ca4edce471313137c8f4497189fe391a41cc6211e1d209e20b8cee90470abc2fc4815803200ac90d4813871a12e2405c1091042067c723921d09fe228c16a82f105de045c0ec922d100f0eec2bd47ff8c4e12cc8cd801924351f568d5921d033e18b431491ed0a260ba48e9881723f2429c2bd45fda43a173c0ea857905a644c21c7c5d51f9904260cf88210212072c1c78a2f148a370433c438f833e042441081cb071e15f427786788afb35dc4ee438f833e0e3c0e5c1cb07330d248c841cb904204240cf81cb0afa0e642fe84e10cf3150429c81990a3605c43ec87d50a2917f64e18b05173619e454e43998afa20840cf8109039627445858bc1055e473455841cb8b9e072c1cc85fd0c4e145c4ac87f988d210a22fec333065e0a74914457d821220840cf85fd1a8215f23f3c11702dd15f6274857c8bfb18dc82385fc8cf30b5415791ca8bfb067c47a457d8afa3aac534457d9842045c916816f003206648cd835b0c4e0cd428b8c970661148659489bb15fe2e242de82af0bf9072e90e85cf222207541dd83ab0c4e0b9c17481cb07f710a428b43998afa1452084c109073228ec0cf90c914450e660cf8109073228bc4108a21148a128c5728a52873320840848399033e148433c83fb09de3aac90447e59d5627a23d4c5dd0cc61b9628d853887f713bc1fd46799bca2862290c19f145613bc26aceab13cd0e660cf838fa1922892084c19f10420e3c0848b81174213840cf8109175e2e0455384a105aa12e43b5838d0c162eb2084c3990a42138408441dd84221692084c3990a4219e4251815b063e2dac413882313a23aec558907b05aa07740ed82f109aa042233cc4e1177d14861cc84a309ba12ec08b811d024619e43d485211bca26da290c4a3071a1f940ad831f0ff21dac3728eb307263aec040851b0a4248c40aa86210d5e1f9c87a86630cce05bc0b985ed0bde0d4481147e790721f9a372c6e516e91fe625191368fcb0b4c91847a98946067c0ad831f16d6209c41189d124320e4c75d81852462055416982ef0fca1aba33cc399094613741c68ac105aa41ec8db854d0ab2185431e8bd08733067c5c58b991bca2d921c7c38f0732350433c46e58ab2476a33cc19f11e50e660cf90c916f50e3e410838f21920e62254c55322e21f02253c5cf22550e660cf8399094e3794254466d8b9e15fa254cd771531129e1cc819f1aee2a0a1ccc19f07ca056c2b2831f1016201c4dd8b8716be105c54982d50c720bc417781dd03b6042430784a709521734336825b0dca0e8c21c41099d76185475981850aaa042433c438f90420e3c0cf8dd30732288450b8a2f1ef628ea1ccc38f1042067c6e983990f523aac4ef47a987f63dec75589d887f73aac4ed4399871e067c6e98eab13b90e3e410831f02b6067c1c783fb07321ea459e8b670feb0e5477d47a9833e056c3d485cb09460c7c25d84dd023a048c1ca839315021fe43fa89b316b23aec759852102aa1abc3f3c67503b641ea3d4c4a316ee2c9454784ed05aa13743b5838d16ea182e2ac91b8873313bc1cc87a91d5613bc53a83950c1612e23d4c399094613bc18f84dd1d560e7c1ca83930f521e9c53e898709763acc75d811d0a4205543578ea70fcb076c33a439989de0e647558a84873313bc75584dd131229c41c68f151512191479c8a8d0b7a3a9429c839914cd0fee1fd8b6b168e2efc1ca8df68d47146c71e43fba46a13c44b8921716362cd44d487e50fce105c16a8639094640a417882ef1d761854084812303b606142aa86788733146c8f7438f833e48cc8e08a9d17022ccc5cc8813138620545b282d5082e10d421b8399071e0bc417781db04b61ffc08486a307f5470691b91c1152246fc59351c1a38213cc5398b2f05aa105c17781d923b20e342bf857b0b9e15645988cef244547067558a9914e6262c20b8f15086a14e454b838d0a36191479c91ef153629a415791c0a46f2a0c8df8b16a4672d7c5c58a9316522dec5c38639082e193c919864c8cf305543588678a46b3aac5438a771ef62a7a919c3f3086948c68cd8019245948665b5921917423acc5df522fa43a3bd48cd8019005e0f1c2bd522d82de05cc07980b2a457173c0ea5229a20e093400c802f078d012e025822ea44f07ec2bf52258aba156c8af5223965a13cc5c252218c7218d454b521f956213b4540521d8c4a15748cd521b827a480290ccba109462e2a6e9cdd3142e29142768a2e9ba748646e984f31411486650684f11449485e54984f114ed485606280d30935484e0098726a42300ac25a91eca41f2c1c19645cb8b96483627084e911fd172e90684e50b95035e06b915ea41b2e2c2758b288bfb17f45c4512381be0f6c2d14e9f804e466a2e5c4e3168d067e8f3819e83ab466c0ea8332833f172c4109123033e3a7c25587690992) (ReplayFast.packedGroup 6 0x35dc4c54fbb89d23a9a5b5c9c312f728bc0ef907b1539028e4bd90c90146072c48a497b91ea028e0518631039625ec7f68fbb2192242c5b588f0a0473a4c5b34fbb8146072c47f84e905c218c481a8a5092f725ec0e582e11862480419a811721d2234c49389fba15e21ea4bdcc31066a231c43690af11f9028e170919b00420064618834f1d3e18c4051865b0ba227ec4bd40a38c6203640518d198bb6196a051c2e11dea466c0108333093a30c41a88b7d2142028c0b880f901fe08ba58dc39d07362c8a4e7cd19139d17f61ce839b1635072e2fe81cb1303036448645fd8bfa072c48845fd8bfa482c4c04f7b8056466a54fcf75153d34665578f75148528c627c8e46938b39145cb8534937726ec5124981839627145188d1905a646ac4c0811705e2222a68cc62b0c8225fc90084c31c8d28c617081332401271631586410bfa15440e58a5105a60b8451889bb05de077c4e2898f09463caa4ddc9bb1eea2a4a518ca3113c228942518f888bfb0e643158d1909561da469d85170a3626043209105026225fc58385fd08460cc41a789fa9e730b54795849f231134f60ef8d3c9e570b547c44f1b89da14e264bc2e923352e262708e9296d71384581465986321962586c38d0ae128560ef82f2940b3ebc117499f8192037424d498182de47e406d818f1e0525fe869919a83970e640e5481595be0eb458341cb902a072c315865b0ba203644bf8981133e21e448d81df20f622aa4cfc99f16d621ca4cfc99f0dcb16e42fb85dd229a139c372499f90d2077c4cf85b91e29267e83d889a930325fc0e5862b0cb6174406c8981161a267c7ba8a6e930325fc40a80d9130223324fac5b922e9260643381df05de184416a856f0b7229924bfc815039618ac32d85d101b225fc4c0889293e7325c29d4981911a22044c0886092ff25fc1708133211525fe4f98815039618ac32d85d101b228144fa888712fe292c50a8b89147125fe446898112ee16e44bf49819e2a16e4441497f930225dc6ee897e9e2b0abc857833523763c22502c8150c820c6427f86588bfb0b9c19585fc94070a7c78449f593ea280c4ff89f91e9a28126fbc5510b9127ce0e586410c56346425587691a76145c56f851b0a66108c88291f9160e04cc4f94d19902a25c229fc51b0a7e067a5cbcf0908e239124f9cb7d1d3e466c199832f00320084015829d21aa0d4407084ab13e52df629884210a29205653491ab1c8e13e440a82e923fa3d540cf4ad9902a0ba40cf81990c4e144c28d853a902b20548cd4aad88e62b6250dc0691f7523ee01784b483970e640e5467983be0bba0e5c0d9039624640e58a1b14d223ec06c8aad1bca2df448184ab0cf2145c26f918e96fb2df47958678839729a40e5889110ee3dd445441cb94d223ec06c8b9703962ab41cb8d19216a077c72384df0cf221ba68cce4709be19e444441cb81b223ec5348a1b172e15444418d19039612ac3b485170a6210a4017919b05a6467c4344d1994ea3dd44d341cb83962c9a5cbcb97155a0e5c8ec4c978a3641047224b979bca2e5a50dca6911f6286a509ca7d135e3dd45094b97934629c47ba8a06971313b45c3c39b09b9286e25b80d90396286c48188ed22fe237250dcb87120e23a450d8888970f128c556839d09c212e25c2c37f079123ee1cc8b8511f629a406c8e4709f2072c51189b916fa3dd45484b8591f629a406c84b71c8e137c0e5890714671ffc474890314372fac4b1c1df10dd1ffe5198e931435072e3ff81cb0a26145c8cd85310a660ba4214896323f12b960ef8bea91f729a406c8ae51c8e13e447d8de511cd2dee2a88b5f85aa12947c44ae59c8e137c5568ae509ba0e7448c4ae5955a128c5724b03873a1372556c8ed110a21ac7ba889c94d30c6408f4a51a3360ccc015802f096a43524f3c39d1bb517f6784829f0499075626f84ba8397006401585fc833f05bc0b8804d02790426203911081b3067c0e589e701b2075451240d981b20754084882122ba19e24fec4e711ad27ee83f901d02e1279e0ea810922ba03641cc8821094225ec29984bb022e47e20eac1d513ce03624f8c4e311b5279e6188351033e0b849158333093a466c0108ef5245e25ec29890b100f2433c11749bf8a7606648e4497d85c23bd48e3830492f732ac28a40d990420362404c0dd09290366747819f039603640848809148228c450e8a251486128c905897d13fa0abc4f34809a41620244c08a51140646d4406c5dd1c8e453426f86e490131904404897b147227ec8da85dd0bbe453451a877f8ab21dfa404cde5110914862ee851b229903661708f1b101a03640cf8521170e411c31c8aac8a43203406c82e110163a7c0cf89bf10122dec5af8b89244a105c0fc852119de0c145c281290af6191440b83ab242126fe86480d8901b0b8478d80d905c2202c74f819f0c5a34644f88a69137e20345819225236a46c42ee86450b42167c3148211192d27c60cf8b9709de27c268cc0d9033e346453488f29a33067c68c88e705c2202c74f841703f2067c21a838d0af61cbc9124d1981b229a617081f91a320c124f3c9e71d75036606c8a691215325e1c1915e81b30364534892496d70abc5b54b8b8c8a19925bac317023d2dae8da83590bba0cd478440d994d223c420b82e110163a7c21a838d01b248948f04aff8bba)))) (q (q (q (ReplayFast.packedGroup 6 0x1e8c30081df1481293625480a30dea13dc27a87f7149a028c74f87ff0a864132526c7ff0952028c37a84f509ee1fdc4e64a419c36389c6868e1d1c62070c0208d28939b11f424890b08deb12a4051862f0cb6176c4e686210dea150c3334a3994aa16e450b46f58c5e0d447aa86f4939b028c254862f0cb6176c27b84f50fee3a7c2a189cc946708cc85e822c939b1ffc4e68814945f16bc5e9483389520b8441945a7826618bc32d85db145e0b8409983051ef63a7c05184f509ee169c3fb81e71586148a517c44709a128ae18a9058942738f43b3834f205d12a669b84a893d7148c17f46f59f6205c233cc39d0de912a6254867905c20b4c31380a3144227ac17781df10f527ae51d8a5313d612943eac5511f1119e633c80a31f9a176c3ea82e105d2067c0518621034a3d5478249f5834a15144e749d7802a04f467246798cf2028c1708621228e28ac25089d68cf3186c0518fed05c2188416989f5142628bc8a38a390cf22902517ca3308fe28ba520c4a30aa213741cd8f2b130d28e62518551170e3e244ec4a33937e2282517ca391e9a282a510c5290a2527d630d80a31fda0b84310886d1e0a13ec4438a2313ea2882511cf7514e528867ba8a9a94273f3431086270a26145c2228fcb02e1275e25c839b142526e674988f08fab06b43ea49b588fe140a4cac021233525f63219146905f3a7c051919b1dfe008407084210a4e14523ffc351065d1bd61cd8b248c670d3c2f586648953265426a86f50c2e196c2ed87ff094a19043228633014626e42548b0309ba0e6c2458b2489532d945ca841709511ffe3208617105e3a4c5c046f5932a1ffc4be86f513862c0c4db46f58ffe26544be84a5137215444da82ed13ae2c0c37a49d7894a3cac54e49b9973238a45bb49b58ffe26544be84d513722c0c4da8a20937328bc4dac63114a11ffe4ca84d50ffe408c5c047ff89aa1ffc4eb89b91d2626d24ebcaa303be0bb405185511c8e15c427d88d914660e5c5ae47ff89aa29a43ff8a22939f40b433140af8aa202ba4e6c34f065a0a7c3344981930209324bec62b12f926ee1a78814932b028c74f832f23360d3c1a88981804220524bec4d514a120c63208a50905f19043228baf137627245d688258b56177c2fc46b7869e1adc1964815890e11d407044d581463a7c294832f2336458428a834f004232ac77f8b7d01c1072e313881481471354051898081b33aac55440a389aa072c06c80a3179613a406c81cb09aa028c5e58eab15690cf616a8a871d55028e8848399105e036426a81cb13aa209452680a30c422e9c41a84a5067a47ca417c4d5039603644ea882501462e9c52684a5067a0cba051c0d909aa072c52680a309562ae4289851705a6273a412c4d50396036417080a302660c147bd8831106a20ba26ac4d5104a0b844be8a41234627324bec4d5104a189c051897d09be13241c68995153e21c24ccc5b7155d25f64be80a30aa2135441282d30c4e467c438497d904a0b8426a8ad912f9265641282e1111613560e5899909aa13a449244d5904a266426a89d705a60bbc0ef899493af13544cc81cb13ae028c4128627154d13564cc882505c2072c26a8a529457442c5154a9f83be42d2543c4df1492132a33cc2d30cf12666884897d839625f42a88825150e266431f8a9f17c6272254fc0a305a6189c3b48517139f14c452489ce950f25f40518551104a0b4c313919e939f133c0b98443195925f641282e117052096412897d139e03648d24a458c4612b48eb49cf92fa21c40518ab9153e209452280a305da25f431786370c9a3dd42d685b71556273c2528e3d1fda146c75d8a86953f20944be8a9e8e27157c3894a4592fa072c8ab882483bb15840ee482596be20949018a4496bf20cc412897d148a2c3627288f495873aa4560c3ad099d291669b882592fa072c522897d0396028c0998305104a3dec74f882e942b045c50a49959d5626524bed10912f92a9e0ef82f505de045c3088b0d099d28561c684d092fb072c4be8aa717060ccc11b8ac10aa228540ef8b5f13312b064eb8d3d158128565c18509014618bc0e5855121de172450a907b1331285650a825f0c260b542fa91371fda2b0a5c1c1cb11292a9e05181cb12fa2ae44e48baf1476077c55385511e712ae6197862f09561da432f897e92fb028c419c13316d520be0fb81e70a463aa426784cb07521412291c1e703ee00c2156c2a50542168a051c0a301b2148c15690c91705148e15680d901463504291455786220d6410391028a4735dc54a42ad8146072c06c8b91073203640e5897d149a2ee44ea82ad17950cf6587883510620cd455c90af05aa2f343b58bc71c7a2ac428d85d11d762dc2156cb0f106620bc55c84e10942423c7958117024604742aa855702de19d40cc835b0a760d8419d833d0a460ab434b497d81b2072c4be8bb896d73bd4182465189de3a9c26e856b0ca12b0e52a8f7515852ac62f38e3d1fce181a37aca211eea2a3a344c6f50d1117e687785f904ae37da4ddcbb11fda2d9a2d3c12f03ee0c122bec27f0b4d028e1cc80a30afa26ec8648ab095b33aac4f04ab183962efc5228ab1137f12842a88f2a8afb15f46a0857d01462b6427081cb16d626fc8be4b6b947637044dfc51d137d2b662be84e101462b622bec0a303962dac2be8fbb03be) (ReplayFast.packedGroup 6 0x3df2083d14d1fce3c22059c10702f6049a022c0450165472e027907e9d3f175c74f51c98baa15fa088c1110a2539ae044829f1c4d33a60b1815d19d138fe73585891c7d471e146820ca383108c1c54f458b120a347a24de7810602046f3480388b6200a8ddc5f108e2199a8dcc29f04a546de23083e0a363381c3334dcd872e15b26b2c1010a95355e27b8f049a0716dc6ed4cf399e605840ae8d0299e733cc0b18dcc9a9f353c66a4d439a8633226a9ccd91aa6057c6b24d4f9ac2057c6a74d439a86057c6ab51a59ace33740af8d549bab058c0b08dd4a34700ac09b51a18762176a8cfc0290791464621e91a0993f142c64f5189996a142c6584d3fa31234fa134c03504d146266d284db1b393dfe7bf82b2a2ff0c5c767517d87fa3f428b8c0c901ba125a8afc09510f544de00b9136a2af06540a646cd8382095c36646cb999a331c3658ccaa26f00b41e4510b805e00b4175837ea20b020c13f82571e41440e2eb8576a1eb47e40c6816ea1d3011c09e4bb397662e342778bc6a1a7119c1c083e2a04f161c81286c90dfa1702005d02707a6002c0078f2487130e2428b85130af61cae1bd87f88627017402f83128d731cac35c45278a4e117c28c50b78546194a845c5e70b3d422602b8204a0cb0c640fc883905fd0e2631185130a2e0e243fc46598cb221ea82ccea909913f6611b8fd8a09b015c5c14cab9c8e137c4f94c6f846e096c65546f78b16161c73c4677850231ba20ec247014502761bb845300c202140c086770d2a1bdc7a5868b083a3dbc0a7809ca09703f403181971f354106044829b01c11c9e20680fd0a862a1a2b4c5691c8e1cdc38cd04109d21d3a2b4c71f2096137c31f80130e321c9c16a84f90e5e128417784b90c2a0e340ec854d0ad215ec39d504b89be410669b874ea05f188430f90310a2540a66df80a2a0470edc888501789be34da7e5c23704e93eee317862909860c127c9c0ad20193dee2eb8f929eb717548324c1b81d2306a348c5d70d213ce602e8f5a9e3b05f480b4eeb847a3baa339c0810ce51dfe321877e858f121421442bb858e0aec0704ef780aa3bdc09c4eff8abe0f6a768c6410cc60a947224e9f83ea44aa740c04700f539f627a854a9cf719142f786649cd3173c72bcab10ecd38c62bb918b102d38b602a83c69c4f04047b1457383b215ca711c1af1c0d0d76157835c9c3f17a48254e1d86d6386e14c90c29c0f0d341a580e08f2315643c8444f810e022c2274db38116145a6bbcbdb1c0d1fce04380c5019e1fca078c61f0c420452059c0f1016535062ad83b10aed34f60d6905889e71ce427987289a5316643144d1d835a05d2689c0f702e12d7607e823293772d744dd49d187862742581c2031605343e11d825e9a1b095c1ac4cb7876212b42674cab9a2638b412c8e22986b173c2bc4be39a1e392468e825d1c3d2e0e0458b8297a7065c1974809819220225dfc1c704a12ee61708300970f08ec81d4b8386f600c2531c2ef1ebe0b545314b5da42e13cc5ae4b5f8966144c3fc851696bb29cc53b84ef15012c0e75e8a5102520c0256fc2d721ad2b662748ed0957315e4312855b0aba0c14551c1290061294617182e5006127461d88a5089db26cc4e884ed13852a1e231849494b730d426d8cb694ab36cc26d8e6885630a3c1584a538546085a528c133149d25ee4bd91f8949f346c18282e300612936099830689d713ac46949fd9d5200c409584ca9377487c54e499589c227f2087c10f022218a24bdc19102dd1fde16b82d514b51fce0dc816c8ef706ac07085a7814205c2275c4e5118d1356258842881af0e64051848501ae10ac05184d508fe3c7427588e311c2169c441465989ca21b22d3c5b722e9135626f82e109aa169c09989bb060a13440ec838d216e1fca2d3c4d503a112a627284eb165d074627284eb11ad072e21f865a81af074443d81d1014610ac26f91490ef6196443680d70c4e132438b81ca83a312a421589950146137c0e8847f0b4e25ea0e8c0d70c4e074426487f7071a072c41f8a9f0f4526568ae842a81af265406b48318b4e23fa32cc4e310d112a6318865b146610ac26f84a90c821962254c1990951169e27188e489ab11fc05144a990f6169c254863105c2135441844a991a60fd4493442b8856028c254862f0cb629342ed81ad092235c2526c0a3148318bc32d81ad1467112c0b8442b9a6e10aa4fac5ad0b6e293a4ddce9f01461ffc4dd80d68ef7004c3bd49cd8c3e13224c0c11705e920ce73e84db1ce91bd60658297054228ca215c833095218bc32d86f5130210ac4fa8621139927d6215832e939b17fc332442b8c5e028c7f6865b1c8e2734313862106562884520852d0cc210ac4fa49cd86a2028c8cd8021139929062ff866293031bd4254862f0cb6176c5268a4101af028c74f87ff065a2604125829f0cca187c2648adf075a035a526c4a90c5e196c2ed86f5132a29063138447099127d618e8e57124a3a042e28e7a932b0d441a780a31d3e265440a46f58dea293431082e70c6609341988a4d0c421bd405184a909ea13dc3fb8a4119ca27d40b74a41949a0d4417380a30dea1884319824d0c4e288431284a90c5e3fb441984f7063a13d43fb865b063e04c42638205148214b42a2842b1bb22c1c1c58a1307c129060ad8e3d139e198c10b80870f1e)) (q (ReplayFast.packedGroup 6 0x1a5c7a383d307ca150c765468b8ece1a2c08f83190e391a2e41a883f0f4630c43b088410b7216043ef8c310fa60184045808700fa02243dd90df066e30146538c43185e32042298377021608ec11f83d30f1e1bb40f88671007e317a120c241023e20fc045808918fe326c34585c519451a2e120808b1936310408f866105ba327c40e4391811241d2120c19d04820e441a4833e872318ac32280d1019e021c012808918160e441a9868b0436087c1398149181a198489286230c4a25fa606cc0d0382319426d8c26981b022461584db190d302e723868b043e20f60678087107a300c7aa8d90907b03a40738f5518991a2e322883c8ce7033c0628087011230040738f5318950e46339837708a601840678087004a02243458c3d1802302c33085a31912086c62d821f007e052463e8c2b050a0e42605c0890d16033c0128c870292136c615468b8c8a1a2c41ec5a50c4a302a3c6c78d107a08ec3e84c0b81a2033c044833306a51a2e04380890436087c139868b1806317412d87168d17021c38b825904ae2ff2339ce470116021c0448c09190a19cc345821b18c6087c12d82730e2d1a2e044808b190a311c2c0807d18e6168c14381c30cc23f8c65d46738116021c0678d0706ca3d52120c19d106a20fc2a882410bba179c42085b90b8e20fc120866105ba20742c0808708a60ddc1e986ed0de21a2c79486731d12105c606850b181631dc10d821f18ca306c6484c0d810e30ec5fc821b043e30e460d8c3e8ce7022c0448c3d190e142c6304241810e02242d1821b043e09cc3c782410ce61714402cc0118b6097463e4673981a325412e8c668483022c0438089181231bc642419d833a090465486730cc22012652c321194932a6622808b2311318628a881c900b31140448c83003a00a400a8ca523ee0c843e946738112320c0458cb11972171441f42418c863c3c32180891906021c64983190482087c10d8c8d04e6318412b8716848316046228089190603440678015004e31c42d281c31d1218943608f4b0ce631841028255066609046cd46738112320c0e18c45010e301c06880cf04b63ecc120831f1b35067606880270e86201408f8ca90e7a16bc18d821718e2161c65c80891906070c14380cf004a05246198c45010e301c0458cb1018a1ca43538725091632940dc87390cc2314465a819d02be11543394ca98e7a16ac3a54805810e301c0458cb1106a16bc2d587fb108220fc91d8ca908661204402523b890200a400a8805079a105c69d881ca31314548c4881c878317541e05239805e00b417552378ba63f32386c3bd0e1a3d6a8cec645233948d62588516a46709e407a80b083db15740f68f5aa46307c413a42d985b20464178522f81f242f2915c87d113e0484423522986924896164808ea4471844177521f835a152a4a7cb290242253a90ec0f70892408290dc54f0ad9486647185b711b9485e2d8891aa41722540ef891ca41316b448f51fd8bd6181a8fdce411b6e0c347364e1d862a36a25cbc19122312a7e1a48b971c8a3c2470e91fa91d7177c2fb42f385e6243454f891311d647f448a48eb8c5623ac32d4efd821e00c2475d20911d6137c77e811f122923ae179890d11d6176443884df2416222c0ef907b1145482e77e831912294826723891505e6243454f891323fb16dc9044efd85e6243454f903f122523ae179890d11d63bf447a839d0942244454f891305e6243468184b922ba245277ecefd0956240447582f3121a19144888551082e171c2ee8663235b146c7d04fcf84920cca77eca9f12260bcc4868efd235a24541c685b71f9d46b677e838d153e244c179890d1f6e236c2dc82f3121a3f3e6ed89109e2700647e74efd89922a7c8d682f3153e132426f8913121a40fc48a4a9f85e6243439c87371dfa188c54f89151e260e344518e570ba223ac1ce88f50992411e26f8eaa9f37077c7af4f138e6e1ce454f891512221d9c71e81970bce0bcc48688a30c72376c2dd88db091e411c47a8f9b032e037c15085350b4639741fe9080953f2444179890d0e721cdc08f8e570ba2174c4758f1311b60e5c4388319153e222a789c7370e72395c2e888eb1c8e137c179890d0c8a47f277ec7671c7a065c2f382f3121a191439c87371dfa245472391251cae137c23685d10a6a23ac7378f1307b647f632a8e9311e93c4e1c185169dfb0bcc48691fd0ba223ac4888f1311b616ec77e4f138ece38f40cb85e70c8a1ce439b859f0b420f641508f12a3fb1cdc39c8e569dfb236c1cb8dda85e70bcc2ac85d50aee0ef447a89671dfa25c448a4efd89ca3aac45142f38ab21cdc39c82f3122a47f44518efd1a4e23d277ec3b70af607a40fd8eab1d52137c77e42f385e61cdc39c8e69122647143bf51fd8e6e1ce4734849285e723ac90587370e7239a4489855923fa232c3228657122a16f446d82f31202228c31c864f09be139447a83b709563bf2905c5590e6e1ce4734891323fa232c322865724122452179c55923e621c49059217071a15ec53381d91116244421b809504b221542e6861105e5485e9058434a42307d42eb827aa417105c4885209946e228a8fec2af10e247ce0fa85d70af11dfe3bf914ca3db0ef42644e1b88e2386a8f0c31d0459476e1e684f50791473602d805d00c230ca7bfc33305f20ba409e41279efe) (ReplayFast.packedGroup 6 0x19cc24287350e5a128c8bb4673803a19cc39e85b70e9519ce19f87250afa0cfc06780c5037219cc3d580d105a2007435c874b0b7a11fc39446b98116022438b874b0e8e1cd439682af0476105c727467387221c8a2bec0cf018a15f46ac81b283070d940c1457d9ab2033c0128d3b018a06e419f89d68aeb34ec0438025002a155e0b88138803b00743a944198722023a1bbc2c50409007600e80d300520f8c00e80d300520f6c1bb801c8817096c12c8d6a86ef10047da433f87221d8200ec01d14d21d4a155c3190235087604380891b95007600e8753043a376478b80cf018a06e401286411aae275a10ecf17019e03140d88015004a04dc1558d39010e391c27c8715043a1ca2155ce47002a009409b80870e2a04241f8872909f213ec398908f0e7108761f881088127034c0678d3b09ee14d203ec3b5089d010611d87c5082e1f0a01fc16119f9007601f801d008215648f9807d0126034406282d1094e086435c4093869247aa03ec55900fa47cc047407d8ab20344067835323e60344062876705a1010601f862d018a034403e801d0082375c1684041803a19cc020407d807e175c00e80d301a2033c04380891eae47cc16286250c3a17c419983530cc9007601f801d0126087403e8349043a0e44062801501120aac723811f044e01ec20583330c4a15ea155c0d1004e085c3dd87a322764782084ccf51a9d01f601f801d012608741c880d1004e085c11781d900fa1eec83d87a280fb00fc345801d012608741a48109063e03440138217019e022c03e80250112391c0a4883d06ee1e1c20c82ab191a323c63e8c3f18d630b422982870386060479242aba39a00fc2b2808b00fa02241558259055e0cfc61e8c85185616fc0c084530df51066045808700fa02246008c09180e2fe46018bff17ee070c229818121e10dde043841906ee301c2c48bfe883332342c48c6a86ef473406980d1011601f4044833f0b0a16246348c73187630a463d825904fe114c0c085f10be61b5219fd1cd011602246588c83188a31c46198287038609640c0810b0f163dbc2be86cf08321ac40ac421d810e4844338410981a2009c0498217003a0e441a487a50f260b54898822e8127007401f80930d721a2c338821d0ce20d243ef8779023e086c084421d81120884199883906921f7a049c03f0ab2007419a86450b3e16942f3868b0126088408f8841215e1e3a049c03f003a034406783550ab219142cf85e70b4a1a2c1a98391066a0224049811f04360ccc16981090eee18fc2ab4109810e022404ec805013a2ff412b8c02813b096412d8c5c8127021c04487bb0f4621043c782af18fa300c12d907a803b00fc045808700fa022410e801d02121c443dd883f0fbe47ac86f87d3067e0cdc6218c81180a329c6458c2f047a08ec11f80e908a60ddc0c0810b013a030c35a84170d62024c0ab41098212391428d8e4709be150c29c808906621f1a1e3c5cf0c0d042601f801d02110cfe0448c83194a3112084cf091c8a047c7238641063e087406980d1019e03140458087004a0054013906505d60cfc10d90f30be2173c7fc8543021215d4227849509f204f40b68d390e5a30745fa8433183104262e7862d0c5204242bb84c109fd0cfe31680d100520054013822f042e164c895882d0c5217542608407078d007606980d1018a005400e8e47023e3c2403d8227067e102c2e7882d0be10cfe0628015067d1bb611085a4867f089c03d907d081615fa10ec087011247ac676808e803b20fc3dd80d1003a00a400a8089004e01043ef868b0f1e0cfc10b821d094e21048fb82af0fa60cdc11d8e48867f01043dd833f10761ae62ac86450b490cfe3ef8089067e0cdc19887d28d17021c0448cec8083060c020403f8d1600fa19fc087011238fc113833e8d1701843a9467386920b04047467181a2033c0478352867f09cc5f1878e8513188463c4061818a00540308e468483095c666419d998e15ac66940978c3e145a030c40d00f500fe01f819d01a2009c10b808b011201841208c73012e31ec2c2883680c30184120c5890e85018601280cf01a2009c10b8061029230a2030c0d1004e085c0458c7308a6021c5ff8c3b011231a403080d3019e01f4085818109b631dc3308c6d05120c8426c8c750a8614d428481590d62030c074901118d5025e63485c518f501068f59033011d00fe2c0819d011209043b3868b012e20d441f88410b72010401f90330662023a01fc03f1069010641f88350b02060c01fc7df23d61f4c030808b010e01f404487bb21be0cdc6028ca7188630bc640845306ee042c11f83d30dda19c4020803f2169060e0448182812f022408f809703070cc419f40979c8a047c72387670112025c19686271b66391c72280cf0a86271204bc0cf004a05241768581011601f40448097043e088c39186b9187a3214640867318d2316c0c18453037e0a3479246b98116021c3d98c05194e310c6178c6d18be0ddc0858287038600fc35c47b381160c8461d8c47184a114c1bb830d0f661ee42dc8f44812f160441e8c0b012e322c61f83210e45025e2c0883d1816033c0128149018a021c00a8c0d12fa3edc0dc813d02da34e46078c1118262fd460b8181012d30362a19214812f057c04b4c0b80c20314045807d011230f46428c8118fa114c1bb81830506))) (q (q (ReplayFast.packedGroup 6 0x333412b81e1033a0dec21e84288edf09fc12b81271f523dba3b6c4db0e211d8e03a8bf48ec3333c10d8cc68ebf08e4663475d80c603ec070475b85020a1c6668f8d19951d6679680748eaf03e42a28727081a3b2c34e850482f305e466147558b1233720c2c18519851d2e76b916886d30da46674747999a1d0e1148cce8da7095c15a45c18b0a334c0ce83e9213645942e042438516090c36985e28e7b020c84e4739a322334a398ced70e4b007466e46d58bea161c36a87218102330a36ac28100be3c9436a81bd038609548cc8cca8307161c00081828e2f119c03485872142332c0e18e891dda3ccc12b867f198e39bc21e8cd320322fd411cc227199d00260a68cc08003000400482388e2b01a466e801d0bde4072363c6c719811c460a48cc08d9f086c667467382ee05322bec5d11ae1155e07084631ff913ce16d90d6897b174c1629230894f194c11a435f90da210c090886083732f745e34183851e01c20b3c37704f1033e07e8e8081230b3411a407d82663392020c6230c3e422a00ec01d010e01f4048835f0afa010406781670f321e843cf85750b6205b43ce87570ab233fc8f9823b0ee9059e020857d06be01f400e8087004a00540b385750e22206c2de85b10fc620644168171076e04e20b3c57d008207e418286271b661cd2067c04100fa12f41c887c51bb20cfc3ad86730f79010603e8025002a142402080cf1bb204da020c0410afa0d7c03e801d010e009400a83910fa21f3c2de85b10f7e1f340fc8967105a1f0c0b883b7082e1d6c09c8182808314240b38041019f01f4043816d06be02440dc84a6808301f4043816702da15f43d5833f00821dbc3aa875d1cee1d62020c0d102ce0cfc067831f0afa01f43d5801d06be13cc2d885570f220d4c2ea850919fe060c680872500820cdc3db4557810e05b43b6883721da1e1a0b3c35f00fa021c0b3855702e21dc22abc1670afa024403e801d010e009400a85bd0b621b3c2ab471183f215f2367c0870d9e05c43ab46cf82661d7c3b681f9076e20b20b3c1170afa009400a815b029e04dc09c87ab043a059c39680950e2d08762ea821c8afb0d7c36744f3810e05b43b8878d19fd0d7e03e8dd906be12f6048871c86bf01f41af857507220cfc25e857d09e519ce03e8391067e15f6391857501a2033c1a98d01066e1c82279c35f1a761d8c864801c897b0cfc3ae8cff07221ef42be84bd04761f7225eca2b0ef10d7e1af84bd09e60e442be87170e5a1cf439a874721b21c8a2bec0870112174c6a544f386be024403e8025002a13ca25ec35f012201f40128015097a13ce09b84a6897b0d7c3d587350e2a1c5c1c884bd1a8e1c8a25ec3910e5a022c0438089012a348c6758417029e1f3a020c39100821cc2253c7990eae1e5c3cf841703050d7e048871d09021ca400e8485090213cc03e86470b6a16ec39e85d1090a021c0128015043a04e428380e506be1db2072c0e51aa50d7e0fc84a681230244176807d003a009400a835f1a7612f40ad8137030615f42e8821d09021cf42dd87288afb1cd439684170e8d060e04580871ac6060c6e8816319ed12f603e8dd90e290d7e1768015004a04f41af807d010e05b469c801d0e7a0bc416a91550f590d7e03e809105da0054012813d010e05b469c85cf05e2184c16a82f503b215fc1c684bd0f59060e04580871ac63542048c07d003a0d7c04882ed002a009409e808702da34e46104091803a1d2c2de85b10d9e060c69d82ed004a005409b87350e8e1ca43a189670d161cb40488fa086c30edc8428d1686bf00743238be7003a1d2c2de85b705da009400a8183026e1cf426f90690e5108761de844e8307376403ec21d0e96060c00e85b70b7a1cf439485d500f906e600e87a10b6e16f42d8879b0f2a259c3ce4183843a19cc2be8199003a022c0438025002a06e40c187a10f321e5c2db85bd0b621e6c3ca879d0ab21e7c8f984170eea0d7c0d681370eae1a2c04a8d3919ad0d7e3c982af06bd060e06780c5030606c4873821d030615f40cc87250e961cd43968747082e0bc41b086110bea171a0c1c1b9035a1c440c18015004a19cc09b821d003a34e4345874b0b7a1ca2345c4f520d1060e00a80250ce606e40d681370afa022c04481831a9235d46c5868b06ce0cc46c283210f8a1f0c20b87ce8d17021c667808b1b1602246ba8d7d0d1609643c587830e63105c4354711843a1b3e3a58cf1003906e600e81b919e208743a541b9819e03140dc86cf010e1bee2eb8f568d9f033c06281b30146033c062808f0371087606780c5043a06e40d982c9011e0b24051435f86c21e4a10ec6730df6087424280cf018a06c474783770d9e0aa42be8199002a0224916811706be0cc438887390e621dd239cc08b01120d843eb87db0ef21ef43ee81df21c50d7e37d8335043a0aa40cc835f0e491b3e04380891fd10dde00a802706ed08767478673002a009c367821d04091b3e37d8673003a191c18e86ce8e63007439887930f360d6c2d683350ece1e72398c2f105ae0bd40ef87ca8e231e5c77487c28d9f005406286ce8df73a3c33980c5002a009c1648205059a48948f583650d9f08d4245807a8d7313d426546738ce63a3c06780c5067e06c40dc8ce5026619cc00e873d0b761ae424587e08d7315f419f80cf018a06e40d88ce5022e) (ReplayFast.packedGroup 6 0x44743af418383063372148c07507ca0f6a143c6d519b9078600586e319b906f600f80250016038c7b141a1801605320cec5950b3a18a20cac31f04a5064e07e8bf507e201d2089c01f004a03f47d140ef81de044c66f82850e95044e23280ef04fa007c012802b001603840898253199609fc66681930ee21d820c9c2cf0be1044e012827d003e03bc016801700562f7c5838113042e05de2c98d28822700b4012801f002e2c1c077827d0056044c66082170b3633542e0832e81df007c6648021851e337c00584650eb5003614c8f62800f1b2479986f30cfe0f4c00380728017002c666800d0e862fd2005ccdd001a2fd40048cc5004233240bb828101de064c1f2840d0806336466a85890016116466d819509b233020c9c0c9004233241408cdd001a2fd406d869900f642f40ce8019003600cc66381bf0326082c360867d03c2095412b824d1995064e2c085891d8a3352042c3e119a9003666e8021199200340758cc5031a063c6608cc319a20c343c386a70d523b840028f290d0a1e442c091c680bf180c24d400d801a0084664817700be33542c483f100160a343c98cd080bf0b1c1488cd7010a008466481bd19b600340bb80dd0dfa337c1598cd900be3d9c38b405f810a0084664805f02ee0374064867f0d0a1a0c35286ab219a1aec6d6828705023344666818f03261e343018cc51982330c24d909f0a1614dc0ac8ea303410ace0108cc9037a336c1fc82b2858f0a4466b8085004233240de8cdb001a0f942008cd9056701d43418dad19a2064c26b8cc08523008466481bd001a05dc76e83e507fa334c03a803b0cfe1a0434386ab0d7a1b9c0c18cdf05660a1c1408ccb199a0a4480842b38042332402f81770e423c7a0c1c28f03050a462c083fd19a6100466c83e51cde3bc42188291038e06742e184e507490a46284817701b6094c18f8cc30a260564313810b065e064c660420da1aa094a006c0dd019202f40de8cdb08b2115466a8cd7070200341f283f719a610f440482c7092d003605e81bd19b6116466a800d0cfe01d20dec021199205dc0ca819719823cbc668400d9e661aac060802119920a442c08e890416083466581bd001a0acc660830d19a2065c66d845509ae335c76e840119b10ace0bb80dd01b606546618cdb08aa335c1c08253085e0c7c7f84291817a00846648177056633441488cdb032a3cbc66042b3832e336c148c45521a6335a010c74b0042073607780ed198a00245fa402181b6333c110821b17ea331c1ff86870db6008466881cd198206346628bf30dae332c12a8700839b333c110802119a20a0c5fa83ff0d0e1b6c1488cdb0d06016c10d8cc70f161aac35281cd0ef2337c662833b0566136c12b8cd51d62332a010c1930f26330466a81cd19be0084684433b82ee06340c787871982330c84f8cd106760cdc04081590a4a1a5a3c9c193032e45a4660478b8cfe0ffc3c542b7850a0ada1ffccdd0e960374076901900ea334c1fc83f119b20ffc66a479180e60fdc1f88cd31d8e33523c3c18d0f0d1e360c987878f0e3302148c19703220a42120c45b08ae335466b84011db90736120818f039a33123c5c04917e90906024872104810a463bc8cc484832fd466882910ef233140c88cc319b611743c58039198e086412080ed19991e2e0c88cdb08ba0a4402e81771e3e03b43a5c75719990736024819719b61174661817701ba2fd4075874b039a33723bcc7570ef11e1e79a8cc28ef3036c3bbcccd024f2fd46688357050603ac3678cc7024e095412b870119951d5e10f8cce856f17d415b4241810205dc1208f788e97136c3a58cd4839b037406d8bf505160a441428ccb19a233340e68193032e330466d8219042e136c26b8cd519b216541ff8cd30af606741fb840111b91d2e0408f7909ae00ec66c871787fe334a37ec05b051e161c378cf2503c71bfc00281e28dc701a400e80e1214209f415082971996332466681c30eee082c07686c90dc63f7c2e2871719ad00860e68ccb038a331c01380210de2166c3b8874b19a91bc601783730d6733542e0c4db080b198466d437388de0f8a05dc27d00ce007405d85811d42085c665802b04fe33347b08cc109b6040c76b8cda817702ec6ae824180721d820ddccd306e61702004c00900930884667400999ba03e46648049001233640dd86b319aa10143bc8ee3217a332c00d8033198e06740e182408d67002466c875719b606ec66980491992337400e80630b120fa41b9845907a61bc47948e8919960a7c3598cc1031a389a359c00919b21d5c8b4400999ba1acc66a8049003a03e403186fd01b6136400446b388061aca37ec465203a3b0c66084d719b51ace66480490ef2332c0e18cdd0d3203e485e807b198e067400d803304831acc2c08e890d8219f466781e104520902024c69919ba332466f8cd30f16012466c83f304721e1a024ccdf0f16337466485870092331c0ce8787204a0f9436486fd0a9216fc32385048093012476c478b99ba17d43a34787998e0674813478387ca0fdc1ee837919a51de623780f900c6022414f80e11d8606446608cdb09ae33642028ee3003647523bbc01d0b12161c66a8fbd19bd1dd604181c321e10ac622b82b08ee31dc407e8bf48ee307040ec859b19aa33742c080e3019a00e41f8806f1aba1a0466b81030cfa)) (q (ReplayFast.packedGroup 6 0x1a001cbf5034233040e68ccd052a332414b8cd1061a0a6466f85870526332c7448f330cfe1b1477080b9028a000c03983e507ee3f44669407199ba00741fe8cd317ea016c034800100163324010807119ae03bc66f800d199a406433f8f3301e233440828cc51cd6332c7c7830d028e3302082c1cd0002002c0be81490d8d03c60058cdd003a01a40068ccd039a0a947138cc5080a05fc86640ef80e2335c0348cc917ea0ff46698cdd003a0f94230800b08ae03bc07080e30202060c0bc8cc481df3374664858708ae2fd401d800b01961b8c66880f119960a4c66681cd0306030e0c38673198101c60348cc900422fd41fe8cd3007633741f2807119be161c06180ef199a0a4c66580f19d123ccc33f807281df3374664858717ea0aa40e690190bea08bc33f868703b23ccc36d8e8904c60ad2061ccdd003a01a400580c280e30e040348cdd003a002c03880c3955a39ba038cbf519ba0ff4669800b003a01a40068ccd203219fc799829f19963a242c08372801b040c006401f97ea007c07780bd017e019c7978cc8803f1c94005801f05323e7200fccc517ea33340388cc90cc22fd400f812680e31c0c077401f85460a94664870319a1000666180710186337c00f802500160a640008f9081df198466840018186337c0d08cc100023354238916880e3000466a81a11982030c66f80ef00e2332418685c119a103be66680ef19a2030c66f81a11982000435940ef81de07340388cc9005604140788113032a332a082c1a11982007c012800b08a2038407e810117ea1c0c66240ef839a030c66f8071199206846608181000233540778105005a037c152829f19a2332c1868321038603c40ac84530a1210bc66b40c380e233240d08cc10302000466a80ef0b16116c06181bd199a07340c9830d052233420dec0c301be000466a8071199206846608181020a002c149829719963344190830d09b613643848cdb19b21b0435686a102b1030e061800119aa116c0388cc9034233040c0808100ba03bc34d8f29037a3334159805903c62fd20dec1a1198201c46648ccf0002335422d818101de020402e869b1e52162c1119025198d064e0008cd508b60684660818101de02040388cc90b163cea061c00119aa0684660801f004a002c07180e108c645a2038c02b00e2030c0e68ccd02ab0a5410b40c380e2030c0d08cc1030202040008cd501de055466f8ccf044233745fa8585061d0556038802b14a5030e0008cd50056116c5298cde80e30684000807101860a840aa81a119820604040800119aa0174077801f004a002c2328cdd01c2064c33f86ff08b210120aac001034206f403840c381863372089c00119aa068466080810302041407784d919b2136c66d805d0d361b8434a86ad1e3a0d040aa8cc506aa056c79140f1800233540d08cc10102060408280ef09b2336426d8cdb00ba1a6c37086950d5a3fac1908fb902b63c741aa8f231989030e00081a1003e009400580710546030c22880e10202040c07e87771989030e0d0800100e20a8c0de8581034233040c08081000233540778ccf04420c3c5fa407181e245bc2cf8623022900060d08cc100ba03bc19d858101860004664859b19be33746618081030201c434d86f90eae33342fa85e480e30cec0008cc90426007c012800b01c63e8a000c1a119820b1c01281a11982083c1868cd101de0cec2c080c30522002c0008705199900060898bf501860cec2c080ef005a0734143846f07b60f940008070850f073406181a11982083c1868cd1050e337a148c297053a333466581cd0e79044e10781a119820a44005833b018606846608009198a05ec0898581052e084c14e8ccd1992332c0e6877485233344186804980923322061c0c317ea00b475f40c3818602f4228802d0521030e0168451034233041ed833b041e002c2008cd919ba135c66d82b1199a030c246853520ee391c90682f281871a1c36d867f1e6602f4228833b041e007c012800b01c20d0c664859b0542410466f8cd119960adc19b80c286870cec2c0820f0342330400f800b061a3a2466890a119950ac60d08cc1003e009400582b0867700b47e142b19fce040c6688f8b061a3322107c461005a0f6c1f282b11dc21a142018bf5041e33340e68074859f0ff466e8f6719a50ac60d08cc105620b1e0c08cc28563068466081050289083e0d08cc1020a0ac414c8295052e0a4c66f8cc919a2332c66e8587041e3ca4354900a85630094104c00b0e09030e1048ccd0186062e3ab8cc881870684660818701060174077830d05621144236846f0186336c66f86df03150ac60d08cc1061a061c077802d05621b741a142098412330a158cf591f92083a104c1a11982061c082820902b214241638105034233040c3820902b203bc041850906760b3c664830d1e72336c01683e30b020ac41078cdf0d8a1c5436f901b19890cee236846719b6142c66b42cf810603bc0d08cc1030e017416790d10df200b419d8cdf074a16047788cdd19ae17d42e285e2874b0684660818700ba03bc34b8683005a0f741f28ccf0442086c5fa9007198d0b3e0168451059e0cee2cd83e2859f337c22b82c79de2335a104c1a11982061c041805d01de1abc3588683018611440168ebf07b62fd41f2807483871abc7ac81c3061a0822159c1cd0b16) (q (ReplayFast.packedGroup 6 0x3bc2dd85b5178903be5f280ef179903c6295851281df15945f28a2e818f174c2be40c3832e1d9a060d0530af502fe15f91fc817b38c48c59053102e489a05dc57b0c4a0c1205cc3bf099d02a62ac8806810b0b0c11740839cda39641908dea80eb00b400d81368017002c6968d1504ae3492039c073122a138447f407389d22c32038c5d30bb2125a037c5ab0bed01ae0818eca80cf0b94094907080cb177c2d985f680b70ecc268403b876e133431191108073188430f8133099e0c141c685728067132c20384ce804704d48b98012804307f409a8304800702a45618002803f0a94862400b8016394412d8e2e8017097412c8e2480130a6430182d0800b2f5c5a98bd916b5000e05491f6800300040058cc900063344141874a8007002c6648757001633240048bf50002030400180e3199a0a1413f800519be332c66a8cdd1d4202ec2c08cd7202a1ce2005c0010006031c0104005800209fc665828519be0a047588cc88003000c08080010012002c66b8cc50066335400280711db9002e0d08cc10012115c22a801e800b1d840048bf50046333400180e30196002c7be867f0d0e3d7436d803919962fcc0028cd080731a1c36d8023199a00040198cd50006038c7588cdf19ba17d403782b48067068466080030012116c22c8101003f337c00f8cda80270b84182400180ca0002002c1c10edd00060028cc90e42008c666800301c600245fa805b1e3e00cc01d80390002334a002c1a11982000c39080130009019600181a11982004e0bd8012800b000c07180cd00122fd402d86ff0d2e3c7c33f8f59000a01d410583e507a2160404240238206000a000ccc7038a000c06580c7018a00245fa8001042e16040188b8306f2335c66a8f4319b9004e0808cc48007008c0098cd500d2000c0328cc9050200245fa81cd00b6002c230806719ba0074070829f1996020c03586970e7a1a0c2c090191d8e334a035c0670026335403484610016337400e80e1054a030c668406780ca002c0018cdf00ce3344664828100122fd40e68001029201aa033c01319aa1184011800903c22fd2011c01319aa01a4001806519920a040048bf5039a002c22881a100d633448508ccb0046019c66f8ec719a600ec036867f19ba3ccc2c38e8880cf002c0098cd500d2008c66f845719ae1144001806519920a040e6800917ea06840358cd12142332c2c08e891dba3ccc33f82ce8047008c66d800300ca332414081cd00122fd40d0806b19a2004c66a80690e61008e001806519920a040e6800917ea06840358cd100263354034800b08ba115466f8cd7054a3cf2009c0010016008c05f81490025008e0048bf5000607340328cc905021d5405c8cdc8027000c0328cc9050200245fa81cd1982008c2c0801319be337405c845919b6007c26c8cd902e63eaa009c0230b0200245fa800300ca33246608281039a002c401845b07ca0fbc009873d09b633646658cdb0a86118c76590a10ecd008e001806519920a040048bf5039a016c0118cdf0b16116c3a086f080473304001806519920a040048bf5039a002c66e858907e21d0433b8f431e7e335c66d801f0046332c3ac8e88804739ac5f880230fe212043fc406580ce0a6c66582a319be000c0e6800917ea33742fa86cf198e3d4403285c50db2335c34191912032334a033c06700163cf466b80bd00e6335205ec0670016118405e407380ce002c0398cdb08c602f639280e080e7019c66e800300122fd4005801d01c2119466f8585050a06147a1406f84aa1272032c27f0da501262e282428007000c666400f9d6a125a003c43d092d000e66e818b0006007400585870b12337c66a82991435000e0048bf50006019403380691982001c6648cd507e201243da830d19a2333c1118cc7007201bc33f800f0b82337a024c003009201a403385a319aa01942e08cc0809300245fa8067199201940038cd1051a01aa001c04919be00740048bf5001602f40778cc90b4601cc34980e11996000c14b80831d1233447ac8f330cfe01d40048bf507ee0fe46698cd90e3609046d68cda81df00740048bf50002002c7c580f119aa086466380ef0292001a078c295003a082205ec0bd031503be0048bf5007200040058d5d19ae11a43b68cda817b012466f801d00122fd4005828f00e61a4c0708ccb00063a24799867f017a335422d80b8817b00245fa878300121d8a039c28f003a00245fa800b01be114403980b90e0a335205cc3f10cdd01ce0048bf50342001a024c01d00160032004c7470472337405c8cdf003a018c07e800b00e611840708cc7009233742fa827d039a00246628587037e082c7768f5904ae1b64665870b053a334205cccdd003a018c07e800b00e6118407081cd05520024662800105460a7c1528cc9199633441ab8239198e1b2c3668eeb061a1c42039c0fd19ba00740048cc500c6002c66a80730172337c23280e105460a7c1528cc9199633447448f590db22fcc3af40b999aa33742fa82390d3206ea039c0fd19ba0074031800b0b1216146648cdf05463d8a02cc383099d003e79986eb00b2003c84d406b9982061c3634007998200740e68ccd001601ac001870519aa03ac66280e3000e3fe48b44007839a333407583691989000e5fa81cd199a02f414c82950526337c6648ccb0b0e3a240018cd507e2) (ReplayFast.packedGroup 6 0x15442e6823b134a03542e983e116590c3e1878e3d0a36128c1ce8ebb16b212a426e430f89460e7c1878b5916aa154420b85cd1e4e3acc19185830c290c3e3a1830e873f0e744f3921b16a108fe0a9815116562d3c2518b4b082e3acc75d851b1c7a2d2431a85531f061f020a9cacd15aa2b2c564839d0c2213720a8c8d511b205442f18153047b105c79385dd0df245320a9c1510bc62cbc8c2871682a3178c3928b2b16962cdc20b84a3169a1fb43f58eb31d76053c0a881530a3633bc4a8914d16921774192873d0b8e08fc11e8b3f0aaa10d428f84370d520e7c07486b48e4b2b445668ac91596105c88645e38e4a178c5938b2f1656105c3988b2d0c8a3c9c2ee86f90cc51cc66778b308bc71ce439d85e30e622cec5ab8b5b0e87154420b84a3073a12e46ed8eb3205619247c147318e721cec2f1839d0e622cf46818b388e631ce439d85e3073a1cc48ec84ec8e630e746ed873116b1178e5a585e3169d1cfe03181bf0cb606b42d3814702e2381c84b836e8bc72cdc20b84a31d663aec0a7851b12a21cf459f84ef0bc6150421b8117033202340b6473d80c61fbc3228de9037e199c15281ab1a26125a39dcad1159a2b4c56a85b713cd1ce646e839d0e720d045ad4739873a449c5a88d0316a91cde81c8b3c8e6336ac729472f805623ea290c8230a421432392cb2516462c74390c5b70c9a1c7e31c8a708e330e7438bd15d09b91c561ce91268e23142c6f74679966619e45a7470b9106077c46e4709a2f226a2382c0630a52356414387038a52198a380c06313d51bfe294854a8c23139456443258c8a05ec33183350bba0c9430885c88dfb018c0978aa285bf129416f46d982661b62379c1330de6412237cc51b1d391bce31384ca8de304cc26746eb8be2198a0eac4a103a91b6682485698c4e133a034c5d72005018e90986d900c615a418c80690e9d018e034806309f61d3a36fc1f1209101a603184df1d561c7a031c0690c6e018c32740699c8e1d3a031c06900c6139427492130e5e1cdc36f840e8dc70cdc6868ea28dc304cc26846dd815a176413d46dba30612e236cd21300d2018c36c872f0db613d4207811f0e9e484c36c872f071a0edc39d80d50e7e440436e46df871a0edc39d848b0dbb1d2468187448db71cdc08f87188db3047c3a78d270e3d1b5e09986d5899e189c18046d38ba643822d3c1a90b4d07861a491eb03c11b3e70381ba8d9b2d2c86b89aa8d970a7422a46c988220e2a363c3971a651afe2ea86be8d8b07640de46c18c3e13e482146bd9d0639e426d8db685173a5c70b8e5f1d3238ec65f8dc308b60a2a276d1a917962b8c5ea4189831213b235dc095000104160828e128d673aa4267443b873a10ea358c3d722dd1ab631486ab896612c401845258c461492354c80d0bf50a1e33382870a951a9e1cb843481930324065852906a619a2352c505231d1a8652d8cbe85170a2c79b469b89ca23f234bc46b08511a5625981148d2702243e4418989e213bc4d4417f82fe06246d7468580c6011c77e468390ba04844494681913e1394456440b8816000233fc6651c36199a33ec103093519de56c88e48403175c1008691102d19ce18a8d3c8cdf189c25684af0a464122330c6210c4a1682309d0510852183603a8cac8363033406e81b08c03146c75d45f589ea345c26884af026d17968f686231eb50c8681f84df0641178e27790da8b870f84508415d9baa342c0ae8cfa8b8300548cf459d831e05e22ccc08704e5162e40f8272840308042bb4587822e3ba22c2c6370c99080682982010afd07ce0028e7e83cb07940f980308afb23cc09088888ae735940d8854a8a5723fc42f81211129149608a871289b32c0451c44d7947a24d40cd89fe864f0c9c48844a7922623440cd885c88df2f0471c897488cf1fdc178445d9e32146222ac6210c36189c106442ba3d63c0a143c101050d1016211923487ff06447fc40d78aca035a1fcc56508550f861f0876680bf040c02f43ef8bb244a20b5c5d921c10026081800881df05ac07743e3881a033a1f0d10115610f4e0e88830874b14cc8b0405986f201621c0c4a704650dce0298f0c86d3014c01890a7040a0ec482c400788be001a1a1c13102561c4a1a0c4e51df10cee71e818b0ecd0c9e42d88ce86431934304860d0ada0bc41c6811709990c3e2d68b50861b082411742cf8c260c9a163ceb501450ade3d485f6856b0b2c0d48370856714c47fe42b1839e08ba14dc4f709950a4e848906085230d3c198428f8fce436a146c62d221d0a1e232801e850716bc2a78dcc850312847bb427d854608ca121c529229909062eb82c11b9108e66b2849684470824750832c80bf119402f4219812a0992107c5010916140a105c99513e223d20d0c4c703410826150821683c7105c2e341bb8376199a0f0c349037647ba0bbc59902ee073c17541cd96362cc41cb8b62838b0b2c1b841c38c02196a0dfc6450a5a17b433141bd876a47220ddc36d06d6386c33241a180aa25cc1e54195870a0f6a0c9c019005604e20c5c2a11fdd061e0658ff6830b04bc0948712830701547f0417d90b223e4090888e82f7191433341799f8a199a0acc4552151051e0b8804d02dd05162bb855b14d5049e2e99002822707fc52741059a1610cc70440f3809a44ca077c0f3009a02c2002c00517ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c6cc41ab80c606aa287c063205913f6031901c89e7018c76b44d580c63f9a248c0631f3911d60318ebc81c3018c070441b80c63aba018c0630061104e0318ea887f3174c1f0439f85aa29e2164cdbf07f1054646b8151059221344418121061f339c44d42c994d20b220a8c2c902a218ac46e823f061e2352194c39d11a90b2686488e4847f3ad406b4189890a054e2948a2109aa14520a8c1530312190445881510cae48dc4d28aef165e08ec7518a7282a3062478b81530312054491b88b1059208fc2e890e10ba20ca42e884a11f361782194c0630efa26bc4bb8e570aa2128416b8329135908fe11f839f171223521cfd23715e626a45a1823b1d4629da164d23715ea26ac5a5823b1d4629e211fc0630c8214a46ac89cf01e2121428a84b10ff906260a98189047e1214164423f82a6062411f85d121c2121445888dd073e25545138a16873f172c20d863708260e7a20dca0d129e418a1cfcde3083618dc77c839f0ace1b4220dc7e90a1d08fe458818902a617442c190e1090a08fc35185cb1a6d104e00e86d0873f128431b861505ae170a11fcb4f0dde1ad20c4c15302a206245958b33047e0b265949109166508fe2948e3d01aa2cb20c4c413047e054c45885cb0592062446e42c98c22147c16485d3073d104e031823f02a605442948d59092211f4328439f873e16b41f084748313147c1cf81890b5a13cc209847505b6106c3b344a980c63564290865b0c0a124423e8e071ed111d658f8b891681104e5388b8914ed08fe2548475116208fc20989b32072268a23ac153095208fc2e9865b078a172c27e847517dd15568848b3e8953054c45881510a5238f430885211b7e12a2290c0631ab214a430c861701e2273a254c4a90827104c576903915f5104e279823b1d46104c54044f3964240e45ac44a9936626b48a5898688eb19e488485fc82a7054c46b4189935e261c2a884a105b63e220a9c18912e2054a0c4c153023e238c0a981511162062446e4243847617220c4c6410e0a137c0c484a1097215ac7af8319110506261ae824282a722c40a8818902a612a427984750a3614a44ed8b4688eb2d6c23a8a8105b62ccc2908eb51366172c250863f0db61552290c6190c2e1464331852116b111d603187fb090e11d4328d1b10c97187c51044f389e62d1c325851b13b5192e54082db0a26127c3ea8b5889e72bec54083370c9626cc2798b588c9714a475b85128c13154430a45218bba1044793439f873e192a26ec52909b90e7e30486391ca629c20a9c18902a60e7c59844dd8e0a08e430f852682a7062426e815316b607344b68ef882a7054c28fcb2517122d1a26ec18909ba2c8c81c8b5a89bb062426e8151164a19e48938b550c8a1c1426f8e9289bb16dc51b8413a07229c21d0c0630c8a06fc8d8423f967e44245a741898c222caa0a8c1890c82195c0c48151047e104c59585d10c5643841d04413831218ac0a8823f0ba2438475a851f0a42137425185e11f36018c251877d1cae26b44c382d70825178603187951cae28444ec82db0ed62242290caf5141e29e416b83370d99147e03187bf159a2b2c4f68e5709462b3c2a7915b14ad143e1f08b40859f053c71e87670a360cd4167850e831306241e98d371665062629085e102a208fc2e890e103122cdc59e8a0b134e45ec59a418982a208fc2e890e10a3e14842f086511ba606247cd86ef9f0e2cfa328c6ef0ba2438432886a3942e3e6c4d946519bc61a8c32887088d4717448708a0d0d462842377c5d1169e1ad63f7918107c22d22290c5e10a3e08fc0a886b50cc2160c2908b3d14162cd487b894c8a43172c29045839d6a185c16286dd19c2071c14ec25323720a743324521894612ec08b906f0a420b5c80985828d471a8c29c46b5969e2cfc2778661141e43dc82b89510d53045c83746618ba24382308d0c9169d17860a88485047d160e4aa8ea70f0a15ac25c45218946285c4988e4b0a36378c71e8a108a3f2b542728eab14ad13765058f9b134d08fe2c18f170b0618ac0a8823f165629a41d0ca091d6a288c4d2423f8b06054411f88b111c629a446e88d90c56391c26f8eb5118a13742b58f5f12ee42bc19b89d8847f160c0a8823f11610d762ee85f6847f180411f8b3b15e2269c53a8337215d08fe308823f15f226c453f8e7716ad08fe11f82db09460d744ce851f15ed0d7616d84a3066e42bc3ea89ae847f18ac251843114ca0e843d38823055e14842ee84571e12453453e83350a3608ec6ed85e106ba08fc85c4611969a2bd478a89aa8c0318ac75a45f985821b722f1d21911c9171e2db88e28b0712a4472455596b2147e2a885f921ae18542ee87648953237447183d3207d0e8675a8986873f2ccc191c5b70b09098659e85b7146e29d211fc26107421bba11eca7f0b6e2a020a9c5cb207d05460a98f1702a6054411e8b19158e2c5c2518b2106462b1c320862b14e208fc58f85e7067619842d1846d03290c8e2518e3d163e29c411fc2db0ed508f60a9823f164e2cac11e8b2e847f054c0a8823f061f12841ce915d097108fe59b84a3047e38f428d8ebb169508fe59b84a316922d2c2a9823f0c02453211fc4172289054e0a98b171632128c58e8ac7164a2c842a8871f0c2a0b6c538415382a62cdc39b8b2682a7054c0a8823f061e2cbc3f08b33082e) (ReplayFast.packedGroup 6 0x23140a880fb09ee137c00188db0257066c4f940fb89be237409580fa8007000c4264115822a02e4018423d832e477c1a941a985720b0c07040ed848a09ca01ccffb0cd1003e0bd80ec800700e40078151000606a487d834923d618bc11f823d058e487c8e9852d090e1cf211ec1510072003c11e823f84d606a61a481a90346446477983310c4207f63498664800700e4007834923d61d2c01c800f069247ac0a8862f0cb607f4163823f035a000c2258a0f1a3a045c1cf82f083fb0544317865b0bb6003c01c81fd04d70b0487d41fd807206b4282400f80723c5c00740b386ce19fa007c03902a218bc0078eb5016629040fe826b098619dc0b8861f03523b343338663011e0d9439285ed03e509ae0a88039001e2904317865b088e465a130c6710e4907f60a8800f0c5e3ec20bfc52f01db17c433440b38c5e196c0598173089a0982059c44b1a39003e24981510c5e196c2ed8039001e20040d68491243e0dbc04fc52d0a5e0d2c308400f91ba054401c862f0cb6027c30f864503fa0a6c067810d000a46dc12a81ad06aa05c42d3827104de09ac0078de708a21194059828b02fe47343508a5501da3c8488282851cc10a6e400852d0a5e197c15d8f6883fb06b468e84cf1f5e09c41378f13061a0dba04fc62f0cb607ac09884c321d620040d680a104e209bc39f836f0e4a2d14296809e83d706b40b7415b835a04cc0b7403982a218bc01c81fd058e400c2ed81fd02a200e40ad864103d60a6a187d18f203d0a6e44190030536045c187429b82e647e40b7826b174507ae170813303d6004a0fec1fd02b50a563208d56838f33943af415b8072056c0e342618a0a13420e3c1510c5e098411f88dc80070b840998cb3209205d40e3800284fb04cc5dc426182a208f63178d1882b7056c471410ba0f6339c0ec81170215056e0ad867711ba40fc472415b82b605443178eb502a209a446e827d09be08f43908b24847b0544134826102a20a5411e8b7b09d90a5614a849f0c3e17dc2ee86630a363aec470429589960c8408b8ce7150109f681f8b59167a2dec5404269895628820adc03902a2220c17086de82933d7c0ef8868807309a40a480391162220c774811702b509a601c81fd8c82355c0a841a58c820a1c8a641498072054431781330cb605240adc97b0c8239148ff8178829304cc27b829b0de613442568057088e0f2201cc5e3007104ae2e388e4807300e433b80fa8217424c4a486dc81f71e1447240f584224292059cdb116b634d45aa409f839e085c10482a30cd5020e209821123ad0176118822d01f601ea01cc1510c5e237401c81a50a5a020c08b812b0262027c37a805d000a136432283430cca02cc2d2905d032902ce3178211082605da053d239032901760a880390106027c37a81a50a5e04ac0a481310a5a056c18e8e6d1b6e37ac02e88c50216029c0658e7b00f63f746508e7901663a1422d80f51d420a5472c8e6301da1a7a07ad1fb1c821bdc53d40b3853209f2053c53702b606ac0708e0306ae398c3ae80f5194209a4697409f803a16143fd4083834a0544041861f0a86132a041c15100721bd418e81a50106455c0538665013e39ec151829f000a47ec72c8a5714fa08ec4c340838112007404187be813f1bd4332803902a2069418e9157014e14bc296853702b612dc0d580e101c602cc00281fd0c4612bc256817523ae027c108803083fb038431784cb099e442c38d81dd211207f40bb8017090e476a0fec22d0eba08c2059cd8f1b6e380c05988831136010c83d40a78a5e14b43ab8ce503fa187c33282a3053e18bc0fe86230c4e12b40b781730a8a3e1405381d70db51d5e6728610834b00e437a817b0cd20014860831d1d0639e426d8db7029a04340d2816e8deb0544317865b0eae00e437a475f83563e54070475b9f5e09bc11746f5863a1bd23abc18f146645c237ac6f506a500e646e8151026601f43ab875b02a205ec333800500711d5e0a8875700fa04cc3adc66f03fb132c2a2816e83d701f4099862f1d6a07f40f58b8500c51d5e0a8862f0cb601f4099866f0ebe1d6c6f487570bb51d7e09984cf0c5e196c22681728eb719743acd17102f11d5e0f883050c42198c0bc82a501ba17c23a5c31b0e951d560c983048923487c248852d0e9f032c24b4491a43e14bc24846d19c7a14bc36846b381ea02d2031c0630d651a4e03186928d9f018c36746ad80c61ab2355c0630d551496031852483c3018c0f0428780c60a1a1b9c06306e519be031866e8cff018c33f41e580c60792100c06304011d2e0318a9e8687018c1a1429380c60a4a0ddc06303750da603183688e93018c7cb411380c6044a060c06301811c4e0318712830b018c0c2400380c6000a3a3c0631e791d16031904c801b018c006401f80c6007a2abc0630aad1d0e03190528e7b018c7cc473b80c646c239cc0631cd1041e03181068e6f018c82c473380c639aa398c063241d0aee03182ba8e4b018c703471f80c6388a38bc0631c3d02f603180bc8e13018c55c46f980c62e0a377c06316051b6e03189fc8da3018c50946cd80c6294235ac06313a11a8e03188148ca3018c527461180c61dea302c0631559148e03185228bfb018c58345e180c647da2e4c0630e650f0603183c08b87018c40b458380c6430a2b3c0632141148603190b08a3f)) (q (ReplayFast.packedGroup 6 0x20c127848b03a20d041a2d10915510d06431808303be0d04545913d046e3d7c1778a5f05a60d14196434183be0bd4753811709be41dc44e8095227a0d04793841711410d062e28436849f020c1a0824f12661d9c71e8335032e0fcc245913913f10d1600e8347068a1362127c34122ce0d04127907b113d093e0ef824f13150d0622e884508ba074404187671c7a0cd40cb83f309160d0426b839d13ee3c2c50e44d789ae0d6c4ff445da22a074422e907b03a24454127845d927a25044a28ae512510fce00e834b09b10dce09091632145093e16a854b05e1074624080838106093c0e8845c849f16f40e885b50106247a0e8c01d0106074412783730b9e462c0fc8c350c46156c46f863507e60e6434943f38c8e19fa1b9c003049f020c0e88373003a093c1f985cf03f21c2461a862510150dce2e984bd03e20b1475082bb940a09ea127c2bb0106093c69b42bb857607441b984850c110dce2e883bd0d7e19b40968372857716d40e8808309e2173c764838d0576193c77c922089e31cf42da85bb01062e345b684f105011cf6242873d0c721d9239ec5d10c1216d40e880830c8e26ec54b8e371d9118262da85bb01062acc8df860883a3478c0e8808308bb191c39e41d183a2478c44141d188ba07443bb833d0c4641ec0ec8c3488bb11742d691e303a22d2c53c82d50ed615de24f833c88bb478c04188de87e716d42dd8083122d093e2da83f310b223bc84c8874842b3aac55e41d183a2085412743798c3a117210ac0830b6a085415dc4f111f1093e7558083230229ea10ac5b5010608544f285b50b7a020c7558a97157a3a9c77c81d9071a19b210ac5b50b76071e7558ab28107020c74f87748107478c3ae80030106071c0fc8778838f0aec8f1875d0106000c00e889b0c72193c26f86f507860ec436d88830c8a06fc11f833d06f214bc2628215038d020e8f1801d0eba000c04186370ab218bc32784df0c8a093c17085770c52131477a882c8aef132c65b85770025093e3ae91e30106093c001477b83de104a3bcc01d0d6a20b22bbc4af08e90aee3bb863923c60aec3274083a3c61d743bb86390006193c26f86f523c61d7400191cf071a15dc3ae91e300060ec41e1855901060cf23bbd1e311351dd68f180028ca31764801424f8ab200740fc86f707860ec432886cd073208440eb8eb92246093a041c01d0c3e020a3b8c3b105c60e62192c23b0a360c923b7cfaf04691db653689411e162aa23b2c6470b96193a3b0cea703b21d823b1c13b00011d8671b882c8ebf06ec367871f03891d760e88d368eaf0e545b7474b8e26168239fc0db23bd1176311852908ba1c0a39ecbe111c51ca6896822e875f0ebc8d34053809e014c0ba43798ab243cc1bc91d68e430edc27a86f48def07e436e46f5803a1bd437b84c88e37076437a470b8baa464c33546f7895a12bc0fd81e900611bd62bd862309911b7600e857b0176156c2ae83988d43032c06f84988d3f433c783849882270e640894693a326132a2bbc977140e426449843739a8218b400e85770c4618741b9467f87a6193a337c8091e2119ae1de908523d911de244847701c11936780810e8c1b139447c46098b763a522f1cf711785171e48684ef11ed169e1d486da8aaf1da4234901e8aab104c314454b9caa077c1af45458c5e12ac31444cd803a16842d186230ac2157c1cc84cc8a23188c1a18032899b39741fe84cc89db03ac80a44d988f6123c07044b7849209d21ccc135073112a62d185a108da3bfa248c12d0e250dce1b984ce8097015c025445b89ca221a228c3d901c111362748912873f44245214399825a00c21b3c4e511ed0d962a5852f08350c8e0ec8ea6810b01e404243218e261ab2186c4a1214506be0d781c485b70b8418a8140859f41b42e88f80857713a446d429b80fa19ba0a8c13300fa0542056c0ad02e10a4e11d8df682a319bc26540fb835a2004149921e800703ec32086570005052630687f88257435412840038006052407d864102a2355c05188c511b6391c26f812b10990a2e89b80628293000c07d814911b907862e881e0829322c45348149110508f671e823d0ecd078632080bf03c10a1e2998768829f129472540fb91ca03ec0a783990007000c0938150829f226c0a786390cee193a0a7c8dd050e22c40a8862f00063fb40a7826911b1053e3178dbf0c6e0a2c14d82db094a0aec0a78dc711c10aee3048952853729c486c8a7c851724ac4d18285135d0a1e0a8862f000603ec6df88dd090a12a40ad8287029225dc5038a0b21b22242143c99b13da3dd452b4285882e12940a7851081f7239407d88c484d7049c05140fb81f60a14143800302a2236c09380a304d62132143c555050b237400180fb0c6e1ca43688f6511bd0786244855681f703ec001815111620784093886883c3220c3858f5e81f703ec0f08003118a237446d826b9e16035419a876711bd078607d815111ba000c31b88b10c9a16b413488df059e236207dc151109a1ca40998d370cde461a001c8e31136054407d826b0c820a1c145800311ba220c46d82d5063607844588d7f11b212ac44182f1022e324c267828511bd0a2e0a8829504d50a1e07d8b7504d50a161c6912684e346ec33240fb81f6391c135c8e304d62372137c3a50a5215ca135c32311c908fe143866281f7) (ReplayFast.packedGroup 6 0x81e01d8eab115505864168407053d004601d8083002211fc103816105b214442d8876c82c3081c0418011090611fc239803b003a05844fa83130b62291c51f89370a720ed48d38dbd0a36187439d8a00862700ec3f242078106004423f8647040e0b6418985b10b6e2ecc0de81d906810c4e01d808309de1b1430942d9810611fc01d89670b11081e041801108fe058404182070b6216dc75583410d8a2aca103c03b010608542778eab0b5a07640de8ab682c3020c0088473090611fc01d89670eba0074322873b0a360d8475585391331004610380111266349c4974011840e00440b085b11a6e0b642728a2885b3137c00e808300ee1dd4329829f03b2139450c897913f20abc10c420782c216c469b820705b213944ad42d98106004469b820705b2137c3298311a2760a7a16cc4e5127d081e69b81610b62183469b84df0106004403b86450ca61c1414f81d91f4e41ec103429f8ab2191400e882d07fa08fc2cf852f0bde106a103c8a913162a0c5488119812a43e2008c011023213a42728a2482330044054ceab10f900460b08077053e0b6400884e912ad004604185b106e60b5432485b707ca339c83d80430232076418980a90e8226f45c98b6103b6450484c8415002102a604183730c9200ec00e86450c26156441680a907560ff4879859f040e12742328311219e126419a81010e620dbc45a8337118d0dce2748a9285b30a7c755889e853f13940b0903d053e16c4755876112850a7e286816180ee00ec04183e502c215942b58637053e3aac16a907b19ce0c4c021848d218e0b645b189c11022025484c81db086e0dd4008c0110dd20e8a0b0c077007605821a0d07b12862a5c1a0837289df13bc4af896921ba251a277d07b155e2a6c27783728c6b3aac16a84df0e360bba2b5d0c914591236272895e853f27a454d9115128d069e75584df053d058624681a71306287c52581611459069e16a907b034e077c2b5892d226a2702246cab7132e18d44a38be915190a7e8c6805a82c32fa449d407780ee1bec0b041a7971e404c4b74077810619fc23c8161091a007432987250eea01dc160836f034e151c20d86670cd20a8c14f861f045e1e240ec86930b6216dc5f68f5f148d1a4e04186b9022e00ec34989f514950d1e44982d51246246c2a883468eeb11e42468725074214bc73d841a8cff058433f86fb9ef6487437d47559a6e00ec226473d89d22aba394c6a1069247bc27e8463219e0dba309c03b0b1114362db836087df118c232866286c33aac3ba416181061ca40b0833d0bae0d8219ec08308ae0fbc23f803b0c8e2dcc03b873d071a0cf42d885b70bc610d219ec03b0c6e020c27a801d067a16b428689f488af13d400e8645047e14bc20d85ef1cf60a8422b85a30c4645f468b450d979e2eac3bb8abc867b2dbc5258bc9156e2e9425284170a1a0cf428d861f047d0fbe23f85290c250586041816107de1ca40b087550b6e020c06c84df00b6045c27491531479036688480d88eab00ec3bc41618e52020c3aa87290f0616dc3b284df210e13a451e8aa916d22ed416a82f1022e41dc5ce84a5082e0584759478380761ca43bcc7790c921df63be87830f0b13a4521478389be13a45578bbd19ce02bc08b84a520ee2e7a3bec4e9176d1de601d864f0c7229bc5578dbd128d1ca6041872908fe0fbc01d85890eb91ca601d80830c8e00743298e9f1ef647cc0fa921d0c3a1ca415c90110ef2106c13881970cc51de6808861d0076433c231866286cf00ec1b3416182c210da3bbc4a5015d1dd65548a9513c643dc4a0476d948613bc516475d8eba1d962db864f0c722aa45368dbd12811d7601d864f0c7218d44f48aaf21ee251a3aac3b71ef51cf627a8de1095a345a394c2731d42478233fc637007619fc32746939dd20cf4530467f889a17d62db84e9121901de03b84090be9184e828845f0c25194e01d8d3706cf0d9c2db869a8c6b2a6c2db8a948b8f103411945899d5a16dc2e344bd8ba6181a22bc5a31cba16848be89cc8093115c024424f826e00c41d48062807700ec093824e817f0b142e980bf0979119e40f822e817f3a840f887288083145c28a862717a500ee1278083003a122c02085cf076e02f4247847b017e3b2488380e10b1218dc88491930076045c3278467240501060209109121a16b44874381863a0e02304c53320a116261748351065900fe08485891a8633a401f8dc48947128c75d45b5876e1bd2288d05b14510d0655584ef152d0cee16682350466194c150836a8083020c020824f0676122c051433b8682179c322801d067614442d0457782661b5c180854b87720ea436644d789e207dc0f384cc849f135c12744f185fe0c1c09786cc899b1bf43668300849f191c0398d3680830104041824f099a38f43b38197003a191431984d8899b020c24585e71c7a146c322864706761334039853905e5135e245808288bb0b844ee424f8082020c5158e1d031e122c24781b283a30b8c3aa40418082007439c40418082020c0e886390c9e122c90141d1891644244f040418082020c245910910a90106127808303a2122c020833c87e713a45da43478aee18520e8c24f010607443b3848b066a01043b68083154e26141a3835a80831d9c71e8197008212ac1ec8534868f066c245898e86831d9c1a683f283a3))) (q (q (ReplayFast.packedGroup 6 0x7e419291b7000a1af2192c33f064a003a0f9c1f3124d18361d684928adb003c2b69195145617d67728f808adb003c2fa856c8aef15dc33b41ef83de0ec410e42db85b6003a2facb750a09178e7728370843b1b3410e457795b215da2dbc225245e0dc20d9cd770005003e00781b30b6e28ac18a8f4f060d16de0d9800f062a02420d9c5b703e2003c0d98e1c88fb166c86041b3831e04040d9847d04c116de515800f801e191c1e9850300220c5473f45b5805a006c09c45b19fca0c1a2cec631022e0be401d45898196036c0d943af892648541d745858d46176a058c0b10196083201bc037006a00022bfc23304120daa1f3cbdb07cd15e685e807b026a0c1a2a2c4c7075a15122bbc4e7122915b62499215068b0c4426484cb075a04b41a28700843b0e64180420b9fba43048a6400f801e137c8bf83d2801f2dd400788e483e716e448e400f862a003a035cf4122ae199a007c00f16ea01ac19f832280d7140c0f981f91a0a3f9400d8055008e0f7c10e8e70801f0c542b6806b06da3b9407f81b301b60644007406b89fe082c1a6814d1b6a15ac0358461106515b61b88ee50ad5053e4b08adb029e2e022b5c67d12ba0dc21d1c2990be1087664e83eb1ce907fe83c81ff07460c1a0f6c39b0ada183c25c4063822e4152027c70d043a0ef42ea8cb714d6013c03181ed1f490dee25583f306f6145a1b9d07706e641ca2abce3d0bce12a22aac2a30cc9059e2e98089010e059c13b44838c4246e42418664896f14a46f44475877a41ca1e0c2e71f9d079601782c503ca174c25b43af875e11d41e04545868a0c02293c3b10d99144688f88c6817b07e461a855b0b9e462c7648661017a38b4009450d8d0623f2100c7ab0bae15e43128200817b0e4464b80bc89e30284070420190161c22033c7ab00ce0802277c1f909d3071c17f44e585361bc224cd14f108904660fc811882271eac2eb8d410d2215fc1e1811288ab215c5bf88cc868b189c1a24261869209821e0c3af0781046622a807d0231124603e857687ff04041ff448d805a2d7a1d7c55b075d120e19586ca88e712b456041458baa051222dc60d1241115e37784f087fb043487a43a380aa3f920a5c10d02960b9418042db862a1c1c09a82db05820ff473983a288ab01f435a421384260ae4115444d8bb2029470041d78422075a20ace911d2e0fac65f427984f609e415c825287fb05040f8822b1f5e01ec38780cb08a90fce80f855708510ed63138a2087670dfc02a83cc835706ac0b743a787360e5c47343678c8a0d9a1d1c1f10ede1c3a1cfc5ed0d9d080e1018d1686e70ecc28243678e2615521b0c64501b214a428182e10722008c2a2911b0e250d1e1cc8523060d060e17086311fc2060c0fb8012868b0b8c1cc80b90d9904966f88da31c2a049465e434186a22f4c0bd433d8b3a199a192c64506220c543188eef060218a40fb849086230c5431384af095a1c02101c3b907520e6420986b883d300442c24083821e48b203bc21103d100ee89f86288023020c01d801100ee1c8469b86470d0101de01d80771a6d004600885b7114a00ee31c864f002200ec2fa80110106080c01d85b10b6e245c23f891909ea007432280d9047e146c2db89031f4223b2103c55f07ae0e9c25891c0840700ec1b38eaa807700ec1018082807700ec32380731d55080e1db90470de9069e32281a68077020c01d82030c721c8432784df0622116a101c0830e42080a0b0c1bf02a500ee041803b03f20584101c0110b621834755403b803a0edc3458d170dba04b42568474802300ec0088206823304cc36c84cf04061dea008c03b1156020c01d8119064a004414f8637068d0c96041872102310a7e27a815084db0c5407d41c78c4a0b8c17285c314cd014e029826d212900460e3803b053e020c00883250d363aaa192c3b70ded0c8e18a81fa86271c4c2a2429f80760a7c041811908ae1d5216cc4f52102420c2558527203e0ea4214429fa412246a103c44d040d07ee32281bf0ebd07a612481d6838f00ec45541a78bde168208cc03b0d3634da06cc6450e0901de27488a28023020c03b80110e420cf4008407781b201dc08c85b1111d046601d839e80ef036400880770106071c26f864903d216c40d383b70e16420431a89431512264c55d81191541069e2d885b70076020c3238ab312d6274c0d38ce716e6045c8a090770bc507a60e384df002201dc01d808303d20edc84081fb042b175433541fb8c6a265c4a38a8d157e046455241e980760c4c0e3c0d90022020c0f485b1038e0edc31a88a6838f16dc2d881c683d3036401d91810429036601d808303d2259c06c8d370f0a16dc2748a3c81b300ec04181e912ce004406c81fb0b6e069c1a241fb834e1cf206cc08303d2259c10385b701b107a6008803b01060a7c0f487850b6e07ec26f85b483f7442451e41e98c8a00443178083003a0b641db8559105a07ec0f48063021e093a14fc01101060a7c26f85b500ee020c008829f064616dc84384df064a0edc41681d913021342192c34509be339c08b9077064a0fcc2748b6902322e72192c4e913950c8e14f803b0022020c19183b70c6a1cf2191c29f00760c4e324877d00210a7e0088083053e0b6610385b700ee00ec322801d0eca1ca47558991156a2aa452e83250a710a7e1db83231059) (ReplayFast.packedGroup 6 0x217c1ea82af0aa612843b5809504460d64185830919c508e60f48319017608e4237c92711e2248447f8715123908e618c81e9000a07e400983d4817718c468c81e9063202ec09a812d05f20bf408b80050c6211641c887430182131426383b70c5208e422ec16911a511660f4831908af00141ea416990f623c442f8169122908e68188238817718c405d8d1885f741cc29482fa850b2f545bc897517620a14575443f83d20c6407d42eda2861acc33d80b5016e08bc0658019042d02ee0fc80bb00264564310831504db03443388270837309b417688eb037110b647888ff21fa24721b2c4df06c90bb689382ec86b7066482f835a875b2c5458783ad16210bee17d9050883f2454204c8f11216379449242cf94420a340b78199067a146c16789270d0213ac22d835b066e23ac57442cf859e0fb42048afd08333a4c58242cf859e2de2204c35b066a0d7433243ed97222dc45d384a317950f9e46983d9922a217c1bf8f0a87ab230c43d88ad11a639dc49243c98a0613721e1c37f215d0ebe1dc907286ff230c19b88ac8593102c6b4414386fe050a11cc23901ba15ca03ec07d09ca04cc1d4854b0a460c1213cc1e9118502c6164848b07a5019e0fc81bd0c62175c0338f7b23e61a441dd86230c3a09e405882b4875b2c4c41289a0845308a42c540778ac201da1cfcb9913862b6c54e8e7716090e56237835a86db12ec47f436b8cb6150c21f85188697249c85788d2837706ec42f433f88aa0d6c587433b8a0a0542194c1f9186a1894181432391ae0ca446e41fb826a07ea18ac3c30a4d0c3e2b4830281cb45b4072830e86232b9c11d89d485f710b43958768838b0bec56b401182aa017400881c485f72bf454789b71cee2dda176cddb17a10b2e2a7858c857b116427642b5a46609d211ac2b5057a2e42118d0b50595055611a815504610b2e5cc8e9316ed0af61ca839b16e10ad61cb839b16c908960f88ef4843b16ac49341fb8826080a0f9c2c50ba644ba0ddc9150336234a0d1c1a303e506be170814108b9068e2de85bb123504960f480fa81cb150c3b44079a36e4812008c0cb042d001618a8005067e00440d78079064611e407240fb924a242c461891d11e2436443d40e58e4a0dac15e812480230c5407d81f103f20cfc002863100220ad403c81a301ca0d2c1a6860480f336a423d872480230c54008864501f607c40f381f9067e001431880790676196c2ed857f057a0b2c09280dd0c09049639280e107460db40c8866880230c5407d81e703ee07e419f800514d206ec1a5834d002200c410e84cd0a0201e4302880f081e1364230869e80230c5419f8011056a0fbc36740e581f607c40fc832480230c5419f81bb069a0d2c0028605062a03ec0fb802d03f604e41808625000a29a4280833f03e2079c03c807303760f9417680b70022178c392848f044a15fa059c91511fe24745c488f0802302cc09280e50022217a112c3d70b3e119434f41fb862a001419f80fb00f206ec1a6834b06220ea40fd830108e641cc3129207044a178c29a8663067617c2112c2cb0d9e0f5490241fb800a00b418a833f03760d341a581f703f207c40f3863105f60d9c19d81fa80f301e411285e30e4a0daa0d1c36d06d60af40d14371a16a3c9c1c686c8868b2e040f18b64862f116c18b426d84da2dda0d1c1a303f50c5e5d690db172907ee32d86050bb503ee3188315060e0bfc310862505c60cfc07d8685000a01e431386cf03f60b6e21285310a3107ee1ea81fb08120e2a167cb9b1d262f32136cb9917a21c545e541fb883e45b207dc31501f608d20f7c925123a23c44f388fe81f70b2c15e831505fe188419f800501f61b3c1cf83d922dd071685e807b008e0c1a0d9c20d04e5056e3ab8b8e81f70bfc11882e3042d02466bb8bdb07da0f9a029c10917f60fac679800100a6057c6a640539abe0fac6b04005800a0c5402985b7060d001618a8053000a04bc7a781c500f5014e00280fb02b60c5c029809109fe06b40b7800501f6056c0298317012213fc09783171e9206b47e68cf902e1024603e85450dad014e002815b062e02440d98f49035a0c1c0298d1c83670014097815b01220c5c7a481ad1f9a425c0b84091800a056c18b80fb09fe024436b415b82b603ee8bf80fb03f6111c87040fb836600140f7831501f641e420c8457005a0eba119c57b017615742ad86fc8367001413680050dc20f4c0f783150ad611840d941fb800a09b424981ef83f600140f7815b04660c5c04841ef83f6001474782cf02661bcc0f784ca859f3a3c0fd8661078907ee0fd800502b60c5c36b82338ce613fa0adc0050a06056c28241fb83f6001418a90e10c6203ec7f984610bfe0b3c1b841fb800a0c548bf86d707a63a3c0d94005862a00120f7c4ad00ae46541e4414b85c2466a007cfd51aed001600780050af20b2c07c837081233c3c7678621098e0c02002c00f05b6001417f830708320b8c09a90e1043a052c1d687710122176a0a5c0050462003c2b6800505fe189c26482db05c610642a4814b06d900162b682db000a106416682331c3a079c0a5c1fb0411001616d800f000a015c20c81ef05b61064007800500ae052c1a283258bb643820a5c4c706021064366854523424382002c00f05b60014264841906210016007814b0ada1b5427b82fb0a86)) (q (ReplayFast.packedGroup 6 0x7a401c801105c2050476f81f900f209f431880a30cb6247405885da802329a403c803900ba1c1c0f88a4d03d2004403380bd822e10b2008c07900720174383812f028207c400840bb9da217c2048c0c500f50176072809103f2076402e81e9000a01e401c891d0176124403980bc817701e40f485770a0a05440768230812301740f4803900f2293403980bb00f200e405f82ff038e024205fc0052355024603c8039060e04bc00882fe80bb18c403c865b03d201740fc81f70bb648b40998bbf03b2122c1e283d301da140c72d80bf0121017601c80790c620c1c17f812f0c420b8c104811100ba08b40e190bf0cc9017601c807905fe18843188307025e0b8c104865b0bb6017413681c68223196c0b88045212e08aa07dc491067501e603c8039035d03be1e882ca81db08d433c40e58072047a05ec231038a0e741cf409186222f2a03cca69012200e40f48005017a01e407680e503e207ca076c1e90072001407281ff08dd039608b845c80f3024400280bd03d2045c03c86d308b901e60f48039012201e400280bd036a15d425583f3005e04b409a901f0df2132428284ef084a03940f881410c42082411681a9074614cc33140e5822e05a41d640bd812201e401c85291ab2044413485b50a4602f2048ca6900f207a404880b300e602ec01c9066816712ac83b80330a09024601c807903d200141da830303f20bec185846e80f300e403c811f03d2107a03cc039023e07a40488079007203940c980fb03e202cc2d840e583d201e401c870701f5024601c809103d203940f881410e0e189c17181350ea6080c00840e5807202440928079807207e403c80e5065219b42458ef681cb01e401c9067022e07a483281f900720a143a980ed09d20f4a03cd065007207a4072812d026a1d4c3a184ef208a189c3b880790d9903960fc9065007207a4181830f0ea60c52008c2e3002102f60c98529022204e4059c04702a9024627b8ece80730c640f4803901220bf409980e5017a02cc10080a2817b00e4048813305fa0c640f48631017a08046df846e817b02f4318803901ca0244099831903d203bc058891c81df0c9405ec0e50072024409980bd01de14a481787d90a2a2fc438140ef8072024417e80e5072208cc09980bd02520be408b831903d20014077892707a6196427585c3215e0d6c19a8365049632ca077c92701db41545c08b9916ca209c5ca40e5863200e4048813303d2045c17e8459040210b205dc0bb1239033e1bc8d590a5204cc0028c3504660f2406784070dfd033e19e861f0711024601c831903d202440f88201060a0b94067807d0165033e01c809103e20c1417186210c4e004c100831903d200143188dbf0cb60ed4104817302de1d6c19e829f0a360b3c06780bb07d9033e493845b0b560fb2048c039000a024422c82e12401025e00281e907a9024604b8091076a0c12048c039012e14a488d86310cb6339418c81e703f207dc11386ab0bb614643a29073012102fe2b890b50a9e2f4205dc8f11d2623fa03ec31900fa0cea048c48b041e000c1e291b70121025e01c80970176004a04bc039012e02ee0fb922c812f00e400283050c4205bc769833c80730c640f480bb017e0b7c01c8097019e039424980b3000a06d42ba82f903e218c41d280ef04520cb40898399044602141178521084a03b2089c02f0ffa12ac82880ed0cbe0ac2077c4ab03e23a841238249010a038416d839881db414430485310351039617c81f10c62175c34891f302263b2411186230c3a156c02a9001010a178415a83510ace14c428c8f190cc5033e0f480bb0632025c16f80cf016602ec05f82df012e00e40f8901f07e600bc21280e50d42094a072c0f3219e09ca067c1f10bae044c0338ef71d91025e01c82df05f202ec05f81f1063200142948d590222025c1d280cf03a20f2409c8223008e08bc15c841a819f09bc1d28d590a5241441f187fd08be00bc0d48223045d025e14680bf03e2001406781d10b6a0bb43fe8096819f407c16c80e480730c640f4841f05be045c05d80bf063207a41bf8039124e247418b85ab037100e616f82f9017607c4318865b00720e441e08333044607ec13380cf045d00e616f80bb017e07c418c81e9000a1d4c01c80ef03f639f4079852f0a5a106c0d480ec81df07a418c837f000623c44908283123900e60c381b101de17c401c852f0b06038413980f921650dfe05d80bf05be0be40f880050c62175c3d5869123e6044c764861d00aa400417686b7065e0d4420d42df817607c418c81e9060a18948f982df076a02cc83990771a76152c28242df863202ec0f881e9060a18948f982d3123a22b4490890b0c7a0b7a184c48304510bb614e8229041208bc15c827106a6037429786ea8413085c10485548473119c0d940bb800a0c2417c837f022e07a418c823901760bb48cd843f0916117221fc0031e2621ec4788921123a217c04a85af0d8d0dfe184811703d20c6411c80bb000a0dfc21f830b00e62474478906b11fd10fe08b84ab144211721bfc239087d0c2618482e116d50c260f48319047202ec0028309024a0f9c185c30b041e1bfa185c1b102a50c260f4831904720014469885f06fe3c2c48a82fb024908e674780bb817608e40c9810d05f20c640f482ed000a249c43d88ad11a623c449088ff124a) (ReplayFast.packedGroup 6 0x582007c6310042004432282e100260e4400281850c5204a40998143096a0e141c3800f02823e4c011850100aa0fe424940558dda103a011c7ff0c8a06fc35b8610801f0084051863100420b8400886450ffe0e44368865b0d6e003c0fc8584801f008417080110c8a1adc318865b07221b443ff882d0b0900160108391002201ac1fc8013000a0044322800f00461404035805500420204170814103e20e4402e807900ce021403e8cb3048e018c070407d810a0d3c29080638bda018a03cc5b5092601e4226804d0bc22df4290405d802207a40108013000a008c322800f05c2045c318807d0c5101560088e9f0c8a003c2da802100aa01741a785e081030d44618407d893e01cc1b6407989261764806827b084219f2035c0110c8a004c002800f0326052c01040238022191401082e107220d8435b83410835003e01082e107220044011812d06250016009811703d20014007803880cf08842ca840e80c7021422885a280bb008417080110c8a0e44318818307660cbc1a88604801f00841708013066600140c980110c6219142da8ed50c52466c123814103e2156408683910b0207a40df816b06820ecc0d480e101c6106c217850307a6000c0ca80ed1d0e38d46dc8ded1d1a399c2298181010244747218221001d001600980110c8a008417083910c6204b409a8367042200142f3874a800b07a4318801100420e441708013026a04b41b381e700ee0ccc125919d098a20b402e8005042208dc322874b0bba018c19a8113067e37dc58940639862008202ec6d10cb60d042c2401380420b841128012807716e40f6402180220aac0f4805d007601cc47f8063000a07a4010801100d6017449280672356135c258803b11fe419c183891d03b22fac4788423040e1464001851b1e360bca01dc05d004203ec0f4802100ce34ec01d805d123a004403c81f10282346c171901f068e104449284050d4a3c9c2ee86b080f3019c02e80b30c62019c25580110c8a04ac00281e91a76017408b812d026a01e4366840508b9019e00281e900ba004411e89270042019c03591ab09ae24942af88ff0072045c183830103b207e4313891d1e9a000c1eb86b10bba0dc2035c00503d201741f3406780ba008407d800503d20174035894b00ce2b12035c1e900ba0f62033cb0b1afe2c2202ec067002205ac0f4800500d6017203cc0110e26191431883670c52079c07a4067802200840f4809703e205043838e9f05a6045c0338a4d123a24942a888ff0942415430a863f0d01019e00880971d3e019c0f4802102820014383862703e206fc32286310b6224743a9804d008e084c0d982a9035214bc0bd833506b201e2033c1e90042025c0a08005002201ac74f870705c62474493875303f6000c2dc88f1072e01466ed8924807700440fc9045062a20b2010c00503d2019c01081e90022014401d82f705ca01f403988ff11e2128425c8e29071a20b448e403b80a20084008864503d218c404181f10dbe0c1403988ff022e04bc09480bf0e2600ea041c0510042004432280050c62020c1fe91ab01620c1434a81e703ee0c82058c1e90042014404180b1000a01cc47f91ab002219140c2859c816300141fe81330d2a01f2041c1e900a200840088645016201cc47f8083123a02f418281d904620e7447840bd83d223fc03980628107004431881f90ab220b44058083028502c60f4802100221914318829b023213948248629123a0e340ec854d0ae1014601080110c8a00140df80510c4a0be4672816f03560cf42f7811080f32bf4275841880a307a40108051051a07c436f80bd06090146002801100d60084318865b0bb607e4416807905f2014203cc021000a004403586310cb6176c08c81f9105a156432283051016020c0678142804300140f483e703d20014010806782d60f52010c005002201ac01083b505ee0b8c312862703d218c403383d5061201e4493891d01620394079840f024a14bc08885ef0ea6106a092c64502f637a419a85ef0b3608e4154835911a503ce26f89250a8603ca088c6451716062c2d040f38aa237a42ee89b9068903960f48021002200141ea82e3090648748be870f043e0a22058c0030b7207ba03cc02105c60bdc00281e9002201ac03383d5090606fc17c86270c8a1ae426787590006170429781a904e640840658353171617740d185f7124d00860f4800507ce07a4008800500d600840f883d480d7191471e87670bce062c24584a8804307a4010816b08ad008600881bf02a600140f4801100ce0f543188645060a00840c9829d045216d41d9806b037e249c76a875300f202c42078597033a37a433284d5045d02c648e80ed00060f4c1ed8db91d0e16e44928ddd09b6053a03cc0110c8a008400281e907aa0c140c9829d03d2249c00880f30a861c3c6f482a9238900863188011000a07a41ea81bf0c8a346c01087530e260d9c7dd802f0422075c11f82450a5e038404291d680cf00440f480051d3e0f52008ca69002218c47f6801102d601e403380b103d2004406b891c80cf0394318806681cb00140f480b101ca0eb40888335022727ec1ca4111986201e2072c07900220b841c883332336092c61883510d4500e60398038816320840084079802218c475a809680cf3ad4008405d924e21ec1e188d28073415447f401181ca)))) (q (q (q (ReplayFast.packedGroup 6 0x304078816f007901ae0d4801f0302018c37f852900d6036c064848b0be103c66c78d8d182a361c6c48d5b030a0af2064c50320a24644839406b800a003c18e81a903023564006806b16ba0382035c005001e0c74031801f0dfe14a40c8861f0a32464426785c70a05018e00f86ff07c6003c29480630c3e185c817851901e2001422f836b201210a407f806b019205ac747849680d714a430f851908be03c46ac865d0a1e1d3c035416b800a003c294866901920d4c14b82a100e2064c11740ff9cfa25ca031c70308ca0644294818900c503e60f488e4803f3564294801f0a92069200fc1a901fe063c002800f003e35642f482a50e2e147c07c838081ff14a40b5401f8a5205ac07f8529003e032c06680f90176067200fcd590a5206a40c3801e81ff356407f90bf0a3e06ac8178702835714a40c3c46b0a2903fe07f85290cce19a430f851908d6061a0d4c64b0e050676002800f0701061e6ac8529003e05aa007c1810a52003c6ac871f02d7192c333400f8a5220ac0c0800f090e054a007c00f030205ac130836e801f14a46ac8603020600341d0800e830314a422f851482e7383c70483eb18ad05ae2948a210a2a20ac2588eb70d2d05a627c901709ea24540b584810812101c0b4416ba02e13e4493816b123a06040b9851b20a210444928f270bba177c6f4892082e7405c27c84f502e624520c0d01709f2242c80b84f909ea262448a417389be14e20b5d01709f213d448a84df02d647a4485416b876e05a680b84f920e6045c0acc8ad000a339c0544127824e028c0aac8bd2226225a093c8592226211a06ac005015102ae83f90ea815300ec0f48f17112900ee0d480a903560674055803b01063edc446816901a900ee44080a903560674093888d01aa00ec0b44127904202a2055c0a9110602ac1c7888c815702a40d585b901a902a60ac888d03d2225478b88810152224c06a81690b7200ec7db88828153056444681e9112a391c78b80ab111621f44428881112202a42a884f9110605541cb812704d615c443086e310fd05660ac8e8f112505662f981e9112a19040ac80831aae124a0acc88503d222540ac811f063605ca0acce470c8213dc8a388870fea220a09fc6431aad02a6315888b1e2e2204054902902a902ae78b80aa81ab03540f48895027e137c27d84f7110607b4443413f83d2391c44a40d583d222543208f05111607a444a864109be0ada055c0ab111e220414a803b830200ec2f388928157035444191490155035614188848157035444a402180422492052c8f122be217a042c02b192d010602084411fd9010602085d1219624e412581d301122f4c23b4041827e174432d8e8f02d6059c020808501560b1430d81670ba209dc19680a509e6181a09fc0850ba2108432d861b17a60cbc19984890acd02ae1238476810b04fc88d82dd0a3218642588159015602120acc0410ba23fcc0ac8476827f001409f41478a561d8a074c171028e03dc0c340e781ce03a46ff41ab9126067634e81a883030d54443818111223d34441418191023edc4be819c81532204054887e82e70674440403ba29a146c320877f111a05cc441888709c6060438188890076224c24287191109060627f8fb482e718ac4be811f1116221c0b981810a7506a60f48894833b18ac445811f19560606054887f110e1c740cc84990352222432d816f033e051c0b8802b1efe32bc0c040a99116221c0548e47033a32aa0d4c88b02e647a2054cdc101510676443849909be066427f90551df2045c0ce8885073a22341468861112239dc43e419d89be02a4320909310c21204449817782ee42ba054c0a91129064e017801b040906462948703054a199a0c5c547150d061e225807120fd057e2848ec08133057c04c40c7818e3f320c2c185242e24720c2c5ad0439060e320914d1fde19920c0c6ab0a2d05fe2b381fc82f703f424d4177866a199c332851b0bba14f41ab85fa82b3091c13b4007887a3b0400384931e260f1489b8f73079d00f60f4852a806b00d401e8c2281330dd421981590d1202620b9c4e1111505a6446888f0b56224a0b0c4c10795055624c8caa81f703ec16441518032468a048c0150121053e1a184ce8297001418e4135826a0fa41fb8c50814f029c1ed414990f608ec46141438e5e07220a0c18f0322391209ccf090316453209ace0507e2313a099c603020d04be1c387fc825b1a3c4ae412b81963fd2094c2971e110496232914c8233482c43d40178056005c10240bb8176453208acfdd21a60f7c1c18518822721ec478813b0a5602d435d885e8223096c726410d840a42248a840fb8002102c12e8d7280b301d402c40f580ea11ca079c131075d03be1cd8ef881db16bc0774085810a00c205ec1df222e285405e40e5802a00a41e5844e819f02242cc40bf8b4e1cda05ecddf0add027e1608801243e027c7b440b19e264222050c3a70645025e07e8496810b009c0f240838d821952040c473022901f6234814880f300140bb4077800a3f1a035c5f1237611ac238904e80cf48e41c34063a01e198a02ec07507e5015605085a8809f1cbc0e740238e861ab2010ca991215004e3128524802311d4027400f81b603741a6817e800b29a4008864500420b841c88631002600140c2812f0ffe003c19786ad069e079c03b80a3105e) (ReplayFast.packedGroup 6 0x7ac4694011816601444698005015200442fc887b1042247406b810a80230014054801119ce22b2008c925022e00142958011123a154402d862f1d6a465408c81290add02ce00280b30151018e00282f501510146028890b124a018c48e8551000a02a42528f2b1159018e0318e8f124d042e7cd802280c7249400280a9022a247408e810b10f6046415780631a1e217c06b8278823b045448e892500a2242c47880211e4e17742ef8921235a37a2085c159000a176408590030a55042e002810b015104561468925022a008c0a48ea31159045643d82af0be600140548355023a23c4096834b04be0cd411b811505dd04b62ea892503b244ac0de892101b2177c2d98822823b21ec49280511216105c6778921023a07644168123871a10d208ec005015217cc1aa834b066a0bbc74d8237022b0b4c19640b383b2055203fc023000a04d2028c0b300a204b447f807f04f200140548161061a217a028c0b300a2247400784ab01f247b2059c0b3001e04fa059c0050152003c03f827900a22474456828d022901fe00280a900fe161c059407f800a02a403f8ee88167003c059407f80a2247400280a911fe04740908123104201fa096c00f00e501fe028891d11e2249403f828d10f501fe03f80050152003c7af88ff05ae14243a68b8721ae076c19c815700e61abc77c83930ce90146028800f0aca054a028c00f000a02a4096805100460b5c524837280a3003c07c80410aca420c8408129071a0142096c565000a02a4096816114c603cc354811882c3003c00280a90146042e08588ac825b00140078355029604b20aad07b115904b609d81b5037604b202dc16900b5054e48a88f1123a04fc5c488fe827f245407c840906f6420202ec05d027503ae2c484fc81cf03ac0738d0a80ff07a43a8800500fe3f32075c0eb0d1904d67af80a8825b14ac6ad41298346036208ac0a30a56339a07fcf5f004503ee0658f3081e702a47748022817f111c24940ab80360fea02cc05907b5027e04f80aa817b0a64094406f82823d52034c84310ce066c438405780ae01da032c397244615c2016c27f038242b2011c023117209e4320802d118201946ab88b480cb008c45c82790c82451c06c8e8f117603ec6ee88be805b00b406c8069116a01943fa88b280cb43fc77d88bb071a175468f88bd00ca22fa034c02d004622e400788b704f203ec39184f7000a069425280a90a3601a4459806f117602f4077406f89ee0852034c8b71d7622fa016c0231172452413c40238046212413c802d115e00be0cd8caa805b3c5c13c4023917e00b401188bc805b1c8c01688bb0e7200bc2eb80691a3e470c45a402f918200bc432402d84f203ec01688b30c022194877800503be02a2017c0fb04f23a9464988ae805b154413c80fb13ce22d47db8dcd01b1008e13c8641004622dc01688bb026a22cc141871901b2195445a402d804622dc28e84a51d76208445940238aa6160413c86410e4618ec079806f005e00b425880bf11761d0c01182d301fe020c1d880d9022a01941c58959118103fe7cf88b4817f00bc2a980fb0e4604d4459828301b204b40b480be81e7154c07f88bb01e622cc09ac2790c02219407d882522ea230433080a881e703ec14180d901e604b672988b481ff03ec07f88eb118104068fa842880df0404037855d025a22d427084a101f612e41c688eb22222302096c55d04f2190431584ab0106072406c8c3500ca2302037c279117604b443292371182177c037412d800a22ec07d9175015104062c082790c8218ac3918031091a180443288211176158c356810105ca02a2080d17501f709e407d81011176020c06c812d117a16cc46085cf200504b608088bb0e4604b439c88c0825b09e408088bb0ab247cc6498865115e2bfc3bf410181f609e408088c10b72049e51880d8820309e408080d90b5e22f43218c930bce38f409c84a8820309e451880fb800a02a445f88b5094209e409388b901f60e3477c84df1e0a190c0aa40fb917e22d4250827901f603644be815481f7040446080fb117622d42d987f5117a47444594127916a03ec45d84a10152138485188130a6e02a445f8f7b112e182c093410181f63a3c45d40ff8b9e3f3413c40fb917e22d400280a9137e225a07cc1690a0903be30080d901de21e407c886d1e9a21da07cc13f10ea218c16a863b0a9e003c5dd886e81df036491b80ef10ea1214141886a81df48dc06c86431f6a355c26f80ef10d9036606c88e081e30d647af82a903b23f6413a40d981f218ac00180d91bae238a06cc00301f203642ee85df0efe237a06cc89b000a02a489d80f90006190407880d910d23a7c348820881e303c443480d981b246d446240f181e2036446285f301f219040018e9f0bae0aec15c91b304e103c607c800301b2231431582af221e21a206ccf1701f1028672a83e50141032609a817281830df40b0406b8202062a011c62d0045018e0ef82af04ca0bd40b183f4803f1524096400f9a8a007c00780d90c8a288430c8627095626d4097403d801603ec72a85b90a19007e00781bf096e17bc00f8d590d46054a00fc00f01b213ec31585291c7a45c40e58514801f06040c48529001e060405d400f801e00140d48063003e1bfc6ac8529063a01ac15190b7042e006401580c91cfa122c203840d0802)) (q (ReplayFast.packedGroup 6 0xc0028549090e015409d814980a6215c4288719109d051e0708567140504fe72384fb09ee3ebc089813100c7003c3208063027d050e00786411d3e04fe027822e814f190400280a6826b001405480231dd203be05484f709f603bc72a413189f6150c07b8125092d041e25a80b4809f041c0274067820e019a046c1070119015e0838056825f041c326412d820e072a094c1070285029e08380a6824f041c0974077820e01da091c107032901e60838078821f041c087411d820e25fa08cc1071b7d045608385c88197041c0e740c3820e3e1205bc1070cb502d60838628812b041c1634051831a05b201dc46100b10086083916b00ed000e0018118803709ac249400380b6008400188a11c8e241c26f805b00a2240c437801b1cee008c051882109ee23a414088f28043016c028828d1205006e00280f10076006c43781e9022a008408e890310a6391c27b88f301863dea00dc0f1119207a408a8021023a240c7478909055e006c27b80831f6a03648de89048037214c09188e9012a03c4464811d12063a3c48482af04aa001409d857d00021acc05a87b1228602dc06580cd105a241c00c801b049a109c2f88d82824707a408a8021023a240c12a873510a6001409188f30afa07544298005022a07a40108735023a240c12a81230afa1754078803b206e41f2091c4f7077a47b42f284d1095e05441b4411d83d204540288020823303c446441159202214c08a80f1005e232208ac0f110a607a45848ba10006139c6de4113820e3ad2085c8f51fa602a2083c62b00b503fe00288911ed600144488ce7115103e623f80e480e7190402d4011802201cc81a40118c820042039c64100e5013e027820881e33c5c02d40eda3e2199a052c349066243ec052873281af23d47e98ee881ab181c33284d50cc5030e1c69134815b14b40bf409f8c064532032c11b043e02b2028c0050152027c4b1809f00a241ec4c64051800601440618f750f5e07840328a848187014400180b3018616bc48240c380a202cc04f8005018628d45d49175138d030e0618f090bba000c31d80ec81870144059809f000a065c1a8914d0bba030c2a7886f01aa277c7cd8a5881ab3dd4448824313dd030e56e8ba90526271a059c0c31c7902b63208556813f48dc028408d841a1cbc129407f892a2a1c89040638c823c142a18e3c801b003408340519212014447980030b72377448340518006242414a86e51201000e028890903d23a3c001807f0ba2004432086551e0a137c031407f83d23a3c001807f174e02342458baf000a12045b3809f0c0e177451d80ad03b2077c4e48fcb1bed02b6303881d091e1c5c2ee848b07c224840568ae1000a3d7c51d40ad8c762e842a88005147609ac4b280a516123c9c6fb85711b7a066c219853d02ca134c785907b0d86163a052cb9721f5027e5d7800514760aa416289c903be343c10c8ae104d62592046c48b17422e042708ef9073a12045b3407f8c82195478284df0902018e48188e91d2623ca028c05100b707a40084051824e236432086571192014406a890311e62284250863f015e241a028c0050152190472384df000a014401188a1066e42bc43785d701e101468a3865700b6045c03180510fe60eac1dd85fd2401018e2be885280b7415447940519ef6028a01cc25904ba3882008c03900a212ac00884110a2d0046010801111e200e40288435071a03e4840405180422454008840880730014028852b004200e2028c021000a014420888ff122a018c485805b033201cc147405b800a02a4010892500b6028c0118149122a40ec028841100c6242c28580730a75018e28b851500e612cc29f405b851a016c056819900422454039854080b72474478802111fe2e2448a405180b6014411b8925051a0292028c05111a6016c47f806303b201fc48e82c11f5a09cc478808d087501fe02888d30482016a031c05b00c6014412088d280c70144469805b123a0b0449288ff000a02a45f588f105ea3384295405b8042249400280a910f6016c03f814904b6018a03fc925000a008447f807f013e04642e6860f0aa6248441680731025027e00280a9013e03fa03fc005015200840ec806303b201fa052d02b1239016e43d892500b60764052814904c502960ec809f800a02a40108063814614ac17a405b800a02a443d8021124a016c051814901663264410891c80b721ec002852b0276051c02d8063022602dc35980cd003610a46b682571b01018e002852b013e110c03191c90231016e002814710f6016c04f84450886098c49280051f7e046204fc005027614ac0108d6d023206f428385cb1b3d016e002813b0a56044c05b80cb019a006400d824d085235e2010c05b0022027c052800f004202ce21b88f0813f00440078021121623c402888d3124a1d4c04f828d123a154480185d3124e02cc3ba89210bbe078a059c6a701b1027e02d885f000a02a447f90c71159016e00880b300a2234c0d6805b013e123406b84ab0711035e002819e813f016c7478927002202cc4928021013e33bc4168920813f0044010812311e1016e02888d3002223c448e805b01ae04c4085839711ca05a404f410b8216035c255801106f6144c2a184c88217014446981ad002223c40108171011a10e206bc91d002223c447f839d00b6045c85d405b80a2) (ReplayFast.packedGroup 6 0x16a004c00f000a022404380c5003a011400a80a3001206dc03080b5013e026405680a505aa0bc40cd8dd51a1500560028e8f02cd00260448045003a0314045800f000a028c0db80150012016c3208f05229a024c69c90e51ace35ec6d38da10b8a0c9a00ac015004e00141178e8f0409000602d92370042016c3208005004a3a3c00080190052013c078822f017a00240c140298252064c00b82eb0ac6041a010c05b0c82003c7828019081a13fa00cc05b0c821954000800f0042391477380188047391c02d402180b603c47eb86410caa003c00cc69d00fd000602d86410cae009402d8e8f0c82046402480210caa00040328179091a0014007802305661d2400c83ff02dd006600290a7009604f400c822e80470054047813d0fe5000602d80210c82195402480551d1e001402e8023002a00a4043801d1a720f346d0872d000210cc6cb402380ce012402d86410042001402e811900ca3c1426f8e8f0caa0acc012800f026603ac3938c1f091e3ffc26c87171e120cd439282a101fe08bc0ec8023007e36f401b403f918e0c3450089ff007e4232033c05b0092015428a406580b6012402a85330a29008e01b884b0a8201a424c8adf004500de05480d71171008602d86411e0a016c3208049001e0084784807f0cae3f5a010c02500b6190403284ab00d600dc2f582b31a763a3c070811900421d24033406b81960822033c0fd045d019600784fe806f003c01b40558c820014033810080933a3c2e8848101861224240805b0c82003c02a80490e2d01562e8805b0c820352024cf05006f0a1c27f401980320822012c05b1926179c01283c7097a001401b8027002a081400e80d3018a022c0438089004a0304007849500161e0404b8fb500de031c2038069020900de01280c10ece38f432280b3001e118c01b84d905420ab40d384030c461cfc11780ab00ed00de2f386451c7a12a42f38025018238f40078a8701ee038c3b3804900d604ac03284630c8a02cc00285f3043612741a980a3019e3ed4074916f024e00dc04e8069189231346298c4b2156316201bc6450182179c012916f024e38f40078a8701ee038c03580d9000a17cc01b806900aa0fc470c8dfb1c26171443b40559bfa37cc6fc8e112156382a01bc0d90b0217cc00583f707e20154072803700da02a434381df0dce0282074c05909fd03967108d1104b238aa02acfb5034201d47ed80551cc9033e0a580658236016a024c12b2095009607285e700ca033c1b186450caa3a3c2c0800f000a17cc0448015004a021c045801d06ee04f43f98d391ade36846d38d7b0002096c0e08048819f0aa43b3833501ca48a406740e58ece135471e406580ca016a060c5d107c2030416682a909021d9c19a8065019f0d6404c40c39a760392060c5d10bce181a007c00f00b502d60f487a2815b07a43dd40a583d21dca050c1e90b7d027e0f48828813307a43ef409783d21e3a048c4ab00050236839800280f7053c05a40718a32000a031c7690005012e09790e8808b0d24198403d80560a2a01ac04b045e030403b400f801e391c27b84fb0a864534002813b08ca152407480b6801f00f43208e470a86453400780350cce01c42a484f702ea04c402291cb00c500f6723800f0a9205b42258fcc801f00f40078e470c82150c8a685dd09ee0014054807b012214348da86570a2101ee72384f7000a00d405486410a86199c8a680710bba339c07982f5014a076444c8063236a22aa007c005006a391c27b835f00f6076400784df0006129404640919c8e150c8a685ff1f99023617a84bb12f101ee01a8e4709ee00141af8543229a119426f807b10e63a3c05d882d071a12fc436407b800a391c27b803506be00f432085430cce3d048a6807109f60364031822f08fa21e42dc8d3e807b047c72380350c82150c333914d00e2119476884fb01b213dc00780050d323ebc04880fd044e01ec070801906a2094405b85ff012e051401e813480e31194081826100110156719825d1a6100d67238055006a089c08f403580aa07d427b80550a92030c0b884fb006a044c1e240358a86015400784df09f613dc2a4803501b2095400280711caa02342dc85af0a1a38f40be408d800a13dc32085430cce3d0427d80d9082a03bc0508dbb09b63a2a038c4f7000a04ec007805509be13ec2a18549006a03640388c231b2e0fac6ce407189ee001409d800f00aa137c27d85430a9200d406180d9000601c4242814880e3150c007805509be13ec27b8549006a044c08f821b0c8201c42d2854d01b20764046809911ee056c25f4099839a15c2038d14d08ca02ea01ad14d08ca177406180d900060014105917d1dba3f542c88e3d201a25cc8818171092e038c0388001006a023448d81cd1b2635342858d94811b000c2dc90db11ed00d66d28d671b4235546cb8035013101c672a80a10a1a3db42dc8f270e223a4202ac0550586391c02a807101a60374006407189f613dc038808d0a86027c24b408d8bb20a3407c4071817a038429780b709f6049403840558c8204fc1398055015a453423280cf027e19041398055015a08fc27b8ed10cce003c0a38351011902b629780ac80ab03f472384f72292033409f82730286054c02a84870789054e32080a702460cac1178eb11e11015609f8e4709ee050c8a480d9001e))) (q (q (ReplayFast.packedGroup 5 0x43bc036405b810a016a019c03d0002003c019817a810f189491c91d6810300f4000800f006603ec2f8808080df1afc00f40279db6009a005c221004d0026004800a808301bc02040858bda11b402e408380ba119400a403988ca017201ac0350071013e081804e803b03c400e402581e2009202dc0a700b501be078806f00b501a60788068810303c40c1805a802b005402d407f8282016a03bc0f10272016a038c0f10a2101b6078832680d703c422a406781e2129a032cd5700b5018e8ee805a80c303c48fc405da29a016a02acfb700b5014e782805a80a3190c02d404f81e20b42025c0f10369012607888ca808b13dc02d40419f6a016a01fcce720aa227a017c02f10a100c606e80cd01be118c018403d9462016a017c0f100b6003c463802f11e900e60ae91a48067016c32083ee80631d1c014401b812a006a013c11f00b500760bc801d1f82401200fc05b0106479200ec0ed2009004e20e8290801b021c2784007801a016c3218d5723ce45f40038039007e003400e801f0c4a15843898343006600f42248013029a0202009c0510025007e02d8007007200fc00686431aae00742d280cb1926000400f4009813a009c004401f803e0ea4306401f80621b6c08784f9003e00f4224816c807f003402d8643003a104c8be81dc800f001c006805b080e3ed2003c00100b60104260803f08c600343218d57133e001c80280208083016c7da800c807f45f402d800d0c86355c01f85f5088e3f3201fc03f00b60034321865700b600343218d570002009201fc69900c6057c01f8041004e382c2858dce808330dc2858c52807f31540138e0c804b115401284a68073016c1dc800d0c86355c1df8001092500d65fd80270211003602d8001001e46bc01c8493133e00743208e47001a130434c806b022600d201cc4071c8d00de231900480530244038402787e20362012c5b901b1000e28980028043145c00140198a66000a00bc5310005005600080ba801303940048d2104ae34aa004c0390221000600480008023032406c400980120094750807304120b9c1994009823200241a880db0855002600780050012034406f85eb0c660d3c30f80110cd214d413580410256046401982bf054e0054042824b008e093a00ac6330c3a003c00890230232187c2f5834f000a0a9c125810d045d00260788119002a002423b800f0146307c26c866f00b604cc03f80cd002e3a3c002800f0146009411780b103260f74747800501b2003c064806908aa02a47ba8846802f3a3c3208f0f1e0a003c05180250c82001406c822f006a064c00b8edb07ba014a00ac00f001211dc26c80fd00fe) (ReplayFast.packedGroup 4 0xc7c24980fb0862044c07a80b9099e00ec02b804f1f4a1a6400380e7242a0454015824d001201a46b38dff1bea342c6fd8043013600b2008c00300a2019402a800b003a0044174811d0ca204642494011800601440298055000a00340a884c700ca00540138137008e013400980590022005c24980fb0cfa044c034824d0011005e00e80b70006014400581190bfe45bc08e40138006014403280dd006600c2006c00300aa007402880650035000e0078001007a000c4cf80370105000e0068029000600c40968013000a01d4214401380164644267400d801600840018005025a01f2001c0150016007400180a302e2004c00c80170019005600e8015004601140b4801a802b008c022804a8017007430f806500a605a4005801b0095002e30f80650122009400f8015001600ce01b8038802b187c0298169000201944cf400b8c46187c012800b0b4a019404890050029009630f805302d2189c8db80850245007e30f80530002130c0b4809100ca018c00e801100de267c00d8037004a019c1ae805c803b00740078081239e007a00ec01d007a000400780bf016d0076040803d0002003c039899f003a00cc048808d00ee01e42c9810e8067003c000803d00660204002805b242a01040088073010e29142d1805f045e076403d802500d6)) (q (ReplayFast.packedGroup 2 0x8c26f800b022e000c002803f015100360018005001e23f4489908f022e1434005c00f02de01fc0304009800600ba003c8131ef5000e004800300a2019402a8005002201bc00680150016133c01d8119071a1a64003921d006a215c054911710850026008800300a20194037800d00aa001400a800b003a) (q (ReplayFast.packedGroup 1 0x1c00180050046003c26f80a90012004482a8121021601cc0bb88428027000c00484a1000a48ac31f80a9015e03fa008c00300120124038908e8017) (ReplayFast.packedGroup 0 0x4001802309be0014006800b0012415425080131caa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28791 : (runProg 6 (evenMask 217) (s28791,get4 s28791 0) p28791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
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
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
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
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h77 h84 h91 h94 h104 h107 h110 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s28791 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4540 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z909,Z5347,Z909,Z909⟩,⟨(R u104 Z1849 104),Z6719,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2908,(R Z7446 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4786 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5452 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2068 104),Z6820,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3352,(R Z7765 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4876 u12 12) u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1337 u94 94),Z5611,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6937,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3823⟩,⟨⟨(R u7 Z716 7),(R Z5204 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),Z5766,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z7122,Z2613,Z2613⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4654,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1004 84),Z5371,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1899,Z6745,Z1899,Z1899⟩,⟨(R u121 Z2957 121),Z7505,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z287,(R (R (R Z4805 u12 12) u76 76) u91 91),Z287,Z287⟩,⟨(R u71 Z1172 71),(R Z5483 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R Z6846 u28 28) u116 116),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3415⟩,⟨⟨Z459,(R (R Z4896 u12 12) u76 76),Z459,Z459⟩,⟨Z1461,(R Z5659 u117 117),Z1461,Z1461⟩,⟨Z2405,Z6975,Z2405,Z2405⟩,(R (R (R Z3992 u12 12) u76 76) u91 91)⟩,⟨⟨(R Z783 u12 12),Z5245,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1732,Z5821,Z1732,Z1732⟩,⟨(R Z2661 u116 116),(R Z7161 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4304⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4724,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,(R Z5399 u117 117),Z1044,Z1044⟩,⟨(R u104 Z1954 104),(R (R Z6769 u28 28) u77 77),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z7595 u28 28) u116 116),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4823 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1219 84),(R (R Z5504 u91 91) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2164,Z6884,Z2164,Z2164⟩,Z3500⟩,⟨⟨(R Z492 u76 76),(R Z4960 u91 91),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1574,Z5688,Z1574,Z1574⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z7054 u77 77),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),Z5274,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,Z5850,Z1757,Z1757⟩,⟨(R Z2689 u20 20),(R Z7276 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z4379⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4768 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5428 u91 91),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6799,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u127 Z3257 127),(R Z7687 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1268 121),Z5564,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u43 Z2243 43),(R Z6901 u77 77),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3611⟩,⟨⟨Z657,Z5019,Z657,Z657⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5712,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2548 121),Z7075,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4080⟩,⟨⟨(R Z887 u20 20),(R Z5320 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1816 u107 107),Z6074,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2829,(R Z7332 u77 77),Z2829,Z2829⟩,Z4476⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4562,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z938 u20 20),Z5353,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z1857 104),Z6725,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z2939 57),(R Z7466 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4791 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5459 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2072 104),Z6828,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3372,Z7800,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4880 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1352,Z5630,Z1352,Z1352⟩,⟨Z2295,Z6942,Z2295,Z2295⟩,Z3866⟩,⟨⟨(R u7 Z723 7),(R Z5211 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z5771,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,(R Z7130 u28 28),Z2623,Z2623⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4668,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1013 84),Z5377,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1920 u117 117),Z6751,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7513,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z291,(R (R (R (R Z4809 u12 12) u76 76) u91 91) u117 117),Z291,Z291⟩,⟨Z1182,(R Z5488 u91 91),Z1182,Z1182⟩,⟨(R u57 Z2102 57),Z6856,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3428⟩,⟨⟨Z472,(R Z4922 u91 91),Z472,Z472⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5665,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u127 Z2430 127),Z6983,(R u127 Z2430 127),(R u127 Z2430 127)⟩,(R (R Z4004 u12 12) u76 76)⟩,⟨⟨Z798,Z5251,Z798,Z798⟩,⟨Z1740,(R Z5828 u117 117),Z1740,Z1740⟩,⟨Z2665,(R Z7176 u77 77),Z2665,Z2665⟩,(R Z4323 u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4737 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1054,(R Z5404 u117 117),Z1054,Z1054⟩,⟨(R u104 Z1963 104),Z6779,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3079,Z7634,Z3079,Z3079⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4830 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1223,Z5522,Z1223,Z1223⟩,⟨(R Z2183 u110 110),Z6888,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3506⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4975 u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u127 Z1583 127),Z5693,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u104 Z2498 104),(R (R Z7058 u28 28) u77 77),(R u104 Z2498 104),(R u104 Z2498 104)⟩,(R (R Z4038 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),Z5290,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,(R Z5857 u117 117),Z1761,Z1761⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7297 u28 28) u77 77),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4399⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4772 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1109,(R Z5433 u91 91),Z1109,Z1109⟩,⟨(R u71 Z2018 71),Z6806,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7716 u116 116),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4851 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R Z5582 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2248 43),(R Z6919 u77 77),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3641⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5039,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1649,Z5732,Z1649,Z1649⟩,⟨Z2570,Z7083,Z2570,Z2570⟩,Z4098⟩,⟨⟨(R u84 Z894 84),(R Z5324 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1821,(R Z6266 u77 77),Z1821,Z1821⟩,⟨(R u127 Z2859 127),(R (R Z7343 u28 28) u77 77),(R u127 Z2859 127),(R u127 Z2859 127)⟩,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4579,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z947 84),Z5358,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1871,(R Z6732 u77 77),Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z7473,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z264,(R (R (R Z4795 u12 12) u76 76) u117 117),Z264,Z264⟩,⟨(R u7 Z1149 7),(R Z5465 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2076 104),Z6836,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3378,(R Z7815 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5645,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6952,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3966⟩,⟨⟨(R u71 Z740 71),(R Z5216 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1715,Z5777,Z1715,Z1715⟩,⟨Z2651,Z7145,Z2651,Z2651⟩,(R Z4256 u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4686,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5390,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1924,Z6756,Z1924,Z1924⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7523 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z295,(R (R Z4814 u12 12) u76 76),Z295,Z295⟩,⟨Z1198,(R Z5492 u91 91),Z1198,Z1198⟩,⟨(R u121 Z2126 121),Z6863,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3446⟩,⟨⟨Z484,Z4940,Z484,Z484⟩,⟨(R (R (R Z1497 u77 77) u94 94) u125 125),Z5669,(R (R (R Z1497 u77 77) u94 94) u125 125),(R (R (R Z1497 u77 77) u94 94) u125 125)⟩,⟨(R u127 Z2441 127),Z7009,(R u127 Z2441 127),(R u127 Z2441 127)⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R Z805 u76 76),Z5255,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1746,Z5835,Z1746,Z1746⟩,⟨Z2671,Z7227,Z2671,Z2671⟩,(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4741 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1074 u117 117),(R Z5412 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1977,Z6786,Z1977,Z1977⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7641 u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4835 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1232,(R Z5528 u117 117),Z1232,Z1232⟩,⟨(R Z2188 u110 110),Z6892,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3524⟩,⟨⟨Z615,Z4996,Z615,Z615⟩,⟨(R u127 Z1595 127),(R Z5698 u117 117),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u57 Z2512 57),(R Z7062 u77 77),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4043 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),Z5296,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u43 Z1773 43),(R Z5864 u117 117),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u126 Z2812 126),(R Z7301 u77 77),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4412⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4777 u12 12) u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1121,(R Z5443 u91 91),Z1121,Z1121⟩,⟨(R u71 Z2023 71),Z6811,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3319,(R Z7744 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4857 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5590,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2256,(R Z6923 u77 77),Z2256,Z2256⟩,Z3649⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),Z5045,(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5741,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7095,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4112⟩,⟨⟨(R u84 Z901 84),Z5334,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1828,Z6638,Z1828,Z1828⟩,⟨(R Z2874 u117 117),(R (R Z7393 u77 77) u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z997 84),Z5363,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1885,Z6740,Z1885,Z1885⟩,⟨(R u121 Z2952 121),(R Z7488 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z269,(R (R (R Z4800 u12 12) u76 76) u91 91),Z269,Z269⟩,⟨(R u71 Z1165 71),(R (R Z5469 u91 91) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2080 104),(R Z6841 u28 28),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3386,(R Z7852 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z446,(R (R (R Z4890 u12 12) u76 76) u117 117),Z446,Z446⟩,⟨(R u84 Z1435 84),Z5655,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2347 u77 77) u125 125),Z6971,(R (R Z2347 u77 77) u125 125),(R (R Z2347 u77 77) u125 125)⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨Z758,(R Z5220 u91 91),Z758,Z758⟩,⟨Z1725,(R Z5784 u117 117),Z1725,Z1725⟩,⟨Z2657,Z7154,Z2657,Z2657⟩,Z4284⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4701,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1028,Z5394,Z1028,Z1028⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6765 u77 77),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3022 57),(R Z7550 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4819 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1209 84),(R Z5497 u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6868,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3471⟩,⟨⟨(R Z488 u76 76),(R Z4948 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1556,(R Z5683 u117 117),Z1556,Z1556⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z7038,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨(R Z809 u76 76),Z5269,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1753,Z5841,Z1753,Z1753⟩,⟨Z2678,Z7268,Z2678,Z2678⟩,(R Z4360 u91 91)⟩⟩,⟨⟨⟨Z88,(R (R Z4746 u12 12) u76 76),Z88,Z88⟩,⟨Z1079,(R Z5423 u91 91),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z6792,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3120 u128 128),(R (R Z7650 u28 28) u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4841 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1245 57),(R Z5547 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u43 Z2198 43),Z6897,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3547⟩,⟨⟨Z625,Z5015,Z625,Z625⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5703 u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2535 121),Z7070,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4064 u91 91)⟩,⟨⟨Z864,(R Z5315 u91 91),Z864,Z864⟩,⟨Z1797,Z5962,Z1797,Z1797⟩,⟨(R u126 Z2818 126),(R Z7309 u77 77),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4447⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4781 u12 12) u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1127 u94 94),(R Z5448 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z2061 104),(R Z6816 u116 116),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3323,(R (R Z7752 u28 28) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4863 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1317,Z5595,Z1317,Z1317⟩,⟨Z2282,(R Z6928 u77 77),Z2282,Z2282⟩,Z3756⟩,⟨⟨(R u7 Z707 7),Z5198,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),Z5750,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2608 u116 116),Z7112,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4204⟩,⟨⟨(R u84 Z905 84),Z5342,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1838,(R Z6715 u77 77),Z1838,Z1838⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7427,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,Z4507⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4543,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z910,(R Z5348 u117 117),Z910,Z910⟩,⟨(R u104 Z1851 104),Z6720,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u104 Z2914 104),(R (R Z7451 u28 28) u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4787 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5454 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2069 104),Z6822,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3353,(R (R Z7766 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4877 u12 12) u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1338,(R Z5613 u117 117),Z1338,Z1338⟩,⟨(R (R Z2292 u76 76) u107 107),Z6938,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3824⟩,⟨⟨(R u7 Z719 7),Z5205,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),Z5768,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2618,Z7127,Z2618,Z2618⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4665,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1007 84),Z5374,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1902,(R Z6746 u116 116),Z1902,Z1902⟩,⟨(R u121 Z2961 121),Z7506,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z288,(R (R (R Z4806 u12 12) u76 76) u91 91),Z288,Z288⟩,⟨(R u71 Z1174 71),(R (R Z5484 u91 91) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),(R Z6847 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3417⟩,⟨⟨Z460,(R (R (R Z4898 u12 12) u76 76) u117 117),Z460,Z460⟩,⟨Z1464,Z5660,Z1464,Z1464⟩,⟨(R u43 Z2406 43),Z6976,(R u43 Z2406 43),(R u43 Z2406 43)⟩,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨Z787,Z5247,Z787,Z787⟩,⟨Z1736,Z5823,Z1736,Z1736⟩,⟨(R Z2662 u116 116),(R Z7168 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4308⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4734 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1046,Z5400,Z1046,Z1046⟩,⟨Z1957,(R Z6770 u77 77),Z1957,Z1957⟩,⟨(R u121 Z3046 121),Z7608,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4824 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1220 84),(R Z5506 u91 91),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2166,(R Z6885 u77 77),Z2166,Z2166⟩,Z3501⟩,⟨⟨(R u43 Z509 43),(R Z4961 u91 91),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R Z1579 u63 63),(R Z5689 u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u104 Z2485 104),(R Z7055 u77 77),(R u104 Z2485 104),(R u104 Z2485 104)⟩,(R (R Z4032 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),Z5275,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,(R Z5853 u117 117),Z1758,Z1758⟩,⟨(R Z2690 u20 20),(R Z7290 u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z4380⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4769 u12 12) u76 76) u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5429 u91 91),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6800,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z7695 u28 28) u116 116),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z334,(R (R Z4846 u12 12) u76 76),Z334,Z334⟩,⟨(R u121 Z1270 121),Z5572,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u43 Z2244 43),Z6904,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3613⟩,⟨⟨Z663,(R Z5032 u117 117),Z663,Z663⟩,⟨Z1637,Z5714,Z1637,Z1637⟩,⟨(R Z2556 u117 117),Z7076,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4084⟩,⟨⟨(R Z888 u20 20),(R Z5321 u91 91),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1817 u107 107),Z6110,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2848,(R (R Z7333 u28 28) u77 77),Z2848,Z2848⟩,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4563,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z940 u20 20),Z5355,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1859,Z6728,Z1859,Z1859⟩,⟨(R u57 Z2940 57),Z7468,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4792 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5460 u91 91) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2073 104),Z6830,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3373,(R Z7801 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4881 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1353,Z5636,Z1353,Z1353⟩,⟨Z2310,(R Z6944 u116 116),Z2310,Z2310⟩,Z3868⟩,⟨⟨(R u7 Z725 7),(R Z5212 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1706,Z5772,Z1706,Z1706⟩,⟨Z2632,(R Z7131 u28 28),Z2632,Z2632⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4679 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1017 84),(R Z5378 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1921 u117 117),Z6752,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7515,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z292,(R (R (R Z4810 u12 12) u76 76) u91 91),Z292,Z292⟩,⟨Z1184,(R Z5489 u91 91),Z1184,Z1184⟩,⟨(R u121 Z2115 121),Z6859,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3441⟩,⟨⟨Z473,Z4925,Z473,Z473⟩,⟨Z1484,Z5666,Z1484,Z1484⟩,⟨Z2431,Z6985,Z2431,Z2431⟩,(R (R Z4006 u12 12) u76 76)⟩,⟨⟨Z799,Z5252,Z799,Z799⟩,⟨Z1741,Z5829,Z1741,Z1741⟩,⟨Z2667,(R (R Z7178 u28 28) u77 77),Z2667,Z2667⟩,(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4738 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1060,Z5405,Z1060,Z1060⟩,⟨(R u104 Z1966 104),Z6781,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7635,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4831 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1225 84),Z5524,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2185 u110 110),Z6889,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3517⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4989,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u127 Z1588 127),(R Z5694 u117 117),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7059 u77 77),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R (R Z4040 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),Z5292,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1762,(R Z5858 u117 117),Z1762,Z1762⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7298 u77 77),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4400⟩⟩,⟨⟨⟨Z141,(R (R Z4773 u12 12) u76 76),Z141,Z141⟩,⟨Z1112,(R Z5436 u91 91),Z1112,Z1112⟩,⟨(R u71 Z2019 71),Z6807,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7734 u28 28),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4852 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1282 u91 91),Z5584,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u43 Z2250 43),(R Z6920 u77 77),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3642⟩,⟨⟨Z689,Z5042,Z689,Z689⟩,⟨(R (R Z1654 u94 94) u128 128),Z5736,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2576,Z7084,Z2576,Z2576⟩,Z4100⟩,⟨⟨Z895,(R Z5325 u91 91),Z895,Z895⟩,⟨Z1822,Z6322,Z1822,Z1822⟩,⟨(R u127 Z2860 127),(R (R (R Z7360 u28 28) u77 77) u116 116),(R u127 Z2860 127),(R u127 Z2860 127)⟩,Z4489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4581,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z950 84),(R Z5359 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1876,Z6733,Z1876,Z1876⟩,⟨(R u57 Z2947 57),(R Z7477 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z265,(R (R Z4796 u12 12) u76 76),Z265,Z265⟩,⟨(R u71 Z1158 71),(R Z5466 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2077 104),(R Z6837 u116 116),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z3382,Z7827,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4886 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5648 u117 117),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R (R Z2344 u77 77) u110 110) u125 125),Z6953,(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R (R Z2344 u77 77) u110 110) u125 125)⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R u71 Z748 71),(R Z5217 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1717,(R Z5779 u117 117),Z1717,Z1717⟩,⟨Z2652,Z7146,Z2652,Z2652⟩,Z4264⟩⟩,⟨⟨⟨Z35,Z4687,Z35,Z35⟩,⟨(R (R u84 Z1021 84) u116 116),Z5391,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1931,Z6757,Z1931,Z1931⟩,⟨Z3018,Z7539,Z3018,Z3018⟩⟩,⟨⟨Z296,(R (R Z4815 u12 12) u76 76),Z296,Z296⟩,⟨(R Z1203 u20 20),(R Z5494 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2128 121),Z6865,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3447⟩,⟨⟨Z485,Z4942,Z485,Z485⟩,⟨(R (R (R Z1498 u77 77) u94 94) u125 125),Z5670,(R (R (R Z1498 u77 77) u94 94) u125 125),(R (R (R Z1498 u77 77) u94 94) u125 125)⟩,⟨(R u127 Z2443 127),(R Z7014 u116 116),(R u127 Z2443 127),(R u127 Z2443 127)⟩,(R (R Z4018 u12 12) u76 76)⟩,⟨⟨(R Z806 u76 76),Z5256,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1749,Z5838,Z1749,Z1749⟩,⟨Z2672,(R Z7246 u116 116),Z2672,Z2672⟩,(R Z4348 u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4743 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1075 u117 117),(R Z5413 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1990 7),Z6787,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3107,Z7642,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4836 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,Z5529,Z1235,Z1235⟩,⟨(R u43 Z2194 43),Z6893,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3525⟩,⟨⟨Z618,(R Z4998 u117 117),Z618,Z618⟩,⟨(R Z1600 u91 91),Z5699,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u57 Z2518 57),(R Z7064 u77 77),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4044 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),Z5298,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z5866,Z1788,Z1788⟩,⟨(R u126 Z2813 126),(R Z7303 u77 77),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4416⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4778 u12 12) u76 76),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1123 u94 94),(R Z5444 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2057 104),Z6812,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3320,(R (R Z7746 u28 28) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4860 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5591,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2259,(R Z6924 u77 77),Z2259,Z2259⟩,Z3651⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R Z5052 u117 117),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨(R u1 Z1663 1),Z5744,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7107,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4116⟩,⟨⟨(R u84 Z902 84),(R Z5336 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1832,(R Z6646 u116 116),Z1832,Z1832⟩,⟨Z2878,Z7404,Z2878,Z2878⟩,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4640,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z998 84),Z5365,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1888,Z6741,Z1888,Z1888⟩,⟨(R u121 Z2953 121),(R Z7491 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z270,(R (R (R Z4801 u12 12) u76 76) u91 91),Z270,Z270⟩,⟨(R u71 Z1167 71),(R Z5470 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2081 104),(R Z6842 u28 28),(R u104 Z2081 104),(R u104 Z2081 104)⟩,Z3388⟩,⟨⟨Z447,(R (R Z4891 u12 12) u76 76),Z447,Z447⟩,⟨(R u84 Z1438 84),Z5656,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2401,(R Z6972 u28 28),Z2401,Z2401⟩,(R (R Z3987 u12 12) u76 76)⟩,⟨⟨Z774,Z5223,Z774,Z774⟩,⟨Z1726,Z5786,Z1726,Z1726⟩,⟨Z2658,Z7155,Z2658,Z2658⟩,Z4292⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4704,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,Z5395,Z1032,Z1032⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6766 u77 77),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7564 u116 116),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4820 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1210,(R (R Z5499 u91 91) u117 117),Z1210,Z1210⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6871,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3472⟩,⟨⟨(R Z489 u76 76),Z4949,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1558,Z5684,Z1558,Z1558⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7041,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R (R Z4026 u12 12) u76 76)⟩,⟨⟨(R Z810 u76 76),Z5270,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1754,(R Z5843 u117 117),Z1754,Z1754⟩,⟨Z2680,(R Z7270 u116 116),Z2680,Z2680⟩,(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z5424 u91 91),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z6794,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7663,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4842 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),Z5549,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2207 43),Z6898,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3550⟩,⟨⟨Z652,Z5016,Z652,Z652⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5705,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),(R Z7072 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4068⟩,⟨⟨Z869,(R Z5316 u91 91),Z869,Z869⟩,⟨(R Z1813 u107 107),Z6002,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2821 u117 117),(R (R Z7310 u28 28) u77 77),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4448⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4782 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1128 u94 94),(R Z5449 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u104 Z2062 104),Z6817,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3326,(R Z7755 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1322,Z5596,Z1322,Z1322⟩,⟨Z2285,(R (R Z6930 u77 77) u116 116),Z2285,Z2285⟩,Z3795⟩,⟨⟨(R u7 Z710 7),Z5200,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),Z5761,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2610 u116 116),(R Z7116 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4206⟩,⟨⟨(R u84 Z906 84),Z5344,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1840 u40 40) u164 164),Z6716,(R (R Z1840 u40 40) u164 164),(R (R Z1840 u40 40) u164 164)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z7432 u116 116),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,Z4508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4548,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z915,Z5349,Z915,Z915⟩,⟨Z1853,Z6722,Z1853,Z1853⟩,⟨(R u104 Z2920 104),Z7461,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4788 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5456 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2070 104),Z6823,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3355,(R (R Z7768 u28 28) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z387,(R (R Z4878 u12 12) u76 76),Z387,Z387⟩,⟨(R Z1339 u94 94),Z5615,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6939,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3825⟩,⟨⟨(R u7 Z720 7),(R Z5209 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),Z5769,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2619,(R Z7128 u28 28),Z2619,Z2619⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4666,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1008 84),Z5375,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1908,(R Z6748 u77 77),Z1908,Z1908⟩,⟨(R u121 Z2962 121),(R Z7510 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z289,(R (R (R Z4807 u12 12) u76 76) u91 91),Z289,Z289⟩,⟨(R u71 Z1175 71),(R Z5485 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6849,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3422⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4899 u12 12) u76 76) u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5661,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u43 Z2412 43),(R Z6980 u116 116),(R u43 Z2412 43),(R u43 Z2412 43)⟩,(R (R Z4000 u12 12) u76 76)⟩,⟨⟨Z788,Z5248,Z788,Z788⟩,⟨Z1738,Z5825,Z1738,Z1738⟩,⟨(R Z2663 u116 116),(R Z7170 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4320 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4735 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1050,Z5401,Z1050,Z1050⟩,⟨Z1960,(R Z6772 u77 77),Z1960,Z1960⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7616 u116 116),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4826 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1221 84),Z5519,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2171,Z6886,Z2171,Z2171⟩,Z3503⟩,⟨⟨(R Z514 u12 12),(R (R Z4962 u91 91) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1581,Z5690,Z1581,Z1581⟩,⟨Z2487,(R Z7056 u77 77),Z2487,Z2487⟩,(R (R (R Z4034 u12 12) u76 76) u117 117)⟩,⟨⟨(R u65 Z840 65),Z5285,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1759,Z5854,Z1759,Z1759⟩,⟨Z2735,(R Z7294 u77 77),Z2735,Z2735⟩,Z4392⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4770 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5431 u91 91),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6803,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7705,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4847 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1271 121),Z5574,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u43 Z2245 43),Z6905,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3632⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5034,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1638,Z5715,Z1638,Z1638⟩,⟨Z2560,Z7078,Z2560,Z2560⟩,Z4092⟩,⟨⟨(R u84 Z891 84),(R Z5322 u91 91),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1818,Z6138,Z1818,Z1818⟩,⟨(R Z2850 u63 63),(R Z7334 u77 77),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4485⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4574 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z942 u20 20),Z5356,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 Z1862 104),Z6730,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u57 Z2941 57),Z7471,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z247,(R (R Z4793 u12 12) u76 76),Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z5461 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2074 104),Z6832,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3375,Z7804,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4883 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z5640,Z1358,Z1358⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6949 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨(R u71 Z736 71),(R Z5214 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,Z5774,Z1712,Z1712⟩,⟨(R Z2634 u179 179),(R Z7134 u28 28),(R Z2634 u179 179),(R Z2634 u179 179)⟩,Z4244⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4683,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5379,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1922 u117 117),Z6753,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7516,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z293,(R (R (R Z4811 u12 12) u76 76) u91 91),Z293,Z293⟩,⟨Z1196,(R (R Z5490 u91 91) u117 117),Z1196,Z1196⟩,⟨(R u121 Z2117 121),Z6860,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3443⟩,⟨⟨Z476,Z4934,Z476,Z476⟩,⟨(R (R Z1495 u94 94) u125 125),Z5667,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u127 Z2435 127),(R Z6990 u116 116),(R u127 Z2435 127),(R u127 Z2435 127)⟩,(R (R Z4008 u12 12) u76 76)⟩,⟨⟨Z800,Z5253,Z800,Z800⟩,⟨Z1743,Z5830,Z1743,Z1743⟩,⟨Z2668,Z7195,Z2668,Z2668⟩,(R Z4332 u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4739 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1072 u117 117),Z5406,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1969,Z6782,Z1969,Z1969⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7636,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4832 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1226 84),Z5526,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2186,Z6890,Z2186,Z2186⟩,Z3519⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4994,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u127 Z1589 127),Z5695,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2507,(R Z7060 u77 77),Z2507,Z2507⟩,(R (R Z4041 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5294 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,Z5860,Z1763,Z1763⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7299 u77 77),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4404⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4774 u12 12) u76 76),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1114,(R Z5437 u91 91),Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z6809,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3317,(R (R Z7739 u28 28) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4853 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1288,Z5587,Z1288,Z1288⟩,⟨Z2253,(R Z6921 u77 77),Z2253,Z2253⟩,Z3644⟩,⟨⟨(R (R Z700 u77 77) u110 110),(R Z5043 u117 117),(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5738,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7089,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4104⟩,⟨⟨Z897,Z5328,Z897,Z897⟩,⟨Z1826,Z6602,Z1826,Z1826⟩,⟨(R u127 Z2868 127),(R Z7373 u77 77),(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z4491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4583,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z956,Z5360,Z956,Z956⟩,⟨Z1877,(R Z6738 u28 28),Z1877,Z1877⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7484 u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z267,(R (R Z4797 u12 12) u76 76),Z267,Z267⟩,⟨(R u71 Z1161 71),(R Z5467 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2078 104),Z6838,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3384,(R Z7828 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z436 u77 77),(R (R Z4887 u12 12) u76 76),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u84 Z1431 84),Z5650,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2345 u77 77) u110 110) u125 125),(R Z6957 u116 116),(R (R (R Z2345 u77 77) u110 110) u125 125),(R (R (R Z2345 u77 77) u110 110) u125 125)⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R u71 Z749 71),(R (R Z5218 u91 91) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,Z5781,Z1723,Z1723⟩,⟨Z2655,Z7149,Z2655,Z2655⟩,Z4268⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4688,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5392,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6762 u116 116),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3020 57),Z7542,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z297,(R (R Z4816 u12 12) u76 76),Z297,Z297⟩,⟨(R Z1205 u20 20),(R (R Z5495 u91 91) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2131 u107 107),Z6866,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3469⟩,⟨⟨Z486,Z4946,Z486,Z486⟩,⟨Z1553,Z5680,Z1553,Z1553⟩,⟨(R Z2449 u107 107),(R Z7020 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨(R Z807 u76 76),Z5260,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1750,(R Z5839 u117 117),Z1750,Z1750⟩,⟨Z2674,(R Z7253 u28 28),Z2674,Z2674⟩,(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4744 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,Z5415,Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z6790,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7646 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4838 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1239 57),Z5530,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u43 Z2195 43),Z6894,(R u43 Z2195 43),(R u43 Z2195 43)⟩,Z3545⟩,⟨⟨Z620,Z5000,Z620,Z620⟩,⟨Z1606,Z5700,Z1606,Z1606⟩,⟨(R u57 Z2524 57),(R (R Z7066 u77 77) u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4056⟩,⟨⟨(R u65 Z856 65),Z5301,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1792,(R Z5869 u117 117),Z1792,Z1792⟩,⟨(R u126 Z2815 126),(R (R Z7305 u77 77) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4427⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4779 u12 12) u76 76),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1124 u94 94),(R Z5446 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z2058 104),Z6814,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3321,(R Z7750 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4861 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5592,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2279,(R Z6925 u77 77),Z2279,Z2279⟩,Z3661⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5054,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u1 Z1666 1),Z5745,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2596,(R Z7108 u28 28),Z2596,Z2596⟩,Z4192⟩,⟨⟨(R u84 Z903 84),Z5340,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1833,Z6713,Z1833,Z1833⟩,⟨Z2885,(R Z7409 u116 116),Z2885,Z2885⟩,Z4505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4644,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z999 84),Z5366,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1893,Z6742,Z1893,Z1893⟩,⟨(R u121 Z2955 121),(R Z7502 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z271,(R (R (R Z4802 u12 12) u76 76) u91 91),Z271,Z271⟩,⟨(R u71 Z1169 71),(R Z5471 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z2082 104),(R Z6844 u28 28),(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z3390⟩,⟨⟨Z450,(R (R Z4892 u12 12) u76 76),Z450,Z450⟩,⟨(R (R Z1443 u76 76) u91 91),Z5657,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u43 Z2402 43),Z6973,(R u43 Z2402 43),(R u43 Z2402 43)⟩,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨Z778,Z5235,Z778,Z778⟩,⟨Z1729,Z5817,Z1729,Z1729⟩,⟨Z2659,(R Z7156 u116 116),Z2659,Z2659⟩,Z4296⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4712 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,Z5397,Z1038,Z1038⟩,⟨(R u104 Z1951 104),(R Z6767 u77 77),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u57 Z3033 57),Z7567,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4821 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1213 84),(R Z5500 u91 91),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6879 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3489⟩,⟨⟨(R Z490 u76 76),(R Z4955 u91 91),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1559,Z5685,Z1559,Z1559⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z7044,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,(R (R Z4028 u12 12) u76 76)⟩,⟨⟨Z811,Z5272,Z811,Z811⟩,⟨Z1755,(R Z5847 u117 117),Z1755,Z1755⟩,⟨Z2683,Z7274,Z2683,Z2683⟩,Z4372⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4748 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z5425 u91 91),Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z6795,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z3255 127),(R Z7671 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4843 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1253 57),Z5561,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u43 Z2209 43),(R Z6899 u116 116),(R u43 Z2209 43),(R u43 Z2209 43)⟩,Z3609⟩,⟨⟨Z653,(R Z5017 u117 117),Z653,Z653⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5709,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2542 121),Z7073,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4072⟩,⟨⟨Z881,(R Z5317 u91 91),Z881,Z881⟩,⟨Z1814,Z6014,Z1814,Z1814⟩,⟨Z2825,(R Z7320 u77 77),Z2825,Z2825⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4784 u12 12) u76 76) u91 91),Z194,Z194⟩,⟨Z1129,(R (R Z5450 u91 91) u117 117),Z1129,Z1129⟩,⟨(R u104 Z2064 104),Z6818,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3327,(R Z7763 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4865 u12 12) u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1328,Z5606,Z1328,Z1328⟩,⟨(R Z2289 u107 107),Z6933,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3799⟩,⟨⟨(R u7 Z713 7),Z5201,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),Z5762,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,(R Z7118 u28 28),Z2611,Z2611⟩,Z4208⟩,⟨⟨Z907,Z5345,Z907,Z907⟩,⟨(R u104 Z1845 104),Z6717,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z7437,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,Z4531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4561,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,Z5352,Z917,Z917⟩,⟨(R u104 Z1855 104),Z6724,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7465,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4789 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5457 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2071 104),Z6826,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3357,Z7799,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4879 u12 12) u76 76) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1340 u94 94),(R Z5628 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2294 u76 76),Z6940,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3854⟩,⟨⟨(R u7 Z722 7),(R Z5210 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z5770 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2620,(R Z7129 u28 28),Z2620,Z2620⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4667,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1010 84),Z5376,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1919,Z6750,Z1919,Z1919⟩,⟨(R u121 Z2963 121),(R Z7512 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z290,(R (R (R Z4808 u12 12) u76 76) u91 91),Z290,Z290⟩,⟨Z1177,(R Z5486 u91 91),Z1177,Z1177⟩,⟨(R u57 Z2100 57),Z6850,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3427⟩,⟨⟨(R Z462 u12 12),(R (R Z4901 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5664,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2429,Z6981,Z2429,Z2429⟩,(R (R Z4002 u12 12) u76 76)⟩,⟨⟨Z794,Z5250,Z794,Z794⟩,⟨Z1739,Z5826,Z1739,Z1739⟩,⟨(R Z2664 u116 116),(R Z7172 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4321 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4736 u12 12) u76 76) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1051,Z5403,Z1051,Z1051⟩,⟨(R u104 Z1962 104),(R Z6773 u77 77),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3071,(R Z7633 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4828 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1222,Z5521,Z1222,Z1222⟩,⟨Z2177,Z6887,Z2177,Z2177⟩,Z3505⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4963 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1582,Z5691,Z1582,Z1582⟩,⟨(R u104 Z2489 104),(R Z7057 u77 77),(R u104 Z2489 104),(R u104 Z2489 104)⟩,(R (R (R Z4036 u12 12) u76 76) u117 117)⟩,⟨⟨(R u65 Z843 65),Z5287,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1760,Z5855,Z1760,Z1760⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7295 u77 77),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4396⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4771 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1106,(R Z5432 u91 91),Z1106,Z1106⟩,⟨(R u71 Z2016 71),Z6805,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7708,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4849 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),Z5575,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2247 43),(R Z6918 u77 77),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3633⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5036,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1640,Z5730,Z1640,Z1640⟩,⟨Z2563,(R Z7080 u116 116),Z2563,Z2563⟩,Z4096⟩,⟨⟨(R u84 Z892 84),(R (R Z5323 u91 91) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1820,Z6206,Z1820,Z1820⟩,⟨(R u127 Z2856 127),(R (R Z7341 u77 77) u116 116),(R u127 Z2856 127),(R u127 Z2856 127)⟩,Z4487⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4576 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,Z5357,Z943,Z943⟩,⟨(R Z1868 u116 116),Z6731,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u57 Z2945 57),(R Z7472 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z261,(R (R Z4794 u12 12) u76 76),Z261,Z261⟩,⟨(R u7 Z1148 7),(R Z5462 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2075 104),Z6833,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3376,(R Z7813 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4884 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1360,Z5641,Z1360,Z1360⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6950,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,(R Z3914 u91 91)⟩,⟨⟨(R u71 Z739 71),(R Z5215 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1713,Z5776,Z1713,Z1713⟩,⟨(R Z2639 u179 179),(R (R Z7135 u28 28) u116 116),(R Z2639 u179 179),(R Z2639 u179 179)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4685,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5380,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1923 u117 117),Z6755,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7520 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z294,(R (R Z4813 u12 12) u76 76),Z294,Z294⟩,⟨Z1197,(R Z5491 u91 91),Z1197,Z1197⟩,⟨(R u121 Z2119 121),(R Z6861 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3445⟩,⟨⟨Z483,(R Z4937 u91 91),Z483,Z483⟩,⟨(R (R (R Z1496 u77 77) u94 94) u125 125),(R Z5668 u117 117),(R (R (R Z1496 u77 77) u94 94) u125 125),(R (R (R Z1496 u77 77) u94 94) u125 125)⟩,⟨(R u127 Z2437 127),(R (R Z6999 u28 28) u116 116),(R u127 Z2437 127),(R u127 Z2437 127)⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨Z804,(R Z5254 u117 117),Z804,Z804⟩,⟨Z1744,(R Z5833 u117 117),Z1744,Z1744⟩,⟨Z2669,(R Z7200 u116 116),Z2669,Z2669⟩,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4740 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1073 u117 117),Z5409,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1975 u110 110),Z6785,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7637,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1227 84),Z5527,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2187 u110 110),(R Z6891 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3522⟩,⟨⟨Z609,Z4995,Z609,Z609⟩,⟨(R u127 Z1594 127),Z5696,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u57 Z2509 57),(R Z7061 u77 77),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),Z5295,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1764,(R Z5863 u117 117),Z1764,Z1764⟩,⟨(R u126 Z2809 126),(R Z7300 u77 77),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4776 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1118,(R Z5440 u91 91),Z1118,Z1118⟩,⟨(R u71 Z2022 71),Z6810,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3318,(R Z7741 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4854 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5588,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2254,(R (R Z6922 u28 28) u77 77),Z2254,Z2254⟩,Z3645⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),Z5044,(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5740,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7093 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4108 u117 117)⟩,⟨⟨Z899,Z5332,Z899,Z899⟩,⟨Z1827,Z6614,Z1827,Z1827⟩,⟨(R u127 Z2869 127),(R (R Z7375 u77 77) u116 116),(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4584,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u91 91),Z5361,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1879,Z6739,Z1879,Z1879⟩,⟨(R u121 Z2949 121),(R Z7486 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z268,(R (R (R Z4799 u12 12) u76 76) u91 91),Z268,Z268⟩,⟨(R u71 Z1163 71),(R Z5468 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2079 104),(R Z6840 u28 28),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3385,(R Z7830 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z440,(R (R Z4889 u12 12) u76 76),Z440,Z440⟩,⟨Z1433,Z5653,Z1433,Z1433⟩,⟨(R (R (R Z2346 u77 77) u110 110) u125 125),Z6959,(R (R (R Z2346 u77 77) u110 110) u125 125),(R (R (R Z2346 u77 77) u110 110) u125 125)⟩,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨(R u71 Z751 71),(R Z5219 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,(R Z5783 u117 117),Z1724,Z1724⟩,⟨Z2656,(R Z7150 u116 116),Z2656,Z2656⟩,Z4272⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4696 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z5393 u117 117),Z1023,Z1023⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6764 u77 77),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7549,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z298,(R (R Z4818 u12 12) u76 76),Z298,Z298⟩,⟨(R Z1207 u20 20),(R Z5496 u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2136,(R Z6867 u116 116),Z2136,Z2136⟩,Z3470⟩,⟨⟨(R Z487 u76 76),Z4947,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1554,Z5681,Z1554,Z1554⟩,⟨Z2454,(R Z7037 u77 77),Z2454,Z2454⟩,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨Z808,Z5266,Z808,Z808⟩,⟨Z1752,Z5840,Z1752,Z1752⟩,⟨Z2677,(R (R Z7255 u28 28) u116 116),Z2677,Z2677⟩,(R (R Z4356 u91 91) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4745 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R Z5419 u91 91),Z1077,Z1077⟩,⟨(R u7 Z1993 7),(R Z6791 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7648 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4839 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1242 57),Z5540,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u43 Z2196 43),Z6895,(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3546⟩,⟨⟨Z621,Z5014,Z621,Z621⟩,⟨Z1614,(R Z5702 u117 117),Z1614,Z1614⟩,⟨(R u57 Z2525 57),Z7069,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z4060⟩,⟨⟨Z859,(R Z5308 u117 117),Z859,Z859⟩,⟨Z1794,Z5958,Z1794,Z1794⟩,⟨(R u126 Z2816 126),(R Z7308 u77 77),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4440⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1126 u94 94),(R Z5447 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z2059 104),Z6815,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3322,(R Z7751 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4862 u12 12) u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1316,(R Z5594 u117 117),Z1316,Z1316⟩,⟨Z2280,(R Z6926 u77 77),Z2280,Z2280⟩,Z3670⟩,⟨⟨Z705,Z5196,Z705,Z705⟩,⟨(R u1 Z1672 1),(R Z5748 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2607 u116 116),Z7109,(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R Z4196 u91 91)⟩,⟨⟨(R u84 Z904 84),Z5341,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1834,Z6714,Z1834,Z1834⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z7416,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4650,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1001 84),Z5370,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1898,Z6744,Z1898,Z1898⟩,⟨(R u121 Z2956 121),Z7503,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z284,(R (R (R Z4803 u12 12) u76 76) u91 91),Z284,Z284⟩,⟨(R u71 Z1171 71),(R Z5481 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R Z6845 u28 28),Z2083,Z2083⟩,Z3413⟩,⟨⟨Z458,(R (R Z4895 u12 12) u76 76),Z458,Z458⟩,⟨Z1447,Z5658,Z1447,Z1447⟩,⟨Z2403,Z6974,Z2403,Z2403⟩,(R (R (R Z3990 u12 12) u76 76) u91 91)⟩,⟨⟨(R Z780 u12 12),Z5244,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1730,Z5820,Z1730,Z1730⟩,⟨(R Z2660 u116 116),Z7159,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4716 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1041,Z5398,Z1041,Z1041⟩,⟨(R u104 Z1953 104),(R Z6768 u77 77),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z7588 u28 28),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1215 84),(R (R Z5503 u91 91) u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6881 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3498⟩,⟨⟨Z491,(R Z4956 u91 91),Z491,Z491⟩,⟨Z1564,Z5687,Z1564,Z1564⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),(R Z7051 u116 116),(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5273 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,(R Z5848 u117 117),Z1756,Z1756⟩,⟨(R Z2688 u20 20),Z7275,(R Z2688 u20 20),(R Z2688 u20 20)⟩,Z4376⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4749 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5427 u91 91) u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6797,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u127 Z3256 127),(R Z7685 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4844 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1254 57),(R Z5562 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2242,Z6900,Z2242,Z2242⟩,Z3610⟩,⟨⟨Z654,Z5018,Z654,Z654⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z5710,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨(R u121 Z2547 121),Z7074,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4076⟩,⟨⟨Z882,(R Z5319 u91 91),Z882,Z882⟩,⟨(R Z1815 u107 107),Z6030,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2826,(R (R Z7322 u28 28) u77 77),Z2826,Z2826⟩,Z4464⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4785 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5451 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2067 104),(R Z6819 u28 28),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3351,(R (R Z7764 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4866 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1336 u94 94),Z5610,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6934,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3800⟩,⟨⟨(R u7 Z714 7),Z5202,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),(R Z5764 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2612 u116 116),Z7119,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4211⟩,⟨⟨Z908,Z5346,Z908,Z908⟩,⟨Z1846,Z6718,Z1846,Z1846⟩,⟨(R u104 Z2907 104),(R Z7442 u116 116),(R u104 Z2907 104),(R u104 Z2907 104)⟩,(R Z4539 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28791 ok28791)
