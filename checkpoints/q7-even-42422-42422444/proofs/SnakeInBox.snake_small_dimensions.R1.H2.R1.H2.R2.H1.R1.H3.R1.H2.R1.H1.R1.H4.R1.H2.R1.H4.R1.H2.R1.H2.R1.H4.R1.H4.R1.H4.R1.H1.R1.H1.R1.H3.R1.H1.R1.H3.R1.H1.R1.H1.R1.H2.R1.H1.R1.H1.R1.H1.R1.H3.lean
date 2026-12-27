import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s38062 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16643981319) (lf 118754235842640) (lf 90117)) (node (lf 10625756950164884652056) (lf 123152148201526) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 14295867589) (lf 1130525562327777302) (lf 14295867589) (lf 14295867589)) (node (lf 1974385) (lf 101164465651724) (lf 1974385) (lf 1974385))) (node (node (lf 112711552868493) (lf 8855464059666025971736) (lf 112711552868493) (lf 112711552868493)) (node (lf 1324087979878400006) (lf 12885770304) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1513262256791076940) (lf 134701315129382) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 2105589) (lf 7453223278585886048278) (lf 2105589) (lf 2105589))) (node (node (lf 117110136316053) (lf 131951865233436) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959783715651750) (lf 123152416686176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 2040025) (lf 1103500669115629636) (lf 2040025) (lf 2040025)) (node (lf 3277089) (lf 8191264180520473935898) (lf 3277089) (lf 3277089))) (node (node (lf 102815008792731) (lf 9150449850652492824628) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 1103466580496564236) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 8781370829800298774536) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 774702701744422923) (lf 8191264187117543702566) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 10872832132) (lf 9150359763266782461976) (lf 10872832132) (lf 10872832132)) (node (lf 123708011454609) (lf 16643981366) (lf 123708011454609) (lf 123708011454609)) (node (lf 1663051) (lf 137999044706330) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 7010438369321756573716) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 94568469331996) (lf 1433745) (lf 1433745)) (node (lf 101166882275492) (lf 125358016593996) (lf 101166882275492) (lf 101166882275492)) (node (lf 14698569875) (lf 138000118448170) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 8781442895090918227990) (lf 3195139) (lf 3195139))) (node (node (lf 10256632915856673923078) (lf 7527109346167288709164) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 106114751766673) (lf 15301689444) (lf 106114751766673) (lf 106114751766673)) (node (lf 51683154083866) (lf 134704670769240) (lf 51683154083866) (lf 51683154083866)) (node (lf 3326251) (lf 101165808025632) (lf 3326251) (lf 3326251))) (node (node (lf 15944730714125) (lf 119858847760436) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126002723126591642) (lf 1103500665357533196) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 55531914428452) (lf 7969903241739952013320) (lf 55531914428452) (lf 55531914428452)) (node (lf 94565113888779) (lf 909828291610361904) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 10000375941) (lf 1080947480969265176) (lf 10000375941) (lf 10000375941)) (node (lf 15235063971) (lf 1008908577958264890) (lf 15235063971) (lf 15235063971)) (node (lf 1786059) (lf 1130514567882424352) (lf 1786059) (lf 1786059)) (node (lf 2056403) (lf 7453250299084138692628) (lf 2056403) (lf 2056403))) (node (node (lf 10134659219) (lf 10469425180) (lf 10134659219) (lf 10134659219)) (node (lf 102266259734699) (lf 1026937270118940756) (lf 102266259734699) (lf 102266259734699)) (node (lf 9002984002601856041108) (lf 1130522265537675312) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195149) (lf 6125039693076896153626) (lf 3195149) (lf 3195149))) (node (node (lf 48930482233353) (lf 981879283881033772) (lf 48930482233353) (lf 48930482233353)) (node (lf 12550824099) (lf 1130484879457419272) (lf 12550824099) (lf 12550824099)) (node (lf 15101305045) (lf 8781280757807751200776) (lf 15101305045) (lf 15101305045)) (node (lf 3342661) (lf 828753601907441700) (lf 3342661) (lf 3342661))) (node (node (lf 990879889489084556) (lf 9150666023434607001652) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 105565935485086) (lf 134702523645972) (lf 105565935485086) (lf 105565935485086)) (node (lf 66528037642341) (lf 7231790286609372577804) (lf 66528037642341) (lf 66528037642341)) (node (lf 105560230330379) (lf 999903583229689918) (lf 105560230330379) (lf 105560230330379)))) (node (node (node (lf 1253513) (lf 112160387203096) (lf 1253513) (lf 1253513)) (node (lf 12148056227) (lf 116561118134336) (lf 12148056227) (lf 12148056227)) (node (lf 990904631520952460) (lf 1130514568150859812) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66528373178456) (lf 7010456384819777716246) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 46732801187861) (lf 1008892085552283676) (lf 46732801187861) (lf 46732801187861)) (node (lf 130303739076749) (lf 123159932829786) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769429) (lf 16443179112) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326229) (lf 7231889373497756303386) (lf 3326229) (lf 3326229))) (node (node (lf 119309428072601) (lf 136350985551916) (lf 119309428072601) (lf 119309428072601)) (node (lf 30239992635415) (lf 1130507969201946632) (lf 30239992635415) (lf 30239992635415)) (node (lf 123160269373598) (lf 8781325793804024987656) (lf 123160269373598) (lf 123160269373598)) (node (lf 3162463) (lf 7453250308979743342630) (lf 3162463) (lf 3162463))) (node (node (lf 12819112095) (lf 981896874993221686) (lf 12819112095) (lf 12819112095)) (node (lf 141300197630113) (lf 1130493676490096662) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906676909) (lf 6272586616372495335436) (lf 15906676909) (lf 15906676909)) (node (lf 1026943867054456843) (lf 130854232637544) (lf 1026943867054456843) (lf 1026943867054456843))))) (node (node (node (node (lf 155655) (lf 8412417942723020161048) (lf 1071975465952804952) (lf 155655)) (node (lf 123705863954589) (lf 125351171489846) (lf 123705863954589) (lf 123705863954589)) (node (lf 14295801989) (lf 1103469879971020826) (lf 14295801989) (lf 14295801989)) (node (lf 62129454063665) (lf 7453340366678639755276) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112711552966797) (lf 1080947480969658392) (lf 112711552966797) (lf 112711552966797)) (node (lf 11678310562) (lf 8265096220299510841420) (lf 11678310562) (lf 11678310562)) (node (lf 1513271053890756684) (lf 1130525563401519142) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 2007261) (lf 828753600967917590) (lf 2007261) (lf 2007261))) (node (node (lf 117110136283269) (lf 9150395803058917769260) (lf 117110136283269) (lf 117110136283269)) (node (lf 167133284016172) (lf 1080987063388291168) (lf 167133284016172) (lf 167133284016172)) (node (lf 123709622493337) (lf 1130525565817438282) (lf 123709622493337) (lf 123709622493337)) (node (lf 3309861) (lf 828752502127362080) (lf 3309861) (lf 3309861))) (node (node (lf 120409073885339) (lf 9150503893848021368884) (lf 120409073885339) (lf 120409073885339)) (node (lf 32439015923739) (lf 1103472078054785036) (lf 32439015923739) (lf 32439015923739)) (node (lf 6913040483) (lf 7969732104954111623176) (lf 6913040483) (lf 6913040483)) (node (lf 10200743943) (lf 7969786166841337839658) (lf 10200743943) (lf 10200743943)))) (node (node (node (lf 2483101701) (lf 8412526029114077249560) (lf 2483101701) (lf 2483101701)) (node (lf 8265006124671624773776) (lf 8043699252721969889338) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 58829979623499) (lf 137999044902938) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 8781325800401094754324) (lf 811059) (lf 811059))) (node (node (lf 10805715085) (lf 8412526031313100505116) (lf 10805715085) (lf 10805715085)) (node (lf 101166882259080) (lf 1080976068272013388) (lf 101166882259080) (lf 101166882259080)) (node (lf 48933972254741) (lf 138000118644778) (lf 48933972254741) (lf 48933972254741)) (node (lf 3285391) (lf 7453340372176197894166) (lf 3285391) (lf 3285391))) (node (node (lf 10671546515) (lf 102266124582956) (lf 10671546515) (lf 10671546515)) (node (lf 16174817457) (lf 131948912394342) (lf 16174817457) (lf 16174817457)) (node (lf 122610379350171) (lf 138003608305758) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260721) (lf 7969849211738563002400) (lf 3260721) (lf 3260721))) (node (node (lf 17594132414476) (lf 8855446060660679245876) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738356244511) (lf 1130534357749841932) (lf 35738356244511) (lf 35738356244511)) (node (lf 1099008066820260004) (lf 1071931485487497224) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1080962874132037643) (lf 909823887121399856) (lf 1080962874132037643) (lf 1080962874132037643)))) (node (node (node (lf 13221666949) (lf 9150422813661565763608) (lf 13221666949) (lf 13221666949)) (node (lf 12013887651) (lf 1080966172667330618) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 1130525562998865952) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 7453340371076686266388) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 8043645193033766928412) (lf 10403111059) (lf 10403111059)) (node (lf 26941055131685) (lf 125358553464916) (lf 26941055131685) (lf 26941055131685)) (node (lf 1827033) (lf 138000521297968) (lf 1827033) (lf 1827033)) (node (lf 3326221) (lf 8781370839695903424538) (lf 3326221) (lf 3326221))) (node (node (lf 101715094462613) (lf 9150593961442522431532) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557179412) (lf 1103469878763061256) (lf 3557179412) (lf 3557179412)) (node (lf 14832803997) (lf 7453151213295266594824) (lf 14832803997) (lf 14832803997)) (node (lf 3293515) (lf 7453277329477995986980) (lf 3293515) (lf 3293515))) (node (node (lf 2214846491) (lf 918836583665713206) (lf 2214846491) (lf 2214846491)) (node (lf 4362584112) (lf 1103489670777962516) (lf 4362584112) (lf 4362584112)) (node (lf 61030076801099) (lf 8191020978444014092300) (lf 61030076801099) (lf 61030076801099)) (node (lf 13690830859) (lf 107764488208452) (lf 13690830859) (lf 13690830859)))) (node (node (node (lf 614411) (lf 8855392002071987912728) (lf 614411) (lf 614411)) (node (lf 125906229436579) (lf 1008911876493148224) (lf 125906229436579) (lf 125906229436579)) (node (lf 1062970472097415308) (lf 134701181108260) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 141303956299961) (lf 8781343815899115896854) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 83418980840614172431630340) (lf 1026906483793362972) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1062944631225090188) (lf 1080983764853375066) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1549304248956297300) (lf 1103492972131467326) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3277079) (lf 7231916395095520575514) (lf 3277079) (lf 3277079))) (node (node (lf 7969822190145161576584) (lf 98962892046388) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 531458844581576742) (lf 134699301863432) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 53332689952801) (lf 6493947543058389352456) (lf 53332689952801) (lf 53332689952801)) (node (lf 3318163) (lf 882806693175001126) (lf 3318163) (lf 3318163))) (node (node (lf 14966579355) (lf 1008922871206674486) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620231053472) (lf 1130500273559961622) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 62129856929895) (lf 7453205258689818394636) (lf 62129856929895) (lf 62129856929895)) (node (lf 15033171975) (lf 909831585313407038) (lf 15033171975) (lf 15033171975))))) (node (node (node (node (lf 286731) (lf 9150287705672744402968) (lf 286731) (lf 286731)) (node (lf 106113677893785) (lf 7114375222) (lf 106113677893785) (lf 106113677893785)) (node (lf 125907840311429) (lf 1130496975293464602) (lf 125907840311429) (lf 125907840311429)) (node (lf 132507192107185) (lf 909804097522712588) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 918828892453732493) (lf 1116976278525526040) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416589991) (lf 8855419052257054507084) (lf 12416589991) (lf 12416589991)) (node (lf 6107586627) (lf 1103478677137915946) (lf 6107586627) (lf 6107586627)) (node (lf 17249018081) (lf 8781397859094644441110) (lf 17249018081) (lf 17249018081))) (node (node (lf 7822230218758660702340) (lf 981879282806997036) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751783085) (lf 131956428636256) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711950553) (lf 134704670638160) (lf 16711950553) (lf 16711950553)) (node (lf 3260711) (lf 7453232291282698944544) (lf 3260711) (lf 3260711))) (node (node (lf 837756402579759250) (lf 8412670159695316156468) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 32438948806682) (lf 1130496974353940492) (lf 32438948806682) (lf 32438948806682)) (node (lf 7181459523) (lf 7453250292487068925960) (lf 7181459523) (lf 7181459523)) (node (lf 1116978477548142603) (lf 7453367404769078444074) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 4630618117) (lf 9150395792063801491480) (lf 4630618117) (lf 4630618117)) (node (lf 2617548835) (lf 954865382429720634) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 1130496975696117792) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056437) (lf 828750302298767380) (lf 2056437) (lf 2056437))) (node (node (lf 11879587985) (lf 98966515908636) (lf 11879587985) (lf 11879587985)) (node (lf 10994736873683535806474) (lf 136353133035596) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 48384216432660) (lf 1103486374122078256) (lf 48384216432660) (lf 48384216432660)) (node (lf 3350935) (lf 8781532967083465801750) (lf 3350935) (lf 3350935))) (node (node (lf 13745439023113) (lf 9150503889449974857772) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466419) (lf 16643981414) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675162) (lf 5460866824533992112136) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211583) (lf 7969903254934091546656) (lf 3211583) (lf 3211583))) (node (node (lf 88521223397517) (lf 8855464075059188760628) (lf 88521223397517) (lf 88521223397517)) (node (lf 1432179870104207390) (lf 1130491477332590612) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 61029942616163) (lf 5682263784414951669772) (lf 61029942616163) (lf 61029942616163)) (node (lf 112155286749191) (lf 8781560002974881234992) (lf 112155286749191) (lf 112155286749191)))) (node (node (node (lf 319495) (lf 8855301930079440338968) (lf 319495) (lf 319495)) (node (lf 29140078338083) (lf 12483117114) (lf 29140078338083) (lf 29140078338083)) (node (lf 42336164282380) (lf 1130494776941264932) (lf 42336164282380) (lf 42336164282380)) (node (lf 2007253) (lf 8191264177221939052564) (lf 2007253) (lf 2007253))) (node (node (lf 7748434236364146507923) (lf 8412670146501176623132) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26391299309604) (lf 14227914836) (lf 26391299309604) (lf 26391299309604)) (node (lf 1777815) (lf 138001461477438) (lf 1777815) (lf 1777815)) (node (lf 3260687) (lf 8781388854094412939290) (lf 3260687) (lf 3260687))) (node (node (lf 101715094462601) (lf 125355869110316) (lf 101715094462601) (lf 101715094462601)) (node (lf 101716973625493) (lf 1103473177297993736) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332690034719) (lf 6051207670890045292552) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244369) (lf 7453340379872779288612) (lf 3244369) (lf 3244369))) (node (node (lf 2080595991) (lf 1080966172666970166) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389105) (lf 1103500665894404116) (lf 106115691389105) (lf 106115691389105)) (node (lf 60480320979018) (lf 6124994649384040972300) (lf 60480320979018) (lf 60480320979018)) (node (lf 1080980466318344199) (lf 972888582535184458) (lf 1080980466318344199) (lf 1080980466318344199)))) (node (node (node (lf 9887797112474035109892) (lf 119856968712216) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12148056197) (lf 8855464081656258527296) (lf 12148056197) (lf 12148056197)) (node (lf 6375989323) (lf 1130496976098770982) (lf 6375989323) (lf 6375989323)) (node (lf 9445854497302812229816) (lf 7010483406417541988374) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 99516339626131) (lf 85769021341724) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 14630600794) (lf 12819243183) (lf 12819243183)) (node (lf 12691900407449987481624) (lf 1130522266477199422) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3195163) (lf 882806692369694746) (lf 3195163) (lf 3195163))) (node (node (lf 50031738724379) (lf 12080037940) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288703129) (lf 1130525561388253192) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332220182560) (lf 7969687068957837836296) (lf 53332220182560) (lf 53332220182560)) (node (lf 3342697) (lf 999900283486847014) (lf 3342697) (lf 3342697))) (node (node (lf 8191210140627843104918) (lf 1117009263874179126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1613893) (lf 1130507970141470742) (lf 1613893) (lf 1613893)) (node (lf 13503521126143666995278) (lf 7453232280287582666764) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 15301640199) (lf 972881980096708670) (lf 15301640199) (lf 15301640199))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822194189957278826520) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454621) (lf 136347495776310) (lf 123708011454621) (lf 123708011454621)) (node (lf 1613961) (lf 1103486372645683226) (lf 1613961) (lf 1613961)) (node (lf 132507124990128) (lf 6051207677487115059220) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 647175) (lf 136349643374616) (lf 647175) (lf 647175)) (node (lf 11879620745) (lf 123158993305676) (lf 11879620745) (lf 11879620745)) (node (lf 14698586323) (lf 1130511270018580522) (lf 14698586323) (lf 14698586323)) (node (lf 17248821441) (lf 8781415873493153955862) (lf 17248821441) (lf 17248821441))) (node (node (lf 30238650343447) (lf 1080958476085542956) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607919) (lf 1117018059967348836) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232909905947) (lf 16845176912) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195179) (lf 855785095008075808) (lf 3195179) (lf 3195179))) (node (node (lf 981886983952621714) (lf 9150539922645040398388) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 102816351084699) (lf 1130507969470382092) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731139264549) (lf 972878683709308936) (lf 57731139264549) (lf 57731139264549)) (node (lf 954857684640038923) (lf 909820590197129258) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 9463472261) (lf 1008889885857595416) (lf 9463472261) (lf 9463472261)) (node (lf 6644097059) (lf 8265123232001670463546) (lf 6644097059) (lf 6644097059)) (node (lf 14631403723) (lf 138001058627616) (lf 14631403723) (lf 14631403723)) (node (lf 2023651) (lf 720657311219318804) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 1026906483658768412) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 1008922871609426004) (lf 102815948431523) (lf 102815948431523)) (node (lf 119311307415701) (lf 1130514568956166192) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260681) (lf 909809595080851478) (lf 3260681) (lf 3260681))) (node (node (lf 48929945346057) (lf 954857686116761644) (lf 48929945346057) (lf 48929945346057)) (node (lf 3959840787) (lf 136355548954736) (lf 3959840787) (lf 3959840787)) (node (lf 15101305051) (lf 6272523563778688778248) (lf 15101305051) (lf 15101305051)) (node (lf 3178821) (lf 87967910199328) (lf 3178821) (lf 3178821))) (node (node (lf 121506840682637) (lf 1116991671688282164) (lf 121506840682637) (lf 121506840682637)) (node (lf 864796144299262110) (lf 1130494775867523092) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 65428391780391) (lf 6272559594774731063308) (lf 65428391780391) (lf 65428391780391)) (node (lf 12482723851) (lf 8781623053369664536624) (lf 12482723851) (lf 12482723851)))) (node (node (node (lf 145136138895364) (lf 8412634115505134338072) (lf 145136138895364) (lf 145136138895364)) (node (lf 10773132750418740527108) (lf 8265060184905422045248) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 130305886871693) (lf 1130500274499485732) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147447) (lf 5903651740395191353366) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004497941) (lf 9150539909450900865052) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390292645) (lf 9150666041026793046100) (lf 97318390292645) (lf 97318390292645)) (node (lf 1826967) (lf 16845832272) (lf 1826967) (lf 1826967)) (node (lf 3195157) (lf 7453232287984164061210) (lf 3195157) (lf 3195157))) (node (node (lf 101715094446217) (lf 1116987273641803820) (lf 101715094446217) (lf 101715094446217)) (node (lf 1098977826827436180) (lf 1130500272620437512) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1576312102422429726) (lf 7010438362724686807048) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3342675) (lf 8191264186018032074788) (lf 3342675) (lf 3342675))) (node (node (lf 6375596055) (lf 105559961894966) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744817) (lf 1103512760522489876) (lf 141300197744817) (lf 141300197744817)) (node (lf 16175177957) (lf 7453160222693544607756) (lf 16175177957) (lf 16175177957)) (node (lf 119853881704455) (lf 12348883024) (lf 119853881704455) (lf 119853881704455)))) (node (node (node (lf 86321394720901) (lf 9150593950447406153752) (lf 86321394720901) (lf 86321394720901)) (node (lf 125906229502117) (lf 1080969471202213952) (lf 125906229502117) (lf 125906229502117)) (node (lf 62127843434573) (lf 138001058676774) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056379) (lf 8781370837496880168982) (lf 2056379) (lf 2056379))) (node (node (lf 99516339658901) (lf 1080949679992946716) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 1026943867188707424) (lf 16040452267) (lf 16040452267)) (node (lf 14564368537) (lf 1103512763341062206) (lf 14564368537) (lf 14564368537)) (node (lf 3326235) (lf 7453340374375221149722) (lf 3326235) (lf 3326235))) (node (node (lf 85232590831888008332066826) (lf 102266661453876) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526425) (lf 1130534357481406472) (lf 12953526425) (lf 12953526425)) (node (lf 141302345441441) (lf 828750301493461000) (lf 141302345441441) (lf 141302345441441)) (node (lf 3342703) (lf 7969849215037097885734) (lf 3342703) (lf 3342703))) (node (node (lf 53328528777241) (lf 1080983764853276726) (lf 53328528777241) (lf 53328528777241)) (node (lf 11953868503918561476612) (lf 134700241387542) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16108085422) (lf 7969786150348663422988) (lf 16108085422) (lf 16108085422)) (node (lf 131948912394251) (lf 999910174259544138) (lf 131948912394251) (lf 131948912394251)))))) (node (node (node (node (node (lf 155653) (lf 16643981323) (lf 1071975465952673872) (lf 155653)) (node (lf 10625756967207516225564) (lf 123152416636982) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 15369609413) (lf 134700241584150) (lf 15369609413) (lf 15369609413)) (node (lf 62129856913489) (lf 101164465848332) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 95118293049477) (lf 9150611964845915668504) (lf 95118293049477) (lf 95118293049477)) (node (lf 1324114368157466630) (lf 9150666030031676768320) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1513271052884099148) (lf 137999850012710) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 2105581) (lf 7969732112650693017622) (lf 2105581) (lf 2105581))) (node (node (lf 99516339626117) (lf 136349911810076) (lf 99516339626117) (lf 99516339626117)) (node (lf 1450033) (lf 1080987063388258400) (lf 1450033) (lf 1450033)) (node (lf 1777817) (lf 1103512763743715396) (lf 1777817) (lf 1777817)) (node (lf 3326241) (lf 909811794104107034) (lf 3326241) (lf 3326241))) (node (node (lf 120407194837147) (lf 105565196386356) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576115755) (lf 1130488178260787212) (lf 34638576115755) (lf 34638576115755)) (node (lf 1153045214564909216) (lf 6272631650169745866760) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 864774695634010123) (lf 909818391173873702) (lf 864774695634010123) (lf 864774695634010123)))) (node (node (node (lf 1089541) (lf 94568200896536) (lf 1089541) (lf 1089541)) (node (lf 7084274890716363292816) (lf 8043645209526441345082) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 50033081294923) (lf 1130522264061280282) (lf 50033081294923) (lf 50033081294923)) (node (lf 974931) (lf 7453160227091591118868) (lf 974931) (lf 974931))) (node (node (lf 1433759) (lf 810733698457960476) (lf 1433759) (lf 1433759)) (node (lf 96768164659336) (lf 1080976068271980620) (lf 96768164659336) (lf 96768164659336)) (node (lf 1744981) (lf 1130522265135022122) (lf 1744981) (lf 1744981)) (node (lf 3219847) (lf 855785094336987158) (lf 3219847) (lf 3219847))) (node (node (lf 10256632915856606773254) (lf 8043618180232095678508) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 132504104607917) (lf 9150666049822886068324) (lf 132504104607917) (lf 132504104607917)) (node (lf 51683154018330) (lf 1103512765085892696) (lf 51683154018330) (lf 51683154018330)) (node (lf 3178801) (lf 7231979448788838760480) (lf 3178801) (lf 3178801))) (node (node (lf 18143888187405) (lf 8412724202890844700724) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227823600260169882) (lf 1130525561656688652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57181383196708) (lf 8191264170624869285896) (lf 57181383196708) (lf 57181383196708)) (node (lf 1080958476085461003) (lf 972878686393663536) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 11074117765) (lf 1116976278525100056) (lf 11074117765) (lf 11074117765)) (node (lf 11476983971) (lf 8855446063959214129210) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 134700912476192) (lf 1679437) (lf 1679437)) (node (lf 2056371) (lf 7453277320681902964756) (lf 2056371) (lf 2056371))) (node (node (lf 10403094675) (lf 7527109337371195686940) (lf 10403094675) (lf 10403094675)) (node (lf 102266125508770) (lf 1026937270387376212) (lf 102266125508770) (lf 102266125508770)) (node (lf 9003002017000365523092) (lf 1103503966308384816) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 7010483408616565243930) (lf 3244301) (lf 3244301))) (node (node (lf 396334361072533512) (lf 9150566939844758159404) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 12550824083) (lf 1103464381204840456) (lf 12550824083) (lf 12550824083)) (node (lf 15101305037) (lf 5534689829625983565832) (lf 15101305037) (lf 15101305037)) (node (lf 3162443) (lf 7453232293481722200100) (lf 3162443) (lf 3162443))) (node (node (lf 990878240020267148) (lf 131953475846196) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 105015844126878) (lf 138001058529300) (lf 105015844126878) (lf 105015844126878)) (node (lf 1621357445551800420) (lf 7453151215494289850380) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 1116998268757737483) (lf 104465953521726) (lf 1116998268757737483) (lf 1116998268757737483)))) (node (node (node (lf 106507) (lf 8412670144302153367576) (lf 106507) (lf 106507)) (node (lf 15369281699) (lf 8265123235300205346880) (lf 15369281699) (lf 15369281699)) (node (lf 1062962225558880396) (lf 134701180911652) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121139304) (lf 7231817313704694988822) (lf 8121139304) (lf 8121139304))) (node (node (lf 46732801122309) (lf 8855446047466539712540) (lf 46732801122309) (lf 46732801122309)) (node (lf 792728653582860428) (lf 1026940568653824090) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332287332377) (lf 134706147819630) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162391) (lf 7453250302382673575962) (lf 3162391) (lf 3162391))) (node (node (lf 119309428007049) (lf 918833285130797108) (lf 119309428007049) (lf 119309428007049)) (node (lf 34638307581975) (lf 1103489669972656136) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 6051225685288554807304) (lf 1843297) (lf 1843297)) (node (lf 3211615) (lf 828759099599880230) (lf 3211615) (lf 3211615))) (node (node (lf 14966595743) (lf 112157031759926) (lf 14966595743) (lf 14966595743)) (node (lf 869299194036617376) (lf 1130494776001740822) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15906480301) (lf 7453178237092054122508) (lf 15906480301) (lf 15906480301)) (node (lf 123152416636939) (lf 909831583702794302) (lf 123152416636939) (lf 123152416636939))))) (node (node (node (node (lf 286727) (lf 702645111598841880) (lf 286727) (lf 286727)) (node (lf 106113677910169) (lf 1080989262411497526) (lf 106113677910169) (lf 106113677910169)) (node (lf 15369543813) (lf 1130491477735243802) (lf 15369543813) (lf 15369543813)) (node (lf 62129789796400) (lf 909804095912099852) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 774704907479523460) (lf 1116976278525493272) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879637157) (lf 954875278034370636) (lf 11879637157) (lf 11879637157)) (node (lf 1728595) (lf 134701315325990) (lf 1728595) (lf 1728595)) (node (lf 1941725) (lf 7453232285785140805654) (lf 1941725) (lf 1941725))) (node (node (lf 6641530511650192507012) (lf 98967589650476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1369155863667154988) (lf 1117015860944126048) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 16711885013) (lf 134703731245130) (lf 16711885013) (lf 16711885013)) (node (lf 3162407) (lf 7453223284083444187168) (lf 3162407) (lf 3162407))) (node (node (lf 102815008776339) (lf 112162266251316) (lf 102815008776339) (lf 102815008776339)) (node (lf 34088820293674) (lf 1130493675819008012) (lf 34088820293674) (lf 34088820293674)) (node (lf 7181475939) (lf 828753600028393480) (lf 7181475939) (lf 7181475939)) (node (lf 810733698323546123) (lf 909828291207708714) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 4630585349) (lf 810731502655930392) (lf 4630585349) (lf 4630585349)) (node (lf 8265006124671624741008) (lf 9150503897146556252218) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 58829174300739) (lf 1130534358689366042) (lf 58829174300739) (lf 58829174300739)) (node (lf 679987) (lf 6272586620770541846548) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 810733701947621404) (lf 11879456909) (lf 11879456909)) (node (lf 1400875) (lf 13691076684) (lf 1400875) (lf 1400875)) (node (lf 48384216547396) (lf 1130534359763107882) (lf 48384216547396) (lf 48384216547396)) (node (lf 3293443) (lf 7969849206241004863510) (lf 3293443) (lf 3293443))) (node (node (lf 86871620378770) (lf 864785693569187884) (lf 86871620378770) (lf 86871620378770)) (node (lf 16174686353) (lf 136347495776358) (lf 16174686353) (lf 16174686353)) (node (lf 122610245066907) (lf 1130534363252768862) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309873) (lf 8191210140623480274976) (lf 3309873) (lf 3309873))) (node (node (lf 15944663597068) (lf 9150593965840568942644) (lf 15944663597068) (lf 15944663597068)) (node (lf 34638576148511) (lf 1103464382010146836) (lf 34638576148511) (lf 34638576148511)) (node (lf 1099004218327990436) (lf 972852293282758664) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 1116991671687872523) (lf 7969903263730184568880) (lf 1116991671687872523) (lf 1116991671687872523)))) (node (node (node (lf 13221798021) (lf 102264782405656) (lf 13221798021) (lf 13221798021)) (node (lf 15235113123) (lf 12483084346) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 134700912672800) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056518695862450) (lf 7969849205141493235732) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013723795) (lf 9150449837458353291292) (lf 12013723795) (lf 12013723795)) (node (lf 26941055131661) (lf 116555346919508) (lf 26941055131661) (lf 26941055131661)) (node (lf 16577716441) (lf 1103512762401538096) (lf 16577716441) (lf 16577716441)) (node (lf 3162383) (lf 6125057707475405668378) (lf 3162383) (lf 3162383))) (node (node (lf 119307280507029) (lf 123156845821996) (lf 119307280507029) (lf 119307280507029)) (node (lf 29140413874196) (lf 1130491476527284232) (lf 29140413874196) (lf 29140413874196)) (node (lf 14832738461) (lf 666607517010395144) (lf 14832738461) (lf 14832738461)) (node (lf 3342667) (lf 7969786163542802956324) (lf 3342667) (lf 3342667))) (node (node (lf 2214846487) (lf 981886979388424246) (lf 2214846487) (lf 2214846487)) (node (lf 4362584096) (lf 1103492969312894996) (lf 4362584096) (lf 4362584096)) (node (lf 61030076801067) (lf 666609717644263436) (lf 61030076801067) (lf 61030076801067)) (node (lf 1008922871206674439) (lf 999906881764573252) (lf 1008922871206674439) (lf 1008922871206674439)))) (node (node (node (lf 1155085) (lf 9150539907251877609496) (lf 1155085) (lf 1155085)) (node (lf 12148121765) (lf 9150593972437638709312) (lf 12148121765) (lf 12148121765)) (node (lf 5436465227) (lf 137999715991588) (lf 5436465227) (lf 5436465227)) (node (lf 141303956054201) (lf 6051252714582900473878) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 86321931657363) (lf 8855464061865049227292) (lf 86321931657363) (lf 86321931657363)) (node (lf 1062946280693858444) (lf 14630568026) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1549291054346960920) (lf 1130514569895690302) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3293463) (lf 7453277323980437848090) (lf 3293463) (lf 3293463))) (node (node (lf 7969822190145161560200) (lf 98963160481844) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 531458844581576726) (lf 137997836746760) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 53332287299617) (lf 7231817306008113594376) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342687) (lf 909828290939273254) (lf 3342687) (lf 3342687))) (node (node (lf 12819095703) (lf 116555078336566) (lf 12819095703) (lf 12819095703)) (node (lf 1153027619828400288) (lf 134702523662358) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 62129856929871) (lf 7453223273088327909388) (lf 62129856929871) (lf 62129856929871)) (node (lf 15033171979) (lf 972881979022901310) (lf 15033171979) (lf 15033171979))))) (node (node (node (node (lf 286739) (lf 85772107743256) (lf 286739) (lf 286739)) (node (lf 123705863938201) (lf 131948912361526) (lf 123705863938201) (lf 123705863938201)) (node (lf 125908377182341) (lf 1103478676064174106) (lf 125908377182341) (lf 125908377182341)) (node (lf 141303419363505) (lf 8781559983183671934988) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 918828892453707908) (lf 10201415704) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879637129) (lf 9150566957436944203852) (lf 11879637129) (lf 11879637129)) (node (lf 6107586579) (lf 1130500274902138922) (lf 6107586579) (lf 6107586579)) (node (lf 17249018049) (lf 6494019608349008805910) (lf 17249018049) (lf 17249018049))) (node (node (lf 7822230220957683957892) (lf 1008900880973873196) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030849709) (lf 136354475212896) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101272217) (lf 138003205521488) (lf 15101272217) (lf 15101272217)) (node (lf 3309863) (lf 7969741125347505913888) (lf 3309863) (lf 3309863))) (node (node (lf 981871590655615122) (lf 954862083894837300) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015911276715) (lf 1103478675124649996) (lf 105015911276715) (lf 105015911276715)) (node (lf 15369789603) (lf 7453277314084833198088) (lf 15369789603) (lf 15369789603)) (node (lf 10469212171) (lf 909820588586516522) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 2483200005) (lf 98966247473176) (lf 2483200005) (lf 2483200005)) (node (lf 2885984291) (lf 8855392020763685584954) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 1103478676466827296) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007251) (lf 7010483405318030360596) (lf 2007251) (lf 2007251))) (node (node (lf 792721505079361672) (lf 864776894657511452) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 10994736881380184383498) (lf 981901273845153876) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 119311307530389) (lf 1130507971886301232) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178761) (lf 909809593470238742) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346069) (lf 112161729380396) (lf 48929945346069) (lf 48929945346069)) (node (lf 3691421747) (lf 1117024657037197418) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029609626) (lf 5534653800828964536328) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244351) (lf 8191264183819008819232) (lf 3244351) (lf 3244351))) (node (node (lf 86322065875085) (lf 9150611980239078457396) (lf 86322065875085) (lf 86322065875085)) (node (lf 1432179320012849182) (lf 1103472078591655956) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 61029942616103) (lf 5903624713299868942348) (lf 61029942616103) (lf 61029942616103)) (node (lf 112155286749195) (lf 972874282441506864) (lf 112155286749195) (lf 112155286749195)))) (node (node (node (lf 1122313) (lf 9150449835259330035736) (lf 1122313) (lf 1122313)) (node (lf 55528894275619) (lf 9150666026733141884986) (lf 55528894275619) (lf 55528894275619)) (node (lf 43985633050636) (lf 1103475378200330276) (lf 43985633050636) (lf 43985633050636)) (node (lf 2007221) (lf 909808495569223700) (lf 2007221) (lf 2007221))) (node (node (lf 1220629) (lf 954848889755303964) (lf 1220629) (lf 1220629)) (node (lf 26391299309580) (lf 1080980466318524500) (lf 26391299309580) (lf 26391299309580)) (node (lf 1827027) (lf 134703731900490) (lf 1827027) (lf 1827027)) (node (lf 3293455) (lf 6272640667264605274138) (lf 3293455) (lf 3293455))) (node (node (lf 119309428007063) (lf 1116987273641771052) (lf 119309428007063) (lf 119309428007063)) (node (lf 1098979476296319140) (lf 1130494775062216712) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12913153249393756454942) (lf 6272568599774962565128) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260753) (lf 7969849213937586257956) (lf 3260753) (lf 3260753))) (node (node (lf 4228112411) (lf 1116994970222805046) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389089) (lf 1130525562193559572) (lf 106115691389089) (lf 106115691389089)) (node (lf 60480320978986) (lf 6272568601973985820684) (lf 60480320978986) (lf 60480320978986)) (node (lf 1080980466318344203) (lf 999910180299456586) (lf 1080980466318344203) (lf 1080980466318344203)))) (node (node (node (lf 9887797121270128132100) (lf 8412724187497681911832) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 15369412773) (lf 9150611986836148224064) (lf 15369412773) (lf 15369412773)) (node (lf 7449731147) (lf 1103478676869480486) (lf 7449731147) (lf 7449731147)) (node (lf 1121531563521802424) (lf 7453205264187376533526) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 117108525670547) (lf 1080949679992913948) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040468655) (lf 9150666044325327929434) (lf 16040468655) (lf 16040468655)) (node (lf 15101272277) (lf 1130525565012131902) (lf 15101272277) (lf 15101272277)) (node (lf 3244315) (lf 909828290133966874) (lf 3244315) (lf 3244315))) (node (node (lf 50031738740763) (lf 7084387492795500675124) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416622745) (lf 134699302060040) (lf 12416622745) (lf 12416622745)) (node (lf 123710025212065) (lf 8781343808202534502408) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244399) (lf 101166210678822) (lf 3244399) (lf 3244399))) (node (node (lf 1318945) (lf 14227767350) (lf 1318945) (lf 1318945)) (node (lf 46734412128323) (lf 1103489670912180246) (lf 46734412128323) (lf 46734412128323)) (node (lf 1648379043718676558) (lf 7453250294686092181516) (lf 1648379043718676558) (lf 1648379043718676558)) (node (lf 15301640203) (lf 8781623061066245931070) (lf 15301640203) (lf 15301640203))))) (node (node (node (node (lf 1204357) (lf 8043555118842196099096) (lf 1204357) (lf 1204357)) (node (lf 106113677861009) (lf 868406) (lf 106113677861009) (lf 106113677861009)) (node (lf 1777801) (lf 1130507970409906202) (lf 1777801) (lf 1777801)) (node (lf 1153054011731837104) (lf 6124994653782087483412) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 647199) (lf 8264916049926136627228) (lf 647199) (lf 647199)) (node (lf 12416491657) (lf 1026932872072429644) (lf 12416491657) (lf 12416491657)) (node (lf 14295916691) (lf 1103492970789290026) (lf 14295916691) (lf 14295916691)) (node (lf 1157561459784024256) (lf 828759098526138390) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 84022336846697872777953286) (lf 1116987273641377836) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953460909) (lf 15301656676) (lf 12953460909) (lf 12953460909)) (node (lf 52232909840411) (lf 134706147213392) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 882806692772347936) (lf 3244331) (lf 3244331))) (node (node (lf 1286173) (lf 116560312827956) (lf 1286173) (lf 1286173)) (node (lf 1126004372998078634) (lf 1130514566540247052) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 57731139018789) (lf 7453340364479616499720) (lf 57731139018789) (lf 57731139018789)) (node (lf 981879282806915079) (lf 8781559999676346351658) (lf 981879282806915079) (lf 981879282806915079)))) (node (node (node (lf 10000343173) (lf 1026904284635512856) (lf 10000343173) (lf 10000343173)) (node (lf 11208532131) (lf 981886980462428218) (lf 11208532131) (lf 11208532131)) (node (lf 1671371) (lf 1130507970812559392) (lf 1671371) (lf 1671371)) (node (lf 2023635) (lf 7453223277486374420500) (lf 2023635) (lf 2023635))) (node (node (lf 5570207763) (lf 85768752513052) (lf 5570207763) (lf 5570207763)) (node (lf 102816082649251) (lf 1008922871877861460) (lf 102816082649251) (lf 102816082649251)) (node (lf 121510330671253) (lf 134701986218032) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293449) (lf 8781559988681230073878) (lf 3293449) (lf 3293449))) (node (node (lf 18143619751945) (lf 8855392013067104190508) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550840499) (lf 1103458883646619656) (lf 12550840499) (lf 12550840499)) (node (lf 14832853205) (lf 6493884492663606050824) (lf 14832853205) (lf 14832853205)) (node (lf 3195205) (lf 972865487422292000) (lf 3195205) (lf 3195205))) (node (node (lf 121506572181645) (lf 12080431156) (lf 121506572181645) (lf 121506572181645)) (node (lf 105565935583406) (lf 1130496974890811412) (lf 105565935583406) (lf 105565935583406)) (node (lf 62129454243941) (lf 6493920523659648335884) (lf 62129454243941) (lf 62129454243941)) (node (lf 954868679756480523) (lf 909831590682116158) (lf 954868679756480523) (lf 954868679756480523)))) (node (node (node (lf 145137145552902) (lf 918817893713018904) (lf 145137145552902) (lf 145137145552902)) (node (lf 10773348923200854310916) (lf 9150503900445091135552) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 121509793800333) (lf 134702523777060) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798647) (lf 6125012669280108625942) (lf 7986798647) (lf 7986798647))) (node (node (lf 46731190542357) (lf 116558702215196) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318390292621) (lf 131955623329876) (lf 97318390292621) (lf 97318390292621)) (node (lf 16577716375) (lf 134704671424600) (lf 16577716375) (lf 16577716375)) (node (lf 3227925) (lf 747682205907861530) (lf 3227925) (lf 3227925))) (node (node (lf 119307280490633) (lf 11543593004) (lf 119307280490633) (lf 119307280490633)) (node (lf 1098979476296204436) (lf 134702523547656) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15101321435) (lf 7453160220494521352200) (lf 15101321435) (lf 15101321435)) (node (lf 3227993) (lf 909817291662245924) (lf 3227993) (lf 3227993))) (node (node (lf 6375858207) (lf 1080969471201902646) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744801) (lf 1130534358286712852) (lf 141300197744801) (lf 141300197744801)) (node (lf 16175177933) (lf 675616915288408076) (lf 16175177933) (lf 16175177933)) (node (lf 119853881704459) (lf 130854232637520) (lf 119853881704459) (lf 119853881704459)))) (node (node (node (lf 112709673787525) (lf 123155503644696) (lf 112709673787525) (lf 112709673787525)) (node (lf 125905692565637) (lf 12885737536) (lf 125905692565637) (lf 125905692565637)) (node (lf 62128917192783) (lf 1130507971215212582) (lf 62128917192783) (lf 62128917192783)) (node (lf 2105595) (lf 6125057705276382412822) (lf 2105595) (lf 2105595))) (node (node (lf 117108525703317) (lf 1116978477548781596) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 8855464099248444571744) (lf 12819226791) (lf 12819226791)) (node (lf 1843417) (lf 1130534361105285182) (lf 1843417) (lf 1843417)) (node (lf 3178785) (lf 7453367395972985421850) (lf 3178785) (lf 3178785))) (node (node (lf 85232590957989897477251082) (lf 8412580087702768582708) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711688377) (lf 1103463281961631756) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564942040) (lf 7010483398720960593928) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3252619) (lf 7453367402570055188518) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293661) (lf 1117012562409111606) (lf 53330676293661) (lf 53330676293661)) (node (lf 11953940561512599404548) (lf 137998776270870) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16108085422) (lf 855785093665898508) (lf 16108085422) (lf 16108085422)) (node (lf 868363) (lf 8191327257303536304202) (lf 868363) (lf 868363)))))) (node (node (node (node (node (lf 286725) (lf 7822122132363240767512) (lf 122052770775120) (lf 286725)) (node (lf 10625756967207516225560) (lf 1080987063388209206) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 13758931077) (lf 137998776467478) (lf 13758931077) (lf 13758931077)) (node (lf 62129856913457) (lf 1071957875780075532) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112710479093893) (lf 125354526933016) (lf 112710479093893) (lf 112710479093893)) (node (lf 1324114369164140550) (lf 131954281152576) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12396716473473078771788) (lf 1103500667102363686) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2105565) (lf 6272640665065582018582) (lf 2105565) (lf 2105565))) (node (node (lf 117108525670533) (lf 7822230229749414133804) (lf 117108525670533) (lf 117108525670533)) (node (lf 62126769446957) (lf 1117015860944093280) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711884953) (lf 138002265931850) (lf 16711884953) (lf 16711884953)) (node (lf 3195173) (lf 8781559990880253329434) (lf 3195173) (lf 3195173))) (node (node (lf 102814874558611) (lf 8265060178308352278580) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576115739) (lf 1103469879031496716) (lf 34638576115739) (lf 34638576115739)) (node (lf 1153045214430691488) (lf 6493992579054663139336) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 1008889885857349643) (lf 8781559997477323096102) (lf 1008889885857349643) (lf 1008889885857349643)))) (node (node (node (lf 872488965) (lf 7527082313574408159256) (lf 872488965) (lf 872488965)) (node (lf 8264866511433774596240) (lf 864793390150582330) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 50032947060803) (lf 1130525562596212762) (lf 50032947060803) (lf 50032947060803)) (node (lf 974899) (lf 675621313334919188) (lf 974899) (lf 974899))) (node (node (lf 11678236816) (lf 7084360458003596869660) (lf 11678236816) (lf 11678236816)) (node (lf 101166211170440) (lf 1117004865827815500) (lf 101166211170440) (lf 101166211170440)) (node (lf 48933972369429) (lf 1130525563669954602) (lf 48933972369429) (lf 48933972369429)) (node (lf 3252619) (lf 909828289865531414) (lf 3252619) (lf 3252619))) (node (node (lf 10268893331) (lf 837764095804915756) (lf 10268893331) (lf 10268893331)) (node (lf 132503030833297) (lf 131956697071716) (lf 132503030833297) (lf 132503030833297)) (node (lf 50033282596890) (lf 1130534362850115672) (lf 50033282596890) (lf 50033282596890)) (node (lf 3211569) (lf 7453340377673756033056) (lf 3211569) (lf 3211569))) (node (node (lf 144131132739452940) (lf 1008905279423381556) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 1564735) (lf 134699570495500) (lf 1564735) (lf 1564735)) (node (lf 130307497435301) (lf 909801898499457032) (lf 130307497435301) (lf 130307497435301)) (node (lf 11543085067) (lf 1071957878195994672) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 13221601413) (lf 10200989720) (lf 13221601413) (lf 13221601413)) (node (lf 12013854883) (lf 123157785346106) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 1103500666699710496) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859795) (lf 855785094202769428) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 8043618171436002656284) (lf 12013707411) (lf 12013707411)) (node (lf 102266259726498) (lf 8855464092651374805076) (lf 102266259726498) (lf 102266259726498)) (node (lf 9003002018649834291348) (lf 1130525564072607792) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260685) (lf 7453205266386399789082) (lf 3260685) (lf 3260685))) (node (node (lf 88520954929301) (lf 119858310889516) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482805) (lf 1130485978969063432) (lf 1482805) (lf 1482805)) (node (lf 15101304989) (lf 5682263782215928414216) (lf 15101304989) (lf 15101304989)) (node (lf 3195211) (lf 7453250307880231714852) (lf 3195211) (lf 3195211))) (node (node (lf 990879889489035404) (lf 136351522422836) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1581121) (lf 1103486372243030036) (lf 1581121) (lf 1581121)) (node (lf 1621361844068098150) (lf 666609716033650700) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 12885426187) (lf 1071961177267748926) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 221195) (lf 954846690732048408) (lf 221195) (lf 221195)) (node (lf 99517413499043) (lf 9150566950839874437184) (lf 99517413499043) (lf 99517413499043)) (node (lf 1062970472097464460) (lf 1103500666968145956) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8121139288) (lf 7453178242589612261398) (lf 8121139288) (lf 8121139288))) (node (node (lf 83417800140907063963435012) (lf 9150593952646429409308) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1062946280693907620) (lf 8855464095949909688410) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526426865689) (lf 138004682702958) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211543) (lf 765696604417376282) (lf 3211543) (lf 3211543))) (node (node (lf 7969714099905612644488) (lf 981883680853508148) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 65425170161703) (lf 1103492968507588616) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332690018385) (lf 6125012661583527231496) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244383) (lf 7453277330577507614758) (lf 3244383) (lf 3244383))) (node (node (lf 10671579287) (lf 1117004865827602486) (lf 10671579287) (lf 10671579287)) (node (lf 1153027620231119024) (lf 1130496975025029142) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1080994217999302828) (lf 8781343810401557757964) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1080987063388209163) (lf 7969903271426765963326) (lf 1080987063388209163) (lf 1080987063388209163))))) (node (node (node (node (lf 548871) (lf 702645111867277336) (lf 548871) (lf 548871)) (node (lf 123708011454623) (lf 1117018059967332406) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377247941) (lf 1130493676758532122) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129789599792) (lf 7969903243938975268876) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 918820095555379332) (lf 10201382936) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416508069) (lf 8855392030659290234956) (lf 12416508069) (lf 12416508069)) (node (lf 6107603027) (lf 137999850209318) (lf 6107603027) (lf 6107603027)) (node (lf 1153058959936815324) (lf 747680006884605974) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 7822122132367603810436) (lf 918828887084285996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 167133284139057) (lf 15033253984) (lf 167133284139057) (lf 167133284139057)) (node (lf 14564368537) (lf 138002266128458) (lf 14564368537) (lf 14564368537)) (node (lf 3211559) (lf 7969732118148251156512) (lf 3211559) (lf 3211559))) (node (node (lf 120409073901723) (lf 8043735278220454035508) (lf 120409073901723) (lf 120409073901723)) (node (lf 34088820293658) (lf 1130494775330652172) (lf 34088820293658) (lf 34088820293658)) (node (lf 7181492323) (lf 7453232278088559411208) (lf 7181492323) (lf 7181492323)) (node (lf 864776894657298443) (lf 1071957877793341482) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 1409392645) (lf 810731502924365848) (lf 1409392645) (lf 1409392645)) (node (lf 8265006124671490523280) (lf 112162668904506) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 58829979639883) (lf 1130493677161185312) (lf 58829979639883) (lf 58829979639883)) (node (lf 64877763379250) (lf 6493947549655459119124) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 10805715081) (lf 8855247889082935050268) (lf 10805715081) (lf 10805715081)) (node (lf 58827831877675) (lf 9150666036628746534988) (lf 58827831877675) (lf 58827831877675)) (node (lf 48384216547348) (lf 134702523875376) (lf 48384216547348) (lf 48384216547348)) (node (lf 3318163) (lf 7453367393773962166294) (lf 3318163) (lf 3318163))) (node (node (lf 1253401) (lf 9150449846254446313516) (lf 1253401) (lf 1253401)) (node (lf 132504104607889) (lf 868454) (lf 132504104607889) (lf 132504104607889)) (node (lf 122610245001371) (lf 134706147213416) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326257) (lf 7453367399271520305184) (lf 3326257) (lf 3326257))) (node (node (lf 17594132365324) (lf 123157382692916) (lf 17594132365324) (lf 17594132365324)) (node (lf 11732417495893935570974) (lf 1130485979774369812) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 9003074083391570215076) (lf 8781623031379431981064) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 12080021515) (lf 8191264192615101841456) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 73735) (lf 8412580072309605793816) (lf 73735) (lf 73735)) (node (lf 8338730055520019054755) (lf 1080966172667363386) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 43985633099844) (lf 137999447556128) (lf 43985633099844) (lf 43985633099844)) (node (lf 2040053) (lf 909808493958610964) (lf 2040053) (lf 2040053))) (node (node (lf 14161207443) (lf 105563585773596) (lf 14161207443) (lf 14161207443)) (node (lf 24741897609229) (lf 1080980466318491732) (lf 24741897609229) (lf 24741897609229)) (node (lf 14967054487) (lf 1130534360165761072) (lf 14967054487) (lf 14967054487)) (node (lf 3211535) (lf 7453223280784909303834) (lf 3211535) (lf 3211535))) (node (node (lf 88520954929289) (lf 1026915280154820652) (lf 88520954929289) (lf 88520954929289)) (node (lf 3557064724) (lf 1103472077786349576) (lf 3557064724) (lf 3557064724)) (node (lf 1826911) (lf 8781316786604770230280) (lf 1826911) (lf 1826911)) (node (lf 3178833) (lf 855785095276511268) (lf 3178833) (lf 3178833))) (node (node (lf 4228128799) (lf 1008908577555300406) (lf 4228128799) (lf 4228128799)) (node (lf 35738289045536) (lf 1130514567077117972) (lf 35738289045536) (lf 35738289045536)) (node (lf 61030076604459) (lf 8781316788803793485836) (lf 61030076604459) (lf 61030076604459)) (node (lf 1008922871206674443) (lf 107764488405060) (lf 1008922871206674443) (lf 1008922871206674443)))) (node (node (node (lf 42334217805837) (lf 116558433779736) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611185285) (lf 123158187999296) (lf 11611185285) (lf 11611185285)) (node (lf 6376005711) (lf 1103512761596231716) (lf 6376005711) (lf 6376005711)) (node (lf 1153058410315284696) (lf 6125039690877872898070) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 99516071190675) (lf 9150611967044938924060) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702699) (lf 1080983764853407834) (lf 11879702699) (lf 11879702699)) (node (lf 1549304248486494232) (lf 138001460625470) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 3326231) (lf 792718202181648410) (lf 3326231) (lf 3326231))) (node (node (lf 1269787) (lf 1080962874132054068) (lf 1269787) (lf 1269787)) (node (lf 531454995955236886) (lf 1103500665089097736) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 53332622901280) (lf 7453178234893030866952) (lf 53332622901280) (lf 53332622901280)) (node (lf 3228009) (lf 101166210482214) (lf 3228009) (lf 3228009))) (node (node (lf 14966579351) (lf 116555346772022) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 138001058545686) (lf 5033730115) (lf 5033730115)) (node (lf 62129856897103) (lf 7969732107153134878732) (lf 62129856897103) (lf 62129856897103)) (node (lf 125351439925259) (lf 999903577189777470) (lf 125351439925259) (lf 125351439925259))))) (node (node (node (node (lf 548883) (lf 6641602569237720039448) (lf 548883) (lf 548883)) (node (lf 106113677893777) (lf 136347495743542) (lf 106113677893777) (lf 106113677893777)) (node (lf 1026937276964839556) (lf 1130500273828397082) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 140753663541484) (lf 76972793921548) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 253963) (lf 9150666008041444212760) (lf 253963) (lf 253963)) (node (lf 12416508041) (lf 119860458373196) (lf 12416508041) (lf 12416508041)) (node (lf 12470404363979179180050) (lf 138001058709546) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 17248952545) (lf 7453250300183650320406) (lf 17248952545) (lf 17248952545))) (node (node (lf 7822230220957885309060) (lf 94564845535276) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953460911) (lf 125351439941732) (lf 12953460911) (lf 12953460911)) (node (lf 136904298930329) (lf 138003608223824) (lf 136904298930329) (lf 136904298930329)) (node (lf 3326247) (lf 7453250305681208459296) (lf 3326247) (lf 3326247))) (node (node (lf 981886983952629915) (lf 954862084163272756) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015911276699) (lf 1130500272888872972) (lf 105015911276699) (lf 105015911276699)) (node (lf 15302680738) (lf 855785093397463048) (lf 15302680738) (lf 15302680738)) (node (lf 810742494416699403) (lf 7969903260431649685546) (lf 810742494416699403) (lf 810742494416699403)))) (node (node (node (lf 4630683653) (lf 864774695634255896) (lf 4630683653) (lf 4630683653)) (node (lf 2886000675) (lf 9150539925943575281722) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 1130500274231050272) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007219) (lf 7453205263087864905748) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 918820090991263772) (lf 1204243) (lf 1204243)) (node (lf 10994736881380117200906) (lf 119860995244116) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 117112149942421) (lf 1103489672657010736) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211529) (lf 7969903249436533407766) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768329) (lf 8265096202707324796972) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959857203) (lf 16107044970) (lf 3959857203) (lf 3959857203)) (node (lf 9224362949183415074970) (lf 5682227753418909384712) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277119) (lf 909815092638990368) (lf 3277119) (lf 3277119))) (node (node (lf 88521223348365) (lf 125356405981236) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405487) (lf 1130493676355878932) (lf 106115691405487) (lf 106115691405487)) (node (lf 65427989127207) (lf 6051198665889813790732) (lf 65427989127207) (lf 65427989127207)) (node (lf 123151745204235) (lf 96764003221552) (lf 123151745204235) (lf 123151745204235)))) (node (node (node (lf 1188963496369373188) (lf 105563317338136) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 29140078338053) (lf 131953878499386) (lf 29140078338053) (lf 29140078338053)) (node (lf 112713566560397) (lf 1130496975964553252) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023543) (lf 8781559987581718446100) (lf 2023543) (lf 2023543))) (node (node (lf 29139004465171) (lf 954848890023739420) (lf 29139004465171) (lf 29139004465171)) (node (lf 24741830492172) (lf 1117009263874359380) (lf 24741830492172) (lf 24741830492172)) (node (lf 14967005335) (lf 138002266783818) (lf 14967005335) (lf 14967005335)) (node (lf 3326223) (lf 6494001596149522546714) (lf 3326223) (lf 3326223))) (node (node (lf 88520954912905) (lf 11543560236) (lf 88520954912905) (lf 88520954912905)) (node (lf 1098979476296319124) (lf 1130496974085505032) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12913153249393756454942) (lf 6493929528659879837704) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293521) (lf 909817290051633188) (lf 3293521) (lf 3293521))) (node (node (lf 6375596059) (lf 12482723894) (lf 6375596059) (lf 6375596059)) (node (lf 141300197744825) (lf 134700107366420) (lf 141300197744825) (lf 141300197744825)) (node (lf 60480320782378) (lf 6493929530858903093260) (lf 60480320782378) (lf 60480320782378)) (node (lf 1117009263874179083) (lf 111063023288394) (lf 1117009263874179083) (lf 1117009263874179083)))) (node (node (node (lf 9887797121271134789642) (lf 1008889886260592664) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 15369281669) (lf 125357211287616) (lf 15369281669) (lf 15369281669)) (node (lf 7449862223) (lf 1130500274633703462) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410180837560) (lf 8191075027137100775446) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 117110136283283) (lf 1116978477548748828) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 131956025983066) (lf 11745452199) (lf 11745452199)) (node (lf 1777877) (lf 134702925938750) (lf 1777877) (lf 1777877)) (node (lf 3277083) (lf 101165405372442) (lf 3277083) (lf 3277083))) (node (node (lf 50031738707987) (lf 837768493851426868) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622837) (lf 137997836943368) (lf 16711622837) (lf 16711622837)) (node (lf 123710025179297) (lf 6051252706886319079432) (lf 123710025179297) (lf 123710025179297)) (node (lf 3285391) (lf 1071957877524906022) (lf 3285391) (lf 3285391))) (node (node (lf 53330676293663) (lf 1026940568519524406) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042021443) (lf 1103492969447112726) (lf 55531042021443) (lf 55531042021443)) (node (lf 1966319) (lf 7969759128750899150860) (lf 1966319) (lf 1966319)) (node (lf 835595) (lf 1071961172301643838) (lf 835595) (lf 835595))))) (node (node (node (node (lf 1335429) (lf 8264916047727113371672) (lf 1335429) (lf 1335429)) (node (lf 123705863905425) (lf 1117024657037197366) (lf 123705863905425) (lf 123705863905425)) (node (lf 14564237449) (lf 1103492969715548186) (lf 14564237449) (lf 14564237449)) (node (lf 140753663541424) (lf 6272568606372032331796) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1216014782356865030) (lf 774704904928591900) (lf 1216014782356865030) (lf 1216014782356865030)) (node (lf 12416589961) (lf 8855464088253328293964) (lf 12416589961) (lf 12416589961)) (node (lf 1794259) (lf 1130514568553513002) (lf 1794259) (lf 1794259)) (node (lf 3162371) (lf 7453277321781414592534) (lf 3162371) (lf 3162371))) (node (node (lf 10256524826167014998022) (lf 11543167020) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11879686289) (lf 1080989262411546724) (lf 11879686289) (lf 11879686289)) (node (lf 50033349713947) (lf 138004682096720) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260715) (lf 909828290536620064) (lf 3260715) (lf 3260715))) (node (node (lf 18143888236565) (lf 8265123228703135580212) (lf 18143888236565) (lf 18143888236565)) (node (lf 1126004372998078618) (lf 134699570298892) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 57181383442500) (lf 7969849198544423469064) (lf 57181383442500) (lf 57181383442500)) (node (lf 981879282806915083) (lf 93465468338218) (lf 981879282806915083) (lf 981879282806915083)))) (node (node (node (lf 11074084997) (lf 83569729257496) (lf 11074084997) (lf 11074084997)) (node (lf 11476967587) (lf 9150566947541339553850) (lf 11476967587) (lf 11476967587)) (node (lf 14631403723) (lf 1103489671583268896) (lf 14631403723) (lf 14631403723)) (node (lf 2023603) (lf 828753600833699860) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 1080949679992520732) (lf 1812127763) (lf 1812127763)) (node (lf 837765199746654370) (lf 8855446078252865290324) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 9003002018649834406084) (lf 138000521101360) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326217) (lf 972859989864153110) (lf 3326217) (lf 3326217))) (node (node (lf 48930482233365) (lf 9150539918246993887276) (lf 48930482233365) (lf 48930482233365)) (node (lf 12148170915) (lf 1130480481410842632) (lf 12148170915) (lf 12148170915)) (node (lf 14832853197) (lf 7453115184498247565320) (lf 14832853197) (lf 14832853197)) (node (lf 3227973) (lf 8781623044573571514400) (lf 3227973) (lf 3227973))) (node (node (lf 720662262378037388) (lf 1116991671688314932) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105565935583390) (lf 1103478675661520916) (lf 105565935583390) (lf 105565935583390)) (node (lf 66527500755045) (lf 828743704692031500) (lf 66527500755045) (lf 66527500755045)) (node (lf 1026926274868150283) (lf 104465953325118) (lf 1026926274868150283) (lf 1026926274868150283)))) (node (node (node (lf 1122437) (lf 8855355973274968883224) (lf 1122437) (lf 1122437)) (node (lf 10773348927598900822020) (lf 954868680964603968) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886822541) (lf 138001058660388) (lf 130305886822541) (lf 130305886822541)) (node (lf 2040055) (lf 6272586621870053474326) (lf 2040055) (lf 2040055))) (node (node (lf 46732801155093) (lf 119857237147676) (lf 46732801155093) (lf 46732801155093)) (node (lf 95119232770189) (lf 136353669906516) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108007568621060246) (lf 134705074077790) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3277077) (lf 8781397861293667696666) (lf 3277077) (lf 3277077))) (node (node (lf 119309428007061) (lf 9150666019036560490540) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638307680295) (lf 138001058430984) (lf 34638307680295) (lf 34638307680295)) (node (lf 123710025195679) (lf 675614716265152520) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277145) (lf 8781559996377811468324) (lf 3277145) (lf 3277145))) (node (node (lf 10805829787) (lf 1116998268757737526) (lf 10805829787) (lf 10805829787)) (node (lf 106115288670369) (lf 1130488178931875862) (lf 106115288670369) (lf 106115288670369)) (node (lf 16175177901) (lf 8781325796003048243212) (lf 16175177901) (lf 16175177901)) (node (lf 1117012562409111563) (lf 118759604682840) (lf 1117012562409111563) (lf 1117012562409111563)))) (node (node (node (lf 95118293082253) (lf 1026904284770107416) (lf 95118293082253) (lf 95118293082253)) (node (lf 125906229436549) (lf 1080969471202246720) (lf 125906229436549) (lf 125906229436549)) (node (lf 62128917192781) (lf 1103492970520854566) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056429) (lf 6272631657866327261206) (lf 2056429) (lf 2056429))) (node (node (lf 99516071190661) (lf 10469851164) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040452263) (lf 9150612004428334268512) (lf 16040452263) (lf 16040452263)) (node (lf 16711950553) (lf 1130514570298343492) (lf 16711950553) (lf 16711950553)) (node (lf 3211553) (lf 909811792493494298) (lf 3211553) (lf 3211553))) (node (node (lf 85232590957988797898440714) (lf 864790091347263540) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711622809) (lf 1130484879725854732) (lf 16711622809) (lf 16711622809)) (node (lf 1013431976714764448) (lf 7453205256490795139080) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3187075) (lf 909818389563260966) (lf 3187075) (lf 3187075))) (node (node (lf 53330676293657) (lf 14630469686) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953940565910645915652) (lf 1103500666028621846) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16108085422) (lf 882806691430170636) (lf 16108085422) (lf 16108085422)) (node (lf 16107044871) (lf 972888577166475338) (lf 16107044871) (lf 16107044871)))))) (node (node (node (node (node (lf 548869) (lf 8264843990133075312664) (lf 999917871512141912) (lf 548869)) (node (lf 88521357631641) (lf 15033172022) (lf 88521357631641) (lf 88521357631641)) (node (lf 15369674949) (lf 1130534358420930582) (lf 15369674949) (lf 15369674949)) (node (lf 62129856716849) (lf 7231979437793722482700) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112711552835717) (lf 83569998086168) (lf 112711552835717) (lf 112711552835717)) (node (lf 10847144912192639614982) (lf 136352327729216) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1513271053890756686) (lf 1130522264866586662) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2007277) (lf 6494001593950499291158) (lf 2007277) (lf 2007277))) (node (node (lf 117110136348821) (lf 8043591158634331406380) (lf 117110136348821) (lf 117110136348821)) (node (lf 167130062790700) (lf 15033221216) (lf 167130062790700) (lf 167130062790700)) (node (lf 15101272277) (lf 1130522267282505802) (lf 15101272277) (lf 15101272277)) (node (lf 3227941) (lf 1071941381092147226) (lf 3227941) (lf 3227941))) (node (node (lf 120407060603027) (lf 918833286875807796) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576050203) (lf 1130491476795719692) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 7453223270889304653832) (lf 1859683) (lf 1859683)) (node (lf 1116976278524854283) (lf 7453277332776530870314) (lf 1116976278524854283) (lf 1116976278524854283)))) (node (node (node (lf 1409359877) (lf 8043591147639215128600) (lf 1409359877) (lf 1409359877)) (node (lf 8265006124671624773784) (lf 105565599039546) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 58829040083011) (lf 134700510019610) (lf 58829040083011) (lf 58829040083011)) (node (lf 811091) (lf 675621314945531924) (lf 811091) (lf 811091))) (node (node (lf 9731940489) (lf 8264952078723155656732) (lf 9731940489) (lf 9731940489)) (node (lf 101166882275464) (lf 13691043916) (lf 101166882275464) (lf 101166882275464)) (node (lf 46734814781461) (lf 134701583761450) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260675) (lf 972878684648833046) (lf 3260675) (lf 3260675))) (node (node (lf 10671562903) (lf 9150422824656682041388) (lf 10671562903) (lf 10671562903)) (node (lf 12953460881) (lf 136354743648356) (lf 12953460881) (lf 12953460881)) (node (lf 122610379350219) (lf 134705073422430) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244337) (lf 855771895499833376) (lf 3244337) (lf 3244337))) (node (node (lf 17594132414484) (lf 1008905279691817012) (lf 17594132414484) (lf 17594132414484)) (node (lf 35738356244535) (lf 137998105378828) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099008066820260036) (lf 8781559980984648679432) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 864790088797028363) (lf 7453340386469849055280) (lf 864790088797028363) (lf 864790088797028363)))) (node (node (node (lf 11074183301) (lf 837753100688637976) (lf 11074183301) (lf 11074183301)) (node (lf 15235080355) (lf 125356808634426) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 1103503965234642976) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 909828289731313684) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 102265050841116) (lf 14161191059) (lf 14161191059)) (node (lf 1417261) (lf 9150611997831264501844) (lf 1417261) (lf 1417261)) (node (lf 1777875) (lf 134701986414640) (lf 1777875) (lf 1777875)) (node (lf 3293453) (lf 8191075029336124031002) (lf 3293453) (lf 3293453))) (node (node (lf 84122774184073) (lf 1008900881645305900) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557179428) (lf 1130488177992351752) (lf 3557179428) (lf 3557179428)) (node (lf 14832804045) (lf 7010429355525432049672) (lf 14832804045) (lf 14832804045)) (node (lf 3260747) (lf 7969759141945038684196) (lf 3260747) (lf 3260747))) (node (node (lf 1302559) (lf 864793387331960886) (lf 1302559) (lf 1302559)) (node (lf 35738356162593) (lf 1130507970007253012) (lf 35738356162593) (lf 35738356162593)) (node (lf 1621361844068098148) (lf 7969660049559096819724) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 112157300195339) (lf 909834889216999492) (lf 112157300195339) (lf 112157300195339)))) (node (node (node (lf 352267) (lf 954846691000483864) (lf 352267) (lf 352267)) (node (lf 125905692565667) (lf 119859653066816) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707854107422429315212) (lf 1130525563267301412) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121024600) (lf 693636812966674454) (lf 8121024600) (lf 8121024600))) (node (node (lf 83418980732527781374738436) (lf 123155772080156) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1062946280693907596) (lf 125358956118106) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526963769369) (lf 1130511271360757822) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227927) (lf 7969759136447480545306) (lf 3227927) (lf 3227927))) (node (node (lf 7969822186296669536392) (lf 1008905279020384308) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 65425170161687) (lf 1130514566271811592) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332690018337) (lf 6272586614173472079880) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277151) (lf 855785095410728998) (lf 3277151) (lf 3277151))) (node (node (lf 12819095707) (lf 13690830902) (lf 12819095707) (lf 12819095707)) (node (lf 1153027620231119008) (lf 1103478675795738646) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1957999) (lf 828750301761896460) (lf 1957999) (lf 1957999)) (node (lf 1117015860944044043) (lf 8191264200311683235902) (lf 1117015860944044043) (lf 1117015860944044043))))) (node (node (node (node (lf 155659) (lf 8855139800492854706200) (lf 155659) (lf 155659)) (node (lf 88521223381137) (lf 15301640246) (lf 88521223381137) (lf 88521223381137)) (node (lf 117111747289221) (lf 1130494776270176282) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129386946608) (lf 8191264172823892541452) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 918828891648401540) (lf 1080947480969691160) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11208532105) (lf 116561923440716) (lf 11208532105) (lf 11208532105)) (node (lf 5704933443) (lf 1130534359494672422) (lf 5704933443) (lf 5704933443)) (node (lf 17249018097) (lf 747680008495218710) (lf 17249018097) (lf 17249018097))) (node (node (lf 7822230220957885309074) (lf 954857684640120876) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11879702701) (lf 9150666047623862812768) (lf 11879702701) (lf 11879702701)) (node (lf 136903762026649) (lf 1130534361910591562) (lf 136903762026649) (lf 136903762026649)) (node (lf 3227943) (lf 828753601639006240) (lf 3227943) (lf 3227943))) (node (node (lf 120409073868947) (lf 8265096207105371308084) (lf 120409073868947) (lf 120409073868947)) (node (lf 34088820228122) (lf 1103475376589717516) (lf 34088820228122) (lf 34088820228122)) (node (lf 6913024067) (lf 6494019600652427411464) (lf 6913024067) (lf 6913024067)) (node (lf 85769020735499) (lf 7453340383171314171946) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 2483134469) (lf 8855247886883911794712) (lf 2483134469) (lf 2483134469)) (node (lf 1335331) (lf 8412670162993851039802) (lf 1335331) (lf 1335331)) (node (lf 58829979607107) (lf 1130494776672829472) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023669) (lf 7453178241490100633620) (lf 2023669) (lf 2023669))) (node (node (lf 11879456905) (lf 9150395794262824747036) (lf 11879456905) (lf 11879456905)) (node (lf 10994520700901422022666) (lf 131955086458956) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 46734747664404) (lf 138001058758704) (lf 46734747664404) (lf 46734747664404)) (node (lf 3326211) (lf 882787995705966614) (lf 3326211) (lf 3326211))) (node (node (lf 18143619768341) (lf 105564659515436) (lf 18143619768341) (lf 18143619768341)) (node (lf 8855301943827497320592) (lf 16107044966) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9224371956933029675210) (lf 138004682096744) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162431) (lf 909815091028377632) (lf 3162431) (lf 3162431))) (node (node (lf 88521223397525) (lf 1026919677932896308) (lf 88521223397525) (lf 88521223397525)) (node (lf 1432179870104240158) (lf 1130488178797658132) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1099008066820014244) (lf 5534689831825006821388) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 105557411676171) (lf 909823888732012592) (lf 105557411676171) (lf 105557411676171)))) (node (node (node (lf 188423) (lf 864774698452910104) (lf 188423) (lf 188423)) (node (lf 1351717) (lf 1116994970223198266) (lf 1351717) (lf 1351717)) (node (lf 43985633099788) (lf 1130534359092019232) (lf 43985633099788) (lf 43985633099788)) (node (lf 2007269) (lf 7969903248337021779988) (lf 2007269) (lf 2007269))) (node (node (lf 14161240211) (lf 9150503880653881835548) (lf 14161240211) (lf 14161240211)) (node (lf 26941055082509) (lf 1117009263874326612) (lf 26941055082509) (lf 26941055082509)) (node (lf 2023641) (lf 134702926594110) (lf 2023641) (lf 2023641)) (node (lf 3244303) (lf 738675006653104154) (lf 3244303) (lf 3244303))) (node (node (lf 101715631349911) (lf 9150611975841031946284) (lf 101715631349911) (lf 101715631349911)) (node (lf 99517816152213) (lf 1130493675550572552) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690034767) (lf 5682272789415183171592) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211601) (lf 909828290805055524) (lf 3211601) (lf 3211601))) (node (node (lf 6375612447) (lf 102261695397942) (lf 6375612447) (lf 6375612447)) (node (lf 4362469408) (lf 134700107169812) (lf 4362469408) (lf 4362469408)) (node (lf 58830516477995) (lf 6051207673089068548108) (lf 58830516477995) (lf 58830516477995)) (node (lf 116555346771979) (lf 111063023091786) (lf 116555346771979) (lf 116555346771979)))) (node (node (node (lf 9887652997285959254020) (lf 981868288764755992) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15369347237) (lf 1026926275271098432) (lf 15369347237) (lf 15369347237)) (node (lf 7449747535) (lf 1130534359360454692) (lf 7449747535) (lf 7449747535)) (node (lf 1153058410315284664) (lf 828750302432985110) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117108257235091) (lf 125354795368476) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 1117012562409242714) (lf 11879702695) (lf 11879702695)) (node (lf 1549304248956297240) (lf 1103500668712976446) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3162395) (lf 855785094605422618) (lf 3162395) (lf 3162395))) (node (node (lf 50029725442067) (lf 1116991671687888948) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953526453) (lf 1103503963624030216) (lf 12953526453) (lf 12953526453)) (node (lf 53332622835744) (lf 693629114774667272) (lf 53332622835744) (lf 53332622835744)) (node (lf 3309929) (lf 972878685722574886) (lf 3309929) (lf 3309929))) (node (node (lf 14966841503) (lf 1080980466318344246) (lf 14966841503) (lf 14966841503)) (node (lf 441397848425660483) (lf 1103486372377247766) (lf 441397848425660483) (lf 441397848425660483)) (node (lf 61030076833871) (lf 828753600296828940) (lf 61030076833871) (lf 61030076833871)) (node (lf 1080989262411497483) (lf 8191327250706466537534) (lf 1080989262411497483) (lf 1080989262411497483))))) (node (node (node (node (lf 548899) (lf 7084324427007554584600) (lf 548899) (lf 548899)) (node (lf 123705863938193) (lf 835638) (lf 123705863938193) (lf 123705863938193)) (node (lf 1777861) (lf 138001058578458) (lf 1777861) (lf 1777861)) (node (lf 1153054011731837104) (lf 1071933684510949388) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 647179) (lf 131951596797976) (lf 647179) (lf 647179)) (node (lf 12416589989) (lf 9150593979034708475980) (lf 12416589989) (lf 12416589989)) (node (lf 1745107) (lf 1130507971483648042) (lf 1745107) (lf 1745107)) (node (lf 17248952513) (lf 765694405394120726) (lf 17248952513) (lf 17248952513))) (node (node (lf 1237015) (lf 94565113970732) (lf 1237015) (lf 1237015)) (node (lf 16174686383) (lf 1080989262411513956) (lf 16174686383) (lf 16174686383)) (node (lf 1794139) (lf 16442523728) (lf 1794139) (lf 1794139)) (node (lf 3162411) (lf 7453277327278972731424) (lf 3162411) (lf 3162411))) (node (node (lf 981886983818403986) (lf 8855392017465150701620) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015911211163) (lf 138001058463756) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 909828288926007304) (lf 1876069) (lf 1876069)) (node (lf 864785690750451723) (lf 8191264189316566958122) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 4630814725) (lf 954846689523843096) (lf 4630814725) (lf 4630814725)) (node (lf 3422871587) (lf 116560715481146) (lf 3422871587) (lf 3422871587)) (node (lf 99740291233317385788735498) (lf 134702523744288) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056439) (lf 7969714097152671875092) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 1008892084880850972) (lf 1543675923) (lf 1543675923)) (node (lf 102816082665643) (lf 8412724220483030745172) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510599237781) (lf 1103492971191943216) (lf 121510599237781) (lf 121510599237781)) (node (lf 3227913) (lf 8191264178321450680342) (lf 3227913) (lf 3227913))) (node (node (lf 48930482233367) (lf 954857685848326188) (lf 48930482233367) (lf 48930482233367)) (node (lf 3959873587) (lf 16643981418) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956382669815962) (lf 6051162634893771505672) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3350935) (lf 8781559994178788212768) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682645) (lf 1080962874132447284) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691405471) (lf 1103473178103300116) (lf 106115691405471) (lf 106115691405471)) (node (lf 61029808365607) (lf 6124985642184786214924) (lf 61029808365607) (lf 61029808365607)) (node (lf 442379) (lf 972874283515314224) (lf 442379) (lf 442379)))) (node (node (node (lf 1188963496369373188) (lf 8265060162915189489688) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 55528894341157) (lf 136351925076026) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793849485) (lf 1103478676735262756) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147495) (lf 972858890352525332) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801122323) (lf 8855392004271011168284) (lf 46732801122323) (lf 46732801122323)) (node (lf 26391299260428) (lf 14227947604) (lf 26391299260428) (lf 26391299260428)) (node (lf 2023647) (lf 16443179088) (lf 2023647) (lf 2023647)) (node (lf 3178773) (lf 828753601236353050) (lf 3178773) (lf 3178773))) (node (node (lf 101715631349909) (lf 1080958476085968940) (lf 101715631349909) (lf 101715631349909)) (node (lf 9002839869819446395028) (lf 1103478674856214536) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1576312652513787934) (lf 828744803935240200) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3342673) (lf 7969903257133114802212) (lf 3342673) (lf 3342673))) (node (node (lf 4228112407) (lf 1008911876090232886) (lf 4228112407) (lf 4228112407)) (node (lf 106115691323553) (lf 137998642249748) (lf 106115691323553) (lf 106115691323553)) (node (lf 58830449360938) (lf 7231799293808627335180) (lf 58830449360938) (lf 58830449360938)) (node (lf 14227767307) (lf 1071967774337515594) (lf 14227767307) (lf 14227767307)))) (node (node (node (lf 81000834017453136196747268) (lf 8855446045267516456984) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 99517413499013) (lf 105560230641728) (lf 99517413499013) (lf 99517413499013)) (node (lf 53331750412365) (lf 134702523793446) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056411) (lf 720658410730946582) (lf 2056411) (lf 2056411))) (node (node (lf 86321931657349) (lf 10469818396) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819226795) (lf 136354072559706) (lf 12819226795) (lf 12819226795)) (node (lf 16711885013) (lf 138001460822078) (lf 16711885013) (lf 16711885013)) (node (lf 3293467) (lf 7231979445490303877146) (lf 3293467) (lf 3293467))) (node (node (lf 85231410240267290920763402) (lf 9150422829054728552500) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136901614280857) (lf 1103512759717183496) (lf 136901614280857) (lf 136901614280857)) (node (lf 141302345490593) (lf 6125039683181291503624) (lf 141302345490593) (lf 141302345490593)) (node (lf 3309935) (lf 7453340380972290916390) (lf 3309935) (lf 3309935))) (node (node (lf 35736342732825) (lf 119853613269046) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042086981) (lf 1130514567211335702) (lf 55531042086981) (lf 55531042086981)) (node (lf 16108085422) (lf 7453277316283856453644) (lf 16108085422) (lf 16108085422)) (node (lf 131948912394247) (lf 909834883848290372) (lf 131948912394247) (lf 131948912394247))))) (node (node (node (node (lf 1335443) (lf 774702705905336344) (lf 1335443) (lf 1335443)) (node (lf 123708011454617) (lf 16107044918) (lf 123708011454617) (lf 123708011454617)) (node (lf 14497120392) (lf 1130514567479771162) (lf 14497120392) (lf 14497120392)) (node (lf 140753663525040) (lf 6493929535256949604372) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1302673) (lf 9150359765465805717532) (lf 1302673) (lf 1302673)) (node (lf 828759099600830600) (lf 9150611993433217990732) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1728659) (lf 134701583564842) (lf 1728659) (lf 1728659)) (node (lf 3187075) (lf 792716004769005590) (lf 3187075) (lf 3187075))) (node (node (lf 10256632912558071889926) (lf 7084387488397454164012) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 16174686381) (lf 1117018059967381604) (lf 16174686381) (lf 16174686381)) (node (lf 51683154083914) (lf 1103503968992739416) (lf 51683154083914) (lf 51683154083914)) (node (lf 3309867) (lf 972878685319921696) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236557) (lf 9150566944242804670516) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126004372998013082) (lf 137998105182220) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 57181383442468) (lf 909801896888844296) (lf 57181383442468) (lf 57181383442468)) (node (lf 1008900880973791243) (lf 1071950177185366058) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 13221568645) (lf 83569997692952) (lf 13221568645) (lf 13221568645)) (node (lf 12013838499) (lf 119859250413626) (lf 12013838499) (lf 12013838499)) (node (lf 14631403723) (lf 1103492970118201376) (lf 14631403723) (lf 14631403723)) (node (lf 2056419) (lf 7453232284685629177876) (lf 2056419) (lf 2056419))) (node (node (lf 5570256915) (lf 1116978477548355612) (lf 5570256915) (lf 5570256915)) (node (lf 95669055742114) (lf 123159530176596) (lf 95669055742114) (lf 95669055742114)) (node (lf 9003002018649834406036) (lf 1103500667773452336) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178765) (lf 8781623039076013375510) (lf 3178765) (lf 3178765))) (node (node (lf 48929945329673) (lf 116559775957036) (lf 48929945329673) (lf 48929945329673)) (node (lf 12148170899) (lf 1103463281693196296) (lf 12148170899) (lf 12148170899)) (node (lf 14832853149) (lf 630578719991365640) (lf 14832853149) (lf 14832853149)) (node (lf 3260741) (lf 999887085186564128) (lf 3260741) (lf 3260741))) (node (node (lf 990879889489084564) (lf 12080463924) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 864796144299262110) (lf 1130500273425743892) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 66528037642343) (lf 7010429357724455305228) (lf 66528037642343) (lf 66528037642343)) (node (lf 105560230330375) (lf 972881985465417790) (lf 105560230330375) (lf 105560230330375)))) (node (node (node (lf 1187977) (lf 9150503878454858579992) (lf 1187977) (lf 1187977)) (node (lf 11611185315) (lf 9150539929242110165056) (lf 11611185315) (lf 11611185315)) (node (lf 1062970472097464516) (lf 1130507971080994852) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2039929) (lf 6493947550754970746902) (lf 2039929) (lf 2039929))) (node (node (lf 29139004465157) (lf 1008892085283848220) (lf 29139004465157) (lf 29139004465157)) (node (lf 97318390243469) (lf 1008926170412744794) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777753) (lf 138003608961118) (lf 1777753) (lf 1777753)) (node (lf 3293461) (lf 6494019610548032061466) (lf 3293461) (lf 3293461))) (node (node (lf 101715631349897) (lf 131952938975276) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638307680279) (lf 1103486371437723656) (lf 34638307680279) (lf 34638307680279)) (node (lf 14967070879) (lf 675614717875765256) (lf 14967070879) (lf 14967070879)) (node (lf 3342681) (lf 828755801064947750) (lf 3342681) (lf 3342681))) (node (node (lf 10805829783) (lf 12885426230) (lf 10805829783) (lf 10805829783)) (node (lf 141300197695649) (lf 1130491477466808342) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906676941) (lf 6125012663782550487052) (lf 15906676941) (lf 15906676941)) (node (lf 14630469643) (lf 1071975470918910040) (lf 14630469643) (lf 14630469643)))) (node (node (node (lf 112710479126669) (lf 1026904285038542872) (lf 112710479126669) (lf 112710479126669)) (node (lf 8412526040113556504708) (lf 1116998268758081600) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12396716473473078771788) (lf 1130514568285077542) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2056413) (lf 6493992586751244533782) (lf 2056413) (lf 2056413))) (node (node (lf 117108257235077) (lf 9150666010240467468316) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040583343) (lf 125359358771296) (lf 16040583343) (lf 16040583343)) (node (lf 15101272217) (lf 134703328395332) (lf 15101272217) (lf 15101272217)) (node (lf 3244321) (lf 7969903251635556663322) (lf 3244321) (lf 3244321))) (node (node (lf 85232590957989897410068490) (lf 8855301945472603127860) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1116998273120764056) (lf 1130485979237498892) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 9445746397716005191840) (lf 720650714149552136) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3219847) (lf 7969903258232626429990) (lf 3219847) (lf 3219847))) (node (node (lf 10625612834976808796184) (lf 1026943867054456886) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 11953940565911115702276) (lf 1130522263792844822) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1958062) (lf 909828289194442764) (lf 1958062) (lf 1958062)) (node (lf 16107044875) (lf 8781623067663315697738) (lf 16107044875) (lf 16107044875)))))))
set_option maxRecDepth 524288 in
private def p38062 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x438602790e0a213013c0148135220f0154881c09d214f429c35946a985f61aa414450f583ce07ac0f781c7192630445f28ca500ca013c23a809d0d961a7c391867907760f1418690e98c0a32a24a0c7750de91aa600f90d9003a19f417d90b105ca1e6c33d86790cee0eec84983c3078a023c04581c703de07ac0f08443033611041f582950c2e1aa48748be917c22f745fb8c010592173428d8940a1d3013c86685cd12b61734239867721d20b246068c6718d6146c3028aeca1d330d460a8b59026a43a2354c6a917c943360338cb918c23424164847521591aa66088ca5193a019405e84750a361aa2858c67922051e6e33e86790f3643d485882fb219a0b94881c243058943ae33c90e4a16343d43cd867d0cf2440c0e390b1189e43ac172910585ee0f0a881d103199a433633c90cd0775440e87a8c8f0f360b1c33e867906060b9417b82c5003e4364615806522020bdc8499097014a07bc695510180a219e487ed0ff215943d687e81c721ea1e6c16e8cab00ce0b7c66681ef1a56425c0f58c07009e0274365869f0e460b1c183867921ff0f141dd50fd8cf243f417d83c2a1fb339487e90b7189d43f687a879b05be333416e8cab191e014403382c70cf242c41dd83c5214942e685c870aa1f706c486a50f98efa1c2a87acba90f3643cc8758c4f00c619f487a82e921f207bc0f581e71a56301c61590fd026a43ea87ec04f212e42c487050f98f3643cc178867921f143ee14c8b78a1f343341df50f78efe1bc287acba90f3643cc8758c4f21620bc403182c70cf219dc16c82c518de007c01790d91856067c03786bf0d3e1bbc87a83bf03de07ac2208d2b180e343c05e851b02f143d63cd90cd21e719f433c82e705d60bdc87750f185d643be11e82c4a1db1bc43a3c77f0d991aa60bc86f10dea1a8c35486cd0e8e02740068430a1d7078433c82f107ae0efa3cdc79b19c943a6027806721c1439e37d8200a1bb02f402790dca1ab19e433b81948f3719e486a90e30f363334872c3d10775438e33c81e107a60efa3cdd0bb19561e6c1648c6f21aa313c14d8b79009a42c403390cb03de07ac0f38d2b180e30ac84b813521c302f486fc09d21bb1b3c86dc6a50dce047286cc1e7077943563cd90bb195619e405080a305f60bc46478ccd05920b2c6378ba90086022c0cd83bb078a0f4c62790d505362de286ad0d5025a04ec09a8bdb180e435e060812aa1ab42c402881ff21a71bfc35286b700b5434614090cf8dd21dd438850c38236015437190b98efa1aca851c6fd21431dfc36c479b8cf2430c3cd90a307751e6e33b879b2172027c0f781eb03ce07846958c07185602f48509094a14719e41e183c5217632ac33b90c30f3642e403380a105e233348518c4f07a63392861d0bb218632aa866c3d119c9430e03390bd078a430c85c867907860bec1788c8f199a0144852d0a51a39432e33c83c2a1931bac11a8281218f1ab438950c58b161742861c67703de079c6958c2b2183146c84a50bf8e26027435686d2a17b19e41dd50af8cf219dc85750bb8cf20bdc16050b9a162313c67290b78cf242d61e983baa163071c33c86770392072c85850b3846a0a02858cc07185642be0648198a15b0c1c855c09d21531c8c853c77d0d95429633b83070e461a7c365809d08d64252851c6790cee0c1c39187290d3e1aa43658701013a425c69585610ac6080c0cd909b032a30aa850cc2b189e426c84b80650a3605e484fc6f10d464276366809ca137066c0ce819f17b62ea484cc0410115425e33b8471212b110468750938cf2424604f908f81420f0a846c67f0c8218c420384bca11709cc54f43bd8cf219dc0cc43bb877a028c1dd50898ca210042a384bc8ce3194427b8670848f0914123864aa0cf152c83350878c9a142c3365085864e0faa841c07f08d142060b881a6a0ff1934347866ea0fb1934347866ca0f7090401050758c9a125c27b9074a0f31234290437781f20dda83bc1fd079541d608384be86ef193419d837706a941ce328849709f2152407d84bea0e307ec1e5506f8c9a19b2836c2190b090cb633c839d073e0d0415f4319865a0c64052506b803e1652834c54b00fe085c0e05067842a01fc0e0506585ee0af2831c2f5057d41862a385df081a117a82fc64f0b4e1a2c25e505d847e08f41d0505b873a0e8411e905985ee0afa556c4d909a60342552c6850a86089c11281e107c92a8e1a780c502152a7e329836f06a52a7654e8a9f0b7617045524a9f955a16f45514a9d953e2a742df8a9a8ceb1a4433a505786121c2c3be8722874319e41d0472f8efa1cba82ac7750dd1414e19d8352848308fc120864aa0a31974336504f815a077c0a68222a09b185430f904b85e60292824c54308c9411e31c864509b941163498674a08711ac2425041815a077c0a682248ec31df43b0503f828a40f6060810c845b150c2344227845a027c113503b8a2219d281cc64d0ce940de33c8a50a06b02c419750338efa1d32818c2f30bf940be5b3851b16e140b632982730b5d09a613e8269004140ae32c902989ce1992813c54b0d194096214851ea0470be416050218c8218cc80fc5e3203b150c346501b8852149280cc0cf0325405e32c8664a02b126c01050138cca18941a350118a1a20ba807c5eb0139403619b83a70715402e12182f50511) (ReplayFast.packedGroup 6 0x2743a38718a2271df438b4b8ba2262e2c5c8515d826a01528adc67722b3110464e5157878a0c328a9c77b0e1d44a6098811aa2270b3c1658c54a20b1bfc880c77b0d6d438e0289128a19b04d40ff50b78cee11cc3525057809e4552351c0b5017a42da34fc6a301321a7c8a946a38cee11043514a49a17e0a0a351c6a30d3e3352351c0510d3e1a8c3cd90f5013219f433d9101219a0a6c30b914f17ee2d9c68686050b66222409a8c4121c60bdc64e8a4920ad43ce19a8346a19b1a7c87a80990f3619f433d8617219a43668a78c60a19b18fc318867d0b520a8c33b84411a1a18142d98b170b3633f620c8cfca16f436460750b588822fda5d3d14f19a91a962208c7e8d3f1e6c85b85cd2226433485a847300d243d435281c70396074434f82cb21e60f4c33e867b0c2e2a041828b290b662e9c87d8c288d3f08d433c82b10e2e1a7c39190ff060d440633c8379077543ce33e867b0c2e441462646a580a219e4880809d05921b3c352870f21660d841dd90bb86de0d1c4df50b7a226433485a80510f3611cc03490f3217642dc61881cb013a1b3c352870f22ae2d5414d8ca918aa16cc1188282a2af01440e5809d0d9e1a9438786cb0d3e1acc09a8055000a32a42d98282a16f42dc8665155813a1b3c888c6a50dce048a879d113216a01443cd847300d21a8c87a82c721e6455465486052156071c0e5911121f630c28aac2c7222642d43cd847300d243d433c82f7058a43f400f90d92202072c0e88c0aa22742d43cd847300d21a8c87a867922262f9417b82c1058a43f4163801f17be43645ee81c92201444e2e69112a2971c648a1d1190611444e33e867b0c2e3014882c6050b662ca2866c6a317da444c0f08679077643340e881d90cee305c8828cdea19b1a8c88990fd05ee19e41dd83c503c21e6c23990f5192a43345cb90fb182e1e6c88990fd05ee32542e690b508e601a487a867d0cf6186c66c860722952e2e1648b8aa16b026485a8c78a253009c02a5105a272435285ac0990cf2441485a8c2ea20b1e6c04c90f50d462f8c027847300d219e40e5809d0d961a7c3918c8d0c0a450a87ec67922511a8e882809921fa1a8c8a9d14f18fd45463bf86c0a15742ac184514f8cee1102351c79b0d4643f433b85b3088234328a5c23500a219e433b8aed229a1a7c3919143a1fe0c3287ec1eb215e1a8c04c879b21fa303c2d98c28a1fb1e6c87e8099229617348a184d91911452e3cd90fd0b9a1a8c2dc85b7229614743168389206d45363658717013a05cc15a514b8cee2bc28a4c4d91a29451e26c8ba2a28719dc28d8af0a1fb07ac85791150d461e6c87a80990cf219dc6388c1100a2110426c8c9d194a11cc0ea851b013a1b2c34f872307760f1418690938bd22bc23b9c04301151a8e0f590af0f3643d404c8677088213643b9910518e232946088c9d08ea01a402884d9194a19e40ea90fd09b2329428d81d500d2014404e82c700d2014436686cf0d461a9437887450e1e0a0c0098017212605e4218819b088601b40488b90a27f019c028823522424476158870d0fb31dfc38c47738f36026487a81eb00ce136433b8441215e1dcc30386050fb244fa3fbd11d0e1d1f6633b85cd1a2a1fdc02891430fb11fde2398d1500ce1fdc352870f224232328a0c21907d51fde367809d03aa30823b9c4d9215e450423985cd0be21dcc352870f0fee32248a2c05122411fde33e867b0c2e19dc3fb8aed2242450e28d8c0ea283019c26c8677088242bc89fcc1f18fe3424028912108ea075485f4a498cf22924594505798fe415c890513d813a01c489dc6cb0efa1afa89ac045011d44ce01c808a8d63027435886d4a25f1b3c04e510583d64412895c22f0589448611a828294930ab452451138cf619e489050f58f3643d404c8c7500a219e488980a3038e079c60a8065013a1b3c352870f199216cc141822f046a0b146495113a256026463a879b22764414649912f222644d2897c23500a244bc8578c1521ea014438786a50d9e44cc04e51058cf2441289dc67900ca019c60a8c93077a0bdc89bc01f058944d687a80510cf2027436786a50e1e0f0c17b8c93046a44ba898c2f70589444e89b911321f630d2895c79b21ea026463a80510cf219dc8798b952176018c64983bb226244ac04e9137186a44d45f4911303b2435466291398432158289bc1c9039630548578be8a26b42bc60a913383aa13646625131846a014436786a50e1e44be141912d8b663322895c063038e027287ac67708e6110465c40998cf20bec04c81c70785346630386051a311aa6303889681331e6c87a86a905f619e404c912983c20f0a04cc67b0cf2448403390f321760bec33c828d052a0eec1e183c503de07ac04c9129219a2e1c5bf8b8b22122cf2894cc3518b22d648848be8a19b019c165800a813319dc04c84730882433287ac6a921e642ec17d879b0cf243d41e1512788de3282892c0550006046a891c06f060e1b0488cc77f0e491aa6354828d0cf619e488c81e122430fac1dd511ba236027288fc77b0dcd44763bd86cea2371b4482a811aa2330bec86546ad8d5a1caa005c677060e42b4391800b009e1a7c5f2871708820ac488bc5cd17ed445603280671821444e60a81d117d1444660881d117c944368868c5ca21f06d484c510d85923252885c77d0dc5)) (q (ReplayFast.packedGroup 6 0x46228f0ccb306c62fa28efc0bd03a2019c1c3836302ee46fc8eed11f0de5476e3b4871ea3b319e462c90ef1925475e17985fea3ab475461551c7847a471a8eac3871955474e3bd873ca3a308f417351cf818245828e6c67905b60b0289dd13b013943b61c3809d21da05da819c09d090e40cc36551cb85e618528e4cc93070e32ca8e3c67905b20b0a8d4c1312351471688281fea387013403780572383440436151bf817a046a8dec387055d2a6e5718429153546ee03382aea37304fc09c8baca36f0bb416251b58cf2219a8d9c09d0a9e080a8d8c6d3013a11c48a78c40a35f01340e581ff023646b688f86fea3571dd438e51a982762f7a8d3c7570e6e1b228d2c2b1234701bc8d0c71f233f1da436348d581560b7c3b946b18d621d5a433c24305ea0b12406c80d01b2037446a480d90ce038440651998ed21aaa853d0a700ad450e00d8039038a065a85dc67b02aa05641f350b18cf605240a283e694df1b4c04e492b983642bc5f84717866a0d2219cc677067224ac53790b1215e42ec6598bf1009e1c5c61d81cb2286028c0f48cf3088233ac0348471215618042fd919ca28742bc85d8bf10e2e30ec0e5804f196619fc33b86790332065400f80c3038a467c64b914322e233ec8cc847323371104675519980ce46628a1ccb3192e019c33b844119d6466c17e8c7b046a0ac42fa87190c02450a8cdccb3192e019c8cd8cfaa33f42bc5f881cb009e19dc33c8383058a022417c843d19f633ac034919b88e646668cd90aa8e2f42ec65986770cf207740cc819521f6007c061819b17322f1c031802d00de1b0435f877f0efa1c9438b9199058a0be4184919d99f6466e3038ceca3332e640318c97056208d41198c7b18be0a346685197996619dc33d8679078a0fa40ee8199032a43ec061819b17322f1c031802d2245464e1628c96a17719ec33e894d12b629dc1f283e906de077487d82eb206e26fc19a90baa16329bc60d90b1129b0f144a69036a1630ce44958c152162304488a9193181e08d48c8c2b1231f463c38b50b18cf624ac5378c1b14ee0f941b790b105560be48c889bf232b0cd41c84a778cf229da8c8cc2b182a19ec33e86791842186c8b7c6071499447611a90f5a23a42ca858ca6f183624ac19c867b2162303c87a916f23220fa2858d0b1232719f44ad82e5051a305a8b7c92b14de19ec87a83c507ca0dec1bc916ea323077c5ee8363143545be4958c15067245bc53e870b231f1df43918306a2df24ac5378c1b067219f433c836312b62cdc5ee812b003e0b1460882e5227e09bc61485bd164143d681b8a6f129a306a53ec0510cf242cc140912b182129de4a68a2494df24ac87a916f1829255e387828092570ce449590f5067224ac33c83bb07a2305a495d037125646444a6ca1b074e2a02495d18f060633dc1e4863f0c620a5c33e85a9129a24ac537831f14fa16ec53b494d86360dec1948957129a17044ac518fa31e464618d895aa31f2a0481b8cd1074e286a19cc339206d463610c83e8a3173344146829118be0b246595189a29e33aa8becceb08e633ea1c1c679070531ae0f383c287070b0c160801f01460ef219cc33907060e4419b8a1a87070e0c50d440d805601621c1c383074a0b1c318863f0cf619f41d38a8118d6305c146829706de0de46078c1507d226fc449836305962f745c181df025602a40219179003e023c5d7827f01ba169c2068ad698d718c4321863f0cfa303454f89bf04ae16a4590438387060e9431886430c7e19ec33e8a1b074e2a048be8a9f137e46241bd8b37231607741f48329166a16a459082570b8231aa8c5c3791126190c54f89bf215e18c433b863f0cfa19e40cc80c3231616a45908257176a30b28c5c2ab07ba43ec5c58b95059a31628c4c67b07ce077487d8b97059a31728bec6770c62190c31b867b0cf2093c85d83e703ba19bc0cc8195166e030c108821906aa224c586917d137d42ee12790baa2fb139c8094339871a0e3c19c8337066a45f28c3d17907d545f68be918721ea2d1c60b829d053630541648c0ca30f0b1c60d8b61215e2fc48c48b99014e44cc8c181b1178e30ec09790af17e2029c89981b11876072c8c18bc7009e046c37186e90efa1dd436b8711230e42cc0198c7b051e317a8c4c2cd0596317c14c8cb2a2fb19dc33c917d183642bc5f8918b187607740cc80c3178e04c48c4518ba15e2fc409a9188a15f07948575189a30a013416380550d661ad43be877f0e161b648598c7b230e2e6416682cb18be0a2c65951878cee19e48c18bc701ca066c0ca8197013e006c04551838cee19e48c151858cee19e4012802717322f1c8c1c0c30366065a8bec04d00ce19e48bf90f522fa0efc0e381eb03de07845ee8c25181604d408d86e90eea1b4404e918188e2453c60f517d982e0dbc4b550f5a2fe19e40f3917d21ea0efa8bfc2ff05e21a7a87ac1e70cf243d418a83c2a1eb079c87a82ff219545f60f3867906061a7c8bdc2ff078545e6054910ea2ef1b643bf86b4a2eb0cd41c651739822173460f502fa05e2d1a8b8c67b0cfa45aa8b7c3030cf619f434f916d85fe45ae30f85faa2d311c43525167814e44ca8b2c09f2131458e8b1916516fa06745c151658346067c5d751639762302c0d08b86976b2ed40978be0a2c307ac095515f82be0f4c05682228e8f) (q (ReplayFast.packedGroup 6 0x2f4c4ea838702e2329446082c5058206d411e82eaa33f0d8c33c89d500ca028c0268679070e05c465282c50582473411782c717460a04012806f233e1c4a905c3632415484616382aea417078c05e81c7009a048c37487750e2244928d8cc2503c6302a4abc36323621edc21e81c7009a19dc2208c1f08e2027482b86cf00261dec4ab51b1874a045c21e854d03e247c40e38065017a25cc0b888c10412281c2a79056a35f110468249738cf22752352c6a3087a028c33b8c0f185e43f40f18c7b191225cc35291698cee19e48f883a7147d2e9e33b8a6692e71a8c61781e31912028c87e8c7b087a303c33b867912e631c41c38a3f0d4b146c35249738d4630bc0f18c89014645a421e8c0f00ca071c02686770cf20b04163844118fe146c5338c7907ba42b463a46a392e646c45d386a3242143760268bafa42e016a5d3c135009a2e9c37f877b0d6e1b9c02a8135038e0134001811c974f2e9c0f78135038e013410281ff03362ebc37186e90efa1dd435987230da21c4402a80230002001401290dd198a15a465e50dd838e027c0518307061a027414182c70c0217b404585fb17512ebe0e3813503fe066c10291af0cf619e41dd81f3174e0fac0f7843d009a43746068c250ace308c08e80b5016e2ebc023835102ba042a8d7c679174e04d421e80a3009a339c35986b70efa1dec371872721ba305418382c705920b0460850dd838e02f408e4ba783de43ac66f843d182e019409a81c7009a437404e8471174d339e026920a92e7071c4b9920712e610f48d88135038e028c0268c0f18f602f48df9213235e1b9c5c6819b033a1dec5dc873322ca487c6388c51870e0eb24b9c1f3087a46c409a81c7014601346738c0f18f6019405e835f24262e3490a819b033a2ee48b282c7243e31c41c3897311aa314411982af21b7436c38d4973887a303c63d8c71070e2ee463c867b0cfa19e41f482e506a20d244b9521f858e01348e682dd18ea3144014830700aa486e8808726a42b484c5c6843d181e46c409a81c70146013433c81ff241a1c041c3877518e21ca416091cd058e0c1c63a5213887a303c03291b1026a071c051804d0cf2067c0ff920d0e020e1c3ba8c710d8a0b04163802500dd483605e80652419339e21e8135038e01341b18c1b017a339c904c19b242a07fa673c43d06c6306c0328117038e027c0268ced2436008c012802900562e6462f8ce70116023446a82c708aa4784675846b215946c61e291b12426482290ed10300b5486e21e8c1b017a04d40e39219809a015c90bc6b30efa1b8c08e5193814619e411782352325485686d86fea42710f433c83bb06c6306c05e9211826a071c026811d0dc61df43598135241f013402d5209878a19e48d883bb026a10f40e3804d181e31ec03280bd074e31e44259209033648360bb90db0de5482621e8c0f03e619fc33d8679118e06740fd8bb9148a05742c251b1826a10f40e3804d2362303c03291bf0dd21dd436892090139482e0148054a3d300948f45209814642dc2ff8c8ea40f04d486151e9833e01ba8d8c135038e430a853c04d214d10f68d8843d03ba07a40e3867723d2322462491b5194a337c033828d18ce4424901d203240b11046845203814611cc2ff8d2aa3d310f40ee81e7038e028c02686770cf247a463d8c2f22d248049018c7107060b14163801f032e11040cd8c7f00d242743bf86c100de2e348e68c75078e42b2901c43d240245a48d881dd185e04d40e3804d00ce441a900c025004e2e348c18bb8a3ff01340158056a2d319dc8b451e9814647a423a85ff212d47e61e3830ca3d3028c8f491f921b247f611d8288a3f746d464a828d18a947e68f491b522b6019c8f491b103ba071c33b910923dd47a68da91b102da0ce40ee81c700d247a42e68c31192a0a348fad10918a947a68f491f4a3ef31bc1468ce4a3eb028c14485ff047631ba8f4c069236207740e380a30bfe442462751b1887a05b419c90af17c646d45f2914f17ee173460391a9814617fa3d7c569090d10f60f490af038e028c026843d2352300485a87af23d20274367877b0e1e44ae051867921660a048958be48f5f42bc0f391a917e207745ef843d02da0ce4026867b07d22fa41e387af23d546a621e81dd03d242bc0e3804d218646a409a8bb11892460c5c38063224a1c4c3b491b0a24b028c33c90b3050244ac61850c3809a44943b487130502004c00290c2a24b013435d86eb224947ce23a90968fef1fdc14251f18cee27f28f7c441188147b60cd8200876302741d886d123cb1dd439a443da3ca05b419c81dd03ce42bc026867b17be2fc421e83e923c20f1c3e291eba15e07745ef81e717e20f1c0f48c01216a071c33c90ad058e0e0c5f282ad144d10f685781e9180242d40ee81c70146013433b867923d20274365877d0d7e47ac5bf802523da46a45d680c3032e066c0388443087a2fdc2238bfaa3db42bc8f58b7f004a07a460090b5038e013405191e9220d47ae85781e9180242d40ee8bdf038e013405191e9013a1b2c3be86b323062eb4013813b00a947a6033806317ca47345bf50b58cee11c485a51e583ba079c0268363230a30ec09a80550d661df436586e303ce077461d8135038e01348f28bc7016e04728f3c471013947960f381e919e6071c02691831732018c04e91e388e2) (ReplayFast.packedGroup 6 0xec48da9115038e0e1c19c82ad0015425e21e83b1236a44540e3804d189e32ac0f18d2b212e0274365877d0e4647dc860c2c9060d0d9e1d891b5013243a421e9115038e013433b918906ce30ac62791d503be078c6038d2b017a425c04e86cd0efe1bc4860817e86cf013421e83b121d202648da91890cee253489385cd0b96255c1b389738882307a4abc67712e611d48c94367870e19e433b8a3f21d210f41d891b5222a071c026809d0da21dd439a83b306ce077c0f1895706be14649024367a36a19f433c8c39051a30b417282c912510d7e1b3835f0c59449e88a81c70cee30c4608912703c6027465286d10eea1d9c8cf9158a327078c9025189a36a19dc807d221183633ec64b8cf3201e46228c5c3890c5943a61d880a3232617ec04c918b21d20f1c8ce50e9a3260ec405185fb013219ec0f983e9231643a48da843d222a071c02690a5087a0ec48da9115038e013485685eb150143a605185fb233a0c1453b83050cf2289c05185fb087a0ec48da91d5055a43a28c5c67b03e60ec405191930bf602641f49213150a46d41e3918b192d484e1d880a3232617ec04c867b03e60fa454283c719f6484c2399188a42710f41d891b5222a071c02690aaa41733cc0f68bf0a3b30b2464b51b18d96027248fc3c7070e247a8c9c67b21fb19f430f43b1814617fc1d850a988e23412633c09d078e17be854830c87630ec40ef81eb0bde10f40e380a3009a19e46338c8f1856313c67d8d2b212e019404e86cb0efa1acc87e8cab058a08f4637912b8052016287ec43d185601940e3804d212e0274366877f0e321bc404f8677070e08d415782c7213643040bd4c67876207ac2f7843d0cee43f46448cf3184a319c6528387225611cc902512b98ce329411a843d184a01940e3804d0cee0274366877f0e320ad42e6920498cf10f46128065038e028c02686770cf20b1411e844118ce3424014847323dd43f61d881df03d619dc33d91b107d244ac905914f21fa30bc63d8c7f242631d287ed0fd0cf607ac0ef83e9014619dc33c822f0462464c16291d918623274909c3c70a36299a87ec475038e0134032809d0da21dd43b3867b03d6077c1f49223242643f4620851b22d1488e23a81c7233e33aa909d0fd078e484c8b450fd80ca11d433b8a6721fa484e28d8cb8a41719ec1d881eb03be0fa423a843d038e028c33c8c0f1836302c60a8c11078e0b143e2822f21f944ae33d83b103d6077c8d883e908ea10f40e380672256303c60d8c0b182a08d41e390fca36311d421e867723620ce4905844122e5482e21e81c7014601348e68b8300c600948f7c09d23d31b2c3be86b300b146c623a83b103be071c0268065013a1b443ba8767229e46c48cf8c40a36311d40e3804d00ca0274895914f0da21dd43b386cb0efa1afc05186792362146c64e82c1239a0b1c8f48b9aa363071c2ac519f8a361562895c475038e0134032809d0da21dd439a83b103d619dc22081c70cee42f48078ceaa17b19dc33c8387147e0ecc528851b0a32172c63f90b586ca0d761ae862c8d4719dc33c86a318751cce2e68a3a8d4731041c385cd0a3628ea1d8c5ef076210f40e3804d17ba2f8c60080650e6642d48d48c070d462922807c51b0d4b173457845ef876207b45f181ef17e2028c2f7894d22d21a942ff8c0694fb11ac04e46a58e6610f45ee8065038e013435287130ed21b4c04e842d12af453c5fb46a585061a8e2d98c048bdf0ec40f68be30e6610f45ee806503de2fc40f181c70146013433b86a3050617bc2ff8be9180e11045fb8473013a1b2c366877d0efe1afc38c86a517ca0e1c2e682b48bdf1ccc21e8bdd00ca2fc40e3867b06060fa453b91a9180e17bc87e4733814619e41178235058a2f92351c04d076207b40f78bf1087a2f745f181e30d4601940e380a30cf61c4c38587690efa1b4c391873323c20fa41868a770c02403c2fd8c068e6707b41d8843d17ba07bc5f881c70e261da4387877b0e661b1c3528be5070e0eba352c43d03da2f7403281e317be028c33c82c1239a0b1c8f48b7e8d4701940e3867722561c4c3b486d3013a11045fb846b17f50ec635186a512ae42f41d8836314fa02f41d28117087a071c02691b103e2467c118921292e719dc23991ee87631a8c3528957217a0d8c53e804d23520ec48d889731a5546c61b1920b14f925ce032867912e632941c389d492e7071c05186770cf20b041638441215a11cc68443b1809a0d8c8d48a7d00ca10f40e380a312e646c423a83b0a36319e485291d5058e0b0253ec43d014646c453e87130ed21b4c35d843d038e0134610846d013a000402c519f814625cc1c391d9233e0f744ef519f992a471c62e50bda17a1a8c35280a32442467c91191a919f5488e21e8c1b00ca464c0e3804d08ea487e90f8a48a1fb013404e86cb0d9e1df43bd87230e1e0c3414185e9150142f605186a321fa42f40518c3907a248542ff8c4ea42b179c34f49578d4610f405189572442485460d90fd181548860f181ef1875485605186a312ae467c1e286a5217a464c026922105061c4c3b4914f19d611c490a5221814617fc67d921f8b6633da90ac065038e01345375213850247c638987690dd6048a8cfccf321fa31224abc6a50d46045c21e81c7014619f433c83a506c647c44ab91b1241607c48cf90c30262)))) (q (q (ReplayFast.packedGroup 6 0x27452486cd0d9e1dfc3bd87190e1e0ad4140858d2169172e165891e83e3146c0ea8065229e341423681f0887b10f460882ff0b9633ca608c00b0cf2172c1e18cf28d4b0f0c675443d8cee110421e851b001619e48bd8cea8b970e1c1d88ca4887b0e1c91283b185f217fa0f8c04d0cf2327417c814b858a08f4630809d005247a2005c0a30cee002c22085ff2311002e21e83b1236a44540e380a3009a052c00581df03c2078c901809d0d9a1b443bf87750de21c643a287670bfe19dc22085cb03e20d9c05e817f070e1a8e3528cea83e3301c0f88cfa8b97456c8cf8ca483e302f41c3817e8017052c21e83b1236a44540e3804d0cee19e400581ef03da46a40f884410b963044378877f0d9a1a8c04e4c1182f205ec05e838717e1172e1d8843d236a44540e3804d21b2304404e41f1a352002c0f7814b0cee19e40cd81f10b961104351d0b122f9172e0cd81f123520ec400581ef03da052c21e91b5222a071c04f804d0cee027436586cd0efa1dfc35986f10e321d1484d844106ce02f40bf8387187633ac09a8437000e015a1b3cbf117ee0d9c21b41f1a3520ec400581ef03da46d486c86a2801746a41d8800b2406052c21e91b5222a071c026809d03e243ac0f5879b087a0ec48da9115038e013404e86cd0efe1d140a586770b9611048938015017a10dc5fb5127987210f41d891b5222a071c026809d0d9e1dec37392108b970ec48da8c9483e31b443ba87670d9a1dfc3a287190de244540e3867703e2172c0bd8179002a449c1c38cfb088210dc67551278da21dd43b38c31194a15542b48ca08b97071c04f86770336172c84d9117187611040ce819f19d62f1c5cc85cd008210d4221808ca22f19dc33c90b1870e28fa84dcc4f19f6426c1c382c702fe004c15745cb8cee30c48fd8ca50aaa07ec0fc8a67216221c20a5c43d076246d488a81c7009a19dc0a581df03c2078c91392252406027436887750e6a46a4220817511ba0e1c4ab8d090a3240dc2e583b292af0e1c33c900e91bb300428d8bf682eb34ac28d909482970ec40e380a30cee052c0f781ed11ba05d488b84410bfe45f41c391f5224e255a8facc0708e62fda893c04d224d445e8da85ff21b105d646e814b03da10f41d891b5222a071c051804d0cee0274366877f0de21c6422085ff182205d40bb8013017a0ad488b8c0682eb052c46e8c110d9e1dec37381ef0a9a071c0ba8387241630ea608c6cf0ef61b9c365877d0df607bc1d891b5192e304461848dd829607b446e91a923ea255e4ab8c4ea3eb0ec48da90d902de05c40cd800b087a44540e3819d033e47d4239914f17ee2f345cd88d522ca31841638233055e488638d877b0dce46728fad09523ab11ac68e50d9a2b611cc65548dd829607bc0f691a902e2066c21e83b1236a44540e3809f009a19dc04e86cd0d9e1dfc3bd86f10e321d1437386a308822374627922118820d9c2e684330566110c03682c701222e1a46ec16f02e2066c0f6800b087a0ec48da9115038e06740cf919d175a2dfc46a91d48d4710f41d891b5222a071c026809d0d9e1dec37386cb0efa1bec0058c9722b630c45f288dd11aa47d20a5c43d076246d488a81c7009a19e4901814b03e20274365877d0df61a8c86c8c012446312286cc3b1236a10f40a59203222a071c33b851b088231045fb813521c11a8e21e83b1236a445490181c7009a48940a581f123521e6c04e86cd0efe1c6433b819b02e21a8c0b8819b087a0ec48da91150016480c0e3804d244a46a404e86cd0efe1c6433b851b088231040ce819f179a2e6c46a90d922c9052e1d89203236a489421e9115038e01340f59227070e02740a586cd0efe1bc40bb8003087a0ec48da9115038e48a602691eea407028c33b85ff23e6480a0a5c19b076246d491281eb244e0e1c21e9115038e013433b809d0d9a1b443bf87750e321cd48d4814b1a561a8e6248441033a067c6848bd3174617348b282c70565052e91383870cee146c84a83af02961104351414b8cfe19ec33c819d03f607dc522884b0afe054c0a58bc2a12b19dc84a52278cee33cc220851b19d548968ad851b1949482e8ce920aa44704d4909d0ff03fd48468ce8beca1b30b1c21e83b1236a445415782b3046631bc2e690d8a41b011404551fb986206745dd51f78262015a2e5c5cb06bd47565f28b7f17c245941199210a33b013409a811ca32715a45225189876246d421e9173867245cc61544378b9a10da608c43d076246d460881c7009a462246ec3b1236a30c421e8c11038e013433f8b910382067c46e8ca5231307b45f28135237e48348acc3a703fd237633b851b11b91036026840ca24f04d490650e98daa027284bc56920650266880875080170ec4051800b212e32cc2ff8098a12f0ec48da800b192610f460a8387014619dc33c8441197217fc666900f8b9a29421b3c387002a005c0bf842f0569002e051867b0cfa45ac874843d076246d433b8099201e0d9c1d891b5013243a421e867b0cf2425c4ab800b181630c41f48387144d255e2398956801710f41d891b5222a071c026809d0da21dd439a81df06ce0ebc0058be5070e2f72005c43d076246d488a81c7009a027436887750e6a0d9c1d786cb0efa1c8c35981df21d2425c33e800b192a47ec146802905ca0c1c02a8b8b026245e45dd400b887a) (ReplayFast.packedGroup 6 0x19dc85b90a90d4542de8c9814aa153052c177800b0b6e1b443ba8767029646d40b786770cf228fc2aa83870ad230c2678d1ad04091a8e64b879b08821a8a3fbc1d303aa33ca0a5c00b0cf2488c0a543678fee02720a5c14b19da052c0b7800b0cee0d9c678920b088213648fa8d1d216e34961b189fc99e319dc22090a91a290d9e0e98065009a0d9c04e86cf0ef61b9c64383670296153428c914886cf074c032804d0296027436887750ece34540e9816f0ab1052e0a5836708de11ac908909486cf0d9c678814a99331dfc3a243678296002c1b3846f08d6482c84a436783a6052c0b780650016013433f86770cf61584905809d0d9a1b3c3bf877b0de21c643a286e71a4a321c22084d9099214641b38585193244528cfc2ed014910de8cf8430829705bc032804d0cee328c0a58cf303aa110467591d70f36027436586cd0efa1dfc3598745233e10da651c67708da11ac9024c9985da16da0a5c06503a6013404e867702de19e490a90b10cee110436887750ece1b343bf874503a605bc032800b245a15542b28c9905da052c918843108fa2bd264cd15b194610c420b8445193148d60329233809a0274365877d0d6601640028a48a46319e41608325864a0292917c0b1044910de21b8431192e111c0f88b98a45b3424652843103e2111c5d1522b83364876022808ca42b1b2c3be86b3233d1a9663881f1171905be352816f242a05bc005922a8d4b1a940b7879b123f0bfc48f416f8d4a33b400586a502de1e6c237921d0d3e48ae33c922385e20f0a0b7c16f0d4a484433b916d243a11042358ceaa2db19ec33e916ca43b05bc3528cf180ca013426c84c917e233c40e8813924394846005920b85e616e2895c67b0cfa44aa8e6c67903920f0c61d4a2d8cfe19f4035844708ca19e4516517186c6344e2e689ce9a0f32ac0f88ba8944b19ec33e846f22564252352d14f03a605bc8b886a509b213245fb8d07027228948c98d0f08de3412512cbf722f631fa352c16f0d4a45c41c3847308d610b451291931a39289633c86770016158451291d7239a323c1b189ce944b0e942a6867b0cf213244a68a2507d2087c42391490272344a901c3c7144947ee02d9105040945c635281d302de0194026809d0d9e1dec373917112ae13645fb80bd0992047409c8d06a2e301940e9804d013a1b3c3bd86e702de34948b88c8723f6146426c8bf6a2e30bf490191709a4b01348e684c9017a047409c8d24a4070bbc2ff51fb8cee05bc00585610ac61a9403281d3009a0274367877b0dce1b343bf87190d961df43a683870a9a321c11a82b5085214648e685f50c02410c8a4d14917f5473626c8c068a33074c0328518a33f01340038058a2d7010c049512b85fa45aa660c563090d1a968a7919f0d4a11bc2398d048d4b074c0b78065009a0274367877b0dce1a948da84d917ca02f4264811d0272328a352d19f00ca074c026809d0d9e1dec373816f222a473464386a509b214645fb46a582de074c032804d013a1b3c3bd86e7190e14743524c87809a13645f180bd0992047409c8c868d4b013404e86cf0ef61b9c365877d0e460e9433c84d90992048466082c3058e0c1c184894d0bd2292411b86a499831b3c3bd870f0d961df4359804d045e08f4140836322562f82090c04d23c233045f48139024147a6096812aa39b05bc00582ed0b7319fc33b867b0b72158288ac06503a631c426c9114a33f05bc8c48d0f23aa32ac8da8c8f03a6019426c8519180d46268c4919385fa17fa8c4c1d323ae136426490d918e2328c5f2813922f70d8c861512783a6019426c90d918e2445628c8be4a1b319ec33e8cfb85f245aa2dcc4c90b0a16de05880a48a3302f41b1905682df19dc220816e83e30bb48e6416f8a3234240b78cf303e2146434f800b0cf20bc486c83be82df07c428c8d2b02de46d44ab8ca4884b0ad4009817682df07c428c8d2b08e601940e9804d013a1b343bf8719191205bc65285cd070e08d415a416f8a3232240f88d2b08e601940e9804d013a14740b78cc506bb0d743028d2886bb0274367877b0e1e19e485582c7058608bc52482810b7216dc1ae416f8d9a1dfc35086cb0efa1afc28c8065009a19e417691cd05820b145d182c7045e0094875806f084a05bc00c479b8f3633ea28cc67708821462875c02500e523f648088fd0bd223da85ac5b31a191a9604e86cf0ef61c3c524828504720d961b2862c8a3307c428d851923e60754032804d0d4a027436887750e6a445464e90b522fe33aa85ac51b1a0a343c33d867d0cf20e1c85a82ef21d542d628d90b51a1d44568f9806503aa3414026809d0da61da43bb8d0f0cf619f433c82f7236a0bb46758c7f0c3632e43038a550be60e142dc85b70c591a9628d81f123e60754032800b0cf2052c64e86a51a0a343c33d867d0cf20e1c05290bd016243ae30d8cb90c0e295285ecd050cfe19ec33c8581232631020a5c04d0cf2052a85ac1d5217907c633b844103e1173e02c843da2021c6a0f8c1f11a12147421e8065009a345423585ff05fa0bfc17c8c8919e6329411a81d3013a1b34367877f0ef61c6438782b52166173c85a50d987a2337a48fc00b219507c62ff82ff244e17fc17e85190a36075421e80650cee07c4220891ea1370274608c6cb0efa1d34241491f809a341463f846d046a)) (q (ReplayFast.packedGroup 6 0x2b7c0a68cdf09a22f6a56fca2523ae45cc26c8c8719d6489c3cd85cd19e630ec33f86770cf61604676856915bd321e26c9173070e429c4ab90bd190d429e26c8175222d337e0578ca3862a0292600c31701492ffe33c8387201e339251dc00b0cee19e45b08b6716f20e1c2e68a3b09b240ba5edc57b04552f365a38bb9815e02925ccc51b222d28960058b55053a325242ecb47053a305a36ec00b174e40bc14e8cd50a36337a351cc890ab3146c5d341218eea1b72005c12122fe19e400583c3024319dc351919b02421a8c2ac833910ba31ec8da8c970b9a44ac3cd485d80d20484351892b183619dc33c800b0332030c5e3813121aa066c8c290e30d6a1dfc360885d039630ec67690fb1732111c038485d8d4604844958c1b0cee19e4005819901862f1c09890e30d661df437180b5009a0472351c67708821a8a3a2c60709051a8e090833921621a8c8da9129215e42a485886a3236a44a433b8679001606640618559215e01343a28bf7179a3274013813100ce429c04e8a251a091d1685886a3236a44a433b86790016066406190af009a01a43a28c0101391d160908339236a424c02686cb0efa1acc42e85cd0e8a2eea42ec6cb0efa1acc026874517b51a8e85885590242002c33f86770cf619f433c8ca3215e43540cc80c30d46075c0e6814b17d2301c5fb8bdf0ac243ec26482130c362fec2328b7f17fe181c22391b910b91a8e2ac90b1194619dc33c800b0332030c85786a32162156465190c91772300623991d497730e0c03486770cf2002c0cc80c3016a42bc026809d0d961b3c3be877b0d661b9c85b8c01219648045f191f71771432e034804d013a1b3c3bd870f0d961df439186bf058e048419c8309215a17a48b48a49050a10a4002823106c601cc5f082dd16fd30060268be9177e300463a50c98cee19e40058199018602d485790cb2191328e0908c2b2252305460f8c0f00d211cc651916d83ae052c5eec4d917b9328e0908339009a19e404e86cb0d9e1df43bd86b30e461c3c8b68bdd06c60d9c14085e9045e328a8b6c1210cf245b400f82c3058e0c243038c20a2db0484026916d19ce01546068023047a00828b6c00b23d145261e381fea127424c60350b59972324c2e68ccca163156485846a398fe2fdc5e683630262430a2acc121067219dc8eb86a30f3615642e6919a8ab31a8c2ac82ed192d1a8e8eb800b0cee42d48da82ef0d46110489450b58cee11048eb81210672002c02686770cf2452485781990d4602d406182ed219245b42e68c7f17ee2f3411a83630262047c37487750e2242d4143516da15e32745f281d7219543260268c071956323c0eb8363219242da865c6770cf2002c0cc80c3016a42bc0908339009a01a423985cd18e22eec8658be4a2b71b4404e5149801619e489482ed058244de18e80a48d4719fc33b86790d4544a60909172a1970d8c098911aa16f01346038bdb1802323a854c1d7180e2fdc849c5cd17c930061b191288d4743540cc80c30d4602923a2c02723ed1a8e05580b103891566090800b0cee19e460d8c97226e06620a5c1d703b630048578c248243052c09090b70d3d04860908744886f0f1c511416f8336088a090c6a30ab204840a5816f0cee19e4676912b070e320c2208d0508e210dc8a44ba7a2d22e9a351c6a30e89321e33b9204923f0f1c5d347458ab2048433b8d1d08e646ba351c5590296436464b915b08e2462465245598296156434f891f0ab3048467686a30ab11cce3028af48ab315648da812119411566090855919da1a8e0b791168ab3048467681210e660194026809d0da21dd43b386cf0ef61b9c0b786a3190e1562351c1210e66019402687450d46052c0b786770cf619f4650861b1a3a42a484985b6a1530274365877d0e4619e4524822f22d20b0c84ac2c7060d328e16182c7215515662ac8c888e8b04843998065009a0274365877d0e461a8c0b78ced219617d2399c1d319d91a8e0a58cbd0243052c33d867d024211bc2359095144a45b430f846f08d64254651816f0cee19e42fd82f922b6110426c8ceb18fe2fdc2aac387086f0d8c4e54121829642dc34f9115216e04840a5867b0cfa186c0b790a9216e04840a5867b0cfa186c0b786770d4642dc032804d013a1b2c3be86b30242425402c8065009a0274366877f0e8a1bc40b78023000e000c012843102f210dc5d4844303360b1c049443780ca01340b79169215904860a5867b0cfa42dc30d816f00ca013433b8cb3199a1ccc0e98441236a32e404e8c750d9e1dec3738121198a473421b412189b21324090443783a60194026809d0da61da43bb86d10eea1d9c366877f0e8a1b2c3be86b302de15542f9847d086d473657885e915e944560e981d10fee2fc626c8bf0a19718048b4830ca16f052c858c67b0cfa187c2fa50a98f3628fe30385b68e6719dc33c91c9147d1a8e3038af48b6f19dc57a414b829646d417785b70d4617fc399879b08e642a2399d1f30e6542a68a78d048d4711bc2359193212916de0a582ef001619e41e185b7029646d40b786770cf233b48588ca08b6f052c177800b0d46074c2db91cc8d471a8c0a5800b05de432a351c14b05de002c3519193215216e467950a985de46d4399c16f001616e433b8679194a34ac22083870e663422351c065009a052c04e91b502de) (q (ReplayFast.packedGroup 6 0x155421b88fd17323222464d0b5239240da157c17521b20aba45ac0a701490abe15780a30bf619ec0ba90fc8d4b19ec0ba83e90d490abe0ba800b0cfa0abc5b38c9d070e232449088b505ca0a6c66a492582be3352491c46d0139248664e8cb900162d9c33f867d0cf20b9c5cd82cb1a0a1194490844b19f9232664e8387197219ec1f48c41078e19e451348c585360b922e5c5591989155633f867d0cf20b9c0e08555070e2314464851b1892172c5d148c98cee19e45118923078e0b2c5c348c58cee19e461a8b95198a067c28d88c48aab19dc6498b91186232940cf83c70a36232221bc00b0cee19e45aa8b59169640bc1c38436855f05d433e8555055e31c41c38925147222d4172829b18f128e663a8c71190619fc33e867905ce11945c684470596248236ec6dd191124961578c71070e05d463a867f0cee19ec33c83e9185e0f1c511851b145a3222157c1750aaa074c032867d00a228e4512892514c60e1c11a88b5058e0b94157829b0e3e1da43698a7d19b122d601c80ad1169249633b85610ac6153433f867d0cf20b9c2328a63070e2fec65e8b9f05962494491842912412fee2358bfb0a32451c5bf4bfb88d601440e98065088e2f4e04e86cb0efa2b7e3a6848094c732842359126944b01440e98a2514c60e1c11a86dd1a2a11ac56f46dd944a00e4056867f0cfa146c52c829b05ca1b7256fc0ad00ca0274366877f0de21c6415782c7226645e40cd8bd3017205da531c039015a074c032867d1926329465084710a36027452c86cb05361df4172874d011e32a42218a298c12120a512c67f0cee19f433c82e708ca28941c38a63145232f468a82cb0a36248a531c67d05ce19dc33c8b951746146c4918b8b0536296633d83e5174d28a633b8679088e248451482cb0a363312512c67717223294650851b144928e60ba85550cfe19dc33d83e90c8223f4516c56112af13ec2c248fd80a2074c03286a5070e08d44ab86cd0efe1c6415782c711f9255e53e91e71a2923f601c80a7116b19fc33e86dd95be023a352c67b0cfe160433b8c931862329465083c70a3615a453146418cf605d41f4867f0cee19f423281c10c8215842c284cd1169190633e82e70cfe19dc33d86790b0219041c38cdf0a3623145148a391446248c03681fb170d190633d867f0b02324c5c88c31194a328422383c70ad229622aac1d300ca002c5a98b6b16aa2d64028846b070e08d404e86cd0da21dfc3ba86f10e321cd415782c705960b2459e8b4f008615548bc80a91682022c05c85b9833605da2aac38703a6002c33f86770cf62d2c64383c70ac231442c28363099a2d120bac6790aaa028c0e38175183e303c0348051235245cc61591c703e20b042398c0d17060b1c01786e9088e30820bacc5502ea002c5b3829d19a905d633c8555014616e4162801f003a0b04163867f02ea078c0f881c1238e0aac31b86dd216201940e386310c7e19ec33e864112ae119430a85a90836106433684bd1392341c47e8bfb06c6320c51686a491fb19fc0e088fd02e2458c5d390bb0219272633d867d0c2a34745d48d2f088e2a722dcc5550dba42c42dc48dd80a2477a2dcc5b90cf223741c3900f0cfa19fc6478c0706c6272456fc41908bd23766558c71215216cc65441758dba42c40ba82ab03e223724e5c00b0cee2d4c5a2902f1a4905d64e58387214e05d24e5cc7117ca0d8c56f41758cee19e44e789cb0b9a05d236ec55503da077c33d8d13053a1b72689c67b0cfe16040058677205e2dc45b58d13169542c68d48554a15301940e38ca118e22f94235836780a20d8c1b348c38a26161245ac67f0cfa19e423281c1116a0e1c4e48bfb06c6320c61788c317192fee33c8bdf17f6230c5bf48b5994230c46388b9117ca111c0cf83631169344e2b48ae099bf19e45d18c491a2a230e0cf84471185321e33d867f0b02002c33b8679205e2dc45b58b4b0ad228e24e4c6770cf2273c4e58429139131560058bda90bb0e1c68945b980162d541c38c548aab1554005885c8aab321c2aa82ed0cf619f466f879b0b72489c676861519ee180c2db4cdf80ca321c33c855505da0b0416381f1238e0aac33d867d03a616e485b90b10c2a23746868c7f1a1e3414646c60313c316cc59748dd8cf619f430a867f08ca23744f08d0719be0d8c2db8c830c063232683d0a9143617a450f49e1991e0d8c33b8d1d1a0e05d422389e0a16f002c4ab8b66a163155433c82ed058a16e400f867b053a04ac0a686dd87ce1b724abc00b16f211cc5a9805112ad42a633b89f7142210a44f14c878aaa0bb491885fa91bb19f433f84650cee23745fd8b7f144b111c54a495780162dac5a78b3d005e111c374d13b00e515562aa911522da306a2aac00b144a15548b986e917b619e41c3895718fe2fdc1b189d492af0e1c62a8c8712ae0d8c14e8beca14f445c66fc51b11ba0d8c6444c87870e19dc33c89cb139e10b484985cd0a32323a5edcbdb16c1255e4ab8c8e98ab002c33c8b53168a45c45bc46e98aaa45cc512800b16aa325c6388be500a202f41b181230dd21dd4388829918aa2f36118828095bf19dc91289fc8aab002c1798bcd05e6289456f85b905e62ee42aa4bdb853a33422aac00b0cee19e45a98b4516c240bc2aa4adf85e6002c5dc8b54944b19fc33d8a2523ae45cc51d80af09b2) (ReplayFast.packedGroup 6 0x42bc161816d067201a42168c9517da075c21b8c79217e42ca2dbcba719aa15662148bed086e279a2aac42913cd10de1b18c788587013c0288be2855f05b419c90af001619dc5a98b6716962d140288069039a0d8c8eb8b7908e617345aa8383238e07c41638b4f167a00bc374842913f9052e005814b055e2d1c14a8c16855f052c00582af02960b0c21b8555052a33548958bfe8aab0b0c0a591b52256002c5ac8b670cf619f45bc861b0aa910de0a591b500162d5414a8c948587052c14982c28603077c05242c380160a445ae42af96c20a5466841758e8e0ad20a5c175055e307c180814b182a3084607805100d2306c2ac82c30b6e29f2161cc2108d6078c0058b470d961df43a682c3182e057c21b45598cee078c2b08c15184211ac0058b47015a01440348c1b0cf60f141f28219053630342ac85b783ae2f722acc00b168e42b436882c722662e0a0a5c301055e303c0288c1f00d205d460d814b184a15646158c1f00d230540058b47067219fc33d867d0c36308451f89230c0e10a43658aaf0efa117c3a6841d208615946114559984a460460d814b181e014460a800b168e19ec33e8c2112461b2c3be874d0ab2305c0af861f1852182421b80a30bed156660d814b182a014461289230d961df439183c505860c32180c2af183e05d460a867b07d2302c60d8c0f06720c041afc42d123d0c06034830105863082180c1cd00a2319a161c60918510abe0ba8065055e33ac63d82c30f3645f4180835f19a2002c5b0829b18be08c4028921e86030c04161cc7b1966002c5b082c319da156462f829b19a11566032835d06bf07445f8435d80a229f4365877d0bea17fc391860105f2476418442c398f601943fb8cf308e233440058b610536014433d867d19da33ec6598c5f192e0b2416190aa860333cc28d879b196619ec33e861719ee18142db42c38c1233da157c06502ea002c0e982af06ba0d7c0f182c316ce31fc65c8d0f1a0a01442378607013a1b2c3be87230e9a0c044928437815a33041154301a2ae32e2161c2af02ea19ec33e835d06be186c0f181d300ca10dc35184730ab20b0c52c8301129a31e466c842900a2181c6088a7c86032a143038cd8858705d4157835d06be078c21b86a30ab211cc33d867d0c36074c032800b05862d4c64180ad02be181c1158563090e1d5c39b86d50ffa29f2161c175055e0d741af867b0cfa186c21b81e30d4611cc18085590c62190c31b86d3015a057c14d8223045615d433682c3036a0d641bf42c380a2074c032867d0cf20bac161822f149214642d985ee8da7002c5b5860709b22d141b18a1e860305d4157835d06be10dc18088c90cf619f430d81e30d46155405680a48d47074c0328ccd191e3474028846b013a1b2c3be874d19ca002c5bc80ad02be08ac69785630b97182424344378cf619f430d81d300ca0f141f2843708e615642e58d190dba320c186872b0ed21b4c3518a7c8dbb18fc318829b0cfa16a41bd8b39164a2cbc50f85bd06c617be26c8c048b97002c5a98b6b00a2172604e86070bdd156633d867d0c3631d465e8c8d1991147628e862c8aab002c33c8b5516d60e1c2e6916e886f0f1433b81e300162de46668d1d015a0a6c235855510ba2ea4163913922650d7e157817506be343c65c8c7f0cf619f42e4435f86be0abc0ba8559086e172c644867b0cfa185c39945cb8cf619f42e545598ab234aa1afc2af02ea19ec33e835f18fe32e468785c98c2e1b74686435f8cf605d41f2835d055e19f41af85c90e6a32242e5c6170b951cd62e484370cf619f430b85cb0e6734a436ec60513c11b4616790ac8b9719dc28d85b715e217a457545c9886e0f140e98065001618c433b863f0cf619f45bc8c8f1a56057c14d80510a36185c2d48d2f0b960d8c60381df0b91172e4fb89f90b7627d22e4c6790256007c16182c72149155663782cf10b910de662851b199a31d433b912d15d50d7e0ba835d00160d7c36e8b5286bf05d41ae835f144a272a1afc35d055e05d41af8a2514750d7e0058a2516a90d7615781750cf60fa42aa835d18fe32e46208051078e1ccc68481ed17ee0d8c4ef435d8aaa028c33d817507d20abc33c835d0a9a07b45d38437058219041af8c2f17be0d8c4ef894d0852172a1afc2c7174e14740e980650da20f1c53b842d10ba172439a8be306be277a42ecc8f0e6b014485646d1974e147433c8c7523c2277c4a690250b9727545d38171118202244f344378cf60fa433c88c9086e30bc6188c4f17be0d8c42e4437974e074c03283c714ee10b4849804f013a1b443ba8735086e173428c8c70886f074c6478cab06c631421aec67b02ea0fa421b835d0b95155633d817507d20abc33f86770aaa31fc65c8c4100a20f1c3998a2d1a111cce62081d300ca19dc33c91f3013a299c51386cb02e21df437d82030ad234122aac67b02ea19fc33b8555116a28b41ae46a3809e13645f1435d8cf605d41f482af0e660d7435147338cf619dc33e8c4f1892146c30b873318990d7633d83e90cee0f1c47e8a670cf60fa42ac851d08e601440e9806506b923f6695851b123d22d633d83e90cfe19dc2ac8a2d19891a9602882828c8319f433c90f10581155633d817507d20abc18088c90aaa22d43204555801619e45bc8b55169617341c39202886f05d433d83e90d4a))))) (q (q (q (ReplayFast.packedGroup 6 0x18dc7c085b7023918de38c877f0d9a18da367c067056a0acc11982c70ee63d0a336c04d070e019c37986f50ef61dd435b871d056a0acc00282c70cda4574788466d809a45e48fb8e3e8b6f04b409c83831efd1466185805114360ce41b18e651d3a356c74a806503a60e1c11a82b50e361c6438f877b0efe1da435b87070d9a1c9439886f70a32145c2db8eb70cda39cc351c3c7075d19b60e980a903c619b41e2867f044604b40ab90e31c4519fe032819b036a05dc05c8e228cdb078c18382c70ac245e42ba8e231d6a04fc87145b792463aca28cc06502fe05ec05a80030172066c02a8e23025a0104085834506a23a0416482588707078c2ba8224861716dc28c833907063d947b08d8d1db23a2c6f88067070e01340e9802505960acc38d87190e3e1dec3bf87690d6e1b3439286c7013a43ac037819b033e06847888e3f02ae18dc7c0830b078a089c2ba8f7f0272015a185c30b08f23df231bc04d0ab3248c7be438386c60e0c73245198ab216dc03281d30a323d947b08d8d1d1637c41c3804d017a0b2c31b82b28c8315d41134637a2221c6a28cc05100ca14641c382350bef0ad438d877b0e1e42ca28cc1d31d2a364486181391f2a13247cb85190bdf11b47c945b79eee3e9c77c8f8f1b3638240288065046a009416585cf0561156676c8eeb1bc63b8c0288063059644722aac42f05690d7e1af86f2886f158424e8534885f46ac37a438380ca01441b18d5b1d2a37641c38235004a173c15a435f8ef61adc02c435d8d0a0f9219ccf6b05870d8c75242af8e6e1d2a0f8c77d0ddd052e1ae8cd502960d74668414b855e052c0ee90d5035e43ec034816d215e0d7419c867b03e20f943518ba7085a10a416191b517da013c0eb835f051e2e2c62e8bc3172e00cc374435f83e20d7465742c3829605b4857835d067219ec0f883e5055e077487d867f0cfa10dc2328554855f0d74668814b03e20d742db806902da0ce433d83e5174e10b415791b5051e0b0c6578c3903ae013c1e3910d21590b0e03490af17be2fa42f783c70bed0abe0a5816d215e0d7419c867b03e20f945d3842d0b6e01a433c82c3086e1564217835f0146071c1c18caf0c6e30e48778679078e42b404e89c70d9e0ab43bd8bbb0dce0aba31bc14b0cfe19f48c18464870742bc8f58be886bf42bc0b683390ab21b4c33f86310cee190c31f867d0cf243540cc801f018607141aa808904fe100c2d3435d83e2052c857800b06ba2d9c6758cb917ee0a5414d804f18fe31841b1823105021c4c3b486c706be077487d90d51736066c03182cf005e01ba1afc14b03e20d740058b67052a31fc14d8c61046233ac8578bf7009e0d8c140870b0efa1c8c65c816d067219ec33c83e918820f1c4e38307055a0b1c1c18c9c86bb05b419c90af0c62190c33e806906be0a5414d82c306ba077487d80ad02be4354175819b035e0e0c1ac86410daa2e2c31b83c50432465c034867703ae42b4238842d0ac232241b189108c6f18c431b867b04560dfc288866c8dab19f417582c300d219dc63a8bbf172a316464991e100660b34118828112221c4c21487690d8e01da320c2c317c62fa46028be116fe2eb45c58231005a01bc36186c108571dec3bf87070e1e1c9412d8283077b16ec184435da15e0b0c034816d085e24ac63d8c3b196633dc62f81cb04620d741de80a303d233cc8f18a490b6617fc3cd435d846201a40b68339016a030c5e3803306ba2924141842b0e650d7603485b30f360d74676442f8cf60fa485782c306be01a40b68339174e10b421784290bde075c39580a3013e19046178363217e4492320c1d7215e0b0c32091830daa0f1c04e90ad0d960b1c3be838322661bec0cd86dc8c83190439a83c7171642b239acb9518b2324c166802f0dd11cae85782c30bde19dc33c8199016a030c3958c2f185a2ec41b1823100660a04399c01923321c4a395c6770cf2066406190d50336075c85782c30daa0f1c04e90ad0d960b1c3be83830df61b760ff812f176a0b245dd46d5858631d45df8c5923c208c486882ae8bdf42bc5ef8be917c207341e390ad058e0b241c18be486bf01a40b68339215e002c33d8b6116b22d14351804f03ae0fa45a585ef078e0e0c163835f21591a8e03481dd21aa06bc0cd90fb215e002c5ac8b45167a2d0402781d7005a1a8c03786c10efe1b3453e8b6a8d47002c16382cb07062d522fbd1b50f7e464c84945ef80d242bc0058b59168a2d2c02781d7078e17bc5a080b7025e17dc0f48b7108e2437a2fbc00b215e2d14027920921a917be0058b5516b219f48c18b3d05ce0b2c49742af816e04bc08d41f1801607c4148829316b907c60a5800b03e22f6c33b867903ba066400f85ef016243ec0b68339215e0abc2fb904b0cfe19f423286a28bef18c433d90af02da0ce40ee90fb055e18dc2db866f0c7e0a6433e85a9086e0c5419485f719aa19fc33e84651a0e2722157c3dd053a0aba2f7c679236d15562aa8ba6886f10dc5f645b780162d72157cba7001619fc33e8b5316ce2d141b1842908ca279a0f8c00b17b6052c0b690af067219ec157829d07ce17bc0f8867f0cfa11942db45598ab22e9a2f7c14b055e0a742f746d380761b4a351c6a319a91b4e33f86770cf2450a351cba7212610a44f3836318e2173464745ef8cf60f9c0a58cd5174e) (ReplayFast.packedGroup 6 0x162406cf031ada13ec77f8efd09b204fc304857b0d2a21421efc3df0d1a177c1b7827e8b9f01442e747fd81520e1c2aa819b011a022c11282230bc61a642a1868d0ca619445e5880d12e90d7e101830b1b1a3b641af814f1ed50d7e0ef812b018238fc01380b500360e1c0e9804d18fa019c37a819b06be05da37ac0a9011a022c11286f50445156605a801b070e019c15a85550e32066c3bf808b0e4a4252101c30b04063bac2ac8f648ee7077c0a6812a8da3019405a80c102ee068472145599f0e019411a8387056a1c643bf86cd03a601447d4809d08da13647d64203861615643fe8ee303a61dcc78a83c704063e2c0a88df31dc60194028891f018204ac0f6829b1f2e3d142f786d0923f37cc720802d1e2a3b8c0cf806522460b3c14d8f4484073c541e38ee303a63e2c78a8ee300ca01440a8829b123e030409581ed1f2e28940cd85ef013a1b2c3be86fb0836080c513c5671f29289601c80a72266288e04689f98bc60b9248fc03905363d141188f99014e3904019891f13eb0b1c4f0d13313bf023c2a581be8fef1404828477383be053409580cb01821dcc6f98f8b1c8200b40568c9b05363d147cc8231059e247c1e2835911891dce0a681df0256006c3fb81b913be08c43b949df829a077c095801b0182032c7c58e41015a326c14d8f4506b23e6401988c5078a0f7c3468f930c12247c163808f08ba176c2ef8f910b362c7248fc3070e4e1dec383825b0b3610647c848c584560dfc34884fb20a110ae028871b08561c623fec067046a1ff4462891f1bc63b1416589d585621c643bf87251191247e11a891f1bfe3c744e5c2cb033e248247ec8fd13930b2c6ff494d816a03042aa892b9256067c0ce8dc2925737a40d08e34923f08d448f82cb0592249614d8dea923f05440338387056a1c643bf87250e361dec38388c91bd224840d0891f007638d2490c067070e0ad438f87690d8e1554001806e923f066c6f481a11c6a0304085834506a23c2c0178258918b247c779823500ce0a6c76682c9118a0ac248fc23500ce01440e98387056a1c6438f877f0ed21b3437e86f7123e15540bd80b5017224847238f1d028e0f1c101812b013a07b42a78fd292431c643bf86fd0d9a019c0288151118a04ac164829b03da3c2c7ac83c72365247e053819b22660b1c46248fd8e321dfc3928f1d11930f1c18348c58e321dfc392830706120f1c79a88b58c123cba3fec23500ce02b40ef814d025602d406087fd116a378c71782cb005a05be15887190e3e1dfc3b487250d8e0c1c03783c502dd22d611a8067070e155415a819b0e32413c3bf8725116a37fc0d08e46916b0f1414d830710bb0b2c1648dea8ffb05340ef812b003602d411a87f7033615543fe81db09b23c023fecef3046a019c028829b1d9a0b2415887190efe13643668f0112463bf22aac06703a60e1c2aa81768fef02b482790412266023434c85e3118a0f922accf611db2074c1c385591e220f1c1c387f71ed5109603387010dfa1dd43bf871d0de210923fbc06705363d0c11982c9231e0ad23a3d1190e31156603381df029a04ac00f801b016a032c0608e3f0ab237c4165802d03421cf68d182b28ab302b463e8559209e4104899808d0deb1a6480f4559815a019c63e819b02ee1bcc37a877b0eea1cf438e82b50566005c0028233058e3d0c047829b08860d5413f859708060fec7bd430b861615647bb8fa71f1e1d1c77c47bf85920a6c7a8474780ca16da33fcf5105363eea2dbc5b71f7517de16391788b6f08d414d8f511fd20b2415887190efe3f8c3928609061115662ac8eeb1eca3e1c2fb8e9c8ab316dc2ac867f0e8d1dce7a2829b1f1519fe03382350cfe39946ec8387056a1c6c38c877b0efe1c1c38787251d4a0b2c11a805105363a0401791210612096c2dd8eb88cff0d8c11a806700a217dc6f182cb21e917de1b1823500ce01441c385f68ab33d8476c8e8b1be2019c0e98387009e02f416582b30e321c7c3bf87690d9a1c9437b81770336067c0d08f111c7e02b40aa8307078a088c0f185591f0116de2db867f0e8f3b8c74a81d306c61d1c7c5474b8bc6117a3a3c0bd00a247c4028829b179a3d1233fc67f1cca0d8c11a806700a242cc387877b0e360ac41648ecd05363bca33fc23500ce0e1c15a871b0e321c7c3bd877f0ed21c3c39286f7070e074c02890b306720d8c33f829b1ce63a0439ac3c7218119fe33f80a7226600e404685e311891cce0e9805106c646fa2dbc5b71db11cae05e86dd809e436a2dbce8b017a074c7b0838700ce16dc0cd81770dea1dd438e82b504663d0c369c29b1ed516de05391330d9e0b1c38c877f0e4a0c247c185198c123df2185c30b0a323ddc77c8f8f1b363aa40288065046a07442db812d026a04e40988f251fca392405486d28b6f02f40e8823500ca01443748e490b6e1b7479245b78152443c16385b68dc702f40e886b30efa1b8c8ce46e9817a0744373c051242e438a36ec13500a22eba36ac92308da15a4365877d0df61d34102830509091b4e0da910f07060b1c7f3866d85621c643bf86cd0c6f248c7f145b7a1b60ac228cc30b0a323d947b08d8d1db23a2c033838703a602f433681770b6e3c4409a9221009a019c15a80051efa01547c186b70c121dec39391f88b6f066c026806701521b3c38d877b0dce)) (q (ReplayFast.packedGroup 6 0x41d2336c65d0ce118de32686748b9f011c55145b98c9a41122d4c64f0b510d5e329835686b3194c1ac439d8cf20e7225fc651097d14c633b85308a6719dc29945358cee14d2297c6770a5d169e32785a68b5f193c2d745ab8c9e16aa2d6c64f0b59131632884c48983194426044bd8ca212f2261c65109850d56329835486b7194c1ad43538ca60d4a2dbc64d0cdd16d63268672874719e41d1439f8cf20e7a1cdc679073514de33b853686bf05248e7430b8ca6414a101c00b16cd03360058b74813b3e142378f7c80b70c2c04e8f771f4e3be47c78065046a0334792805b1c120b2c0cf82b10e3e1da4363806f004a00bc33f8d9a80b703347928ef903923e3c03282031b360a0c724805b02923eea02dc0c100a204ac0f68fe706be0b1c8b2819b00b605042da405b80b61adc3bd86ff0402159c2da435f846a01443364283839208d40328051017204ec0ce802721c61acc3be869d0dde1c2c00c82830ab1080e10181511f75080e7d380cd1e4a3be40e48f8f046a0194028835f019a16dc09580cb1e4a3e3c7d382031df2072411a806500a20ac438c877f0d9a18dc5568fe68b6f3e9c7928ef903923e3c11a806500a20304095835f83da3f9c31b86cd0efe1c6415882038f7e3eea066cf8f046a3be40328fa706ca39240668e09059600b40d091a4819b03340a78fba819b0d947248ef90406366c0ef8f8f046a01940288ce90256006c06686f5033606e429a835f013607547f384cd1fca04fc87186b30efa4534437435f86be04fc2dac4d11fc90d7e01380b9046a019402890e30d661df434e86ef0e1600640bb828382f24484859858f09220e2432d862c840701947c785b71f4d0276185820306be0a0c7758d931eca3e1c6fb806503a601341c38235056a1c6438f877f0ed21b3437e86f7013a1b447d083851e2e067c2ac817b1c86052409581ed09a23eb47d5854f075f0504100438583be053c095428385060e1476c8de31dc63b1403182cb046a27521c2c1d3070a01442da8d911be63c5401283c7033e0ebc02ad1c500a916d60288065070e08d438785b9129a0ad438d87190ef61dfc35b87250b9e23f435186c10aaa000c02a85b50d951b06028819b0d822034365cde90282134470646c180a2339c02a8023004a042c1a88dea8d4738d46e182cb1191173e6be89cb1a7916d61658920870b01947b08d8d1e2237c41c3819f004a0b2c39e42838b9e3b8c6f98f611b220d947208283046e08e41ef81a11ec2364402881d300ca009c05c90e30d661ad435b877d0efe1dec36586ef0e161b0436c8727013a05dc0bc807101ce12341c2830d074e18b414285b51f310e1623c8f9285070f7c0d0805103a6019401380b921c61acc3be869d0dde1c2c00c817702f212441c282828b9f0d9403386a31c5e3b646b68de3004e08d416585cf05611a8e033836503be074c1c386a3046a0ad438d877b0de204ac096814f0e251bc60338387046a0ad438d877b0d6e014405a85550ffa1bc46e1880d804a01623fecd49034234f2351c0671be238fc16580b903420acc217817686cb077c0a290d686bf080c185835f1dd6364c7b28f8700ca074c1c3804d046a0ad438c871f0efe1da436686fd0dee3e841b28f17013a156472181490ab2390c0608065025607b44068fad033605ec2a784d1040205047d5455980ca02e40ce817686cb077c0a7812b003602d406580c107461ff21afc20306160d7c7718f611b22074c02883651e2a0f1c2ac8e410d4605247c547318ad647ea351c0c102561a8c1d7c141075d1a8e0f68f97078e434c10285691f25156609d819d238a438a1b2c365029e3e2a1b2c1df19363d84095801b06ca1bd21efc13f075f13447ca436583be04ac0608e41033602d42688f95027e009c0e9806521c61acc35a877d0efe1a74377870b0db205dc0bc80e701ca0e142468283046243ca141c05100320a04141858f06c90d7e101830b06be0ebc1ef85b91ada3b142ac8e2f02923bca2dcc23500ce074c1c3870f056a1c643bf87310b7205243518f1c8b730e1c0e986a31c690f7e6c68ed91e22074c1c383c707be38fc0a48f6a875f16e40288235075e35b476285591c5e03040958ef303da3c040608041078e0734033880d033621443bf871905620b2476683510222247c04e86cb0efa1bec0ff814109ea3bfa48fc46d1df9214637e81ff0282134477f480d813e01040859165011a0d444fc4559878e073402880670276438c35986b70efa1dec36586ff0e4e027410291f908f63bf21d7c23500a2019c0e98387056a1c643bf86cd0e621c3c2ac80c1025607b41d783c71e66248c79743af83a60eba387c067046a0e1c15a871b0ef61adc02880b90aaa06746be86f1804e01622acc067046a0e1c15a87190efe1c94366871b0ef61c3c0e980511c6a0f1c04e912123f218042f68e550bfa02840518559025516e60338d8d1db23c440e98387078e0f7c71f80c10256027c406877f0de21c6415a86cf002616e2406c731075d0f7e09d819d084a07fa1afc06704060c2c1af823507be04b40a781450e261dec38d82b5070e3bca389c6b71b2e438c72343df846a077c095801f003602d406580c107461ff47178ef303be307437a81b91ada009c11a80510152019c2e782b505620b1c164808f1d9a0f7c115880d074e42cc38987690d76) (q (ReplayFast.packedGroup 6 0x18247ea4851853619c40cd8ba2890b382c59e8f5487b714641ed8d7d1e3a08d414d8f0b1e6a0b2445a87be87b702a402d81e107b604b428c83a510a2080c5b287791a9223146c38043174e0b1c0478d97088602a40f0812d07a608ac6cf84851396356a242c56300a2019c0e881331b4215d46d1846d0e261d345cc8484974f08d43df8b991b3d2e5e170808e918b0f2c4ba485180b61464462829b174e0b1c8bc829b172e459c0dc9179053633546698850972f391c75281331723106c7e848c5854202a409681e1046a0f4c3388b91036a0ac43df8b7f0e362e0c019870708560964685834511890f6e28c823500ce016c1d283db172e2e6e6f48a59859629625cbc235173634f416582b10e36476c88f86c7172e0d946ad8bad83a22ea605e811c972f34f43fe8b971a912e9e11a8b8b97161efa5d1c23510ba1efc5c18b3d1c2218247054b9b874a2e6c14d8dff059608d40338a58973f15140e14b9b874a08d41e5806712ea46441658dea972f00b403743db8a32016c1ed8b9b1afa2e8c5cb8b9f0592207a5cbc235058e44fc3df8b9705ca178443f85bb1e69288e053804114452e8e0ac8f1c973708d403381e1015245e40da82c723220f14111815502ae365a1edc51907b635f45cd8e348bdb17b405282ff1e6d2e6e05c8b9b22ce066c1fa8b9f972e3c2a5cdc039014e2e5c78582e507ea178c0cd808c972f0a6c78e43f5846a0b2489f83f5056128e62158f3493eb00e40538067078a27d48c843db8a32016c1ed8d971a9202e405481e100a2019c1e98a39058e0b246c380430116066c0dc8b97029e084c6ad81d11b3e080c86f846d086e368a5ccc6091b492e5e5b28203015207840288067045628fc3468d9f0aee368c0ea846d22b625040bb8b8787020eea51cc3d314712de60e8811c947308d415887d90e4a0c240f08a251b3e181c6d343f5846a1c6c38386db23b60144033803308560fd21edcb7900c2016c28c82c9007202a4163808f22ce06e45c8805107b51ac600f80cb06aa09fa1edc0a9088607840338cd51e9e334c7ea8b8714721a341ed822b0ac615dc7e78fd30912075423686b0972b0bfc0524b91807202a4163808f08860b240f0823507a60a6c0af8f5b0456158c7aa860909121d443a791530fb2451415a85b307023d745c6c2ff07712de602d8b790a312e2e5c38fd487eb00cc353825b01ce163c1fa859c970f18247e74b839eb618247aa4b7f9ca618247264b79846a019c8c88b45874a0f2a369c381078a0ee228cc6d31e22016c28c8d8d168a3daa5bac20508f60c325b8c1c9033a009c02a4b45968a38fc1af8e8b16d704d4371c6e3241d2d9e02081150216024c00f906104fd2d861588b5d8e362d66880920e96ab04d405e80570d66442c3ab4b5387aa0eea5a7c23300522d2e1588b47887a015a5a2c04d0392019c0ce813b0172009c02b86b30d6a1ae40f8871321421adc0bc80e7040212345a0c54f0a3d2cf60178233154b01bc542d1a105611b7636e82b094c7447c08e497580ce0b2411991908da7016c4ba8df105960e945318f43150a38fc0d0802d00de1b0c88086d31b1a015c098813f1d1613447bf4a859ed60e946f88a631e860b2c0f083d302ae0a6c6c68025150a02841dc838105662a8e21e8058950b00941658223033629f603786c314ef440402c4a63859607cc033823314b30f2c8c84a4980860b8422e808e947f0b8451c881f060a213a51dc1d50e2528e602182e1011e176c447497592ea3daa516c60708de120a512c2ff078125d628c8d8d00b6078463f8c7d12ea38fc4eac1570ef125d64ea814f12ea3a2a4eac3d312ea3a2c4e5d16101960e841dd4975804e02e40e881312431248e3598921a216047228cc5191ed523f6347903890a300e43b9801f01960e841aa885105c21a341ed83ba90a302a4047827f101b177c3fbc40308bd146614d8f431f060b2411985190f7f452c158405b8296016a3bbc1a10eed1dbe01782cf0edd1ebe388905502451dfe0cd808a8efb15d43bdc5ef1f2d1de602081b50de91dde05c85548eeb02f4091477183aa4382398c04d0e611dbe03191228edb0144524476b839644223b4c06723791d9e23687ae8ebf018c8e1475d8c9a41423adc54b15491d6633c905a8eaf072c8ce47438396481a3a0c06321d51cf6326903a80b3013402c4057809a015a0bbc06502ed0a06028828080e7018c039407780c601da158c067056105e6032817882ff01940bf406f80c601ba219c069086505ee032817a850f0144143428580a20a12091c04f02450476027811c823f013c08f411b809e046a218c069086110d6034843480e3018c038407580c601d239dc47d08990ad603382b48567019c159417d80ca05f239bc64d0fed1c7e3bd876c8e331dec3ad47078ef61c1a36dc77b0db51c4e3be91b08d3b1df434e470f8efa1d0a24ac73709291c2e39b87788e131cdc3b847058e6e1daa380c7370ebd1bc639b87568ddf1cdc3a046d98ed21dda368c7690edd1b363b487088d971dd43b346c18eea1d7235bc7750e011a863bf86a08d5f1dfc39d46ab8efe1c1224ac7590929006635780188d4f1aac00c46a38d4e0062350c6a100311a7634e801880ab013402a43ad870e074c1d64675809a072409d8027033a0152339c051216515660e485588ce307848af466f8a92) (ReplayFast.packedGroup 6 0x146411a805100ce1ba453791db13bd1ba6005805b0dd21c8409e8b908e43002c02d86e9033a00e428c823503e607242598720909f213c182888e8e430ac43df871d0d6e3f3c23d82008437002c28c805b04361c84050809f014e288c1bc83c094470d7c6ad80bd0082072411a83c307020e84217833b0686066c085477f858e1dfa390c05b0a32002c10d87210392288c6cf43d587aa1a32514c2ff0bf9288e020823500a2019c5118a6f0e26476c3a682b1058e023c2218a291b492e0e6cf8a2388da11bc6d186411b4d1c861af8041039208d414d8a2303362e0c21783810e422e6c740813708363d5a5cdd0ff12e91c860cd829b0e412dfe0f78a248e432e0c0e4823500a21c845bf4b83846a000c05e8e811d720b2421582b096ff019c537871323b61bec3a682b103fe0b1c1648305011e3d5422184828e4308d439082b105923d54236846f1eb219047ae472183921c6c38e911f12821adc0bc82010a9e106c3904aa385921efa511ca2322cd27d62a7811d23ba05e24f0c1c90e3a1adc90949df856212ce16384b28e431c840f78ff90ad63fea390c0a505fe1c84237856b1ffd1c8608e8eb28dd33934236846f1ca23954320c1ef1729086e0e482350436029c6a4819d017210bc1c0909087eb1ab48ab8a4c843707cc11a821b0c820ac416382c907e91906028806703921f6484e86411a92367c097813d08da356c6d084cd1b45190639086f1074a0a6c3208b831c763d54097813d0ece3a047ab84cd1eb1190638d9153228a08d4140865b0e3a250416487bf16fe04bc2ac838987120daa10dc23504360ac416482c703e60fd61fa8d87008612ce4ef808a87eb07cc01c89e08437072438e86b71282086c6a4819d0ab20f6e0ff838121fd086e11a871d128207cc4fa829b04361efc1648e3b170e156210dc05100ce07243ec909d0e3a1adc5bf819d040211ec1fa416f82ae088a005c519046a019c02d83a500162e6c00583db0a32016c0f0816f01421904096821b149a1acc02b84b3004a055c6ff4641846a1ba43208bc694b32a8c1584641977608d403383a507a60d7c52c81e1046a01447058dd903a202f409c8e0d0dea019c15a871d0fb2250484e817708da066c3208e0e977708d45dd8bc79bfe0b2c5e3911305612eee0f083d3149a1acc5e38bbb1b852f1e3598bb1804a0162374c23517621ba25dac057004a37fa5d8c1e107a62e7e5268b4b8d66483a526c235222628e615a86f587020ee2259d0e300ae00946e1416f80160f6c28c823500b612cc0b7812d02ae1ba66ff8575859600945a5416f83c208d40b786e91bfe078411a805100ce0f4c1af822b1bb2074409c8e0d0aea382c707846d14de476c5d846e9846a07840b78dff06be2ed46ec4579817a4372259c00b07b61464259812d0af204b40a7866b0596370c3748dd88cd708d45b044b38a3208d41ed805b03c205bc00584b31bfd05be03382cb004a05ba2bcc2351bfe391c16590e3087a0ac2259c1e107a608ac5cf822280170f6c28c805b0af21bd40968bc71c6a3c7400580a1013e0d7c73980bd03a208d425982c705923c2c1a88b67033619ac2f6c5ed056919ae38e894102ee17b61c083c2896708d40339191078a0f02005c57900b614641ed86f5178e38d4096835f1ce6074409c8f31096607bc799805b147206ec7978c3f001608d4028806708da29bc89791db22020ac41648f0b06a20f543468a49081a3cb2259c35f1ce602f40e88041187e002c11a805100ce28e40cd81bb0bda0b1c164808f1e160d441ea868d1492177c2ed8f2d04fe3cbc015801f20ba01640888f350d6612cc30481f121f21a741208a4d02f245142c784910caa462a1eac3d50cd60dfa2f6c1d1046a0144033913f05621efc3ec85ed213928e60208c3f001608d404582e1058e3c2c158802914712f1e098813f1ce6134479846f58af20f6c02d86f51e3a0d7c7398bb5817a074486e442f82ee10bc15a4ba7870205da170c35100862d9c04685cf022a0b841d0854716a61a3237ac57907b62efc78580430a3208d402d8e350172438c01386b30d6a444c85082b1056a0b1c45a838103364244045457987b6146402d86f50af2014c1534b97848209fa2bcc12d01520784028806707a608ac1118545036a2e9c4e58b97008615e25cbc027026204fc75a85751d663adc0ea846d23dd15e6054800b1796388c09c8e4f0af239343468b970886158c0e881391c9e15d4728846d17a52e9e1e98235176a0784054812d07a6088c0da8ba71777009c02c4ba79c761de601480588deb08d437a9179058e2d8237ac6f5174e1de40218bbf015208d472380b921c6009c35986b52226428415882b5058e022c0cd88b4974f1de40218157029e2efc0548235241e1acc35a911321420ac415a82c70116066c5d380b9004e22d25d3d10b175a388a3bccbbf1e9e2efc0ab814f1c761ba474046f583c22eec5e38043177e002c11a8cd30ef21bd4723819b174d2f1e5dd8f4f177f0b245a74bbb846a0f4c9078bb58d66444c5d8cb8705692ebe329864d06fd214611a8851059238ec5d3c0b921c6009c5ccc6b30d6a444c85089c9856a22d687980e490a308d45a782b11c761c6c88090e287eb39347aa80b907e90f6e28c823500ce016c1d283db173608d403383a510a2296469e485190a23f3c4e482350f7e)))) (q (q (ReplayFast.packedGroup 6 0xac48ed86c700ea1efc23c844c8ceb08d41018d3d046a080c242c925049e25d40fb8ba287bf07cc24283df0da219d41af8dd9033e0a6c5d146d19a7a356c016835f1a91121611a84850da119d64958675124a00b414d8e3a8da302f40e48d3d0596067c158842f07022782242c235053621743df86d1033e2cf424286091eb51b467058deb05921efc3048e108ceb0b2459e80331b850f7e11a82031a7a249411a82c9056210ac7084203833e06de1658aa481cb058c0ac805b01ca3b8c6f18ec5046a0b2c158871b220206dc5d88d6c836f0a6c3388ecd03362cf2072c16300a2056402d800b1be63c541018d9101ca06dc74a835f07be39020dbc12d00ca074409881391c823e546f9802507a63e4c8f781e1193a1df423682271f2e06dc21b40e58406364401283d300ae1ad435d915121421b4428c8e95029e0d7c1c28e41003e006c05a81a101ca01bc1a282c7059e0dfc7a2865f04fe3e642cb884f0c02171a28cc02507eb015c170c6b322162eb2101c29b0ce23d140cd8231059e00bc03786c30d8e1c1c8a986ad04b61a9418485bb1f31058e76c85191ec1056602d81590406058c7b28eeb1f0e364c1fa8f170af20b847d4466b817a48622bcc13b026a390c1af8e9c85c307242bc8e9d03d60d7c1708e42897315ac10042e1804e07240328b7100ae0f1435982e1014229321facf87196e086c1fa8e9d1c8604c401384b88bdf415435144b99f5e02a40f080570d6643e4551914485c3014402b86b30e4e1c4a0b1c1590406016c0b18f6119363b8c6c882e11c820d7c74a81d1017a0fd478a813506be437474a44b39246339a1fac1e113a90b8677183a50172009c1708f15033a04ec87186b30d6a07c485083d58ab2039419a838a85c33b8c05c821b1d2a074409886e684370f4c0ffc14f1395058e0ff80a902c6056402d82e1043635b477e83d51c5e0d7c732813509663c0a1eac235074a2e6210dc1ff01520b840b181590406016c10d81c907aa04b41fa835f02ba214425984b88b4b1acc35c86bb0e26293435b86ad078a2dd225cc09f014216947fe43f5825a0fd40e4809f014217bc25c81171392169639883c5173d12e609686e31c450fd604f80a10cea438c1e28a4d0d650f5611a866b00820d7c51f8141026a2fd47598eb514b23a045c682c716ce06ec1ea8ead00563ae404f80a10c120fd402c43d586a212e4088801f04fe16941ea4b8d846a1efc3048eb8947f19ac1af8a3f09661b8c75c4b6786a22d9a51fc35f10a31b8c759466b8bde2e345dd84b3813e0284304920f07eb1acc1fa86ba85c3002c76241ff83fe04b40b1823502b2016c1d282e1096635b477e8bc71c5e01041af815d1cca3bfc0e5856b16c2483c16386b901161adc8f644b383fe0b84096816300b6086c259804100862142259c12d09660d7c0ae866b058e023c22186e31d663ae475a86090ad6483c04c84888eaf02f43ab44b383e604b425949c99c9e054c71145ef85063932170c12d02c608d40ac800b1ada3b145df8157029e3b347178e650cd6010c01390e3016e0b1c35986b50116444c850819b139107fe0b181590406016c1d285ef03fe30746b68bc71c5e0d7c732813503962efc76682e1033606ec51f4bc7846a2e6609d90e30d6643e48898281056a2d4e19b838c83ff17bc0b181590406016c10d81ff00360104021916110a204ec09a8e2294b30b240148a5890a32efc428819d1c7507fe0e4823517320d7c5e38d0b1d7204d405e8bbf1eb60d44170819b037610bc0ff838100ae2d4c015868d14923fda5e3c35f039208d40288067178e04d475986090f7e0b1c0478443213611bc2368ebb0c823ada5e3c35f03922efc33582c70116023c0cd854b147e1b8c7404a3f86a2483c0ffc2350d661ae488986b7056a07fc1c083c506fe2d4c51f864d0d192eee1418e52973307cc2598b8d8276050409a8e4f09a2388a259c4b30cd517be0b1823502b2080c02d800b183a35b476281e107a6088c4ea819b1c5e272c0138e65026202dc5df8b9921c511fe2b38201235a04720b1c5191db10566053805b0bde3d947758fa900a20194393847f025a057c0ac81631e2e390c5dd8faa88ff029c3938eeb00ca3e1c11a805100723ebc23f8f1703922e34163808f08861db43898aa30e9a07bc24085691f591c9e236872703de3eb25c6c23500a20ac489f87d9154642740f7846d1f5911fe05380391f5e3e1c11a8eeb03c20f4c338822b036a066c2b189cb1c863a7405c81d1085e0e04551913f228a0b1c38a808f0de2110c393847f0c062e347d8472788de1c9a551c5b30e4f2e547d845ef814e016c5518f611dc63e4c02880650bde1c9c096815f02b2058c78a8e411f2a2eee0e4819d0ad61c4c87347279dc601940288039014e0a6c7cc8f450c121c9c163808b011e110c5dd8f150392426c2f7c5ef178e07bc7cb4bc788de029417f8f9a9777066c11886091dc607841e9822b22f2158c4e58e4109123a5405c87510e9e1d540e8915321ee1ab40bb8281201a0c32393c23106121c9c38384191f2200dc2cd825a95472eec76c8efd046a0a6c7818ecd0c122a8a5ddc05304352e2e11a803903e62e2c16382a1011606ec0478bbb08be1a0c1f58a3e977710042018a2302222e6e00f827e944703c44efc26100411c8625480e68dd300e400581c903e6) (q (ReplayFast.packedGroup 6 0x19ac6cd8d7d070e155421282b5017e080438e87d9128242745a0817a8cd706dc14c829d1e9d0b0e14c8e80850701ac11a819b033e24ac6be8f2500760e1c15a871b223e1c1c3998e73129a051c14c810b1e160d1401782cd04b105d611a828302ea366c3bb88dd1a920d946ad4175836e19fc11a83870aaa0ad405a871b22a61dcc0ba428380d608d40cd81a10586366c3fe8387056a1c6c38e911f23ca1ccc1418d5b03be0ce60a2822285871b4411a8387056a1c6c38e915323ca05d482783dd0506391a0bac29d067219ca04ec075046a019c0288175013a16941618d9b1afa0e1c46e8425056a356c100871d0fb2250484e817b0a9e13646d142c380ea002c2d286d1046a019c028838711ba0ad43ec909d0586136436742c3853a3a9204ec17500ea08d4005809d1b3634f41c3855511ba0ad405c8d5b0e3a35240ef814523ca06d41418222813b05d403a8235013a38242aa88dd016a1dcc6ec409d82ea01d4005829d013a0b0c335409d80160a740ba8075013a0b0e0da8fbb046a155405c8e4682eb002c03a823500ce01440ba86710b4a0b0c6cd8387056a1c6c3ec911f213a1ccc6ad80a503da368c371c46d1b3d0b0e16186d5853a37fa161c5a5033608d4033805122ce0b1c15887d9213a0b0c368c29d1f750b0e05282350336459c16382b10e36454c16181ed0d9f0a747e9867588da3f3a161c673053a0b0a338c175033601d411a866b1b360e1c15a871b223e1ccc1808d5a8cd701d411a800b0cd638241c382b50e36447c39983011bb119ae11a9167058e0ac438d911f0636413c14e8fbb0e663a92309c1d303a23aa20bac19b00ea08d4005809d02ea366c6be8387033a0ad46a4871b073e447c42387331ab605246cb417585e608d4028861302ea382a309c19b0c2516960e981c91e4906ee0cd9167011635f4020819d1a910276005823500a206ec051822300160bcc03385a502ea184c6cd809d1b4d184e18791668b4b3f8c6cf8387209e057c19c839f139d06ee18883dd1bfe459c6cb417580ce3824709809d870e074c237817480eb002c7b081bb1be201d404e8ed887bf16242d043d9804a015a04ec09d036e3d0c14b8f6a813b066c0cf81a11e2238fc05883d703c2088c0ab8f6a80eb01d46c68f611db23ddc23c8ed91ec201d46c681bb1be200940058057033e3c4405881a11c7e066c7bb81d3070e013403286b30d7a444c39787130de20acc163806d013a0a0c19786011efa11b42448f810ac60eb60f1822885070f141ee83ad06ca0ce204ec2f3013906ee00580ab00ea36340268ed900ca31fc7b08c7d05063c440e483df08f23ddc17885a5005200ac0138f431ef638fc46a82df149206ec34683d91efa0cbc309920f1f0a1acc23787128b4b015c359910b0af21d5c745457983d6029223fc04d16821c4a23cc42b0d66015c00180050aa910ae1c381f122260fd400982b487bf02ac0cd819d11aa38fc7a1804101160b1c5a742839ed60f7c03a8d8d00160a0c0da8e3f004e10ac359805688573b6405c83dd1ec207c41fa8f7705e2078410d8e8b077207445d343f5870e074c0bb43df83363dac141c00b1db23d8403a82831eee363446a8f430052086c1fa8e8a8507363446a8f43005202ac1c38b470d9d01d603a8f6a84070edc0524163821a0454062835281cb13d424b908880eb0a74005c0e51f4203940058f8a80ab00940cf805480b716cc30285f0801703947798163046a016c16582b123b61b1c033805101ca002c0e4819f14de01d47e784790f7d016e072805b1de5056e90781598132120202dc0e51bfe002c0b180e500b605646cb815b025a04ec09a82031c8d056e0e4815b0dc63a940f583df01423f3c141920e87bf08d40288fcf0082019c5b082c70116023c0cd84430daa3f4c1ea84cd1fa10f562b583bda41e4414100428380ce01442d2415b8506391a0acc00b01ca016c0538159025a1ba40ad8203a39e3a920adc13717210566005816301ca080c1de820301ca058c00580a702b2072405e805b00ce01445c5815b1fa211fc7e990df03de029c05282ff1fae11bc7e74203814e039437441598016058c072819b033a459c163815904060ef60538b8b028e3a92101c1c9046a1cac15841599c8e039602d815901ca3d947758f871bee080c78b81c907aa364c2bc8025077a390c1af866b1d390ef62bc83bc87ab37dc7758f17033e06dc14d8f4884073e1c6fb81e107a6080c6c980251f5e016435990f9149a45140508aa2877b068405c8025046a015c35986b52226428415882b5059a22d2101cf871bee0a6c3388f49033606de1668b3c81cb056402d816301ca080c7718de3046a0b2c158871b220206dc717835f1cca0ef46b68025026a015a1decee3046a378c16582b105363b34017842b1e0506de0d1802d036d080e1de82031be60f5409d81351c820d7c74a43d5804a067c0e483a500aa015c35986b503e242841ea8e4106be3a5405e8743201a05da1eac0b907a9080e11a83df004a080a1efc2831b860d7c5b58dd8877b0f7c6f98d91033e0a6c1de802f1e8912162258070877b0a6c7cc8f4504620b3c03786c30d8e1c1c8a986ad04b60ef435243df87be19d411a81c900ca07cc02884851a7a0b2c15887d9213a02cc5c14485846a07240328051090a0b2c0cf803105621f6484e82cb046a) (ReplayFast.packedGroup 6 0x293603180670e4d09e613c8358949302242344a3f8d2e0ca430b4a39880e289e24b84c093eb101c26249e189ca19924eac6990af5273e058857b03c641324e5c6950d19272634a858492eb125c25f494d824a411a495c4df0af5249634c821907cd248e29f81890a61247e203905e91bb140c45ac061083d217603280690c2521463158390909f1a5c19483ea908f0bdc1df47bf8d2e1a323bec4ad0c4619923bdc1fd0ae11dde2c980208ee71264297477183121d5e24e8530864b0c4c192473389e615ea397c21704120292395c10706b11c9e18282d28e3b03840d546f587e21142374c27306a51b9e0ae81be8dc7142c83e46dd85f21b5611e82be8d9f01a403186ce8da301a403386708d9f11f4227467f80ca018c33ac1fb035119c62c585d68cd7041c25f4613891a14922f6c2f7072e31aa2d2c06908e61c4a2c7c0a90149160e29e85348afb04b402b4579a2161afa2bac0390119155629590188967144c23fc5830d0a15f223cc5b90c6e08a21c6c1d706c6046a1b0c23521c61acc87c91130ce60ad41b08363071910be11a85748857127429c855b0a5d109606181dd035e06421f9c4fb0af50fbe0f0822a8757451432d836a86bf16543254339852e3a0210dc5490d1907fe178832e82df019c87640afa1721a9204ec3e10d1901d624b84bc80ab06d419c400b8016015404e80751f163b8c0578e4106be3a5405e81d1052e12cc7a240bf83d60f02057c02700ae1acc0f88ee3015e3a5410d86711e2a0e042ac40af804e015c359910b01722de203ac0551f16015403a809d00163b8c7c780af1be6009402b86b90d6e1ad4850915103a6014403286b321f245ec74a82971e8a08c435280bf1c820524060836502563c540f684d1033e08045138f96815f3e3c77180ab03a645ec74a806500a20a5c7a28f990462339c35990f90e261a942d98f9b05e602940f6877a813b01540058d91053a3e2a02ac0750016027405780551de60bc41e882971d9a339c0b786b3038e29320b7c2f100ce014467386b30e26293448f81ef1e01015602a81c9038e0bc411a83ab02de37a401280570d66444c2f6416f875605bc02a81c705e20f5c0ff43ab80aa071c17883ab07ae2e7a1d5c0ab05e215e42aa416f80aa071c17883d1173d01560b783ab00a906ee236871280ab06ec1d283031bfe3c741e48054875705bc0dd82f107ae07840ffca4d0d662ed20ddc23516ba0ad41c082f107a219c40dd8297046a2d7415883f300ce01441f786b30d721c4c52686b703de3c2c0ff8e8107563d621f9c029059a37645aa8de887df339c02b80251bd506ee1e882f103c20ee20b7c16f241e1acc11a911305620b1c15a83810d721adc1f78f1d07e606ec72343f381560104045819b24250fbe90786b3046a444c15a838121c90eae10080bd13e905be17883d703c22e7a057c09d015e002c03a816f1bc608d45ae82b1059a3b3414b8ef282df3be40b781cd1d8a0eac3598ce700ae3b3401388d5036a38ba1d5c23521f2444c33983ab056905be77c816f1d8a3bcc11a83ef07e61acc35c90f922261adc339915905690fce67382971d990fbe0558235033623547668b4f19ce0b1c35a809101161aac3578443008201147178efb1e0600a42cd825d01c20ffa0b7cef307ba02ac77c823522f639940a7816f036a38bc01380570d6643e48898673056a0e9c42a43db804a112c1c4c057238201c2161c6bd0de2121a141c149021507fe6f5819f1e1505be0ef816e836f07b4095416f87ba053c11140bf83e205ba057c00b00ea027405781b71f7606dc08b80bf046a339c35990f9222619cc8a282b50cb60e220ddc23500ce014405c8027033a015c35986b903e21a7435b81790402124423f41b7846a0e1c5ae82b482df02e40d0869d02f201c4073858f09220fcc1f740af846a05bc754838708f20ad40cd871b2202339c02b8e81004a02ba0b7c61321860d8c7dd80bd096602fe14b8f50815f23546ec409d80ea002c04e80bf046a05bc04f80af015602c469e8d7d033e07240db8d5b1b2e0d7c3388d49070202e421741b783920bc411a80bd085e0e043358d9682df08d4141816f1ab6365c1e8835f0ce235241c082b50e3a25042ac81ff1af905be6cb81bb1a7a05bc6be819f036e0a5c6c3416f87a20784212819b02de1ff20ddc3d1017a0744178823500ce06ec2178381077207bc6d186e30ee106ee1e882c3017a074411a81bb058e1b72161c1d105e207845c1842a85070a0c161829d07b6067c78e42c387ae0a74161904f03360f6e0db82991e9d0b0e0f083d707b606dc21282c287b7066c0d0822302aa391a141c2830b4a0f6a338c1eb05e219ae1e883b88b4b07ac0ba43db8daa0a742aa82f1046a019c028866b0ce239cc05285a514de456c8ed86b707b60ad22d2c1ef0b4919c614e82f100ce02940f78fd30cea1dc2335c29d0aaa0bc411a806700a206ec05282c703de0ac438d87d9223e42745d485a58cea3ada2aac1c903a239ca215c23500ce014453791db147110960f083d705e208d40e880bd0dea10ba141c1e102eb0bc4052409d80ea08d403380510016027405780ab016235b46cd8d7d1a7a16946cf8387033e109421782b50856080400187d90d7e427423b8070813b002c04e80bf9ada0a74779409d80ea08d40338051001602740ba85a50506))) (q (ReplayFast.packedGroup 6 0x5cc19c8d491b221ff4531807707020ab41dc82fb00150ce60e880bd023a1b948a882b5034201c215ac1d1017a018c6a6847317a505ce0f08bdb02e635242238d4a82e702f40e8806314c606841c083b905e205cc6c8842317a505ce08e86e522a2018c0378bd30596108c6c9400d83c22f6c6ad8d431ac2354c6a7802d0342357423985cd088e01c435f91130e1e10cc21a800d002e16940b982b4856718f43248161029e07841e984dd144a2f8c5ed8157072a05d403583610882057c0968025086e10bc1d582b3087a0ce4223857d00ad0ce60128e9d1c4606843af82cd067115f635e86f10d6a45440128071033606841148e290ac611bc240443d804a387474a81a1088e0e22159c025144a11041598e991d2a11bc303844700ae026424142b3944a10f417d82b2887b0b2c012857d1c5210f470d457d804a06843af42b3872a28941dc838105662f2a1d5cbe3086e07841d580a48a4f123481243ab83c22f6c0a7815706620e9417d812d1c4a3a5c1d58e8c885f18f43248161029e07841e984dd17b6055c1ca806b06c21104096842f029e07841e9864902c218f426e8395144a39a40ab806b06c2110473280250afa111c35e8be50de20bc45168e5e886f05d401281e10c7a19240b0814f09ba2f8c1e98157025a10dc293844708d6015c35a86bd22a21bc4038819b0452158c24045278a3200940f083d3144a2f6c1ca806b06c2110478280570d761af435686f107820bc45e68eea886f04b40b081570c9218f40a784dd17c605d428c81e107a62f6c1ca806b06c21104217c1e1144a3bf47728f070782173417d82f11db610bc776436183c21c6a0bac43707a60d840ba83bb025a02f40e8811d20aa1ae41a183410042008c02b443783c20f4c5f18bdb06c205d40e880bd025a047437290f7170e145c220815702be0e5421b858f05e20bec3ec911f17ba364c6c88d8d046a0eec1c091bb0a4e0b246c34b87970e05fa5eec1d100ca013c1e9815f225e0784512847308d636a2390c0350e412f6e17b80a4886f04b405e81d100ca10da5dfd055118b1ae402b443783c2289408e90550d7210dc6a08bdf1a7d10de5ee8be086c305d40f083d30c92058431e814f09ba2f8c0ab815f06c20bec052436187760e4c0f08395144a04b421b83610e37156c114853f038510de1a0834307260e040f08395144a04b4321858f05e2149c0108023008a231421b8d451ace35c46b28d6b1ac602dc11a84a9059246ec38d86db0e32039c0cd82290ac613aa21bc12d17d210dc2b18213177e015c35986b90d7a444c36086f117b608d48dd82c7059202447678ed1088628b25edce2b1dce3b8425484ea977f3b4c76e8ed91d9617345df48c5809e3b7c6b48ed51c5a3ba40338235016e015c359869d07da2fa4775457389522fc402b43619bc236c469a8de51bbe2f6c1b04395872a0eea0bec0b7017a36c20bac1e1029e2f8c0ab817d0ae623140ba8dd497e345dc0734527808618d432186490c7a149a5f6c343004123160a7815f03c2163c1788d55004e0f4c5128ea105ee3a4c17d8e87025a015c35990f9228a16cc74f457383c2387c6d782f10b1d05f60a78be302ae057c0968be505f60bdc0be8e1b1c3a350c0f083d3144a38a431e86350c86192421e802300523864293c24100420d0c1dd443d80ae1acc87c91450b66389a0becbe307a605f41dd43aba1c61acc87c83aa82fb07841e98a2506820d0c1ca8393070218f43248161029e13740ab815f025a0f4c0f083a517ca0bec2938021004610f474c8d531cba3a1405c857321c608a42b086b30336145c0f8817c8ae7158c74b860708de0b0e1618056887b0084096843d03e6008c02185730e36440402b88c51aa115ce15a8bbb046a39ea21ec63d0c92137409686350c862fa421b82130aee15cc34684bf17da02340488023008a010c1638bf11ab63a04745823308792fc60338bf097db019c22e85e30bb6022c011804317da2fc62e68d611d2239a4758804d21c608d405c83ed0d421ad25f6cebb1d6a3a047598ead0592181c254893a886f08a40dc843697d3110421d80210ab6021411445279a6637746e98dd121c608d43599113056a17346ec84410a4e156c0e1822897cb07840524be387a60784363c0a107810ace01682cb17c60acc38d91db22021b1c02b806f0342353a5f1c2cb08822f8c6b085cd1ab52f8e01680570d6a45443a0806f088e06847324bcb9c3a350c165802500ae1acc8898bcb2376386411a828d1c352f866dc8dcd1b62371403381d1017a2f7e2378bd297bb009c02b4bdb8b9a11046f14bd3809e437a21ed0e3087a46ea5e6c607145a0c242218447059610e47714a63816e0684379c1d114c61bcc0bb4bcb84660b348dd4bc78d2241ba3a3c3070e8e46ea5ddc23305920ac25dac6070619211e0f38397108d2ea61cb906488a701b42294ba78ba60e94155839a974702ac0474b9f8a9602240e24b998b12167a5c8c37506a916e61bd85b8971b03e41aa4b8b84d60d4a5c1c10106e20d525bcc5410d192dd62a084bc822b030c0c8410f822a006c0874b718806169a5b5c4bd0c8a169a5b3c49921112d8617b83c096bb126425e4b558d1e1a325a7c06300ce2d1e12b82d4968318a42d04b3d8bb2187a552c333068d2a8e29d8499097d1bd603480630dea130252cc4990985) (q (ReplayFast.packedGroup 6 0x6243cec5310c920e82291c06300ce148a03ac4f500e9175616987ad00c6019c2ea85238ff2148c2ec8b470fd917563d682d30f3a1f043e7806500d2019c77181e900c637cc2ea80ab1801175603380690d0618742f385d48f9f1f043d682d30f3a1e6467e87cf01420afc160823d06561f6e2ec868300ca01a403187db1bc637ac1cb87e38f2e02b415147db814e0a8a3e7c7ad05a61e643e0879d0f9e1f6c031806919fa33543088e111c2616cc3fa47db80c601a40328de303d218643dec2f901491e5e03480631c1237dc6f483e9078e1ef43cb47cf99fa1f1c221808f003a00e402182bf05da0a8a3e0c7ad0f8e1e8e221843a8f4316342eb479d8f8e1e6422185e58f461794034806300ce0b5422885d7049e0fc42c385aa8f3317842ee878f8da21fba291c7f90bba1e82169c7ad1a7a0b4c03285230f8e1a2c34180630d9e1f8c27d858503e608640d4878e8a470b4c2a687c700ca01a403187991a1a1b3c22885230fc60fc41fb87db09f634ac3e747998f820b4c2a687c700ca01a40318a4d1a6a1b3c22885230fc60fc41fb879d0f3213cc69547c185a61f023dec2570f7934f63d682d30f8e34f436787e29a7b1a2c34183f29a6b1e84686c5e10fd92d3e069834c8f4b062468642d38f8e0b4c36887a50bc21fca169c06900ce1754034806300ce0b4c303844e8f8f1f1c2ef87c88f8f1fcc5a78d350bc61f1a69ac6d10f411f1e36887c69a6717043334d2f89ea12f2695c49916e903a625480e887bb0f741144d29826a45ea692c33b073934760f785609a3317042df8b149a2b0fdc217475f8a8212fa295c0250ebd033e067852a9a27029c5ca4575814e15d2687c03b0182051c0864d0d893214c208ac1e90229342627086609a0f0fb422284309a0b0e841e14cfd8486418a02ac1df0152015267dc0370b360fea67bc0c922c132a62a28695195133ce304903298cf0894633822299db0ccc3164ceb8a960712674c6c30e0e096a672c54709851c360d8808c8d4b1c343524cdf81a6301266cc52d0325335603180691be11b36366825a99a7072c668c0b702391dbe0ec811c84b30b3c3b78cd1078a1b0c3838259068a0dfa668c2cf00dd333618283ce9993075c8bd4cc58a7a1192660c1a300e11a8603382350d411d0e1b18742997b0b3c039436187a60d8265cd0e90e0a154a659c231050132be156900c99571c4c5e986b30006015a392c25706991aae3558724995317743464625826e072c10242398c4a0d2211bc239046e18b2652c653204d328634b8c6e993b151c4ba4c9b83963b02524c5e31491325e118876c992b07448704c93891a12aa647c5d90b4d323635786b48b6f19742db4c89a206339a643d21b0611320e6cc81371aad1ebe3d7828694ef08c435247498222042c2a484bc8def120436cca770ea117c605085fe8a5714ac0cc415f886617c436c8748800b0e1c165800502ee000c009815e800b1bdc4a091db0d8a1da4002806e98ff146c0bf477583a21dd263ec52d0871186630c86830c3931ee0eb812298eb07cc1e548d183ee0f2a404cc7518f6202406e88d098f70364070886298eb20a445480db132131c641e85bd107506b603681ac98df19e43464c6b8cae1982633c6990d19318631184ac98bf15142c046218b3e18843314c5d83c22f6a253c627094e16822dbc37b0b6d31663458c55838206fc020808e98a316242ce4c4f8bd216342e84c4d8bc602241734c4988160082620c01b082930fe2848aa2987701140494c399ebe3dac2e68f74986b034c1a54c3184d60d6a057c0af00b130be32d858d0c5930b606984ac985716243164c299852376c2228dd69853111c2248eae8b6f1a4c2db4c2580c205a2611c3f7095530862a58464983f0ca430f4c1d8a06137260dc0dd0691305e0708348982b034c5fd4c118a0e12f2607c6590cc5303619980d90691302e1998348980f1a2c1734c058a8213cc4ba4bff8b16167a5fdc4e10ef9108e271842297ef10a42eb4bf5891a138c06e84ac97e30df481c4be9893a14d25f0c02500ae47043a04bdf89c2405a5eec2ad07152f36340867b04930924125864a9797192c12583a0978f0144118869c970f3c8c0cf8ef6950b10ec2208a638a7a1d5a4efc1db225d096611882588ffb0dc407ec0fd06b51c6e2b285568dcb11142258e0885b702ac16d808e8d8f079c1cb81908cd702c45f2458f816215f60f180a4857b08f415e44fd8cae198a277c5c10b450e562df866286c30d841bf839503c2088c1dd83c105ee0e840d7818506b210f613889de886f15142798435892e19aa217c58b0b41108e24684ac87570c141e4439586760eea1b0c1e10456003632e800c8673371c09c8dae856b13bc38086bc856702a46e24175804a111c038415f8596057a0b9c0470221057e03791a1237501de050822a8017002c31e83d300ee002c1e981e10d8e08aa03bc3bb06760dfc006c4fd178d002e31e864907a607840af816102ae053c26e8be3144a0e545ed817500d60d8422082b3001635b46a28d671ae600b42e6800d17ca0bec1788d651ad208d41658a8500e500362238d6e801704b40af816102ae053c324863d09ba2f8c0f083d3144a0e540ba806b06c21104159800d03a202f408e86e521ee2e1c005802d056a3522005c1d1017a0474372915100d607845ed83d3144a) (ReplayFast.packedGroup 6 0x2b5c7058ac89157108418e88aa917f095c55289ec91730ca41f248b787e222d2455cad715922afc86285e7147e1864530830303f60f3a453d1cb0c3d228e8eb861e863b0c7421d853d0f9f36a429e86790f9d227632387588ebb14143ae489b89be1d723e7c64f080611a42d385af0c8a18e4021907a8f3b028c111431d91361e7421d853d063a1f3c49585d51156227447d82570d1e38641f887a508d20c0c44fc06b05ad1f3e44d879d063a108445387cf084222c444f82571c161a3c55288be91371e7421d853d1146226c45b86950af637dc26f8dde916f175447084e11bbd22a619580a49137228c3ce843b0a7a0c74210889b0d2a15ec26f8df71c1622e244dc421114e226c3e7cd730f9d226e6ef84e11136384c45b48a78baa23ba451c79d1be61e7421d853d0cf2108445488a70d2a15ec26f88a303123822451d0171145229e2c585d705561f3c6a988a691531754454479d88760c744b5879d1226038429e892b0e4a19e41c88958925719e41c88b1e922714f4070877d09be35c46ec8b548f3b0c7421d896b0842244c4958671218a0aac2f3861501c214f43ce892d02da095c38e842f00d6355e1f88468925703846058a0e92270c7421d896b0842244c705853d01c23834495877c9227038434a8e0d18161c946ec891292d714f470e896b137a19343478c6e92d714f432f8de312d6405c4958d569bc71a546f14e2383e60f3a70ece1d136a387e2108e0a9c3b1a543478e1c98030cac6004e1d938a37744d649f193e2384c49e4e1b894a0d2270cc5a10b1223c244fc89f0d1e382a709c25715493846254842e9c1f0fdc3388451059a34523e7c53f0f9d343634787368f3b1a143ce492d8d2a1a5c347879d129234344964e0d9bb22bfa4b1d01712c5382e86285e70c29382629886330d1937de0c48c6f0c6614c26f9c5d51155341e68382be9be301b42284deb808602326f4c3331bad379618f82e49bc7355c4de4c6b8b7a31aa6d2c31f1b49377e33286230cce404c255859b11dd37762708a229bb70e941e44dd981c22fea6ebc24f068d37462ba82ea9b5312840c785309b4f1084338431d863a10ea5ccc0e1095f2e642574d579aae269a6d2c26f05c9368e1cd81e7032536861e0839a863b0c7429e879d031a063c19282e505ce021c12f80209b3f1f5c42e87de9b3720cc81589709b33030c0854d978a8e10046cb80c30985365e2a384012112130c286810a863b0c742204d9381a61c5a6c8c21308fd3636199834a9b0f1934348868c9afb05b40f981c09ae70aac3384d718d2a15ea6b7c0d3069135b680b8a1a9ad70c7c1754c0f8b82303a103c207014935a6201861c9acf038438b4a4d949a175a683c2ed1a0d35960f28d638192064a6aec8e309c2405c45e4d5b932a355e2708d55a02e25aa686c16d1a19354e5ef88a29a9f100c69e459d8b1216ec2ce4d4d891a33b26a5c0e101ba204a6a4c0210686127c3254b55988e280a1c8c64d16a90c8e191861e863b0e4429e80890baa0c740e181c10a6212846a482eb047a011c0104d4985da02c4162919f003a081c088431d830e060c0448d4905d60c748cf4d49847a351613680209a87028c11543918a7a0e443ab4c7f8bd22b4245cd0171171311e0708c0a968f03842564a5197be286a1c8c2ab084205b463f839114a2311c6a18b4694a30aac528439188420aac1c889be9a8703842eb8629069131fe15c818f0a7a31fc0108081080b10142344a51a32a29421c8c5d70c520e444bc4d41882211a269fc0e1069934f613785ae9a6b189c2eb4d2b85f2186268fc0e1096134360fd81a69a0f0be430b4cd580c20592660c0c3022532f60ee822898ff0adc0c680a4988f465451b49df93be15942b58c46988b12b45ccc62b06912d1e8ca88c694930be42fd4a23a02e25c24efcc450ad2347a4b9c4e109c620c20afc47302bd1fe61388a2282df074c0b746b181821ac2074c03501d11fb62de84fc8fc701444ef471b88da1c6a1eec0b107b91f6e0178cbc8d43014435047c783aa31fa335c2f10cd51bce05e86f28f831a5430f47a58bb6187a3ccc54118211e5e29f87ec8f1f14ec3d2477188d6341a39ec1e919b11b460168cc08c3b152c52446118b762e622f2c2fd0511175629f87708aab019433b806912e5148e33b8679032a11040f3814a87670cec1cd40cf83d2033a169c6910e790b060f48554812b0b4c3d687c70886148c04a85e50bc21e3a04ac5d50f82025403185d500ce01a43e08df30bba33f42ec80651bc61eb434180a1057e0b0411e83971bd60cac3f1409580c601a42ee80671be61eb434180951bd608f415f82f905da187204ac06300ce01a46f985dd19fa33540328de30d0602543088e131c2218742d982ed233e29dc16081e503ce1c441c08dd91c1247941b183b28c2317642ee806500c601a46f180671be61a0c308902305f20e5c05281dd0f2d17563d682d30baa148c3e384430f821e642f287f90d161a0c05485810156148c3cc806900ce17643ed8f971f263c542b486d10fc11f6e0508cfd057e0b0411e87da949b189c29247f98a461e643e38443011e010401c80910336000404a806500d2018c03387f91f2e3b8c6c88e4103623c5409d80570d721adc1008569089d1fe6221808f003a33f415f82ed0886023c01c804305451fb60c485328f9f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ba61b98b8c8d3b13846278a7b0ef62232313c48d155e324c1f88edb0c4e12b22b6c69d15ee15b437489a08d3b1a743e681770676422a540c37117191f362db869d96e23ac434e8177150e258456e8edd02da34943e683a507562ce234ec56d1d621a74374899a8d3b15b43748ee10e6e05b4341869c8dd30cec3744a1b867609f476785d90f9a286c2d446e986ea1ba250dc18504d1263e1f8898584e616aa45bc42107e2117a313c0d302da3b8a2b7c16d20f109f6081827d06b115b61a2856f0b6e15b22d8c045038515b62b6853f03121754743889d116e26722b6c9850ada189c7588b71157616c42468a1b165e2a9c4aa8a7b142e3b6c182816d1d9a263a50dca810666286a540cc2f1437287c54c89e68b632a5457a8aeb128a299c23e85e91ca115b6313856d1a1a3ac45b88ad71502256c59a8aab165a2bc450d830508fa196c246860f0c1a16c46764abb951e2ad45688adb153310a46274a89933a027c0f08c58933b0e845b0839c931b17a4182860a8dcf058437346278ada16dc3138ecd14da252c4c68b11060a281c4c7c333154a0f3c1a4824f03e6034c2d4868b037d263676685d91db216a41988dd6930b34342b6489d8bbe22742088ed28c4f06240b68eb10c4e2c3455f88e195323b6c57046279a82177c0c288e11d5915b62b789c50c4e3ac40bb81890ade14fc2ea854d133626342b6492b8d060faa2b6c99b09c215b2313c9ad0adf2dc40bb892b0baa15343138b13031214fc59c8ab108fa15bc0f981c1093a01ac29a8421089d189e0bb85d50a9a2dc44958627031214fc758898509c215b44c6c1f3182a06fa4c2ca8f15b611f42b789f303e6393a313c17703122dc47668a070666189c1a383410686093c62485aa9257062429f85d91db222de32487e9887614d211bc2ab0ba505de0bb8237133e2674758898d09c23b0211bc177046e2712351d01712d908de5b881771d6208dc6ee899a846f3ac44c7848d134e26142148eb502da1a8c11b89a48f9b176434eced9113a0d041a18c4882ef05dc34e8af68f67386c617469d8d3a2cdc2468e2f144230bc598469d9d622b720bbc17715c21a743d8c4e10de7405c4fe469d9d622ad212ac4e50ef905de5b8825502ee1384246901719260fc425680d301ae038c34e86f302da3b3477183311d151bce270848d203635b234ec3f109c2165c486869d02da3b3472a90128d3b1ec43d984e10c260fb41fd87390d3a094480946a38cb2195c50042378b1a1e8431682ab125505de5868a99091a406c032819b07023a3427286f30fd2281c199865906da0d1c1a48237006605da313ce19003a0d240698edf1db1124e2ec85ae84ab124c12a8eb115ae24fc4f98333202e137c273886d068e22dc226459186f205aa249ceb1151d11460fe83ce84ab3ac40cd859707021f343e5893515762a2421489e9066619641a4834704aa09440bb86270922124c2eb869d059a1ce41fe845082ef4094316901b03aa164405c8176889b10a422684510aca0b3469a851e82ef05dc4a086a29dc73b343ac8e190b5a007476fc68b1dbd3b86309898b085226fa76fc1bf038602a40474edd8c262ac42148b369db7123480d4ed99d9a1d642d44ed584ea16ba769cecd0bbe16a482e8eac9da312346174b718bbe35047678b709a83152c2ef80851a813b3e2c98eac9d9b191c2c98e189d97400479d8569200d3b165f6839a849b093415d80a491c3098c470431d863a117a760d01712c93aee2c685e90ba53ae632c86609d6f0f9c14b83e89d6b26744c2901b134d3ace0f081be9d63101c6974eaf97da0e72756cbed1d530084752c1851c313a867508fed0ad63caa750c5670aca3c9a74fcf291fd615a47f74bed86822fb274ec1bf038602a41154e9996660c144ac4e9785da0afa697c4970a9234ba74ac54901f614342624e91842a0fa2746d017140d3a2e6eb85aa913b169c44e85ae9c8f152424b8e469d0f028c0f7832c9d0b193c2ef8df29d0318a41a34e7b874a07cc1e64e7386660d241e780d303e606fa501cb2107ee2aaa05fc39d07420bdc05f49479406251a72ac24f0b55394e23e806d089d3946182860c94a3294456b4e4f9c4e06fa724c5df0b4d391e28584bc9c87256c720c257154a286a501c257154a280a71fc5db072128667098a189c77091c18b829e9c6b095c2174e1d84ae3872717c333144127ee4fd8e13128538b62a38085081e11a270cc3a120b20e726cbcd971c3210fa715c39f0556175a714c0d3047138761a58e1d0b41389e0698c0a9c4b164c13185a8847308e433242678b26099c2d44e2389860fc4217467580da19d26cbc43b063a126429d878f0a62176c2008d97098601042344e1d87e2034c2614e1981ca0c7249ccc0b202e034c26f84be917f22fc49c4e0d8606388a705c54b21050c7618e84409c130fdc6494b4196820d1a6a9c9bf12b62cdc6a98b0c9be719e48134de38cca377e32b8659142d35ce12b8aa513f535c612b8aa51441354e2708b5584ae404a58fc3c106591df606e877c947f0684228496b81c225aa4f6c25717fd25ae6058a20925b036c419492b86620e822f3c5e70c310c7618e85db087518ae315834a91570cac30f47cf89c2269218ec31d0f9e175446d47cf887614f43e788aa9227405c4f648e18b5e16a4208877691570c7445586950842) (ReplayFast.packedGroup 6 0x2e4445b8a2284972e443c7824b049a15248398497104e1bcc26f84e7097a206c43783f11c691bce3c7824b0de62e42413c8b70f1e092c1269073104e2e44815896491731a5c45c49118312279c2ea478f9722093467e90730f1e354c488902b1035354e24b85490c5133f61268b91116e41cc67e878f8f1e06244f34cfd920e209c2738a188c53095c3144b9181f2152403b88b7138a125c314869d84ae2582314c34d068e034c314869d09852a061f884c493cf157c4ce48b7849a041c337c54905a9199e24b8e2285ab13d44ba424d81f2093416a88b70cce19bc2708a4d13ce27b475c897093cf29342e08a8104ae384c68a89fd13ce287c2468c930a962c7e1f8831c950326844e18e090d2e0ca43d2898a949b405c48e48b785aa093407c866709c222dc246836f185a0d5245bca8110e240ac4fe46678496093216ac24d01f224fc5c88a8110da27cc273865905aa19821dbc24f153d0b562e08adb153e0dbc3ac8355035e213a126c0f900ee0b5412684e1076e354c333848d1796324c70483f11316152c18e851f9a66270a18ec5db063a117c2a684210a3d199e4a28e111341189e51190171c2224721dbc24d09c235b4270862702da199c2e087f1202e27f44f38a1f1926184c2a585db116d093649f8b9113e640ac374886c81f301dc0bb80f9164d092e0c483a10eb2386467e81890742092c1ce83b70a7e127429a824d20ce10ea400c379109d03e603b896100ee03e42b6cd71138910b629f81890c920d0c49185350abe2c7c050856d173610ea07cc07701f22c4a1e6c5db08d10b560c4899d1d0e175207cce4705aa0f3403b8af7067603e41b78354879b0cec72742d580ee258403b8e47166e39041e68d25076605b4155833b033620044018af71556293421690790aa203e41ac824f05aa10bc018913c81f3034c07c842311310f36720833b074a39443ac818107820bfc1788a8715ee2aac55883cd0c322ce2728c33b06b203e444c9077150d390619d81890a7e34941d0899d074a0aac7438533084219c47204e4f83121d6454f4e4780ee2b724f8c9f11331384612b87251c22404a721d1a709012f2e27090131926166c333456fa02e24421e6c3050ade0f3250ccb551d8115be2a58305091a07cc2b7489f943226f22b7cbcb095a227c069860f037e15a42b74bcb83e612342b3856b20f2147c728816d0b9a2f2c0e0489f895a12ac069859b113e33aa3f8c3f70fe1390653f83cb03fa1ba44484e3f820609c41ac4e1f9c3e117a4b3d01712cd38be21784a90699386e19586189c1f176c6f94ddb88fa1dea627ce91014901de627807702ee2bfa627c0771296313c03b8ddb140e2a944d64ddd803e3a926edc257135935f670989e8973714fc0c480f781ee2fb22b6c22b113901de2db80768a9f05b40df450589ee25d2227c3431c310dde0238b9a80ef05dc03b854f06ee29d45738aa11642113c6868b24889f10a44a8865d08fa15b4182844f0a0a41cc0358ac920de0f3c76d86851af919be72189be86ef19bc03b8d0d06ed375e32e9086955710a470747f189623454069824f06b119be2a78c4f0cde1fc4499895b08521cec1f883f71c8e24fa3f8c7f1143739044df47f18fe2095c552842f07e2279c68a8e4717211fc64c584290e76383c1f88e47133519be03b8c4f128a15664d08257154a27f22a7c1770cf2152c71f866f164a19bc0bb854b088601dc6278a1b14ea2b9c8398381164225444da8ac9060a153c83c816d1ce6283a2a7c48d060a1fcc3f885510a9e2aac1e78567213a12b487b91510ab21b4430985cd0e4d2aae1828e510ad20f3a50dc66f02ee29d42b6c9510ada2212337c6790a9638fc03b8a1b06ef2bd44af83771386095c5528a1e86ef0cec1bb866f112e2aac56d4d358a0216d262cc0dd0699313e32e850106ea16d250dc65d171a286a5b8c5050cba2dc260ac421060a0b5c035842f07e211825c8c99b14cf095c55289f29437299c03b8b9114363054411890b01ca2fd449f4c159436299c2b688331577095c5528844943701dc2a58a6717220cec3378abb1436208c337893f09c607f4280837506aa06bc78f4abb867633340f981fd10da123455d907902da0e840e082ab179701ac3934abb8ace2aea5c8c9450ada21c2533c65d14ce2e362828b7186fa16d2533c07714ce21545b8898301ca2fd45304b7190aa0cec3378a6115572aac211469d87e21682196c1bf1d3a028c0f0832c80ef062429f869d0a7e0624326865d0baa12742af8b6117da021458f80f700ee07025b0c6791796386207bc0f7010a070a575c58b0ba52b8600e801f02212aee2568aab81a62e4254cc257068d20b6839882c952b03746054a5184ae345250dc33b0eb20dd4185498f8ac21372470c3f1191d22760df81c10f630104088417782ee062444e8177031214fc34ec49d0fd1189e3ac8c1506b115b6182845082ef15b432f817714361a742b6865f02ee286c75886270ada197c0bb833b157e2c443d8908b14d91ec64a58b0d060a23840b68ddb1a49189e2b6865f02ee286c313869d9d0a15b432f81770676422c34d46278ada3ac4528856d0cbe05dc50d8eb10ada189c3d88ab48c4f3ac42b6865f02ee0cec13e8627151e2b6c2148ecf131e1cea313c33b2116138419d86270d3a1f3680b89e68d3b10a423e869d0676)) (q (ReplayFast.packedGroup 6 0x1dc28f85450f9a301228fc69d02ee227c28f80770a8a38a44ba49058cb2287a3f8c5bd0b8226da379c545080213143f886830882117a28fc69d0de6147a3f8c5450b0a06d422084608f9b22dc4e4469d8de61f3444f817700ee151424b84bd07e21fc44e2869d085d22de10481af13391f3644f80770d221f3431e906e8f9b01dc2a28691113e05dc3e68c05035e161244fc17709e601da400c0a1013e0f023f8c89f12b11f3603b899d1d0e082462f479784261612379c1770adf10dc03b431d9bbe1982125c36f109d05de400817704960cec18e83310de6355218ec31d04960cec31a817700ee1e5c34a8e0f0f9a1fc480982570ade324c80b83f712191fc64b183f70fe2324c48347f1955628623e6c0770c6a1a5470788b68f2f092c19d81770a3e2d5480b8d3312310c76125833b02ee255c482424b849605dc18e8913121e01dc34a85450cf2194c3468e0f12862bc45018c92863b092c0bb89470f2e0c742b78e09126601dc3e687970ade15142468b1f19250c760bb824b128e1f343f8848d1c12324c1f88e1118d6261c03b854506391fc60bb824b128e1e5c50c87cd80ee1a543298e0f0fe21f324a3c94702ed255e5aa899a8f2f062431387971339251e80b89f292870624544839c92230bc41e0424b82ee092c488895f16aa270a488cd3302ed243e4df8b5512b5092e0bb88250496243c69989111552382457649119222382455749118fe22a42125c24b121d1e3e21e8352849734cc03b8af5192619941f88655049613ec3c7490f9a662b6a482d017121d20962ea80768a43144c4e4451184321514413417782ee144419d8521116e2b74482882513f524164c489bd12122aac4cf452180ee175419d854513e224144fd848d19260fc425680d301ba24440df816d0a42184c2a6842118be245e341845e9223084c44c49058ada242245fc33b068606245cd889c916f192403b854503121fa2288c0770d2218f4288483f93da266a413c4fb139105de0bb883f116e01dc2ea8826916f20fc56e45d58ab617520bbc83f100205da437c95d04ae2702400c07705ef1a6410c854512ad05de03b854512222b7417b8a7f15de123464983f1095a034c27d878f0eb205dc1ac831d1d311e3e246854502da1484309854d084211fc0d8846085ef244456e82f700ee176c34a8e0f0cf232943c7886f0a8a1234400486f9286267c12b80770a8a13ec4e48c6503621d6217bc96112222b7443788b7091a0bda45bc9111ae6267a437c0770a8a2bdc24684ab07e212b406983590eb205b4309842108be118434181b112ad20fe0068076905b01dc1ba82d2842f084c10b81af06c20d52413caf7104b3824558479780ee157421d8796903f0604743481580c2144c20f48018bb612ac1f88e1e8c4f176c03b86950c4d1e3e2ed84412091189e2a281891bee0e741d090690aba2f6a17bc961150e01dc2a28b39060a0bdc57b84ad01a605dc0b68525182a093c12b835913890bde03b8189073a0e8415582f70c4e15746d387968c5332643a745118a2241ba313c077031241a40524177873a39ec0df40f98a9212fa03bc0f902ee01dc57f443592ea04145f6442d8b1a174a125c6530eb22d841ac848b185901de03b80f902ee10d4324833b085a1524839824a886b01dc07c8177086a152424b90730c4e092e4da824b1272139c41d4627886a041c1ac8ddd087910d603b80f902ee10b612584e115910cb627388628497405c507407782ee03e403b8b2681f30cb4125833b01f2251c4d340f981f2092c3248549085a137c25f810506823ab2216c42d01f215241258331086910b6125833b065a259c3c740f9885a03e41968627065a252a313c44d1af910b6196824b067626b207cc0f91d1a0cb612583430682192421685490c4e092c19688010c520cc4379c34704ae1bca314c801065a01dc4ac842d0a92092c324862890030cb4125833b00ee35544de442d865a092c19d80f9085a1384333c8bf132910b61968d6d01f10cb612583310c921e3c196842d102a207a216c32d0f1e10b42708a67127d10b6196878f04960cc454c8a4c865b092c1a183410c9210b4333832d0f1e092c19d88250422200428f48258f1e092c19d8d9a903f41cc412432d8f1e092c324832d0a9241cc40f8629104b29342738822903f0cec1a183410c92288c333c5490c4f137c33384be865b092c196878f085a189c4a28bcb127d189e216824b06622a62216c24b06761e3c21684e1133510b6313899a865b0cec196842c90370844400478f8f1e03e412583310c9201dc4b088158a92162c70e478f84960cec03b89c4865b41cc2a48343068206241968667820a008221ac4f51ade25d2126c5db0802117a125c24d049610d2226c2571c5d10d64a58e13140d0936226824b049a26b42a484df08690936226824d04962afc4d684e50dd221ea226c24d04963a32126c24b00ee26ac125807701f22c2c0838359049e1524333424b902a2e4422684e7049609343c78e1320e620fa40acb91089a139c125824d0a9220548398822902b137c12b834d085e034c540478fa0e6207a379d017122d1136126854904962e4471482d484972e4445b86f309ce1384226824b105a356a226c90520e62052125c58b17221bcc27384df049622dc126854920e6125c25e80e507e2209422685a08de7) (q (ReplayFast.packedGroup 6 0x18cc09384dd03c60592455c6810d0e22aa471c0610d1218bc34086870c66238c26e8127014a0fcc4558b0291c71a0434384d902ca078c2c780a50c3e087458148a991c6138446b407f8c9e194c27080e1134501e603084df01a61a24327864d0ca2194c4548ac7136603844768207038a059409380a500fe01e420a841e9153137c31786810d0e18cc71a84dd024e277c71788a90c3d277e31784df0c66137409380d313be16ec030841f0d02193434380a5160a33fc10380b10c3e23fa67fc6890c9a0714059832b11fd2c1632786810c9a194434380450156105430f807f11fd277e31784df0c66137409380d30d12193c340864d0ca22b3c47a84a9014a0fcc10381c500f201fc58289df082a33fa71ac06101a61a04326868709b205942c782070c3e38a4717c64d0ca2194c71785bb15b203844e04e2f8c9a19443298acf01c226e2714c8f50b7623fa4e7c6890d021a1c4e74e2393ce18524e7c7c1139e272270fc64d0ca6222c06e89b8843b1a24340821d0b0938761b788b88437194410d4e11841e0082707c1150a5d382615c83a0812701040494df984de37de2f085a89beb02b41124ded85420a8c030837e92af07a44ab4de183a207240ea8e749bbb18241864d9b803a3b12673cd4d19cd36262e088e89afb14e42a28192936f00e44db4283892e25d425e8049050535ce602854109e635c602484bc9adf177c2d74d518186031c2984ce98a92130a604c689037d2e162a384c497032e1460481a317012e160d0819d170900be01782cf19d21f6a641cc83028204d47534aed9aa205045764d519b1204dc6a84d6d803e042a037c02500dd356e17d82a29aab083c0854d53817a05e26a6d21b060d34d60e68e60850703041414d338d5a47e2689c06700ca37823a3c23305921d1a678c1cb19e2046a67ec6ef0d91334e05681df045532967508e9e99433a740ef81be992b00ec0884b1995f22b042708b188b8716cc53b87150e12170a352c6a514da21540fc88cc8d4b1a9447381f710f51a960fe81fb10251a8635086a48bdf1a0c172436d86da305402785ee990f321c02c4c9385fa47f2635c04b0829317e26f9016985b11ac2414c218cba34d2076c83f004203b41aa47338a821a543994c1586d20db40eb811c926b192431e84dc903b24d440e84e11031303e49e894909c6208249ac4e709ca24d23b1c55302f243dc3b14bcb815a01841124b9b8a2636425c8c69707d12d7602580208eff1774650476987ea1dfc3b449a7804e02e40ce8179134e015a5aac44519f52c7e0ec8cd09617159c0e783ae95e3032439e4573804e15ca577c4a907f12bb609a8e82955f3dbc1b18fbe87f7474c1fd4aab849e0a92554c24f05452a662038c8e95230de40b44a898a7614ba540c337074e0da2533c12f19a509362a3824c949b178469e4a2383de344a4b1c53912c5061e29f818684cf17841334a1b8a762d7250cc0511911118e027911a88c3118c34584608dd3019464a43218dd201da188c32106220292501c5a71c4a31224fdc2b7073d27c6284875e93db1234256c0db0959279e179858e939b228c30a49cb8c7618f406844118bb2104476a49bd97da00840758185093e25924dbc0a7011d269e87b86b4933f049c0b449958142350a0ccc1dd0331261e0e281c1018605ca4bbc0490221241e4838a8692cf00840c28eae92cb049406849638ab61d5a374c6790dd1257e16483c892b317c430c495783de0e724a3c9471f1237e41668f4a928f251c16482cf1be9251e6f682cb1e8d0dee1d38970830f061c1bd49439bf60b3c7a6448580621212499c33b06a9248e0f280c9025524661569194922704740078712917f22fc48442b18b9a0ac2487d14f0295243617f85fe916f22dc4b0490794ae0e9c5104183830614c22b6c56d1c950efe050809f077d22fe4bb82ad137922de59b82ad14ad227e2d486470b260d6444dc0f1004120fe19e833f004120b60288caa8a3f147c74e482582820f523e6cfbd0ad63c62379c549202a008407984be8dd315144e5469d946e43cc4cd4667811230822b6c56d1d55189e7df8fa3078e3c7a2eac3a7109515be6ca8e4502763c622b6c1311b39083e06280c70c95081e10782068a3f078c0df44b38d0a06fa226c335066627321d9c07d03810dee250853084070ed410140f780ee15140bb84df0a3e03da10bc37b05a503de0bb84df00ee151407b86950bb6383c2c286350412189c4ce81b10882119207bc17709be01dc21a82170ada03dc412895b0b1624fc485891d128a19646a640f78ada085c0bb8a1b00ee113410984df0a8a12cc461854d103e15bc34e83b302da03dc4ce43b3a0f226841d98af4889b11342ea8666889b1a74272844d10651a764f9869d1c26265a34ec5c1107d15b60bb821706761ba42b645d589ca224a2b6c56d09ca211460788968adb27cc32c86630b7a170456643b38b8227b210bc217076615b44b0456f80ee15140c4856f133a19244918577117d15be03b8e87041211fa21acb670de50ece03b8691113605da10bc56f067605dc26f8077042e20b423f8add0a9a207c4ce816d0baa41e457b421780ee0cec6ee8209116e26741ac8217086a0ecc15d8e3f004110d61e086d5076505de03b8177086a13cc03b85450a3f1a6483644358a3e05dc44f80770a8a10d228fc89f02ee) (ReplayFast.packedGroup 6 0xd8c3d7912f20ae454c00982868f5f003c00887ae9d73181c84d4eb596fa2dec2368e471b913ab61e88b7e9d4b04ac6d746d38592339c36991ba9d4311b484b4e9f8282483a74ecdbd051a36d274cc4c91b8d3a462d98dca9d1b1d146da49138ea21d3488f89129d1707343894e8780ce44ba142d0b905093a162378dcc9d0736ec14e8dbc8e2b0b24184470b9b72211c6d842078a5a110202dc5b3228a1c54385805b0b9a081c6e1405b80b639fe2378dc49cf701443b690ab045e08d416390591b7102be2d980af24651d1614d8dbc840f16cc04d81c71b8a110473d8dbf040e2f6c6dc91450e2a1bc43d187449cf7076c0e98dc90a5a36c2103c605040e36c40e881d51ceb36bc2f9c4d91b91081e2d9809b0a5a37240ec81cf1b5e36cc06482070d8e36e48a287150e1617ca103c0a1040e33da739cdb3016607343208dbe815f000400880ae9cc313646d74e559b5e0ce48bd4e51878e36fa727c28d1b792ade27284e7156d2c162ee831f160939364978a7b0fda241a53dca7b14960e9c50b492f941e29d41d38a46898f133c263864a923b24bc48e83a71251391e26984d7048d175642285d510a939068fe82a89af33c7c6bc81391cdd37565308a6d09c22a1a4a5c9611296138449f488b911622626e7cdcf059a0b246ea4dcf9b9e0b2c73f4c0f96ae0f1c5af48ab978222ac66d4a5f94be232c0708980903b20746074e3f98e2210a71ac92d10d9060e29f8182985b30b472684491b8930b622584451b851b6636c8c2c9c5f13440988bea9933111461685cd0e9e32642194e1f8092044a616c445185937a63278651003a10526c7d1a70905352e1d081e7073514a60f48529032924b66a5892d116128de4f98a37074e29821abc43d06ad14862a282130a4136162a581c09b070e9c5ee41a783ee069a4e4c507139108e606c823893eb150428389f49ac7141c3af4d3b880e01d269cc5db0c2934de78c81351d4533b66768d391a6e0b2469d4d3985960b346c247098e121c52685cdb50b36370267fc19f040133b669c8d83059e363a29bc49d0a6d16d632e85b4872317741c84cd181de049427c8166989f2ed4615c2b91d892ed6010818f1d5d2e0617480ab01192c1613582e491871a2434088c2959f18246254495892a2662560c6810d0e187a414c5bd111113f63f889af0b7e26c224ac3f713110f561e98b7e86230c446274079892a01e41ea84a909fa0374414864f111722143f6888c90531934327888318a2222a27ec64f0c9a194c27e89b318a226e227ec6530c9e13945608828892b01e4326865115a213f456e4019892a0062560c6530c9a20c43f6882a87ab0f541bc88ab80f233821eac8ab07aa018406984df02ca01e4344864f0ca218cc6258ac10336067461381e51ac61364297841f008a115420a4ac1825a01e40308b73004e015c35c86b709be034c0b284d915810f5603088ab025a01e45b9802700ae0f5435a915118962e9468586d1088e345a1eac06101a6137c4558165025a01e401380570d721adc5678b81184e312c0e483d51a2d2b3e0698689038a2bc46258ba503462b066938b0b18952856144829e92e71a2432786510872105429685b0915722ac0f98061025a01e426c8b73004e015c35986bb22161ab460189731a2e33d45bf866b1a5a331c1e58bb492e7075c66848ab89be01e4317863309ba053c67048a79bbe198a196c62f0c66137218bc6810d0e413203cc64f0c9a194c03c807f065a229c18b8e1e914f193c326865111550cb619686810d0e229a196c07f065a25cc4e7c6810d0e27324c8c62f0c66078c0ef84dc865b137c4e789910e5e1a24340858480ff137c327832d09ca28544e7807f10fa28be2df8880942b139427089ab0b7a21ca196c4df0c9e194456089cf10ca16f41968ab690cb2ae42738864862f0c5c4d985bb138126ae27084e510e925ce327864d0ca222ac3268653062e25cc4d549918c9e19343288653101201fc717881111c7236406e88ae80ff2b042e085bd00fd21de27084e510ed22ae5638ad90cb716ec56743178c9e193470f80dd112a16ec441407f89ca222203cc0790c9a01fc598865b0c9e0c5c58d85c1165d0c5e03084df0d0219443438653139e0c5c30b82fd0546093c4558aa5132522ae2708aa51349196e26f864f0c9a19444f58a15141213842e08a01139e284a03fc0790d021934343807f115616ec471865b114e2872471c6810d0e229c717465b8cb622ac2c4864d0ca2194c47188d9145e22ba471c079115616ec340864d0d0e194c47188a71381238e06984df00c2268c32d8079115616ec2c48b0513222d442d988e316ed2646096802700ae1ae436084ed094a2642582c6810c9a194434382fd05de185c56c8a2f894a33b24d1c2110b212646199865b185622aa471c64d0ca60bcc6f48dec9157193c3268b2680ff01842de85bf00fe193c31a86810ca21a1c3298ac113220c5c30b82f905fe0bf41cd82a3145e087612790f280ff034c26f80610c9e1a0434384e100fe08744538afa843b1a243278681139e23ac109816509b215fa03fc4df0c9e194c03f80e1139e26c203cc0d300f2137c03089a30c9e029410e88ab158213845828afb0b7a238a582c64f0c9a19442df85c116312b063278651160a16fc2e08ac0960b193c32889df958a16f456649a38c5e)))) (q (q (ReplayFast.packedGroup 6 0x2c01b9101241e0e06096812b06710d9e2e58dca861b36bc0eb8e5482fb1b1c6d8411b801600dc09540cb809a402c8fe8db91b6a019c64440af8d5636da005cdc5019636bc0058dc9099202bc69883390236072c0eb8db31b7e19ac0be8dba850f00ac36c84831b86110c63e417d9a62372c90786bb0d5a047e1e58ddc8237002c6e484c9019602bc69883391b5e02d486e40af801637242648dc7019636bc05a874508320e046d98dcb1b82072c2b5817d023a373437683670de21c146dd82870bf1002e24f80cb1b5e013c05a854d03b211b40058d310e8a106c1c08db31b96371c26e847f17a6244c3b385670cba1fd42df87e68017032c6d780b5001604741868bd28017127c08d80cb1b5e00dc19c8135082e36f46d98dc10056047c6db8363015e36fc6e6922907a6002c17f8067077203441cb8db8823f402c6dc8067245102be6d78381015e34c208dc0cb023e415435c811b1a62483c091c339082e10346e0411b823e1bb437887450832106c6d98dc51b82371c2b585f90c4a36ec08d83671d09047e0658daf024607640e58dc91b661d1469880cb1b5e02d42648339023d048e0658daf016a048a1c0c74508362e546d9411b819636bc02780b502360bc41768dbf1b72075c03391548237032c6d780b5006e02945dc80b11a6236cc09a81cb0236118c186d055000223120bfc76d1b6d05be1b18280819702d40648db100ca05fc1c080cb1b9a0bfc17c82fd1b7e36e46db838700a213646e48a851b861f1c238909e819705fc0b78dbb05de36dc0648db105e236fc1768db9070e032c1d18dcb0b66292a0b7c4731b6e11d4698804d019236c40bf82fb1b7e0bd46dc83810142019405a8037177e29bc897816f024a134435691010336371c907830d02820f141118db2861b0c346e54475819236c40bf84731b6e0bec6df82f51b720e1c6df87451b660f1c3a3828f1b6911ce1c080c91b62019426c8dc908ea11cc6988e91192e3a32239c381015f02bc6e5438181920e046d8417f819236c40bf838183aa17ca0bfc037014a05fc6d982b31a5237341808dbb0c0e11bc6168dbf0f5e36dc0648db100ca0e0473d417f9a5237345df817e870334a46e687af1d2236da0bfc0c91b6207243d78db700a203246d88065006e456c4a084731b8630b46df80b507860e040bf8aad8a2e1102239cd291b9a11cc01b8c2d1b7e1ebc6db8051019236c403280cb016a2ab41e18dc90702075484f87c69a5330b44868dbe985b17fc6164d0b888210ec29e853099e317cc673c46d1b8930b66e680c91b62074c3d78db700a201945df915b0d9603246d881d309b213446e48dc70e3637125dfc0cb019211d45568dc88f5f007c144476f839e3a82394c46f225d189638282878ad60e346e4846d039e1204221828708710e362b58dcb0b9611bc1c68dcc8bf3370c616846b09010e360f983030bf239cc1c645f99b9617e46df805f0c8117e6304856b078e47e439486b70c4a39821c6c1f3060634c405981410c8239443984367806e0bcc5dc42878a2e154a121c14100ad05f623781cb009e15ac3018913090d00de6e2803708da37240be876f1a6105f66e2803708da372474c82431b6e371401b846d1b9207bc6df81ed1b5e0d8c0f18db303d205f42b58137177e33c201bcdc5038e00dc6d9838d1a620a1c6df81eb03ce07bc6d7817d1b920d9c2fc8dc7023a1bb4382871a8bf30e3420d8d3086cf04dc12d42879b8a1ebc1c68d31050e00dc6d982431b6e01440e3915b0d6e0d9c6d781ed1b9215a45df820509a217e25dfc3c71d0517e62fc8dc686cf090c6db8287038e0d9a5cac1371b8d0a1e1218db700ca36c40f281e71b5e0a1c6df438d806e36cc1218db7172a0194000800f1b6207940f38daf1b7e04d45df838c972b1ebc1218db7038e48ca01bc7af048636dc0e3803703ba34c491a8db08f5f090c6db80a31b9616cc2ff8dcc8bf317e46858dcc8eeb0924162476f848636dc0e381ed03de078c6d78dbf1a5236ca121c1c7048636cc3a281dd03c634c46d88dc900ca36f41468db500523a2c6e2424384862e52391c68b0c3d090e121813519ce13446d742438f5e028c6de8295051a34c46da920f0d761ab47668dbf0e4636bc0ef8db30e6a23246dc82c704851c8e6de82951d9a1c8c6e48ec122161dd46d981dd02fa1dba766cec12216071c0f581e71b5e05f408e4ec18d66483c5ca4e8b88da48a2391c1ef03c61dd46d945f99b8e339c69880a30e8a36cc09b8daf1b7a079414a829d1b6236dc6dd806500a23a2c39191f90c0217e2685c1df1b6636f40a08d3103ca36c403281ed1b92071c23a8dcb052a0a6c6db8db50b66325a673cdc7067205040ef8db2972b1aac69847af8eda36ea3bac76d014636ec6988dbf078e393c6da8ce7058e0b246dc824384860afa3b6c2911b790c36302830c80b702945ed82fb05e236e46db8dbb00ce08d43d7805b0ed90c06058830088670fb42194745806e1aae14a8dbc84b7106c6e340379b8a10645ca8db70eea36e42ff8b951b6e372c1798dbb0c121d1411a8dc11b6a342c01b82c90e2a1aac12d4b958832372c6db8dcd1d821d145ca4ec19b9618147414b959b6a342c2e14b5587da2d523bac0ad18ba0be46df80a5060207746d78db106c61dd437590c719663a323d7c5b3172a3732143c1d7009e) (ReplayFast.packedGroup 6 0x4d46c5466785f60a22312c1f72101183e23e860e8bf700c41fc8cfd00e117ce740859e86330c645c842ff8be607040f782ff0bf615840c483c28bf717cc17f88270bf517e60e582008be714fc2a28d1c8bdb04f4390452f8276269a0cbc4031add06460c8819703d214ba035c06b1b9e39f41678e928bd7007400f810c8aaf02843ce44f986a205ca269c4690a7a110423043fd8b36015c64683fc88eb2c2c882824288e704f425c90a30e41118e0e08041037d103e023804303850f56063802086af0dcc2a08101097e192424d835687a70ec4486839a87a3383c5f443bf8186064a1dcc0c303ba064a1d4c0a907470104046438d8d0a1a2c60f43858ca620fc487864a86cf1a3c5f843398bb61a5480e43238d2a2de2186c5dd04da35aa17aca031c4a1ddc6248ed485671a5c2ee8322855f16ac3238358850f103c67242818bc60baa13cc27901b60374456427991ae03644cb427792ba252423e893084b726ac43242318d060f920edc1dd1be905fe6418d7882fb13e44ba4151867e03c413c4123880e13043228c8e823718e431d891e823309dc084835881971a1448b40b38bc6199a04bc46d03b61c4a02dc2ff17c9008e20e86f2800f11b4223851b02f21be44a082af0d8a10c400380708023115489a400b80b6008c04b8d31001602cc159846d08de00446e48dcd1b6e13241868dbd07aa36fa059c097019602cc01140cb8016026c02d8daf0046025c69880b11cfe37146d98dcd08da004409a8dc91b6e36f4756917b1b7d004604b8d3108da032a005c01100b636bc01180971a62002c09a8dbd17c636ca01bc33b06b1002e02d8daf02a205fc011815106ce1acc889805b1b5e07446d88011023236dc091811b1b76028404b8d31001600dc1188db902fa3a72118c6c7042a211a0bec2330da5054600881191b6e048c04b8d31009a0544883412380ce01946dc8db1072e219a08cc01100b636bc01180a1012e34c40058037024636d411882870d661ae488986b71b7a046417a8dbb0da636e412d83c507a636cc0e590cd0ed6066c032817c84b7025c6988037024636d411880230142004414386b30232444c17a8dbb0da636e402d8daf04b6211c50c81d11b61046602d8daf024636d411882870d6643e41408dbd0022025c698804d026a04646d9871307a6096a143c1231b6a025c3bc8d308247016c04b8d31050e0ce435981228673004404b8d3100b636bc1438dbd026a36cc1e98023009a43e412d8713023207443398db11b720e5c1df42878022016c6d780971a62013414383c506ce1acc35c83390d6e36cc0e590cd0e260e0603281aa86730f4c6de428785ea36ec008825b06720d9c35e86f10046016c6d781cb1b660acc0ec8dc903a236c404b8d3100162df45bd84d30702370414386091b950e06025802109ae09021b3c097241e34c219cc05b1b5e025c4168d3085eb00446de83d10236096e03380650e15046e02d8daf004602c46d981cb012e34c40268caa8023025c698804d00b636bc6df81d7002244bc8a9911f023636dc1b1816f002631ea08dc0971a62046c0a8c0291d39046e02d8daf1b7e075c04b8d31009a004438986b3023500466df805b1b5e002c03380111b7205446da823d16ba370412d86b321f205bc7278db684b7025c2068d3082a3003c02d8daf1b7e05446db836319661c4482a8c7a82a3019c8058db88237025c02c8d30815f15a42ab405b815e1d84011805b016236cc6e284d109b2371c6e481cf0e3502be359802300b602c46d980971a623a7c2688dc680b713646e484d11b8e025c6988dbb07461d446e2846d0aca0d9a011c1511b7e008c08d8037015e36bc0ec8dc90c82016c6e640af9b8a046c05780971a62134426c8dc71b9215941d1875106cd05460a8802385ea36e408d80971a62013401b825b225e029417c8dcd004636dc74887f485eb046c04b8d31009a019c897825b812e34c4880840d1b82105c1d1417f839636ca0a8c1d703b639d202dc05b1b95046e6e28ce71b92008c6db80971a6233c408d830d1b7e11bc3208dcc823713246738dc88233002c01b812d02323a92011c11b05fa37340578dc505ea36e403382fb1b7e025c69881511b6a08ec01180cb81963722011c0971a62002c0ed8e8b004600820a8c067009a00a4164823300b21acc35d91130d5a2eec8dd8715060e0ea42f58712823700dc05240af9b76372c0bf80af006e16cc8258dcc815f05fc01b919f1b72451487c86b3012e34c49078059025a00ac08d8dc1082e0ce204bce831b8a02bc6e586090e8a36cc04b8daf02a21cb437887670be505463a28db3001647e46df8dbd02a2458204bc38104b6025c3a28db3039601446e586091d42372402f838508de3734320838d1b7e34cc3aa438580a233ca04bc7451b66072c0288dcb012e106c6e381371226172a1c0c7451b6615ac6e3856909923722117c5ed07c5032e3b684c91b8e013401b84d91b5e0ce49079101045e032c052422f85f60bd417e8dbf1b7237340eb80670e51032e1dc84df001600dc6dd8dbd07020a346da86bb0d5a1acc889800b045e36fc2318daf070a032c0e68db288c71acc889822f1b7e0a346da86bb0d5a075c065c0a101960a248058eb51b720acc39a8db2845f02841468db5006e0a24805822f0da636e21dcc7791d39091612282888747)) (q (ReplayFast.packedGroup 6 0x5ac0b381df04510d6619e83588deb384c1998659202e0d2426f80d301b2035406f83471546094c2cc862d09161bd44ad89450d4310a4248836d0d4219c2391c3290d2e0ccc32c83470b3218b42458723127109361268b670881351e1998c2f091624e269ec5dd063e34f41378d4705d534e669c82e4803310a421380189b0b405c5094d838666360a52ad017141109d65668275160505c60b88a549af32414332417d81fe05f25a3c5410fd312643f4462b81c218ac5a341918a7206426bacdd1054535ce107810c9ae3096c2df88769ad7101c6b544bd84e60aba131c5ab04c612f26b7c24f0b5535ae28387990b56098e24d826297f7225c2728ada957b03745fd487790ee2af4273886884eb3764479426384ea098c01049f1a02a27c23aec4410eb933c606389768b5716ac2d7864519e10abe2d582af0b2633f24f8c0ff13e134de2ae85808987006c2098d370c9e169c322863f0c72130a6a7c0f319d134ae03a84f50a76353c26e42ed857e0bb46954d51880e3a525f1c4070a1a2f8a6a7c1ef131d351e90e895981562562269c5d909a5351604588d512b134e66f582e697c7169c322859317c534de2d785a908261dda694d06b041d17fe2a086950a0e2df460089c90c32155c2ff4c3b987626dc20f48a38d2a34a42ed88a295372a6c58a4d358a1a03fc551486390e613844314183893a060a699c6970462185a110c9c904421cca1e8c4990a760f421ebc8ef12a201b4550422184420f5c3208618898b102420f803b098934c615c82e499fb042467e4d298d2a34e2689cd71097d130e3ce84c299ff0c7c5f24cfd81ea0082679c8eb158a37644d84cf18d1612f2676c2212109339e19d8a9f06de09c4672c759126621ae061810c8407080c762475f83c2423c11244f389e621aa08ac107022a1d7a669c0891b0932ce34c918c8a133aac6ce81351e510d5e28483568edb35443b64cab861e44da0ccc549154612fc24d819895db2bb46558f0d027239aa655caed1ae932a66548cab088e11146fe4cab9f8e112c6ff4ca99c023f3c2248fc8833306640e14ca192463282651c1e71d650d662f5835899370c9c6514177995205da64bcaa51816093c06982811c1a2e7a540c16d05564652256c4e509590e2e2f1808905d10dae19b83a70cb22a0480b836b09ca0e2a0ccc199038932361d481b50216043c06390889137040c44d4a598d3245024a3c53b14b101ae6768947027201aa4afc3a712be4032140c089050132260e78200955f2abc7534c838c920d524e4c54113910ece10a83b28b6301242d84b8389c226b21b8cb830c920dc4641873501d9320e19e8b8296d7093c0cb450b880e142c83786830d0a2daa48fc549098918ee31c863b0a16247a63dc651041e12d43ce46158d0e1a0430a4c6f8c0618247dc4c2d90ce0b9260fc6330c6a03422e4c46f0b91306e79f856b20092fc623584470902469c0394be58bba1f025dfcbbf1cdd2f8e07f84c0977f3a8c1e38e9a8c9719dc32584a189420082541ca1d15060e9c5294bbb822e072c6f081d91d8d2ee60e584b8972b11bc303848697230b2c70b4b7d8b0a078c2bd4b7b88b648725bccb79039207447364b799936396a5a9c13921b92c2e09c8f3c949704e478941d7949607440e581d71d85292e52581c903a639c2525cd351cb128ee51d8e79039239a251dc1d103963b22466c0651475231e46688c6948329045258f389513013c0288e8e949715947654a4380763842520c5671d95203e13c880f01c220ba51cc46f1d7128ce7ce8e1505963ed2518d0030c0a3eca50ccb31167216ec5934a03965e1fb459249ed95ba138c58949d187761e5e5f6899c8e57254c4ae85bb129d14a634586830f2d09ee2f0827b04ce312208ac649093610f439540cf819e045429484be88cb1194906845e9357141c3cc84c5116a239e24d810a91b7138c4f646eb91ce138446d4369874e0cdc32c836906d60f2c1e486630266299c37586ad061216fc1c549a7863e2cf24bacd470272388213dc27b0b4d24b64968e3511b603644cd427b8eee09ec2d748e391c61bfa498c25f1a89238e88f8bac919b24c4466486b892e2dd2418c83111c6036c06c8998906321ac40880e110610dee1bd89789293290c2df8a40928328cc2df8a3092630e9c4604917866a306a489c71718162742097ce451e3204bc751438b96a60e2c5d690cf228906460c8853481ff03bc07f8020921f072467f452f839214ba480c02b08e903de2cb80f682ef165c0bb44358a0e10d2002c1d300091cd62868734918b178c6a7414d829a334a456c133163d219627a8a388ee714ec3b943a9836a0ea21dcc1af077120b60318d12901b125c6b9473182821cc2358c01b0d611f362f08da48f8f028405887af9c820a9a0c9c49720e62a240c9470d81521c323cec04720f51db6085810f0092286a3b5c543122e1612037c2cb00dd1d9e0f38bda8ebb150c406421b8bba086a3aac0770e8f178c6f947458d2e0ca459e473581fe1024260472d8d1e1d722a7c0d30a9d145628a837d0c6d1c6e2f18c6e8647194419147158cce402c1cd417195ea05c448047119f1a38141658fa48e172cc459c85e9166d1be669b8d948307157c0c142d780da0b5a36cc403191d1b4e711861e80d701ac6e78dd28d8f1f347df46ab816208aa339cf0f1d12) (q (ReplayFast.packedGroup 6 0x1244552824f06660d2406984df10ee22d41f88275049a305c06a80df151a1f4456987d3185e122c190893b1be2094400c432180c2197c13385e11bf231243238639024a30740b380d102ca0de40f483dd0641124650284e113dd094e80888b5105d09360118493049a0394129436d95f616f458142538cbe008c54e867d0b220ccc32c9017092e0db42de8b0316521fd4273858b1272302c316853b01aa037c5528ae904a61a821b6c023092e197c54e85910666196458b8afb163a1fbc2c68c2f09ce24e4605853b01aa037c5528ae5085212442e885d70b6608cc1b6469d8a1a22d22f8c997135213842f8467d91e616f447545ff8a2222ec50089e3122a28442ff89f68c7f1704315c5bf14a917fe2148e528be3008c351451d804614745b5824c8bcb17942df85c1202e14845b58a088bcb008c6c2851d202e16f412781971415164650585bd1425148655288bb13d63514315451d8a3a357446b451d954a28144f784e10c55144680b833309be35bc1a344d38f9e378a24fd01709be127a10fc21f0b21127e7138c9c89271fc44d8424d804609342de82750fe110d60118d78876326a42708996849b33cc57d40919d4604e46ca40238122008c18f824d160909b627a8a268317101c2494023831602442ee865f063e0acc30f861906421a14136825f202a092c1bf83b1086a03cc674802319260a9a21ac0910bba0c7c32f82b312620c821d8c5f101ca0ec469c41e783ce2892125c50d01fe12fa0c5c0910316092c18f8c4d049b0ec430c424b8122127c0c585dd19fe09341258434898716f453d40079f7a3eec7e08eef000e37ea24fc0910cbe127c18f85dd04de0acc190449f8122062c1268cff086b378c26f80cf082a22d21abc6590cae2822190cded061b402c172424d81060c320c5c091049a062a115c31f0bba08ac582424d918a34f2115d00b04d635d20c6c18d045614cc32489568457063429a41bd985a0a8a0c5c09119fe36946f141298686127c094818b01a1045620b84dc812304542ec824d012204541ab864f0bb20c846ef865f045606f433a82f50036023c12586651296367434e824f0e8a0eec1bf8dd512b6250c1e441bd812204541ab822b0c9e1764190865f0cea0bd440d801b01d6023c6f184df1b3a37544ad83cb03e6335406481bc8457024408a83570c9e1764190865f0a96065c20186d91a821fdc705863f0eee23743df83bb04e60dfc6f184df1b3a375420f844112b60a640c18187045613643638f19177e04dc43d43578bb2152454c8407098619146a78776849b1a544e6424b84e6227a110c83909ca27a20cccc49191d045604882210a92259433a824b0d2a10d43998507139214442628b7d0a9a045404781990f2e06240d78d6306ae122c2de8b2115424094573419992ca06641ab80d30b7a291c38b89b4849719d44b280910442152403b8de309be093412583570b7a2c846a389b486af19f44aa424b820e34da110c0911bc6369429085e48247243430c40cf84b616f4431409182461a5404885d9139902460918091019e0d5c12585fe819f048c34a80910e6627240f985070a822df426288a30cea259426985ff0652088430c87bd1d8a033c5a38497180a034c28e867d0b7a24e44da467d9636384c4dd451d914224a4840894489a71a5439989c90da619f4283854116fa194403084d28123048c45180910a3a378c2f2c38d0b7a0f5e56484e511090e3656884e51119024609188a30cea02441c683d70b7a17921ebc10f07ae202400545e596362a9c4aa8ad1165a29444dd438d97960e3228ec51306e622d4620843d01fa1052269c497180a135c052817d01de1e740ab8e3a871b048c45186950cbe144c45a8c6b082a273400e868b16fa300430c85e51bd9092e1108e1c8247377c26980e5049617642038be3071a40b411386a50cbe101c249824f06fe3c6c33284df1876048c50d84411bce034c78e8449069a262a1c6c4d304960e341e7c4df1bc50e36203838d04c5092e26986750496378c1e782290dd62c1c273888c879f259412584d301ca377c37a85bd07ae2c844a88a7515fe23bc4da858d1a8e07ec199853b079e06a45528ae7059214743d046f592ca134c0728b1b154e23dc37a89ba92cb283c2de8a1684972f2c6f1824b0dd716f457f84e71109092e5e584d31bc61bac1258b1a84530dcc114472395f2139c43e424b849625942738723134925965e5872310551bae63884e7140216f44ff46758be2386a269c65f161a34cc6f184d30dd636744a58dd51b4a176417a8e250686264c6d7899b151e2afc6068c0b0cea127c43680d302da25926d7c4e1188e26b24c9c3431325134e6f184d31b4b36942de8ac909c22bfa6d2cad109c22c1a4c9c2731c32030c01b47cf8f9e264a6a2ca0109c227aa227c18f089d2c3632f8d331bc61bac6ce894b1baa256c8388b0d195e2912269c1970806134c0218d449a671a5c6f183291796096c2de8b3d10c72adc4314bcb80c20de417e424b84960dbc70e81e117960bf619482a9054e47f417e82fb1a6534de48f913503312e0e204883e8f7f176432787be8207040c13882611a6d1a7634e8aa51705367650384e113e5040e1a9835b020620fa69bc89b16cf20fc1aa43198142027c10a83c3063108361068d3692b70e9c51b84e1148908a603081010a1a) (ReplayFast.packedGroup 6 0x4e474444c59e7636ac09a8ebc886f223c21b8886897b058c1ad44b58142028c11244ad811a02843ba44a5854e199c1f2449f87d61d7c1f2449b8d3233b2019c03320123edc3039000892733f41aa449191322c4c0fc890289170ab449e445386a60d54023903c886f184443f44359596184456143b78e160eda190c32106b50a061408c4d0c3a02cc11e8b5d030e1102215cc610cc10d0607d80ff06820ae4213c3a11a960efa201c31f1262177469843fd8032229a1e8c10501e61dda13cc80f04f221a21dbc5f51fbd09f634a867509f6209c5be822284f7176413e889e82a3054413d41a78c92069a106c539041902be23680ae876312d4678438d88d632621b8c6791a910966012825886db00a41fe436b83aa1d8a0ddc1cf037502be0e780ae86d304fc2b94323916607e44eb43218092058a143c5dd064509d66a58da084d30bac174830f0589098e21d83d084ab012420a41bf8e5e06fa07ec27101f9094e06a8798849b04c475e422999fa10f41ad41a7867a33f4143883e82d7161c32383b70b3d040633086230cb221144f984ad1181037e1b7864909361e3a06ac40919fa40546b140bb8032198a019cc6f1461008e2a484f505aa344c0798bed1262008415c83a103660b8a00cc02301aa006412a8434803300cc2df8019017635146f140d58032035401980230b7e35ac4f5883d09ca378a06ac0330b7e006405d80d513d628044b48abd1079035600c80bb01be00cc2df8023140220f41398253032e2a7c4f18ddb13b102ee01180bb1d62035205dc24d0047008c019401980660064011c5bf0b822c6a00cc0bb0202006401184070a92317c131402382d6018401180330b7e02ec0808019202e137c3e78333154a302c12780d31346069c52e826904522b2a134c2c704ce29341b4840b137a2502114c5bf004601dc49b8d831281069e01980230b7e02ec08080190cb213842528a690c5a0dac2c389491bee01da0b5c023017635c480b4101804602ec32c8255049a35c433240bb817600cc2df81010a26035410989bb1816034c66a81250a520bd2080cd6b020102ee05d82550203405c01985bf071902ee20389f5055e03d41344033804600cc2c8842b004600cc0d382550032354424882750cc900ce08081a720e6008c215836d034e040480b84df0066100c2ef854b1c920bd4322864701d6049466a80d1036211a2019c02308560c840d381011aa2405c1d883330b2e066c32c812d18162a94019816b15a61f4c5468acd0b1a30bc05d80e70dae442c60a8bc70b86109c2e8416b89c212945848c2f1605040606a842b034e01841b984370a1a04041b882290f8e05aa21bc437004610ac1b6c36d17be277a076c373107e03b400f878e886f069c12a80d48857008c50f81a708a610ac06a90730916008c21b89de8917144c2ad8d9088a7069c2158435886a035221bc9c3166a2cbc57a83331da110d61098513173614a426c82f501d63352215c3210046280a190c1a704ab09cc129837306a5069e01181a70b22069c2158320834f069c75882548857008c21585910046095421581a7086e30140698c0b09f910ae0d382550a0e1524203826284ab008c56d802304aa225a16fc1ef244509d632b8a1284a7191c19e833f18922612128c2df1745069e0d380d500460934482825304a10956272843484a3008c128866484a7008c0d380d5049a2fec80b424d880e12f20d3c023044209d4126802304a610ac12a80d501ca3014069840111a2069c1d2816d1a4a05c2215ca710b7a29e2200c43b08550c86011865906da40a4129424d81aa095413a836f180a203407a824c84eb008c1b685912056094a12ac023086a2b6c272825390522202128c9ef09ca2102126c83f0f1d08e613887fc81ab035411c85bf137508e606a80231385088633e85bf1b11035611085c10b7e035400c85070a821314011865f1ad626ac68c88e914120fc42008c0b12722a74245849915c62a6c51f901a8443006406a80231ad6164419980231ad624142a0893909162a9431685991649035606a85bf15a216fc12a8221107a311c40542218b7e006440a88f707e22e6206ac221004603540118221120a08e433284e51112093444742398046088448289e1108108860118905044208e462388f911e6093619987b30cc908e60118ada8443006440a83f1004627bc5cc88bc81ab27bc43482791815006611080d50472101c00c85bf134a25a4815869d105508e611080190b8216fc4d7422181aa00642df822101ca101c11c8511117508e62038a4d0d3a17fc50d84df0472405c41e422181aa00642e085bf0046197c57c8a09093e405c6058a9d09be1c8c069869d15460fc454d873a81ab00642df84d3003217042df80230cbe035411086590cca137c6b88b19080622d2110c0d5003216fc6a285e481ab00642df802301aa088432c8333049a19942908c0b09be35c412780d3116a0fc41288ab911a62a2c39d847d0852114c5598937093a0c82128c4e1182e237a126cacb11e23764580422193d622ec6a2877d01c220f425880610a060fc420f40df84421384273883681ab00642e085bf0cbe2c6431f4019849a006420380d5004626a44b6902b04a503561268019080e14441268019080e008c502843509be139c45a88408033008c2f8851d004610d44548023086a))))) (q (q (q (ReplayFast.packedGroup 6 0xff459c80cd07fa001c1ba870b04fa0eec48385f501ea02442dd8ff484fb0334003837504fa0a2c15583fd0e162cdc5758b26851709ac01b833b019a09d41d080a1061e27e417181b3074509f61fe8b3907fa170c59b8b3112c22634543427183ee333205fc923017d098602e82a283ff17ac70c886b00ba0a8c74b81ff0735096e12d8141026e356212dcd7b027239c20ffc80103fd09165398305129d08e665582a28453096c40841d78a1e23f20d6cb7d04461612081c3fd12c20ff459b8a57150e32bc51040b5959202d42e0865a800f040c003419195aa122c51a41718962129c255416b948a29b41d38a06825f02842fe410985e60cba07ecadb18fe2b5a076cb8105c9001e00380fd01d903d61fe8b26816b277c56c409187fa2cc2003c0f5000e0cec1858933171609c405a4007800e0b4c04880df87fa2262048c00701ea0b4c06f826b186212f402e8b8b019a0eec1fe890709f6024486b80a3048a0a9206fc0df019a05c206fc0f5000e037c0848271019a0eec27d828b07fa09f4483868b01220a643e04109819a194c1ad8353064212f406986490c860cfc020833907fa10ec0c8816a81bf037c13980cd077639341fe85f5047102460488fbe81bf037c07a83530c8e0c844c2888a81bf03d400384bd00ba0d641ad80cd09f606b40bf8557206a2852003cc21045209c413580f5000e0cec67240b590d61d62003c22904d603340b88229019a0eec13980f504e2089c08482fb05320a3c1458fc3000e0af406789ec800f03341dd822701ea08a413582730212098413882fb0516459c20e8fbd025e0d54069810d07aa02d406181d707fa41ac1c284cb1a1614dc23080df000d0bee37c8453069e15ba16fc1f903ee29aa16bc5bb11290af6557862706463ca2084c907146e1394084412f869e04ba084c8c7120e042451b80db08550a2e41f8452845303d41ac84bd00ba0aa415282ef0511042649784c3120d03d608484f505160d5407a826104510a2e1a78b8309c1096e43c81fb10a504261a9835b021220fa129c3fd120d08e63858fc482d732a40b588ce835b033422990d7069e0354154417187fa2124421833707fa1754410884917ba224206fc16b0dca037a0b5ca2b1526189452d40df970e381a06ac0a3013e0cba066c0cd047203b2066c36f019a1a6424d80d5065222e43e086190d1619041f940d586de03541ad835504e220fa06ac16b04c2226c066816b04c203541358ce7019a1a641b7816b01be0a641f283eb03c20f0c8bf849b00b609ac130906501aa09cc1698271021a030c288824f0ca641ac107865509f6258c0d6801902e210dc129866082e3006477a801902e200cc272843504a72ffc1eb40df82d6033413080d504d6339c066816b04c203541b780df0d320f94138810d01860d3c135906507d6078468282fb054d06b616b896081bf05ac13880cd04c2035413980df035a0c5434c82df0b1e3ada0d6c699083e15ec2a1841481bf13ec06640d58a82035406f8c1082d703341b78653153e0c2c32486430c7a191c19e825302d635cc02e85290ca62a7c32380cd0c920cf41b7830b04a618f4321816b1ae601742b9416b8d32249452c82190a8a488c0f78580819b0dbc2df827116ce0dbc06688b9109e078419485bf04d605ac03b831900b618620b5c225096a017c3d741078bd22c6a066c0cd020e0dbc0b585b9035a096c1db41ad819a041c2df8273035a378a0b5c5bf04e60f3c280824f164e28645ff8b3682bf05ac4b040cd8b7e09ac066815f19cd096e4f68898835b218c3f6825a82d7240c24881ad1561057e2df826102d503362df827104c20f54066834f01a609cc135824f06de127c34186850d2605ac086845301860a2c0af85350a3a459c21d85c31aae0c7415e85a3164d0af643b84ef10c5057e286810d0186127c34983c50a3a017c8b382bd0ac208941f1841914524194220882d07c22de46f08bbb1476399472f8e671852398c72e86050b9a16cc1f6815e857b459c05181c7057a17f441683e18b862a241f0881d0b3228cc2e48b911f3d0f8601985e485af1c2c388428b819a0dbc2df8261083614720b5c36f01ea08a2066c5bf0ff20332080c68507c20702066c5bf087a031c1b7826b04e61ac4130827109260a2c19383150532093c61080a5019a132426b81e303de157c0bf83850b0e040471f8aaf019e17442ff888282033f742cf8863110503362df836f184209cc130827109260c0c06685c30b323f72066c5bf087a030c130836f04e2124c1398c2106060d3c135824f0ca6137c26780cd0c96298c0808a9d02d6131c315894f05ae23b2263c5bb0b8223d416b895282d7378c47f82d712b904062df8273098e05ac55081010c1e2bf2263c27302d62c92066c4df0532093c06684c70bfe18ac59345ff8b7617c62e08b30898f35e42e840cd89be033426385870b3e040459345e58202174647f8ad915e6225446d8b0e863b0c7425885a3158d16fe1b783530b7e194c1ad86430c7a191c19e8a428b87006450c45bf86de0aa42b9c36f062a15ca2ccc5910c16229c3854591962221dc56d84e3112915ce1a982a5067a0a22294c36f05511436333850d0511148605e8b52849b395c1268daa8a3b0a9c25287af0cce1a64286451191aa461a286c4b507c5124e41f849289c3320c26044d39ede) (ReplayFast.packedGroup 6 0x81c7b840058c12112c09e8f0f025a00042498a2d0912120c7ba856308da016c7b88f670afa12d417c819b000a3d7a249c44b00621d443a791d322a21214039819b03420b1c1658e3d1ebe043c13f84a30b2e0ffa09ec4931b1604f474481370955127e22585fa827b124c6c5849f1c7a04f4255c41b1edd127e09684931b1600ec00380c1192a042c20c8d2e892707cc02984928917001c0874461888e12021f5c00702210f1e02681cf08da2d647434319826204fc2458e88840b112c7218484833f14bc76b41138772145c29687711ed502ae0038112813f440c12140019eda027c6f7819f1ed200042358f6b014f115421d4001813e37bc1f58f6f014e362c0548f0f02823db42b580ab1ec6000425582c28003000c04f8def01523c3c0538d8b07d63dbc00084d91d12072c5a9419f87d63dbc0538d8b013e37bc0548f0f02823db42b580ab1ec647fc35c86bd0d6e1bc4230809b040a0f141e388011ecd027e0cf80010142027c787858f1ec6029c6c5831917c20b1c16782cb1e821b547af446988d63daa18cc19f0002028404f8f0f0b1e029c6c583eb1ede31dc63c84d3027e38f406084db09aa1e7424f419f9eda110c261409f814e362c01283eb1ede00047b6856b0486050435a86b90d7a454435b86f1121e3b5c04f8443088e12b204fcf6d013e1b4403884811c7a11ac23440a787d63dbc0008f6d013e029c0568def1e1e15ac20c8f690896132c0cd81a3033e38f476b845f077e3dac28b846b06321dc2265c0a71bde3db420c8f6908960fac7b780ad1e1e15ac00084850d8a1b2435b86f10902026c25c8137098f1364744449f9ec63d0424f91c10fb5130e22384bd88763daa258ced7095b31f47b543eb89920002058c46f07d500060008f6d1ee215a478780ad01620a9a255c6091ee5129e3018f72893f362c3bc8f40893744045d84491833e3b5a180c4191b1500067b68f7108da0c046f780a7015602a47b184911b163c3c7b6800109270504339848b89a23dba000c04d0ea21d3488081bb0002015a230c4911ed90c067b68f7108da018c1808e89009e076423043019eda3dc423680a109163c3c05683011b163d8c01280590d7a1bc4248c5cb1ee5122e7b881cf00c63db4236848b08c31c4c65c874d0a2e1204221844708c1122e026805f1b1511a622f8f6a88c310e47b5445f8336067c76b80c319b1114e5f087db058e0b2c7a0843d8dba3d7a21bcbd717aa1a3221aca81038510ae210873a883b0ae407b432186420f2a20acd9318ea2e7a190c1f30641104615b82e68817178c0428020880b0ff4418440392f616ec4bf406b80d6096a1c2c38513650fce00e8d6c85ff288c17f43eb8c06120a1f3c0a91bd507160e281c10186325209cc137027235fa13fc23d000e09fa1f1c257000e25ba1f0c3d70c521dc21ebc46b088a12021e9d0ab21360b1c22189b6825f04bc6a185fc84b7096c284406b80d624721e8c56d12ea04fc0998d58875707141d581c2849b0934099813f1abd0f3e34283ea8787007c00d827e87570774355438d8bb238942088020820b13d43798105081233a21c2c9c10b7626e21bacab107ee2b721b9c3f1049e040a1b7c68507cd0d7e12480ec86b7100c01043598a8e117a1aac04704fd0d4e15c8d9a853f0b94433829e869f42244738c9c84974054125433f8132483a042c54b010a101219ec18507410cde49184dc865f25dc234432381822272190c7170a9e45d218ec69920421e6218cc70f15bd0c5635a805684cb0994134430f8b12095c2cf43058a761fa20ebc37d03ad083634c820c85f718ec28542df8a8226aa011c49700450b4e24b8d2a857f001c6f641bf8a8a06fa15ec007172d0abe1f6838c851f0104646428b8a9a290213ec53b0eda2a8a0dec31f03790996020826484f719141e88ce884c7098c551427386361a7a135c1271521099607683a301420b12101c2bb040509865158429147909462ba870d02c908ae52d8a7f085229920ffc24106bd06b60218250823304641a982650925066657e88ed03f629ca0bbc7770331057e20385aa82a30fc413641038b4210bc2c48b2a819b2b1c2718afc806f00841ea80c109b9001e0038375006e0ff4081828f019a0aac58288b682470ff454340cd94ae403451040a385be05440fe88e4806f028c081826b0bba0c7c17580370676048c0d980cc8247028c081822b01ca028c13580370206177418f82eb00820cec003837310d60336091839c81470cec08180a3019a09cc13d40cd86760f4c08180a30ca619e403b800706ea03d40bb84df0a8a1a5430c8b7d1801028e051833b07a5028e0818e1b000e0dcc1ba80cd014603940d6815f01a607fa0d6c6950a0e15040d6415f87fa057a051c0070206028c0ffc037052e1862051c33b0206001c1b983510bd61c54051415190a60b7c46540a3806e0cec1ac8e19014621ac60082608147028c15f8d4a8207001c1ba83fd167203341fe827d000e0dd40ff89070bea1c2c3cd810304e6065c32985e102a229346fc82670816191431c8269095a03b20ffc3fd000e0dd413e833b051e07fc0a8870b16622cdc4b0858d174e0eaa0ffc27d04e60abc06683fd000e0dd459b8b310b1a09f4139870b006e0cec1b983590e2a174c0ff82ab05150abe20382ae851f03341fe800706ea2a1a13ec00706ea)) (q (ReplayFast.packedGroup 6 0x362c0028056800703ec7b682191ede02bc7b48049016215ac7878003018205141f540039d123db40578f69016208647b7856b1e1e000c002846f08ee11ec1028f751ec610646c5920f0d6a1aec8a886ad08a60c242fb8dee816302bc7b48f6d01620d9474481130832081415341138162000e0018f7103c602bc7b48049000a000405286e91dae030c0d78425197a080c01040b181f63c3c058814705a23a22058cf6d1e1e000c7b880af1ed2012410c80051b1602c40ea8def02260f6408e81690d7a07b4378845f1ed611ac23041d5800a00041d1815b888611547b5846b02b502c66c58f6d1e1e000c7b8819b023a02c46f7411d800a00941ec86b50d72454435b807102ea243c22184b08163066c6c582191ede3db40d98ed703922092001c2191ede3db407d80b10336000c74481471b16075408e8f0e83ab000c0b1c3651d1104760e78824800702c40cd8f6d08da08647b78565000a07640ed8d8b03aa442c0b1811d1e1e000c23a41db815e01ca058cf6d08da08647b78565015e3da402480fb01623c3c81f8e8902c60c040eac0051695058e0ec800522161d845d685531dae145c1dc40b1843203ec058848b03e63092089c0fb000a21ac2488806816302bc7b480fb0182058a057c2191ede3db407d800501623dc42b2846d02263c3c0578e89028e362c8ff89010d7a066c37882b5090102be2368565015e001436587050ea61c0c240825d0bf1044e7b680b11ee211b410c8f6f0aca001400081131d1207540ec8ed7035e0ee40ee8517044a154c0aa87651b1644048ff41d581623dc410c8f6f1eda044c744846d0aca00140ea8bad0dda1c142a985170a3611047b5411381f600040a281df028e08940ed8d8a81633db400282a11e1e078c26c8e89016205546fa819b036a06bc6f78ed7090a15e45d640b185423c3c26c8e891eda00146c591ff0d66442c387811301610a8615084c6828f030401d814707d50a861508d8b05a301840e582191ede3db407d8005000e043c64a819b018612e44718ed68543045c7b682191ede15ac0f980fb000a014c8ff81690d721adc2fc819b09150866281821884bb066c15a42199eda086411182a104b90ad6000844308960e8c6f742a1800a105c7b491ff0d721adc787819b07b637bc0d98ed7039208042b4827989923dc212ec0fb091508667b68219082e3da210cc2190447106c6c54219800a00048ff86b32216076c11281df03ba02c474441db800a066c0da83db1bdd06e62b382b50485058e0038e1e829b0d9478740fb89ea3dbc7b684a3000a00040a680fb01ca16d41d18def03721b0435c83d91b1610640aa8a1b1e1e15ac0b141b9800a0ff427641638aea10e465483fd152d053627a85b501ca05342038f731ede3db4002816308763dac2238def07523c3c2b5887310ea16f443c416390b2217c2de885a829b3dbc7b680051ed2107c50d84391ed6111442b856b0aca3c3c7b881e31a5e37d209ec13d145e220a09ec5bd05ad02c65d68ed680ab1ba47444005800a3db201ec0190b890016002813d1e1e04b4000803d0832106c0038f691ede0a3c71e813309523a2402a81b10372247c76b80b90162053431b85631dae066c7b984d90eae3dc42bd846d06d61a5428d8f6b08721d7405a40b1800a04f47878001025a00f420d8007051e38f47b781331d1201540d88ed700ca106448f81df1ed212a47b9821909b2326c7b88f6308da07542b286090f960f4a02ac1df000e00e42ba834f08f2101201ec005027a3c3c0588e3d22f201040da83a91b1600f4096800102c6077c02a903f063a08920b1c005027a3c3c0588e3d075245e42f181b51b1600f47b4802b025a000463b8c791d12134c1c18f7103b2058c22b8c6703ba3b5c0328e8a82c745e402081b507521d2c25b875b11aa058a058c3191b1500f6002813d1e1e000463b8c79007a0c6471e403d825a0ea40da845b08ba319c0ef81da800b00147b4803d0162362c0edc41709a502c6002807388323da201ec13d1e1e077c0028f69025a435c71e84d11ede04fc180402f9b1e01c2002cdef000a00bc1818d8b009a112c018813d1e1e04b4102840d0dee1ad4880856322a212143a0819b245e071c7438aab05a100be0028d8b1ec637bc24d844b0d861d443a087db145a0b1c1658f41087a3dd2002cdef089600c4002803d00763d0471e8f730b3601cc7b187db005e1b0c00b83fa80e7112c018813d1e1e081403991d308360ffc2548f6e80e7112c09e8f0f025a1b0c3a884850902066c0d0856303b63b5a002cdef089600c47b9800505323d042cd80731eea180c058875123a61c7c1ff85c709ca12aa039c13d1e1e3dcc00282051bde0a647a080731dae014c4f38f710446474c5aa8a851ed5088e22586c30ea2121424081a10aca050a102c46f08da3dd44f38f7080e704f4787800103ba01cc23780db9956300464d81091ee901ce09e8f0f03ba3dcc2cd844b006204b40398205090a158c361922f0e0e474c0d78cfb07fe38f400b80dd04b901ce09e8f0f03ba001c1f8812d0002066c112856305be120466087511c7a474c06d83fe800b3dcc0038def089600c41f8813d1e1e04b40008f63054218240028ed703ba124c241874f22a21214039819b058e0b2c11282231ebe0b7c34c827f19822cf413c8e3c892711ac2368f6b0913) (q (ReplayFast.packedGroup 6 0x10e21d80151bde005c04480031c7a3dbc22a8f69095200d422c8443001e3b5c05c800500863d0403787210dc21bbc7b9859b07fd01be0018e3d033a3c3c0f180031c7a06747878f411ede3da42548b8500023dcc2d784790b3600645634043887600546f780170112000c71e845908ae003c76b800118ee31e446a8043033a3c3c0f1806118cd010e7b180151bde10ec7b68f730c12005c04480031c7a3dbc22a8f6909522e14000806f11ae3c3c5f282b30759005e0018e3d1ede00546f7843b08aa3da425480351eda2e14221800f1dae02e400280010086022c0cd872100de1b5c36f86e10242444c0f886ad0dde1ae41ff83f923fe165c00b8d8b01560a6413f8f631ebe3dcc3b4811e8157000c00a8def087611545c28f69000238f40078ed70172110c021808b033600147b78721006a12a437086ef07fe3d042cd8f728087000c71e8f6f095200d400280390086362c7a091ff0d6a1abc85083ff01d2095c40c80a789b2059a037c0031c7a3dbc0078ed7017207242398f6c801f12247b680151bde3dbc03780ab03623c3c00780a71ed1003e2b28005039e080437f86db0df6000c71e85ed0012003c0dd40ab80de00546f78421015e3dbc0018e3d000a15d422a8f69170a12a4030880480df00546f784211eda02bc7b7856508da000c71e8005033615d422184551ed212a424087510e320ff42784015800638f400a80b71e1d00562108015015e3dc46c5806f040e3b5a037c0031c7a06840374015800638f47b680150336068476b80c91d12122423680aa81930774578904f208203246be89d4818f000c71e80b783460052057cf6b01333dbc7b685651b1611b400280031c7a009c02b86bd0de2120422184390a2e00b66c58f6f1eda000c71e8005004e015c359910b115a3a2401686bd0de2159423680991ee500b60018e3d03be07940cf8f0e802b000c71e802d000a02bc00a8d8b0f460e2200ac419002902c62b284ea815f005400280031c7a00b47b68f6b088e0e2418040159eda3da400283db1b16000c71e84ab090a1b0c36d84a90e42005424f406f800638f4016800507b20e24221843918fa145c0378ed68137000c71e800509a2026a055c063000638f400280b703b22f4a037c0031c7a068405c86b30d6a07c48a88179000638f40d0800103a63d9c62e866b00dd026e58f8e888133000424385cb0093180c06d8f62805747fc04c83d68007000c04d81091ed200ac7448f6d09e6343c6c580fb08da02ba015c1091ed2001405580c31dae02c46c5802b05c20122058c0ab0006044c08480c716ea02c2055c1170212026c001814d1dae055408680ab1b15043678781091ed2044c7b7809b0006158c002800100a604740b486b90d6e243c6f7804121320e8c086810b034e04620aac14d1dae044c7b7809b0006158c0028bad0dda415438086b909d6128c0ac8d8b02aa122a0acc1091ed200148ff414d82123da4089809b02b23dc40ad83b9084a286c0a681551b163db423680fa82b705647b881131ede04247b4809b0006001478780ab1b1600ac1fe81b8815700ec27980aa82b3026c0f4873d077e3dac28b81091ed2000c2b183e11ed90536087810d008e0c2a08ec02b048502c604d80b082130c047b6814d1bde0094029811d0006158c00283d90d7a1bc40ac8443088e3dac21c815b0586180408484a71ee904262b180011ee6172c7b182f3014a083408489310549056e236855b1ee1056600283d90d7a1bc435c86b70d6a454404d80030ac61204236846f08d63dc47ba8f6b0e7a114c76b8f63121e0814787414d800a10646c5833f0299047604d80030ac6000408e8def074605147b6414d81363db400083a30006158c05e4145800a10640ad8d8a823b030474480c31dae001420c85191b15044e00185070136144c24540fb8136000c2b18005056a05648ff409b8006158c002819b013637bc0da81b31e1e3b5c0e480fb1ed2080437f910123fe362c2558003013637bc089800501f63da47b681b51e1e06cc76b81c90ac6066c10087030de2137c0a2811d087212042228f6a828b001407d8f69013637bc0da8f0f03663b5c0e480030ac6066c10086ff220247fc6c586fd21ee145c50d8d53028e3a2208ec46b0979044e00280fb1ed23db404d8def036a3c3c0d98ed70392000c2b1819b04021bfc88091ff1b161c0c37886fd21ee31dc63c84430672044c23f876b090211bc7ba8a2314923d9c7af8387155a05ea089c00501f63da404d8def036a3c3c0d98ed70392000c2b1819b04021bfc88091ff044503ee180809b1bde06d478781b31dae07240018563000a066c1de40bd8886115423484808137000c0cd85630136362c05e8f0f1eda00141ec811d0d723dc435b8c8880df3d7c0378f62817b026c0d78ed702c602f40e880051242362c00286b307b1026e03983f1000603ec744809b028a044c6c541459dae000c2b1800507b21ae435b890f0299044e2798146813706bc78780fb1d1200c40cd80030ac6001404d844300e21b1435b8201039e02ba04dc1af1e1e00c40cd80030ac60014000811300e21afc362870f0d6e080404d81cf039a3dc47b38c7d0ece19047b58c390865044e2258f6c81f7066c07d86c5090a3db207dc19b0006158c00290550d6e2eb42fc8ed7035e3c3a058c061091502be26c8f708093) (ReplayFast.packedGroup 6 0x272c0ca81dd08320592068c02117da3822058c0db0041004e27a84190162004c0f081eb02ca03bc49840138162106412f84970e6a41cc27a80e513e234d412580ff004215840928cd1126a059406883e707ba004c60340b181ca41cc058811d092e1cd45f6811f049603fc010868b024a034400980ec823f039424b873517da106421d81190ca2007c15c83a10326391c11c411da122488c90e8bdb05c502c60728419087613d40f081ef03d61dcc0b2834101620eea08cc67901ca19dc21f814b0776243413941178d2e086a089c26d08120082086c59503fe00741af410986922712082c84b21e620ca07dc59d164d028e05182288197131409c80ca81d30d4c03b40e797822f0c34640db847e08f46d1905c819b0b046898d99097d032e6af81411ced032641987171095006e00f801b20d60dc205ac0bd000e003c06e80b501b2034c064866f0441032633780c79c5223b205ec13d111217c443e4009801239b205bcd81161639e2025c04b057902c6105826a815f3f74055c00706fd029e24c908904c5027e28286850cd901ee348807a8093012421d409b804a0e2204cc4f305a5023e55b80cc811b14143428dd68117125c082408786261042040c68f134d01ee349816a80ab015448d4049807e1102022c5430e35010e60689e480830984527403f808a010c34a8077007e14f42ed808100f6119402286950102010c0438041000e01dc1c686951b2e081c347869707fa007470c833108422c4c04583a5073e0aac1fe8b270ce20122045c3fd120641c4543407b80f60f32040c007007e011404080ca8083001c29e803f128e022c02083cc811700fc2ed808106b100fe29e8045007e010c34a80770bb633144ac8464807f001c02180450d2e02046cb801d009600fc103808b05da0e7a045c1ef078230046ad4087803e113a040c0450d2e365c2af82070f2d01ce11e8d0680df1a3431a839a80ab0f8c506404991f626fc60b8ad4808b176c4e6404380aa010c29e8049031a0c944fc8087008a063c4984055808614f4024818d01020adc05240458b06192470484a08087010c2ed853d0cee14b402a804500de1a32022c635063e255c1ce83a117b60204022406f863e01542ed893100af0bac2f780870572008202ac0430a5a007c00d8343176a255c19287a50d2e2742021c0430a7a36a4024808706b501262ed8cc4808b176c17382eb079a0ae45ae4043800e365a01aca1d0b762832016c2b7076a0e7a015c041018606cc08540178422152c04481c106f20c6c1178c4c802b152c04484350715003e27e83848013292c6bb40058516306c7654003920e3c62000c001000a3dc2000c0011ed23db40078f6b0006111c6f7804508860024787870d1dae005c015851b005900160048f0f0006110c0008f691eda003c7b584471bde0114002870d1dae11ac26c80548007001400b8d8b000638f40138f6d00ae1af4378800f1ed611ac7b9802b1ede00247878481090615947b881e3002900060018e3d002e362c0138005062a000c71e802b1ede12a400280171b16003c7b583ed004e3dcc1b68f4100123c3c00086af21420fe422184491bde37ac0cd81b100861c82015c0031c7a005c6c58027001e3dac0348005082e3db47b491ff00561acc387877109923dc42a88e8a802f106420d8f6f1eda003c7b580031c7a00147b4803507da111425483f90e7e1b047b9801909d9004e1cb9130801300247b68569001e3dac23880031c7a00140098f69006a0fb4222802b0902362c3a8841b23a62bbc7b74013818e37bc0048f6d0ad2073c0018e3d0002105c20c8f6f1b16004c0a2922a8027009c1219105075d00260078f6b001211ac7b64009802e3d9c0e682791ede003c7b58069000638f400980091ee2013c26340099ee200247ba80171ece073413c8f6f001e3dac03480031c7a000453786ad018e37bc01c8049033606740458ed7058e07a405282f311923d8a024c1cd001e3dac03487130df6001425c8f6c8013005c7b381cd04f23dbc0078f6b00d2000c71e80090027362c0268027013d002603982791ede003c7b580031c7a12a4009804f00123a2402484451ed901260078f6b07da000c71e8035000a0fe439c873f0e1e048421880e70a2e066c0ce8d651dad004e13c8f6f002e3d9c0078f6b00d207340248d8b07da000c71e84a9006a0014897909d0b4a1b6c8e987d90df60fe422184491bde00e42ba89b703360b1c8a487211ec6004c16d82b11ebd012602691030239010e05c8ed6802f09e47b78f71001e3dac0018e3d000a00047b680c70ad637bc3208f75002e362c013802b04860b0c7b486b30d7a181c02291130de23d8c05e808f05b606b41638f5f1e8208cc15840179ee23db400086411eea07bc0078f6b014a2f6c1788f5f1ec6181c1578072802b00043048048801f005420d800e802b00547b4800f000a362c2648f710136415435c91fe802b105c007c04300e600540cd800f1dae005c7b880031c7a02e47b7800509521c84370870101623db200ac0151bde010c01c80171ee23dbc0018e3d000a000404684551eda3da42b284a909d6159423680390002023422187190ea21202021c01701323dc200bc0031c7a003c76b80b9002a37bc7b7800118ee31e421d845508ae11647b480170112010c6c58369033a3c3c0f180a718cd)))) (q (q (ReplayFast.packedGroup 6 0x1c2ac40b187fa2bdc0588ab5000e268454a89fc81632dc443840af815e0b341678c90815f314c1658c56814f1a041f48bae814313e41a88376813f054c4914095817a1644067808f0b762cc2043c2ef201609d2036c3f10e950056069801480d3034c0a840678bce2baa032c989115e01b4484405b8536016c20f4063816e04dc0a08d6080b70d44203810e8027004c05d80130cb21eda021c10f0ca23552009c01300b6010c3c180070f4e018c05f80d90701010e0038013010e02fc021806500c60df40d580d3013d004e034801300ce001c3ca4067817e01a400980670cfe1e7a033c013017e01a4032806300ce1e040fb80a680cf1454021401380c6019c3938013000e010c04a872d0f510256021801306fa025405f80a10fca1ed40eb836720fe384c55f84df0c72347c47087e0814319fc05f4013812a02fc009867f0f09004e04a8007014202bc00989ac815f02fc0fb806500c6029e06c81a4812b003402140878142016c03280630f1a02543d34069810e019403487df000602ba043c0870161025638e87ba810f02fc02d87c50cfe1fac1a280430142021c04a80a6817f02843c940b1800e1eb2053c5391b0d010e053805b0f8602843c8806500c606ac0d4867f01a607dc3f38787187e010a053c0a10f22016c3e1806500c61f7433f87e70356034c42e8c050fa9010e3ea871d00850286401805b001a0282051c0dd157d028605080770f72019403380b1071d028605380a1014502c63e287b9074e1eda053c0a1014e110405940a78cf20284053868f0436367a050c0a11ad201a403387f30ce21fea050c7eb0cee14fc1c880a0815f184c3eb40a78ffe1fac36787c881471f7c032806900ce149442887b881431f2436787fe810f148c2aa405b8b6e200a021c0070f5501065e78bbd0c0e2f62011c9b3133212540b8401b85fa0ca434b884f0c3e1864118805f00b5004e33f878a800b233c52d81fb152d000e04382d5000e004c02184090046042c06180c5000a000c02083fd080e0fc40728651060a0284213877f0556006a050c3f301a62cc4081824f04ca1774628859d001e1c5c5294087810e1a2c00180230086102407280ed20160c6c6ba40878086001402083fd06e5008e08c8003022e000c0218007000a01041fe831b1662125c27a80f901a60fc462885bb00460282020c0050086101c5938043080e0d5c05d402ba3a20baa001c0050086101c07a811900060a1c0028013015613d407284a30ac60ff41db870b0bea2cc427487190ea2100421f8fd71fc23f6c2dd846b090d000e0218007014e177400280130156102427a80e5092e0ff4057800301f2022c07980d3087e01045f682b901a209d4015808680830eec4838109138a3eec19a8040800700141fe80af0086004c055840909ea089c0518f1f016212ec71880030146089c5f680ab017e39bc09988988163004c055800707fa010c20480e505aa042c06184391e3a000c7578b450455000e1dd8002815f0ff40218007002602ac20484f50a762a8c057827d044e042c05180cd0abe03144e8899d000502be27a8aa301a60ff4003801301560394079818302560c140c484250776241c78c8ea31f7e04dc06440a787fa029c00280070086101c1f88013166202bc2ce8a1d18a202d460540af8b3a270a053c0050026010c203800709ea125c05389b311062834199834901a6036407c88ec814f029c1ab8afb072a2be2053c3570cca139c05e8662800b001c0218409080e004c08c84f501ca125c32885b90cba003437187370d061a1416a80d30832029c00f83f304be092417482e5075206cc18180d1019202bc0db83bb000a02c44d6837b194902c61a48451089900160028c0b06920cd44e34005935a25f42018004815f0eec065825b125e29ec0b585bb08a225fc60589da814f010c20484f50e6e1a1416a865d092e1a0c203811901ca19443798021018a043410740098b660022021ca4d0086004c03a86850e6e02ac2798d2f044e02c434584f5143603941638439014e15d430f8ca9153a380c7908fd5015e3f347ec80310ad62fc2053c4f5083d010e00382b3014e093c13680d3069a09b424b801309ea029c0238749018234bc52685b90162286c03a80e5001e031c1e7835d051e026421c8ca90caa010a063c29b083d010e331804281630c6c697826d09ea286c00980a70b9e0b642138299008e093c03a8685092e13cc11387370156001c3a480c102fe0412053c0750d0a1cdc0098d2f014e13cc058822707fa028c0558f09149a0c7c11380ab01463c6c79080bd0b36031c0038a0d181a26ca058c31b014f01d43458d2f01ca13d41758575083d028648989c28087233c4c4804310bd004e009869c80372cdc3858aea8027004c24b8735014230ac00d83fd080e0fc4053865d16622c9c2ce8061167217740de40a7892e41cc07280a100360ff420383f10e6a0464328824901da1a0c2ee8dd7166203ec59c40a182fa006c00984970e6a41cc072868b097603b408980a70d1609a416280a116f5029e09284970e6a41cc07284f51d5e04a41288cab05d5006e009840707e2125c39a90730ca2093c0538c4f0162006c32e83fd16620f7c59340a78232125c39a907309ea194405380db048227c401080ff024a106426e816503c6263a06dd07309ea029c498812501de) (q (ReplayFast.packedGroup 6 0xa4007802500b20a8c327864d049e01c43048c4b02762264310888480b300940188051005e00a400786510ca600d402c8c43179e345c0b980c117f204d408140598d12193c34086510d0e194c3048607189610dc6458d2d021e05cc050898701820b7403e8c03194e1d0c09a83c719ea19046934025806200bc014800f0c9a194432980591902025c5e7810f004a066c0da8c6304b22e7204bc05900e3193c32680b51a2d009632786510ca6043c050819b036a0b1c0128b9c80b300a402886070c1200c4000802f001e0a8c34486810ca21a1c3298c8b1a5a025c3598bb100b22e940138071086d025e026809b1a4e11b404b88cd018a33d461381d919ee300a04dd0f90d121a0434381e3145233d404d8437004e016435d86ad03c6193c32686510ca602ac20283c5042a0c1c3de82c7194e0f0c11a81b702de300a04dc0010c9e1a0432686510d0e194c08780a1036a0b9c17c831101550146028864d07fa2872028c001001e2aa43298aa5138500960128a7c8063000400782a6805f2d6c01780a9167e026c0ae841e805f026c20f8b69001e2d44028809b16c6027c0548b3f0ca2194c087802f09922dba017c19b08da033c5a481b51676112c018802e8153194c04f89c30ca202a444b80dd15b502a608280a902c22d6a054c0d3013e026c5b1800f16a201445b48b49019e2dbc0548443088a112c5b28b3b001e000434482a3054e107c0a98c7d0dce307c498916a8153027c5b4800f16a201440148b49019e2dbc04d8001054e107c1bc81531686072c0668b7716fe2d7c607836313b5027e0148b690c122dca04dc035049e0fc45b480290c9e19345b9860900322ccc2178b2280e306d40874035801e041a014c00119762d5c01486b90d6e00d4038809b033632b404f864d0002193c05e8cc6813f00040ae814902ae32fc5f38bb91865026e038800119762d5c0078c73006a1944329810f000232ec656815d0292055c65f8be7186633240e583c90e6101c60008cbb16ae003c63980350c9a19443298bbd00e2026c202800119762d5c0078c73006a01c404d8bbd07fa02a204dc001172600a435a915122021a2432786510336070c29583db013605d41638cb5088632dc6f4897318d6330c057846d018e2ea4658407180022ef465d8b57013e01c2054c64d0ca619440008cbb16ae003c639803500f232fc656815306f22f9c52f8cc90791027e0008b5700521acc8858079000232b465f815302c22f9c5338c3280e300045de80350c9a1944329840500022ef401486b322164404026807117ce2eb45338c13036230ca038c001195a2ef4038809f00f232fa038c19b000232b45de81f11826302405c80a903be0d8465881d307ea036464887bd199500d601486b522a21acc0268001025a32b401a8bbd027e04ec0988cbf18662f9c04f807101520d846588097099a330a038c001177a1a2432686510ca6070c2024035825a000432786510ca6043c0cd8035172600942428071196a110c12a4035825a1944329810f00021ec40da80c1186604d45f340298002193c3288653081a32d43bc8bb100b2483c62b8b93004e04b45de8cad0142043c0448254801f00040078cbb022200a4164900b193d00a6000800f1a2e03ec1468687061a045a007c0e70052402c327864d0ca6044c007801916620464552803482330064329864f0c9a003c00082571646182430185f51995044e0008cc718d20b246534029a016000434380e705ca045c0148112822f193c32680190e5500a60008cc718d200a42fa8d2c81f7039c00082a881cf0a3411d80010c6a1a043268c930cce1c5425283fd01f6039a089c113051a2d6a089cb7300321934327800116ae2da43048b230ca61a1c5a6830d10dd00a6014864d0ca6181c4e1864f0ca2321c02c82570d7a2c8c56286f1120a34245ca411198c60a3466b410d800202bc5c98b8905922e3a084c157051d041e00082a2806b193c3268034820b01e45b641038c9e193405e40ff850a016207dc64d0e1503be5cf88ae81cf241c67c408799922f12000c3fd0002021c32685f50e1634b2043c64d0002193c2e14055964217a4592401d962a041c58b4001810e0a740008ddf19c2018403f866480030074043829d05320ca43268b31063e1804327864d18b6000467080510b66338c66b805501ce2fac1b18ccf16fe19ac66e80cf186d039e328814709a222aa043c01d0c9a021c19480ef11320c7c5d786890c9e1a0432886870ca60a945ad83c302e622ac71780e681df03bc00c8c69052e3382077c329010e00741278baf0549021e194832b062e049c0e386150d0e1a0431786350c9a18cc2818c1d16fe03bc4ab825318322d7c677852117dd007614980fb0a060a44194829305de1a2431a86810c9a1944343865316b60a2400e801f0222039c20280ff17d604c404383bb0baa333a07fc689124606fc65040fb85de0a4414480ff01f6300207fc01f003a19443298111115503ee4c8899e817f08cc36680be81f315c44d64081856602043e6831f04de402c15f40ef83d24132076c6491339036e07f85930b4e31ec2d4404b8ca2090402583550981004e00983d2812f004c04b40d980261ca2067c0130edd03360098a38818f004c3f140c580261c4a05fc0130d4d02ee0748966816302c4001894507fa2bdc05882fb15ce) (ReplayFast.packedGroup 6 0x31c2574023800a151432483a10572008c1048ca308c60f52011c649000a0bdc4ce4017800a0bdc2a280230382082400b80ed020d008e002808300fa008c014810500a900a600282f70106008c0f789d0804701340684017887600140038028800b020407a8017013a00c400280590b1601242148e2b02da01640018022809300c404080f501f603bc0664031802e027404b808101ea027c018804901de039c0018107018e10aa024c017013e025c02c809d0852020407a809d0e76000c063403181f605b400b8059005b000c06c40239db6025200bc0890062012434d8007005a008c67580030112178c00b803880470124018869b005a152c2f18679004600aa016c54b011200c4669802d076604042be8280819b00141cf839d0556192402c8da7020d02060488a4d010202e402c858d04ce312411b805e817b03ec077810c809301240594029805202242a580fb0386334c109857701620ec430e406f819a01bc05e82ad01ba291408fc4e31889029605287251385047601f834a8233302c0294087807e0d22037c0a700de245c0434041842e001c02780530082302a08bc04f01c201c2020c00705ee337c06982170082101205bd0f300f1010e0468dd70cf6010a035c06b0191018e03180b71d7e04d46d641138a2e1582088c517087d02c629880b0821b14cc05841078a6a02c2082c55d0161040e2af80b081ff156c05840fb831202c2077c53f016103ae29d80b081cf127405840cf81a6093203fcbe90ac1019e003804e807f0cd4199807e800b000c03385dd1bca33fc159824f000e00fc03383a500b2020400280cf02da062405880d9812a3b6c04e40cf87420cc4036c347009d017e1a1833c800b03d40028d1500bd00fe003803f19fe016404080f50b16033c127831f0f4a1a1468e85a11b2e01b2067c067063e27e2033c31f00cd017e55f8a6120e2017a002c00501530f2c054406785560164040806701e9015e2f189311956015a00bc3fd002d00661fe801880cb0ff4032400587fa0012066c3fd117d031e1fe8374818b0ff443740bd87fa064205cc3fd0e1502d61fe8276815f0ff44f240ad87fa2622054c3fd14b5029e1fe893c814b0ff44ae40a187fa258204fc3fd167102761fe8ab081370ff452b409787fa2c4a04ac3fd15b9023e1fe8a2a810f0ff4493407f87fa274a03cc3fd146901c61fe890280df0ff4484405f87fa236202cc3fd166d01564fd80a480a70ff4510405187fa0ca4385404f87fa2712026c1870161007602a801c808b018428189a280830184289821e8077302c41d40398a960614197402b830a02242f1802b081500de4af90f2802f00dc00b896b15b900de00389c4802f005c48140359f963f1c28d8ef0802b093c00a4001800234a2018c0010ea900be000871a805300043a3402780022d82012c001048d008e000809c803f00043464019938a0cd452b401380020112007c0071369002e13d859308263aa2000c00f0016000434086870c36018401280130c9e193400c8ccb1a06346c6968ce30c1201fc14d8b230b3631b200cc0130ca2003c030800b00021a04343861b0c9a1c2c07e807f09ca331c3548d168027002c00086810d0e185c009800f0c9e1934328801f1a4201840a380b517a1004e00580010d021a1c30b80190026003c3268d2100a6193c03080288027002c00c8d23000232fc690860517fa013c00781cb08323404688846f019a112c0098ba08033132400f832c8017003c00c829b001e106c00580791a42002c1fe800f083201e400086810d0e187c327864d197e008c632400b87fa003c000864f0d021934343800b003e32fc6328d210832187c011cd111a0218242cd8b22803f106c007400b8046009c005800f0d12194c328805f0032325400f810f038a00ec343800105d6137c317864d006e264432087bd021a2ebc659881c80171a1c000802705d6008c1fe86890c9e1a043268651086e002c40e87c10e55009e32683fd00462264000864f0ca21a1c012802f0062009c5d9859b011e1f042fa4027801e00e426f80190c5e1944329810f0212325400f8027006d00c600784df00321a2434086510d0e194c21b8109028e312c09b8c02805f003c26f80190ca2194c5e48109028e30f409b8bf2801700045d98bbd059e002a014c0b5028602f2013c019001e000417f80a6804b10640074019801e006420d800f00c2336c67080010c9e19343288ac10129008e030800e80333384007841b000232b466b8609139e003c34486310d021934343858516fa15ec05687bd0c820f94667806f00322a0a007c9cf0c5e18cc01880250046053c60e8031004a008c0a7816102ae0de40968051005e00a4007802700f234446428bfd0c0e348c6648b7f19dd009e0008bb700822eac5bf80868047000400782a307fa00a40288031013e00941bc88c30c9a008c1278027005e04b490786b3009a193c01a8afd00b206640fa80c508f62f3c0758930806b193403840278c9a194c1fe89811b1a2772011c031004a0de4461812d00a200bc014800f006a0ff404f824f004e19343278097058e026c01180a1154a2832011c0d30ca2193c3268653135a01e40fd80ef0045028630885f30c12320455280fe813f2b3c621409b9a9a483a04bc24f0c9a0164038c61116610166327864d048900960288001005e))) (q (ReplayFast.packedGroup 6 0x420c8a4c8023000c0038ae1002200640d78365003a09a4162806505cd007600f839d003a24d202dc057000e26b402580471c95012e00184e300b6012a03ac003135a04b408780311c6600f60fe81f9007901ce001899a80e3001c02b80711216009c4b889bf195e09c44bc88b1001a01da038c0071386015e0018c0b001a27cc08f8a06803f008434280e700e203ec0818107003e0d0c02b843a80e3039c02380210d0a010419b80b080df000c009406d89c6002a035c00112ed0066084801880d30a5400c404380860062033c29d0031019614b801880c70a6c00c404b879600fa022c04500621a1402540618d0a0c8c259404b86ca014200dc04b0035017e1bd802680b707f4271803e802300444ca405980220eaa02ac011025d014e00881e680a30044650404f80221752026c011146d012e00888008093004428f40059a1a0012023c501000901163488004808719a400240418cba001201fc01114c100f600888a4806b00441dd40318022089a016c011109900a60088854804f00444c14025802220d2011c011102d008639b8004803f00444ce401b80220fba00ccc210009005e5b88004801b00340024013800a2dc4003899b125a302c4f940118b6e0012005c0a3135900262d98a770e1200f2002c00300ce0014005809a800b00640048005013608740048011000a0c6c009837904220184495829e8027037c48b80948013004417b8013068a002430080590036037c03780168037007c00d824f00b2065c0048601002600441bc821100c20aa4181832700a2183405a8021066a24645ee816d074a0dbc62a4021948a11f4047401b8026004400d8024803f007c0118021004b037c62c80b68043007c008801b807e30d402240098022027c15980250036004c0338009014e01e487982570e8a03d2004c0670012027c00d801101ba008200dc0070022006c0138009800e013c04f801105660024043402786f21012012c0410021006e04f801b0023004404a800b00ce01c46b3809a8023004400280088023048c129809b00ce0044190400b80160022011c0f504ae028200cc717000e0062005c0070016000c04a400b800a013c03880e10231002603380530006002403b8059003e002c2ef868b0d06008c06f8a950129008e00184ff0426025404e857f0a9a149c07f40098012019c00183450033045c04a40098232019a001c009000613d40118019000e101c4328d3b1532062c2ec80d30d0a046c2c9824f008e01cc01280991d8a04740274025818205da00cc00901ea000c003804f00320282011c02309ea000c0728009000e00947588d3b211a057c049868b01d6046c12780590876009c056806501b610a402d8dfe804f2d3c0114025800e002400180f50046034c052809101ea17fc050830f009d008e004800309ea219451380f507e2001c04885890b42167406240098012023200ec1e30225002632e8b8d1a1a000c072800705f6197427b85b9092e1cdc006867b0d0a012c03a84190012022c5e680250546035448890310d56435c6cd84dd087601fc0b68023004e032c031825b15da007453d85bb04ae270a013c833109617548ba4023923a096c411400989ee16e4003865d0e6e1a1403a85b50832125c68982fb000619ec025800d01ca3434069804302160a0c04983f3044e191c061802301aa0a444889031133a0324065806304b601ec53d88c703f20022011c2270546402c333871500d5006612b834d00d22d0200bc0170121004607780110032008c29380588047152404a40198a960272008c54d0a8a03bc345800b0a92152c04e8097024602542468007002203d4611856704a60f2a008c545012e152404a80ef009e1a2c005801917ea037c036824f0a060bd44a685a8801700440058095091a01640298007009e0ccc6178090802f016405c842c8017007c00b824f000a16a4323800a802f001c00b804e8043206c06f401f8026008407a8023013a001c027801f01ca0252011c007004203d4027825716820fc41fb84f30129008600280a0803f007c00280f6803f095c55280af07ee2d0200bcaa500a5004607d8005002219143238639004d0046009801101fe02f2008c0130cf203bc00f8005002202c440f857708c6005c5f683a0802f10ec8348bdb1d5d004600980ef000a19241d087591c3210ec15d841d20d21cbc07a81c1002216b2009c077000b0164009800505ee005c42380fb030205b44888c4d0059005e001801707360aac04080f5002603ec010805902da406c2c585d7084202cc04e4017802603ec00b8021891a025200bc33b009e004c1cc833101f605b402c83472036093c1c5809c8027001404080f5002e004c1cf8d25073a0aac15c834300b2162c02485450bc6022466981c3042608b40108e2d12ed004e00280230052004c2bb8cd2805300140118029010203d402c858b002e034402f82ab009100a60f782f70a8a020c20780291339008e001802280530e4c48882e2804700a400282f70a8a008c2f18089045a16c44e84023874a001417b803103e6008c01a83cb14c100d6002808105ee03d41fb80a88047001417b8031042600a40118017133a02ac31e83430256044408a803480932fdc04e4031800a1514231802905ee2742014c0050a8a020407a82091946334c23180d301a203c4079804f012a) (q (ReplayFast.packedGroup 4 0x2232005c001112d002600080070012000c037883301c2043c01d806f01c22e6400680311a7e302c2cd8025107207ec71c40099026000600380030002002406e89f3025a24b400583a5009a2a94001800d000203744f9803f01a604b402380210d061a14028801101f6061417a8ac904ae24fc64b8a8f15ae10a407e90c48017000c004800101ba00fc0069077001500264e180030012017c0968001125a0e9400680d3025a011c01086830d0a0144008818505ea003c05d89bb00ba16ec0674011873a012449a4009802204b400080d3001a011c010801b00aa01141e8806700c601a40098ff100663fcc7a980091ef1004e02589ac8023000c000800d002201b44cd4011804200344d680470002034c00984b31386009c0fe8f3b1e5200440298f3c8027000c096892c800300340018057000e26b4000807309c601c4009803d025a00c408780188027001c4d6807309c6270c00383a500be03a400989ad01f211f44c585e3010a259a009c9ad03fa009a000c003002600040968057000e26b4038801d0846266a00ec01f0069004e001812d0002006c02b8007135a043c00984e3007a00660238e368003011c00040118c061dea000c00700b6015c03a80710006001c09680210d0619ec008800112460182000c0030082001c096825b192a) (ReplayFast.packedGroup 3 0x5002e003400088970006000400380090016003c163878910da20cc2cb8845149a0ccc1f8888d112612bc75d8c2f01c6035c24780bf1549003e41988450006208c4368037188e212c03b88128017000401440098002001c419800f005a00240118257154a0092004c001001e002c004800710660094008884b18160054879401180060042007c00f0016002400080071066004c425804f0829004e001800f00230024005854b000e178c044800d0cf200bc0218011038601ac00f8aad08cd004600185e30112152c01c80590055003e00080071066208c55d888480170004005888510c2000c43683f70b3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38062 : (runProg 6 (evenMask 217) (s38062,get4 s38062 0) p38062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h23 h28 h30 h46 h54 h58 h61 h63 h64 h69 h84 h91 h94 h99 h100 h104 h107 h116 h117 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u97 := (R u107 (R u100 (R u99 Z1793 99) 100) 107)
  have u103 := (R u107 (R u100 (R u99 Z1796 99) 100) 107)
  have u115 := (R u107 (R u100 (R u99 Z1799 99) 100) 107)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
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
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s38062 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4729 u63 63) u127 127),(R (R Z7844 u104 104) u116 116),(R u1 Z4 1)⟩,⟨(R Z780 u8 8),(R (R Z5489 u91 91) u115 115),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨(R u100 Z1749 100),Z6224,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2878,(R (R Z6996 u28 28) u104 104),Z2878,Z2878⟩⟩,⟨⟨Z289,Z4891,Z289,Z289⟩,⟨(R (R Z938 u20 20) u23 23),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R (R Z2052 u8 8) u36 36),(R Z6430 u104 104),(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R u126 Z3200 126),Z7209,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z482,(R (R Z5055 u63 63) u127 127),Z482,Z482⟩,⟨Z1177,(R (R Z5843 u115 115) u117 117),Z1177,Z1177⟩,⟨(R u107 (R u100 Z2276 100) 107),Z6614,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨Z3472,Z7385,Z3472,Z3472⟩⟩,⟨⟨Z628,Z5350,Z628,Z628⟩,⟨Z1447,Z6038,Z1447,Z1447⟩,⟨(R Z2504 u104 104),Z6792,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3983,Z7620,Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4782,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z804,(R (R (R Z5508 u63 63) u91 91) u127 127),Z804,Z804⟩,⟨Z1871,(R Z6276 u104 104),Z1871,Z1871⟩,⟨(R u57 Z2939 57),Z7044,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4936 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5742 u63 63) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u121 Z2128 121),(R Z6476 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,Z7247,Z3319,Z3319⟩⟩,⟨⟨(R Z518 u43 43),Z5224,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1222,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1222,Z1222⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6694 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3525,(R (R Z7451 u28 28) u116 116),Z3525,Z3525⟩⟩,⟨⟨Z657,(R (R Z5396 u63 63) u127 127),Z657,Z657⟩,⟨(R Z1498 u94 94),Z6086,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6870,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R Z4239 u117 117),(R Z7691 u28 28),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4810 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z847 65),(R Z5567 u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R (R Z1923 u69 69) u97 97) u103 103) u117 117),Z6328,(R (R (R (R Z1923 u69 69) u97 97) u103 103) u117 117),(R (R (R (R Z1923 u69 69) u97 97) u103 103) u117 117)⟩,⟨(R u121 Z2959 121),Z7112,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4965 u63 63) u91 91) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5774 u115 115),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z2186,Z6520,Z2186,Z2186⟩,⟨Z3373,Z7294,Z3373,Z3373⟩⟩,⟨⟨Z564,(R Z5288 u117 117),Z564,Z564⟩,⟨(R u121 Z1279 121),Z5960,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2386 126),Z6730,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3641,(R Z7491 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R Z702 u94 94),Z5415,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z6130 u28 28),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2677,Z6893,Z2677,Z2677⟩,⟨(R Z4455 u117 117),(R Z7738 u28 28),(R Z4455 u117 117),(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z4858 u63 63) u127 127),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z892 84),(R (R Z5616 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1972 u104 104),Z6380,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7179,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z459,(R Z5038 u117 117),Z459,Z459⟩,⟨Z1121,(R (R Z5822 u63 63) u127 127),Z1121,Z1121⟩,⟨Z2254,(R (R Z6562 u28 28) u116 116),Z2254,Z2254⟩,⟨Z3420,Z7335,Z3420,Z3420⟩⟩,⟨⟨Z591,(R (R Z5312 u63 63) u127 127),Z591,Z591⟩,⟨Z1355,Z5996,Z1355,Z1355⟩,⟨(R (R Z2451 u103 103) u127 127),Z6763,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3750,Z7572,Z3750,Z3750⟩⟩,⟨⟨(R u71 Z739 71),(R Z5456 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1652,Z6180,Z1652,Z1652⟩,⟨(R u126 Z2816 126),Z6920,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4651,(R (R Z7768 u28 28) u116 116),Z4651,Z4651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4745,(R Z7851 u116 116),(R u1 Z9 1)⟩,⟨Z788,(R (R Z5494 u91 91) u115 115),Z788,Z788⟩,⟨(R u100 Z1753 100),Z6234,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2897,Z7003,Z2897,Z2897⟩⟩,⟨⟨Z293,(R Z4895 u115 115),Z293,Z293⟩,⟨(R (R (R Z969 u67 67) u91 91) u115 115),Z5710,(R (R (R Z969 u67 67) u91 91) u115 115),(R (R (R Z969 u67 67) u91 91) u115 115)⟩,⟨(R (R Z2056 u8 8) u36 36),Z6440,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨(R u126 Z3205 126),(R Z7217 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z486,Z5206,Z486,Z486⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z5847 u117 117),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨Z2281,Z6664,Z2281,Z2281⟩,⟨Z3495,(R Z7401 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z635,Z5371,Z635,Z635⟩,⟨Z1464,Z6046,Z1464,Z1464⟩,⟨(R u57 Z2509 57),Z6802,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R (R Z4045 u63 63) u127 127),Z7639,(R (R Z4045 u63 63) u127 127),(R (R Z4045 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4793,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z808,Z5534,Z808,Z808⟩,⟨Z1879,(R Z6288 u116 116),Z1879,Z1879⟩,⟨(R u57 Z2946 57),Z7052,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4946,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5747 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2151,(R Z6488 u116 116),Z2151,Z2151⟩,⟨Z3324,Z7259,Z3324,Z3324⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z5234 u63 63) u127 127),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u84 Z1226 84),(R (R Z5863 u115 115) u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2325,(R Z6704 u116 116),Z2325,Z2325⟩,⟨Z3548,Z7457,Z3548,Z3548⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5400,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1556,Z6100,Z1556,Z1556⟩,⟨(R Z2608 u116 116),(R Z6877 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4303,(R Z7718 u104 104),Z4303,Z4303⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4824,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z854 65),(R Z5578 u115 115),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,Z6340,Z1931,Z1931⟩,⟨(R u121 Z2963 121),Z7139,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4983,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1077,(R (R Z5778 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u107 (R u99 Z2220 99) 107),(R Z6528 u116 116),(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨Z3380,Z7306,Z3380,Z3380⟩⟩,⟨⟨Z575,Z5296,Z575,Z575⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5970,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u126 Z2393 126),Z6742,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3668,Z7516,Z3668,Z3668⟩⟩,⟨⟨(R u7 Z707 7),(R Z5420 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6138,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2731,Z6898,Z2731,Z2731⟩,⟨(R (R Z4551 u63 63) u127 127),(R (R Z7743 u28 28) u104 104),(R (R Z4551 u63 63) u127 127),(R (R Z4551 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4865,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z899,(R Z5633 u115 115),Z899,Z899⟩,⟨(R Z1976 u104 104),(R Z6394 u116 116),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3104,Z7187,Z3104,Z3104⟩⟩,⟨⟨Z464,(R Z5042 u115 115),Z464,Z464⟩,⟨(R Z1127 u94 94),(R Z5829 u115 115),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2263 u36 36) u43 43),Z6578,(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,⟨Z3427,Z7345,Z3427,Z3427⟩⟩,⟨⟨Z597,(R (R Z5322 u91 91) u115 115),Z597,Z597⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z6010 u104 104),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2463,Z6768,Z2463,Z2463⟩,⟨Z3756,(R Z7589 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z746 71),(R Z5466 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1656 u94 94),Z6192,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2826,Z6940,Z2826,Z2826⟩,⟨(R (R Z4669 u63 63) u127 127),(R Z7785 u116 116),(R (R Z4669 u63 63) u127 127),(R (R Z4669 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4749,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z796,(R (R (R Z5499 u91 91) u115 115) u117 117),Z796,Z796⟩,⟨Z1757,Z6248,Z1757,Z1757⟩,⟨Z2908,(R Z7025 u116 116),Z2908,Z2908⟩⟩,⟨⟨(R Z297 u69 69),(R Z4899 u117 117),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z1001 84),Z5729,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u57 Z2100 57),Z6450,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3302 126),Z7226,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z490,(R Z5214 u91 91),Z490,Z490⟩,⟨Z1210,(R (R Z5851 u63 63) u127 127),Z1210,Z1210⟩,⟨(R u100 Z2285 100),(R Z6674 u104 104),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3503,Z7417,Z3503,Z3503⟩⟩,⟨⟨(R Z646 u69 69),Z5376,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6056,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2524 57),Z6823,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z4115,Z7661,Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4797,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z814 1),(R Z5546 u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,Z6304,Z1893,Z1893⟩,⟨(R u121 Z2950 121),(R Z7072 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4951 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1046 u23 23),(R (R Z5752 u63 63) u127 127),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6498,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3328,Z7271,Z3328,Z3328⟩⟩,⟨⟨Z548,Z5266,Z548,Z548⟩,⟨Z1235,(R (R (R Z5868 u63 63) u115 115) u127 127),Z1235,Z1235⟩,⟨Z2344,Z6713,Z2344,Z2344⟩,⟨Z3608,Z7475,Z3608,Z3608⟩⟩,⟨⟨Z680,Z5405,Z680,Z680⟩,⟨(R (R Z1578 u23 23) u63 63),Z6112,(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨Z2614,Z6885,Z2614,Z2614⟩,⟨(R Z4325 u91 91),Z7722,(R Z4325 u91 91),(R Z4325 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4835,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z869,(R (R (R Z5583 u63 63) u117 117) u127 127),Z869,Z869⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6352,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7160,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z436,Z5015,Z436,Z436⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z5782 u63 63) u115 115) u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u107 (R u99 Z2224 99) 107),(R Z6536 u28 28),(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨Z3386,Z7319,Z3386,Z3386⟩⟩,⟨⟨Z580,(R (R Z5302 u63 63) u127 127),Z580,Z580⟩,⟨Z1328,Z5978,Z1328,Z1328⟩,⟨Z2405,Z6750,Z2405,Z2405⟩,⟨Z3691,Z7533,Z3691,Z3691⟩⟩,⟨⟨(R u7 Z716 7),(R Z5428 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1637,Z6154,Z1637,Z1637⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6904,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4577,(R Z7755 u28 28),Z4577,Z4577⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z4882 u63 63) u127 127),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u84 Z904 84),Z5640,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1992 7),Z6404,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3120,Z7193,Z3120,Z3120⟩⟩,⟨⟨Z472,(R (R Z5047 u115 115) u117 117),Z472,Z472⟩,⟨(R u71 Z1163 71),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2268 u36 36),Z6588,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3443,(R Z7354 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z609,(R (R (R Z5326 u63 63) u91 91) u127 127),Z609,Z609⟩,⟨Z1432,Z6020,Z1432,Z1432⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6775,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3800,(R Z7594 u28 28),Z3800,Z3800⟩⟩,⟨⟨Z754,(R Z5471 u91 91),Z754,Z754⟩,⟨Z1712,Z6200,Z1712,Z1712⟩,⟨(R Z2848 u23 23),Z6965,(R Z2848 u23 23),(R Z2848 u23 23)⟩,⟨(R (R Z4689 u63 63) u127 127),(R Z7792 u116 116),(R (R Z4689 u63 63) u127 127),(R (R Z4689 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4774,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z800,(R (R Z5504 u91 91) u117 117),Z800,Z800⟩,⟨(R u100 (R u99 Z1848 99) 100),Z6258,(R u100 (R u99 Z1848 99) 100),(R u100 (R u99 Z1848 99) 100)⟩,⟨(R (R Z2927 u104 104) u116 116),Z7039,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z4903 u63 63) u127 127),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u84 Z1008 84),(R (R Z5737 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z2115 121),Z6464,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3306 126),Z7237,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z499,(R Z5219 u91 91),Z499,Z499⟩,⟨Z1217,(R Z5855 u115 115),Z1217,Z1217⟩,⟨Z2308,(R (R Z6684 u104 104) u116 116),Z2308,Z2308⟩,⟨Z3519,(R Z7444 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z651 u69 69),Z5380,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1490,Z6068,Z1490,Z1490⟩,⟨Z2564,(R Z6844 u28 28),Z2564,Z2564⟩,⟨Z4215,(R Z7676 u116 116),Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4806 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z827 1),Z5559,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1919 u69 69) u97 97) u103 103),(R Z6312 u28 28),(R (R (R Z1919 u69 69) u97 97) u103 103),(R (R (R Z1919 u69 69) u97 97) u103 103)⟩,⟨(R u121 Z2955 121),(R Z7080 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4960 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1054,(R Z5769 u115 115),Z1054,Z1054⟩,⟨Z2177,Z6512,Z2177,Z2177⟩,⟨Z3355,(R Z7281 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z555,(R Z5273 u117 117),Z555,Z555⟩,⟨(R u57 Z1254 57),(R (R Z5872 u63 63) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 Z2377 126),Z6719,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3632,(R (R Z7481 u104 104) u116 116),Z3632,Z3632⟩⟩,⟨⟨Z693,(R Z5410 u115 115),Z693,Z693⟩,⟨(R Z1600 u91 91),Z6120,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2631,Z6889,Z2631,Z2631⟩,⟨(R (R Z4419 u63 63) u127 127),Z7729,(R (R Z4419 u63 63) u127 127),(R (R Z4419 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z4853,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R Z885 u20 20),Z5601,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1960,Z6360,Z1960,Z1960⟩,⟨(R u57 Z3022 57),Z7173,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z452,Z5019,Z452,Z452⟩,⟨Z1103,Z5786,Z1103,Z1103⟩,⟨(R u107 (R u99 Z2233 99) 107),(R (R Z6552 u28 28) u104 104),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3413,Z7326,Z3413,Z3413⟩⟩,⟨⟨Z586,(R Z5308 u117 117),Z586,Z586⟩,⟨(R Z1339 u94 94),Z5988,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2427 u43 43) u63 63),Z6755,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3706,Z7554,Z3706,Z3706⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5438 u91 91) u115 115),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1641,Z6166,Z1641,Z1641⟩,⟨(R u126 Z2809 126),Z6911,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4633 u117 117),(R (R (R Z7761 u28 28) u104 104) u116 116),(R Z4633 u117 117),(R Z4633 u117 117)⟩⟩⟩,⟨⟨⟨Z284,Z4887,Z284,Z284⟩,⟨Z908,(R Z5644 u115 115),Z908,Z908⟩,⟨Z2033,(R Z6412 u28 28),Z2033,Z2033⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7201,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z478,(R Z5051 u117 117),Z478,Z478⟩,⟨(R u71 Z1171 71),(R Z5838 u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2272 107),Z6598,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3449,Z7364,Z3449,Z3449⟩⟩,⟨⟨Z621,(R (R Z5339 u63 63) u127 127),Z621,Z621⟩,⟨(R u84 Z1437 84),Z6028,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2499,(R Z6783 u28 28),Z2499,Z2499⟩,⟨Z3825,Z7601,Z3825,Z3825⟩⟩,⟨⟨Z771,(R Z5485 u91 91),Z771,Z771⟩,⟨(R Z1734 u36 36),(R Z6214 u104 104),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R Z2874 u103 103) u115 115) u117 117),Z6988,(R (R (R Z2874 u103 103) u115 115) u117 117),(R (R (R Z2874 u103 103) u115 115) u117 117)⟩,⟨(R Z4711 u117 117),(R Z7834 u104 104),(R Z4711 u117 117),(R Z4711 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4731 u63 63) u127 127),(R Z7845 u104 104),(R u1 Z5 1)⟩,⟨(R Z782 u8 8),(R (R Z5490 u91 91) u117 117),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R u100 Z1750 100),(R Z6226 u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2884,(R (R Z6999 u28 28) u116 116),Z2884,Z2884⟩⟩,⟨⟨Z290,Z4892,Z290,Z290⟩,⟨(R (R Z940 u20 20) u23 23),Z5650,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R (R Z2053 u8 8) u36 36),(R Z6432 u104 104),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R u126 Z3201 126),Z7211,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z483,(R (R Z5056 u63 63) u127 127),Z483,Z483⟩,⟨Z1182,(R Z5844 u115 115),Z1182,Z1182⟩,⟨(R u107 (R u100 Z2277 100) 107),Z6626,(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,⟨Z3475,(R Z7386 u116 116),Z3475,Z3475⟩⟩,⟨⟨Z629,(R (R Z5351 u63 63) u127 127),Z629,Z629⟩,⟨Z1458,Z6040,Z1458,Z1458⟩,⟨(R Z2505 u104 104),Z6794,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3999,(R Z7621 u116 116),Z3999,Z3999⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4783 u63 63) u127 127),Z35,Z35⟩,⟨Z805,Z5513,Z805,Z805⟩,⟨Z1873,Z6280,Z1873,Z1873⟩,⟨(R u57 Z2940 57),Z7047,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4937 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5744 u115 115),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2136,Z6480,Z2136,Z2136⟩,⟨Z3320,(R Z7248 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R Z519 u43 43),Z5227,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1223,Z5860,Z1223,Z1223⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6698,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3545,Z7453,Z3545,Z3545⟩⟩,⟨⟨Z663,Z5397,Z663,Z663⟩,⟨Z1499,Z6092,Z1499,Z1499⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6871,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4243,(R Z7693 u28 28),Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4811 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z849 65),Z5569,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,(R Z6330 u104 104),Z1924,Z1924⟩,⟨(R u121 Z2960 121),Z7122,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4968,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5775 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2187,Z6522,Z2187,Z2187⟩,⟨Z3375,Z7298,Z3375,Z3375⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z5290,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R u121 Z1280 121),Z5962,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2388 126),Z6731,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3661,Z7495,Z3661,Z3661⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5416 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z6132 u28 28),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6895,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z4463,(R (R Z7739 u28 28) u116 116),Z4463,Z4463⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4862,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z894 84),Z5625,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1973 u104 104),(R Z6382 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7180,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z460,Z5039,Z460,Z460⟩,⟨(R Z1123 u94 94),(R Z5823 u115 115),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2255,(R Z6566 u28 28),Z2255,Z2255⟩,⟨Z3422,Z7337,Z3422,Z3422⟩⟩,⟨⟨Z592,(R Z5316 u91 91),Z592,Z592⟩,⟨Z1358,Z5998,Z1358,Z1358⟩,⟨Z2454,Z6765,Z2454,Z2454⟩,⟨Z3752,(R Z7578 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5459 u91 91) u115 115),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1653 u94 94),Z6184,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2818 126),Z6926,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4659 u117 117),(R Z7782 u104 104),(R Z4659 u117 117),(R Z4659 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4746 u115 115),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z790,(R Z5496 u91 91),Z790,Z790⟩,⟨(R u100 Z1754 100),Z6236,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7022 u104 104),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4896 u115 115),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z997 84),(R Z5712 u115 115),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2083,(R Z6442 u116 116),Z2083,Z2083⟩,⟨(R u126 Z3207 126),Z7221,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z487,(R (R Z5207 u63 63) u127 127),Z487,Z487⟩,⟨(R (R Z1206 u8 8) u23 23),(R Z5848 u117 117),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨(R u100 Z2282 100),(R Z6666 u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3498,Z7405,Z3498,Z3498⟩⟩,⟨⟨Z637,(R (R Z5372 u63 63) u127 127),Z637,Z637⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6048,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2512 57),(R Z6808 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4059,(R Z7646 u28 28),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4794 u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z809,Z5540,Z809,Z809⟩,⟨Z1883,Z6292,Z1883,Z1883⟩,⟨(R u57 Z2947 57),Z7056,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4948 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1023,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1023,Z1023⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6492,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3325,Z7261,Z3325,Z3325⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R Z5243 u117 117),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R u84 Z1227 84),(R (R Z5864 u115 115) u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2334,Z6708,Z2334,Z2334⟩,⟨Z3550,Z7458,Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5401,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1565,Z6102,Z1565,Z1565⟩,⟨(R Z2610 u116 116),(R Z6879 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4307,Z7719,Z4307,Z4307⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4825 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5580 u63 63) u115 115) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,(R Z6342 u116 116),Z1937,Z1937⟩,⟨(R u121 Z2964 121),Z7141,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4989,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1079,(R (R Z5779 u115 115) u117 117),Z1079,Z1079⟩,⟨(R u107 Z2221 107),Z6530,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3382,Z7307,Z3382,Z3382⟩⟩,⟨⟨Z576,(R (R Z5297 u63 63) u127 127),Z576,Z576⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5972,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u126 Z2394 126),(R Z6743 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3670,Z7518,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z710 7),(R Z5423 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6146,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2732,(R Z6899 u116 116),Z2732,Z2732⟩,⟨Z4561,(R Z7745 u28 28),Z4561,Z4561⟩⟩⟩,⟨⟨⟨Z247,Z4866,Z247,Z247⟩,⟨(R u84 Z901 84),Z5636,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1981 7),(R Z6396 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3116,Z7188,Z3116,Z3116⟩⟩,⟨⟨Z467,Z5044,Z467,Z467⟩,⟨(R Z1128 u94 94),(R (R (R Z5831 u63 63) u115 115) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2264 u36 36) u43 43),Z6580,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3428,Z7347,Z3428,Z3428⟩⟩,⟨⟨Z598,(R (R Z5323 u91 91) u117 117),Z598,Z598⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z6012 u104 104),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2472,Z6771,Z2472,Z2472⟩,⟨Z3757,(R Z7591 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5468 u91 91) u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1658 u94 94),(R Z6194 u28 28),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2828,Z6953,Z2828,Z2828⟩,⟨(R (R Z4671 u63 63) u127 127),(R Z7787 u104 104),(R (R Z4671 u63 63) u127 127),(R (R Z4671 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4750 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z797,(R (R Z5500 u91 91) u115 115),Z797,Z797⟩,⟨Z1758,Z6250,Z1758,Z1758⟩,⟨Z2913,Z7026,Z2913,Z2913⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4900 u63 63) u117 117) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1002 84),Z5730,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u57 Z2102 57),Z6452,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3303 126),Z7227,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z491,(R Z5215 u91 91),Z491,Z491⟩,⟨Z1212,(R (R Z5852 u63 63) u127 127),Z1212,Z1212⟩,⟨(R u100 Z2286 100),(R Z6676 u104 104),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3505,Z7419,Z3505,Z3505⟩⟩,⟨⟨(R Z647 u69 69),(R Z5377 u115 115),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1484,Z6058,Z1484,Z1484⟩,⟨(R u121 Z2542 121),Z6833,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R (R Z4119 u63 63) u127 127),(R Z7673 u104 104),(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4798 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z817 1),Z5548,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,Z6306,Z1894,Z1894⟩,⟨(R u121 Z2952 121),Z7073,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4953 u91 91),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1047 u23 23),(R Z5763 u115 115),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2166,Z6500,Z2166,Z2166⟩,⟨Z3351,(R Z7278 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z550,(R (R Z5267 u63 63) u127 127),Z550,Z550⟩,⟨(R u57 Z1239 57),(R Z5869 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2345,Z6714,Z2345,Z2345⟩,⟨Z3609,Z7476,Z3609,Z3609⟩⟩,⟨⟨Z683,Z5406,Z683,Z683⟩,⟨(R (R Z1579 u23 23) u63 63),Z6114,(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨Z2620,Z6886,Z2620,Z2620⟩,⟨(R Z4327 u91 91),(R Z7723 u104 104),(R Z4327 u91 91),(R Z4327 u91 91)⟩⟩⟩,⟨⟨⟨Z141,Z4836,Z141,Z141⟩,⟨Z873,Z5584,Z873,Z873⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6354,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7161 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z440,(R Z5016 u115 115),Z440,Z440⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5783 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z6546 u28 28),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨Z3388,Z7320,Z3388,Z3388⟩⟩,⟨⟨Z582,(R Z5305 u115 115),Z582,Z582⟩,⟨(R Z1336 u94 94),Z5980,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2423 u43 43),Z6752,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3692,Z7535,Z3692,Z3692⟩⟩,⟨⟨(R u7 Z719 7),(R Z5429 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1638,Z6160,Z1638,Z1638⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6905,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4579,(R Z7756 u28 28),Z4579,Z4579⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4883,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u84 Z905 84),Z5641,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1993 7),Z6406,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3121 u116 116),Z7196,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z473,(R Z5048 u115 115),Z473,Z473⟩,⟨(R u71 Z1165 71),Z5835,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2269 107),Z6592,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3445,(R Z7356 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z615,Z5327,Z615,Z615⟩,⟨(R u84 Z1434 84),(R Z6022 u116 116),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2484,Z6778,Z2484,Z2484⟩,⟨Z3821,(R (R Z7595 u28 28) u116 116),Z3821,Z3821⟩⟩,⟨⟨Z758,(R (R (R Z5472 u63 63) u91 91) u127 127),Z758,Z758⟩,⟨Z1717,Z6202,Z1717,Z1717⟩,⟨(R (R Z2850 u23 23) u63 63),Z6976,(R (R Z2850 u23 23) u63 63),(R (R Z2850 u23 23) u63 63)⟩,⟨(R (R Z4691 u63 63) u127 127),Z7793,(R (R Z4691 u63 63) u127 127),(R (R Z4691 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z801,(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),Z801,Z801⟩,⟨(R u100 (R u99 Z1853 99) 100),Z6260,(R u100 (R u99 Z1853 99) 100),(R u100 (R u99 Z1853 99) 100)⟩,⟨(R Z2928 u104 104),Z7040,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u7 Z315 7),Z4930,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1010 84),(R Z5738 u115 115),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 Z2119 121),Z6470,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3315 u127 127),(R Z7238 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z514,(R Z5220 u91 91),Z514,Z514⟩,⟨(R u84 Z1219 84),(R (R (R Z5856 u63 63) u115 115) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2310,(R Z6686 u104 104),Z2310,Z2310⟩,⟨Z3521,(R Z7445 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z652,(R (R Z5381 u63 63) u127 127),Z652,Z652⟩,⟨(R Z1495 u94 94),Z6080,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2576,Z6850,Z2576,Z2576⟩,⟨Z4221,Z7677,Z4221,Z4221⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4807 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z840 65),(R Z5562 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R (R Z1920 u69 69) u97 97) u103 103) u117 117),Z6316,(R (R (R (R Z1920 u69 69) u97 97) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u97 97) u103 103) u117 117)⟩,⟨(R u121 Z2956 121),Z7089,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4961 u91 91) u115 115),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1060,(R Z5770 u117 117),Z1060,Z1060⟩,⟨Z2180,(R Z6514 u104 104),Z2180,Z2180⟩,⟨Z3357,Z7282,Z3357,Z3357⟩⟩,⟨⟨Z557,Z5274,Z557,Z557⟩,⟨(R u121 Z1268 121),Z5954,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 Z2380 126),Z6720,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3633,(R Z7484 u116 116),Z3633,Z3633⟩⟩,⟨⟨Z696,(R (R (R Z5411 u63 63) u115 115) u127 127),Z696,Z696⟩,⟨(R (R Z1601 u91 91) u127 127),Z6124,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2667,Z6890,Z2667,Z2667⟩,⟨Z4431,(R Z7735 u28 28),Z4431,Z4431⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),(R Z4854 u115 115),(R (R (R Z166 u8 8) u20 20) u36 36),(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨(R Z887 u20 20),Z5606,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1968,(R Z6362 u28 28),Z1968,Z1968⟩,⟨(R u57 Z3033 57),Z7175,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z453,(R (R Z5020 u63 63) u127 127),Z453,Z453⟩,⟨Z1105,(R (R Z5787 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u107 Z2234 107),(R Z6554 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3415,(R Z7327 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z587,(R (R (R Z5309 u63 63) u117 117) u127 127),Z587,Z587⟩,⟨(R Z1340 u94 94),(R Z5990 u28 28),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u107 Z2428 107),Z6758,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3727,(R Z7555 u116 116),Z3727,Z3727⟩⟩,⟨⟨(R u7 Z725 7),(R Z5440 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1642,Z6168,Z1642,Z1642⟩,⟨(R u126 Z2812 126),(R Z6912 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z4635 u117 117),(R (R Z7762 u28 28) u104 104),(R Z4635 u117 117),(R Z4635 u117 117)⟩⟩⟩,⟨⟨⟨Z286,(R (R Z4888 u63 63) u127 127),Z286,Z286⟩,⟨Z909,(R (R (R Z5646 u63 63) u115 115) u127 127),Z909,Z909⟩,⟨Z2038,Z6416,Z2038,Z2038⟩,⟨(R u126 Z3195 126),Z7202,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z479,(R Z5052 u117 117),Z479,Z479⟩,⟨(R u71 Z1172 71),Z5840,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 (R u100 Z2273 100) 107),Z6600,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,⟨Z3469,Z7371,Z3469,Z3469⟩⟩,⟨⟨Z623,Z5346,Z623,Z623⟩,⟨(R u84 Z1438 84),Z6030,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2501 u104 104),Z6784,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3854,Z7606,Z3854,Z3854⟩⟩,⟨⟨Z774,(R Z5486 u91 91),Z774,Z774⟩,⟨(R Z1735 u36 36),(R Z6216 u104 104),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z6992 u28 28),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,⟨(R (R (R Z4719 u63 63) u117 117) u127 127),Z7837,(R (R (R Z4719 u63 63) u117 117) u127 127),(R (R (R Z4719 u63 63) u117 117) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4741,(R (R Z7846 u104 104) u116 116),(R u1 Z6 1)⟩,⟨(R Z783 u8 8),(R Z5491 u91 91),(R Z783 u8 8),(R Z783 u8 8)⟩,⟨(R u100 Z1751 100),(R Z6228 u116 116),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2885,(R Z7000 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z291,(R (R Z4893 u63 63) u127 127),Z291,Z291⟩,⟨(R (R Z942 u20 20) u23 23),(R (R Z5651 u63 63) u127 127),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R Z2054 u8 8),Z6434,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u126 Z3202 126),Z7215,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z484,Z5198,Z484,Z484⟩,⟨Z1197,(R Z5845 u115 115),Z1197,Z1197⟩,⟨(R u107 Z2278 107),(R Z6656 u104 104),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3489,Z7387,Z3489,Z3489⟩⟩,⟨⟨Z631,Z5366,Z631,Z631⟩,⟨Z1459,Z6042,Z1459,Z1459⟩,⟨(R Z2506 u104 104),Z6795,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z4023,Z7622,Z4023,Z4023⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4788,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z806,(R Z5517 u117 117),Z806,Z806⟩,⟨Z1876,Z6284,Z1876,Z1876⟩,⟨(R u57 Z2941 57),(R Z7048 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4939,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5745 u115 115),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2140,Z6484,Z2140,Z2140⟩,⟨Z3322,(R Z7251 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u107 Z523 107),(R Z5231 u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1224,(R (R Z5861 u63 63) u127 127),Z1224,Z1224⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6700,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3546,Z7455,Z3546,Z3546⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R Z5398 u115 115),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1553,(R Z6094 u116 116),Z1553,Z1553⟩,⟨Z2605,(R Z6872 u116 116),Z2605,Z2605⟩,⟨(R (R Z4251 u63 63) u127 127),(R Z7696 u28 28),(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4812 u63 63) u91 91) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z851 65),(R (R Z5571 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,Z6334,Z1925,Z1925⟩,⟨(R u121 Z2961 121),(R Z7128 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4971,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5776,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2188,Z6524,Z2188,Z2188⟩,⟨Z3376,Z7301,Z3376,Z3376⟩⟩,⟨⟨Z573,(R (R Z5291 u63 63) u127 127),Z573,Z573⟩,⟨Z1288,Z5964,Z1288,Z1288⟩,⟨(R u126 Z2390 126),Z6732,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3663,Z7506,Z3663,Z3663⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5417 u63 63) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1606,Z6134,Z1606,Z1606⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6896 u104 104),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨(R (R Z4467 u63 63) u127 127),(R Z7740 u28 28),(R (R Z4467 u63 63) u127 127),(R (R Z4467 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4863 u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z895,Z5630,Z895,Z895⟩,⟨(R Z1974 u104 104),Z6386,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7182,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z461,Z5040,Z461,Z461⟩,⟨(R Z1124 u94 94),Z5825,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2258,(R Z6568 u28 28),Z2258,Z2258⟩,⟨Z3424,(R Z7338 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z594,(R Z5319 u91 91),Z594,Z594⟩,⟨Z1359,Z6006,Z1359,Z1359⟩,⟨Z2459,Z6766,Z2459,Z2459⟩,⟨Z3753,Z7582,Z3753,Z3753⟩⟩,⟨⟨(R u71 Z742 71),(R Z5462 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1654 u94 94),Z6188,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2821 u117 117),Z6931,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4663,Z7783,Z4663,Z4663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4747 u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z794,(R Z5497 u91 91),Z794,Z794⟩,⟨Z1755,Z6240,Z1755,Z1755⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7023,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z4897 u63 63) u115 115) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z998 84),Z5714,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u57 Z2089 57),(R Z6444 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7222 u104 104),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z488,(R Z5211 u91 91),Z488,Z488⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R u100 Z2283 100),(R Z6668 u116 116),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3500,Z7407,Z3500,Z3500⟩⟩,⟨⟨Z641,Z5374,Z641,Z641⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6052,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2518 57),Z6812,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4071,(R Z7651 u28 28),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4795 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z810,(R (R Z5541 u63 63) u127 127),Z810,Z810⟩,⟨Z1885,Z6296,Z1885,Z1885⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7057,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z365 71),Z4949,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1032,Z5750,Z1032,Z1032⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6494 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3326,Z7266,Z3326,Z3326⟩⟩,⟨⟨Z546,Z5245,Z546,Z546⟩,⟨Z1228,(R (R (R (R Z5865 u63 63) u115 115) u117 117) u127 127),Z1228,Z1228⟩,⟨Z2336,(R Z6710 u116 116),Z2336,Z2336⟩,⟨Z3551,Z7462,Z3551,Z3551⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5402 u63 63) u127 127),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1574 u23 23),Z6104,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2611,Z6880,Z2611,Z2611⟩,⟨(R (R Z4311 u63 63) u127 127),Z7720,(R (R Z4311 u63 63) u127 127),(R (R Z4311 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4832,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z859,(R Z5581 u117 117),Z859,Z859⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6344 u116 116),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7158 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4990 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1082,(R Z5780 u115 115),Z1082,Z1082⟩,⟨(R u107 Z2222 107),Z6532,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3384,Z7314,Z3384,Z3384⟩⟩,⟨⟨Z577,(R Z5299 u117 117),Z577,Z577⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5974,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2401,Z6747,Z2401,Z2401⟩,⟨Z3689,(R Z7522 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z713 7),(R Z5424 u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6148,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2735,Z6900,Z2735,Z2735⟩,⟨Z4563,(R (R Z7746 u28 28) u116 116),Z4563,Z4563⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4867 u63 63) u127 127),Z267,Z267⟩,⟨(R u84 Z902 84),(R (R Z5637 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1986 7),Z6398,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3118 u116 116),Z7189,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z469,Z5045,Z469,Z469⟩,⟨(R u71 Z1158 71),(R Z5832 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2266 u36 36) u43 43),(R Z6584 u104 104),(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨Z3430,(R Z7348 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z599,(R Z5324 u91 91),Z599,Z599⟩,⟨(R (R Z1365 u28 28) u155 155),Z6014,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6773,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3795,(R (R Z7592 u28 28) u104 104),Z3795,Z3795⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5469 u91 91) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),(R Z6196 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2831,Z6955,Z2831,Z2831⟩,⟨(R Z4679 u117 117),(R Z7788 u104 104),(R Z4679 u117 117),(R Z4679 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4768,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z798,(R (R Z5501 u91 91) u115 115),Z798,Z798⟩,⟨(R Z1763 u97 97),Z6252,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R (R Z2925 u104 104) u116 116),(R (R Z7029 u104 104) u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4901,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1004 84),(R (R Z5731 u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2105 u43 43),(R Z6456 u28 28),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 Z3304 126),Z7232,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z492,(R (R Z5217 u91 91) u115 115),Z492,Z492⟩,⟨(R u84 Z1213 84),(R (R Z5853 u115 115) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2287,(R Z6680 u104 104),Z2287,Z2287⟩,⟨Z3506,Z7428,Z3506,Z3506⟩⟩,⟨⟨(R Z649 u69 69),(R Z5378 u117 117),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1485,Z6060,Z1485,Z1485⟩,⟨(R (R (R Z2556 u97 97) u115 115) u117 117),(R Z6839 u28 28),(R (R (R Z2556 u97 97) u115 115) u117 117),(R (R (R Z2556 u97 97) u115 115) u117 117)⟩,⟨Z4191,Z7674,Z4191,Z4191⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4800 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z823 1),Z5549,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,Z6308,Z1895,Z1895⟩,⟨(R u121 Z2953 121),Z7076,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z387,(R Z4955 u91 91),Z387,Z387⟩,⟨(R Z1049 u23 23),(R (R Z5767 u63 63) u127 127),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2171,Z6502,Z2171,Z2171⟩,⟨Z3352,Z7279,Z3352,Z3352⟩⟩,⟨⟨Z551,Z5270,Z551,Z551⟩,⟨(R u57 Z1242 57),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2346,Z6715,Z2346,Z2346⟩,⟨Z3610,(R Z7477 u116 116),Z3610,Z3610⟩⟩,⟨⟨Z689,(R (R Z5407 u63 63) u127 127),Z689,Z689⟩,⟨Z1581,Z6116,Z1581,Z1581⟩,⟨Z2622,Z6887,Z2622,Z2622⟩,⟨(R Z4343 u91 91),(R (R Z7725 u104 104) u116 116),(R Z4343 u91 91),(R Z4343 u91 91)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z4837 u63 63) u127 127),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z881,(R (R Z5585 u63 63) u127 127),Z881,Z881⟩,⟨Z1957,Z6356,Z1957,Z1957⟩,⟨Z3018,Z7162,Z3018,Z3018⟩⟩,⟨⟨Z446,(R Z5017 u117 117),Z446,Z446⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5784 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u107 Z2228 107),(R Z6548 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3390,Z7321,Z3390,Z3390⟩⟩,⟨⟨Z583,(R (R (R Z5306 u63 63) u115 115) u127 127),Z583,Z583⟩,⟨(R Z1337 u94 94),Z5984,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2425 u63 63),Z6753,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3694,(R Z7552 u104 104),Z3694,Z3694⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5430 u63 63) u91 91) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1639,(R Z6162 u116 116),Z1639,Z1639⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6906,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4583,(R (R Z7757 u28 28) u116 116),Z4583,Z4583⟩⟩⟩,⟨⟨⟨(R Z271 u8 8),(R Z4884 u115 115),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u84 Z906 84),(R (R Z5642 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1997 7),Z6408,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3123 u116 116),Z7199,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z476,(R Z5049 u115 115),Z476,Z476⟩,⟨(R u71 Z1167 71),(R (R Z5836 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 (R u100 Z2270 100) 107),(R Z6594 u116 116),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨Z3446,(R (R Z7360 u28 28) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z618,(R Z5336 u117 117),Z618,Z618⟩,⟨(R u84 Z1435 84),(R Z6024 u116 116),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2487,Z6779,Z2487,Z2487⟩,⟨Z3823,(R Z7596 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z768,(R Z5482 u91 91),Z768,Z768⟩,⟨Z1720,Z6210,Z1720,Z1720⟩,⟨(R (R (R (R Z2872 u103 103) u115 115) u117 117) u127 127),Z6978,(R (R (R (R Z2872 u103 103) u115 115) u117 117) u127 127),(R (R (R (R Z2872 u103 103) u115 115) u117 117) u127 127)⟩,⟨(R (R (R Z4707 u63 63) u115 115) u127 127),(R Z7796 u116 116),(R (R (R Z4707 u63 63) u115 115) u127 127),(R (R (R Z4707 u63 63) u115 115) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4777,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z802,(R Z5506 u91 91),Z802,Z802⟩,⟨(R u100 Z1859 100),Z6270,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2929 u104 104) u116 116),Z7041,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R Z4933 u117 117),(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R u84 Z1013 84),Z5740,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6472,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3317,Z7242,Z3317,Z3317⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5221 u63 63) u91 91) u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1220 84),(R Z5857 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2313,(R Z6688 u104 104),Z2313,Z2313⟩,⟨Z3522,(R Z7447 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z653,Z5390,Z653,Z653⟩,⟨(R Z1496 u94 94),(R Z6082 u104 104),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6852,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4223,(R (R Z7680 u104 104) u116 116),Z4223,Z4223⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4808 u91 91) u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z843 65),Z5564,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6318,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2957 121),(R Z7097 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4963 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1070 u69 69),Z5771,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2183,(R Z6516 u104 104),Z2183,Z2183⟩,⟨Z3359,(R Z7288 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z559,Z5275,Z559,Z559⟩,⟨(R u121 Z1270 121),Z5956,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2382 126),Z6725,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3635,Z7485,Z3635,Z3635⟩⟩,⟨⟨(R Z699 u94 94),(R Z5413 u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1602 u91 91) u127 127),Z6126,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2668,(R Z6891 u28 28),Z2668,Z2668⟩,⟨Z4447,(R (R Z7736 u28 28) u104 104),Z4447,Z4447⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4856,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z888 u20 20),(R Z5612 u115 115),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1969,(R Z6364 u28 28),Z1969,Z1969⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7176,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z456,(R (R Z5035 u63 63) u127 127),Z456,Z456⟩,⟨Z1108,(R (R Z5788 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u107 Z2238 107),(R Z6558 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3417,Z7331,Z3417,Z3417⟩⟩,⟨⟨Z588,Z5310,Z588,Z588⟩,⟨Z1352,(R Z5992 u28 28),Z1352,Z1352⟩,⟨Z2431,(R Z6759 u104 104),Z2431,Z2431⟩,⟨Z3729,Z7556,Z3729,Z3729⟩⟩,⟨⟨(R u71 Z733 71),(R Z5441 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1649,Z6172,Z1649,Z1649⟩,⟨(R u126 Z2813 126),Z6916,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4643,(R (R Z7764 u28 28) u116 116),Z4643,Z4643⟩⟩⟩,⟨⟨⟨Z287,(R Z4889 u115 115),Z287,Z287⟩,⟨Z910,(R Z5647 u117 117),Z910,Z910⟩,⟨Z2044,Z6426,Z2044,Z2044⟩,⟨(R u126 Z3197 126),Z7203,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z480,(R (R (R Z5053 u63 63) u117 117) u127 127),Z480,Z480⟩,⟨(R u71 Z1174 71),Z5841,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2274 107),Z6608,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3470,(R Z7383 u104 104),Z3470,Z3470⟩⟩,⟨⟨Z624,(R Z5347 u115 115),Z624,Z624⟩,⟨(R u84 Z1440 84),Z6032,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2502 u104 104),Z6787,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3866,(R Z7618 u104 104),Z3866,Z3866⟩⟩,⟨⟨Z777,(R (R (R Z5487 u63 63) u91 91) u127 127),Z777,Z777⟩,⟨(R Z1736 u36 36),Z6218,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R Z2876 u103 103) u115 115) u127 127),(R Z6993 u28 28),(R (R (R Z2876 u103 103) u115 115) u127 127),(R (R (R Z2876 u103 103) u115 115) u127 127)⟩,⟨(R (R Z4725 u63 63) u127 127),(R Z7838 u116 116),(R (R Z4725 u63 63) u127 127),(R (R Z4725 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4744,(R Z7849 u116 116),(R u1 Z7 1)⟩,⟨Z785,(R (R (R Z5493 u63 63) u91 91) u127 127),Z785,Z785⟩,⟨(R u100 Z1752 100),Z6232,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2888,Z7001,Z2888,Z2888⟩⟩,⟨⟨Z292,(R (R Z4894 u115 115) u117 117),Z292,Z292⟩,⟨(R Z943 u23 23),(R (R Z5652 u63 63) u127 127),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R (R Z2055 u8 8) u36 36),Z6436,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R u126 Z3204 126),Z7216,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z485,Z5200,Z485,Z485⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z5846 u63 63) u115 115) u127 127),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u100 Z2279 100),Z6660,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3491,(R Z7391 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z632,(R Z5368 u115 115),Z632,Z632⟩,⟨Z1461,Z6044,Z1461,Z1461⟩,⟨Z2507,Z6800,Z2507,Z2507⟩,⟨Z4043,Z7637,Z4043,Z4043⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4791,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z807,(R (R Z5520 u63 63) u127 127),Z807,Z807⟩,⟨Z1877,(R Z6286 u116 116),Z1877,Z1877⟩,⟨(R u57 Z2945 57),(R Z7051 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4945,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5746 u63 63) u115 115) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2145,(R Z6486 u116 116),Z2145,Z2145⟩,⟨Z3323,(R Z7253 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u107 Z526 107),Z5233,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u84 Z1225 84),(R (R Z5862 u63 63) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2323,(R Z6702 u116 116),Z2323,Z2323⟩,⟨Z3547,(R Z7456 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5399 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1554,(R Z6096 u116 116),Z1554,Z1554⟩,⟨(R Z2607 u116 116),Z6873,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z4263,Z7699,Z4263,Z4263⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4822 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z853 65),(R (R Z5576 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,Z6338,Z1928,Z1928⟩,⟨(R u121 Z2962 121),(R Z7131 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4978 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1076,Z5777,Z1076,Z1076⟩,⟨(R u107 (R u99 Z2217 99) 107),(R Z6526 u116 116),(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨Z3378,Z7304,Z3378,Z3378⟩⟩,⟨⟨Z574,(R Z5294 u117 117),Z574,Z574⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5968,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u126 Z2391 126),Z6739,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3666,Z7508,Z3666,Z3666⟩⟩,⟨⟨Z705,(R Z5418 u91 91),Z705,Z705⟩,⟨Z1614,Z6136,Z1614,Z1614⟩,⟨(R (R Z2692 u20 20) u36 36),Z6897,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,⟨(R Z4539 u117 117),(R Z7742 u28 28),(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4864 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z897,(R (R Z5631 u63 63) u127 127),Z897,Z897⟩,⟨Z1975,Z6392,Z1975,Z1975⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7186 u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z462,(R (R Z5041 u63 63) u127 127),Z462,Z462⟩,⟨(R Z1126 u94 94),(R (R Z5827 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2261,Z6572,Z2261,Z2261⟩,⟨Z3425,Z7339,Z3425,Z3425⟩⟩,⟨⟨Z596,(R Z5320 u91 91),Z596,Z596⟩,⟨Z1360,Z6008,Z1360,Z1360⟩,⟨Z2461,Z6767,Z2461,Z2461⟩,⟨Z3754,(R Z7588 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5463 u63 63) u91 91) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1655 u94 94),Z6190,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2825,(R Z6936 u28 28),Z2825,Z2825⟩,⟨Z4667,Z7784,Z4667,Z4667⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4748,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z795,(R (R (R Z5498 u63 63) u91 91) u127 127),Z795,Z795⟩,⟨Z1756,Z6244,Z1756,Z1756⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7024,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4898 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z999 84),(R (R Z5716 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u57 Z2091 57),Z6448,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3301 126),(R Z7225 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z489,(R Z5212 u91 91),Z489,Z489⟩,⟨(R u84 Z1209 84),Z5850,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2284,Z6672,Z2284,Z2284⟩,⟨Z3501,(R Z7413 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z644,Z5375,Z644,Z644⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6054,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2521 57),Z6818,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨(R Z4107 u117 117),Z7654,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4796,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z811,Z5545,Z811,Z811⟩,⟨Z1888,Z6300,Z1888,Z1888⟩,⟨(R u121 Z2949 121),Z7062,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4950,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1044 u23 23),(R (R Z5751 u63 63) u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6496 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3327,(R Z7267 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z547,(R (R Z5246 u63 63) u127 127),Z547,Z547⟩,⟨Z1232,(R (R (R Z5867 u63 63) u115 115) u127 127),Z1232,Z1232⟩,⟨Z2342,(R Z6712 u116 116),Z2342,Z2342⟩,⟨Z3606,(R Z7474 u104 104),Z3606,Z3606⟩⟩,⟨⟨Z679,(R Z5403 u115 115),Z679,Z679⟩,⟨(R (R Z1577 u23 23) u63 63),Z6108,(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨(R Z2612 u116 116),Z6884,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R Z4319 u91 91),(R Z7721 u116 116),(R Z4319 u91 91),(R Z4319 u91 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4834 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z864,(R Z5582 u117 117),Z864,Z864⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6348,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7159,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z5010,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1088,(R Z5781 u115 115),Z1088,Z1088⟩,⟨(R u107 (R u99 Z2223 99) 107),(R Z6534 u28 28),(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨Z3385,(R Z7315 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z578,Z5301,Z578,Z578⟩,⟨Z1322,Z5976,Z1322,Z1322⟩,⟨Z2403,Z6748,Z2403,Z2403⟩,⟨Z3690,(R Z7525 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5427 u91 91) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6150 u104 104),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2738,Z6903,Z2738,Z2738⟩,⟨(R Z4575 u117 117),(R (R Z7754 u28 28) u104 104),(R Z4575 u117 117),(R Z4575 u117 117)⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z4879 u117 117),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u84 Z903 84),(R Z5639 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1987 7),Z6400,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3119 u116 116),(R Z7192 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z470,(R (R Z5046 u63 63) u127 127),Z470,Z470⟩,⟨(R u71 Z1161 71),(R Z5833 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2267 u36 36) u43 43),Z6586,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3441,(R Z7353 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z606,(R Z5325 u91 91),Z606,Z606⟩,⟨(R u84 Z1431 84),Z6018,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6774 u104 104),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3799,(R Z7593 u28 28),Z3799,Z3799⟩⟩,⟨⟨(R u71 Z751 71),(R Z5470 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1680 u35 35) u161 161),Z6198,(R (R Z1680 u35 35) u161 161),(R (R Z1680 u35 35) u161 161)⟩,⟨Z2837,(R Z6961 u28 28),Z2837,Z2837⟩,⟨Z4683,Z7791,Z4683,Z4683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4771,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z799,(R (R (R (R Z5502 u63 63) u91 91) u115 115) u127 127),Z799,Z799⟩,⟨(R u100 (R u99 Z1846 99) 100),(R Z6256 u28 28),(R u100 (R u99 Z1846 99) 100),(R u100 (R u99 Z1846 99) 100)⟩,⟨(R Z2926 u116 116),(R Z7036 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4902 u63 63) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1007 84),Z5736,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6460,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3305 126),(R Z7233 u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z493,(R (R Z5218 u91 91) u117 117),Z493,Z493⟩,⟨(R u84 Z1215 84),(R Z5854 u115 115),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2295,(R (R Z6682 u104 104) u116 116),Z2295,Z2295⟩,⟨Z3517,Z7438,Z3517,Z3517⟩⟩,⟨⟨(R Z650 u69 69),Z5379,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1487,(R Z6064 u28 28),Z1487,Z1487⟩,⟨Z2560,(R Z6842 u28 28),Z2560,Z2560⟩,⟨Z4203,Z7675,Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4803 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z825 1),(R (R Z5550 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1897,(R Z6310 u28 28),Z1897,Z1897⟩,⟨(R u121 Z2954 121),Z7078,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4959 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1051,Z5768,Z1051,Z1051⟩,⟨Z2175,Z6510,Z2175,Z2175⟩,⟨Z3353,Z7280,Z3353,Z3353⟩⟩,⟨⟨Z553,(R Z5272 u115 115),Z553,Z553⟩,⟨(R u57 Z1248 57),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2347,Z6717,Z2347,Z2347⟩,⟨Z3613,Z7478,Z3613,Z3613⟩⟩,⟨⟨Z691,(R Z5409 u115 115),Z691,Z691⟩,⟨Z1582,Z6118,Z1582,Z1582⟩,⟨Z2626,Z6888,Z2626,Z2626⟩,⟨(R (R (R Z4367 u63 63) u91 91) u127 127),(R Z7728 u116 116),(R (R (R Z4367 u63 63) u91 91) u127 127),(R (R (R Z4367 u63 63) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4852,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z882,(R (R Z5586 u63 63) u127 127),Z882,Z882⟩,⟨Z1959,Z6358,Z1959,Z1959⟩,⟨(R u57 Z3020 57),(R Z7168 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z450,Z5018,Z450,Z450⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z5785 u63 63) u117 117) u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u107 (R u99 Z2232 99) 107),(R (R Z6550 u28 28) u104 104),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3412,(R Z7322 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z584,(R Z5307 u117 117),Z584,Z584⟩,⟨Z1338,Z5986,Z1338,Z1338⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6754 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3696,Z7553,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z722 7),(R Z5436 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1640,(R Z6164 u116 116),Z1640,Z1640⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6909,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨(R (R Z4587 u63 63) u127 127),(R Z7758 u28 28),(R (R Z4587 u63 63) u127 127),(R (R Z4587 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z272,Z4886,Z272,Z272⟩,⟨Z907,(R (R Z5643 u115 115) u117 117),Z907,Z907⟩,⟨Z2032,(R Z6410 u28 28),Z2032,Z2032⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7200 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z477,(R (R (R Z5050 u63 63) u115 115) u127 127),Z477,Z477⟩,⟨(R u71 Z1169 71),(R (R Z5837 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2271 107),(R Z6596 u116 116),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3447,Z7362,Z3447,Z3447⟩⟩,⟨⟨Z620,Z5338,Z620,Z620⟩,⟨Z1436,Z6026,Z1436,Z1436⟩,⟨Z2490,Z6780,Z2490,Z2490⟩,⟨Z3824,Z7599,Z3824,Z3824⟩⟩,⟨⟨Z770,(R (R Z5483 u91 91) u115 115),Z770,Z770⟩,⟨Z1729,Z6212,Z1729,Z1729⟩,⟨(R (R (R Z2873 u115 115) u117 117) u127 127),Z6986,(R (R (R Z2873 u115 115) u117 117) u127 127),(R (R (R Z2873 u115 115) u117 117) u127 127)⟩,⟨(R Z4709 u117 117),(R Z7806 u116 116),(R Z4709 u117 117),(R Z4709 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4780 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z803,(R (R (R Z5507 u63 63) u91 91) u127 127),Z803,Z803⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z6272,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R (R Z2930 u104 104) u116 116),Z7042,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4935,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1017 84),Z5741,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6474 u104 104),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3318,(R Z7246 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z517 u43 43),Z5222,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u84 Z1221 84),(R Z5858 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6690,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3524,(R Z7449 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z654,Z5395,Z654,Z654⟩,⟨(R Z1497 u94 94),(R Z6084 u104 104),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6869 u104 104),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4227,(R Z7687 u116 116),Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4809 u91 91) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z845 65),(R (R Z5565 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6326,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u121 Z2958 121),Z7101,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4964 u91 91),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5773 u63 63) u127 127),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2185,Z6518,Z2185,Z2185⟩,⟨Z3372,Z7289,Z3372,Z3372⟩⟩,⟨⟨Z561,(R (R Z5276 u63 63) u127 127),Z561,Z561⟩,⟨(R u121 Z1271 121),Z5958,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2384 126),(R Z6726 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3637,(R Z7486 u116 116),Z3637,Z3637⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5414 u63 63) u117 117) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1603 u127 127),Z6128,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2671,Z6892,Z2671,Z2671⟩,⟨(R Z4453 u117 117),(R Z7737 u28 28),(R Z4453 u117 117),(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4857,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z891 84),Z5615,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1971 u104 104),Z6368,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3071,Z7177,Z3071,Z3071⟩⟩,⟨⟨Z457,(R Z5037 u115 115),Z457,Z457⟩,⟨Z1114,(R Z5819 u117 117),Z1114,Z1114⟩,⟨Z2242,(R Z6560 u28 28),Z2242,Z2242⟩,⟨Z3418,Z7332,Z3418,Z3418⟩⟩,⟨⟨Z589,(R (R Z5311 u63 63) u127 127),Z589,Z589⟩,⟨Z1353,Z5994,Z1353,Z1353⟩,⟨(R u107 Z2440 107),(R Z6762 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3732,(R Z7568 u28 28),Z3732,Z3732⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5442 u63 63) u91 91) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1651,Z6176,Z1651,Z1651⟩,⟨(R u126 Z2815 126),Z6919,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z4647 u63 63) u127 127),(R Z7765 u28 28),(R (R Z4647 u63 63) u127 127),(R (R Z4647 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z288,(R Z4890 u117 117),Z288,Z288⟩,⟨Z915,(R Z5648 u117 117),Z915,Z915⟩,⟨(R Z2051 u36 36),Z6428,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u126 Z3198 126),Z7204,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z481,Z5054,Z481,Z481⟩,⟨(R u71 Z1175 71),(R (R Z5842 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2275 107),(R Z6610 u104 104),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3471,Z7384,Z3471,Z3471⟩⟩,⟨⟨Z625,Z5349,Z625,Z625⟩,⟨(R Z1443 u91 91),Z6036,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨Z2503,(R Z6791 u116 116),Z2503,Z2503⟩,⟨Z3868,Z7619,Z3868,Z3868⟩⟩,⟨⟨(R Z779 u8 8),(R Z5488 u91 91),(R Z779 u8 8),(R Z779 u8 8)⟩,⟨(R Z1738 u36 36),Z6220,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R (R (R Z2877 u103 103) u115 115) u117 117) u127 127),(R Z6995 u28 28),(R (R (R (R Z2877 u103 103) u115 115) u117 117) u127 127),(R (R (R (R Z2877 u103 103) u115 115) u117 117) u127 127)⟩,⟨(R (R Z4727 u63 63) u127 127),Z7839,(R (R Z4727 u63 63) u127 127),(R (R Z4727 u63 63) u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38062 ok38062)
