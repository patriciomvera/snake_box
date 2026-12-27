import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s15835 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 134704133767248) (lf 57349) (lf 57349)) (lf 12013838499) (lf 13893198023) (lf 819740903416971292)) (node (node (lf 1400971) (lf 7674593220167616217120) (lf 1400971) (lf 1400971)) (lf 7449468967) (lf 51683154083866) (lf 7084369463003828371480)) (node (lf 1269907) (lf 34638576050203) (lf 2105553) (lf 1008906378532159542)) (node (lf 6862900449933387776138) (lf 55531042054213) (lf 3260687) (lf 134702523547656))) (node (node (node (lf 1138823) (lf 8191102041038283653128) (lf 1138823) (lf 1138823)) (lf 11745419427) (lf 14027448525) (lf 98965107179572)) (node (node (lf 112711552966797) (lf 882806693175001126) (lf 112711552966797) (lf 112711552966797)) (lf 11879686289) (lf 15101321375) (lf 981868289704280088)) (node (lf 12147957893) (lf 4362592311) (lf 2023635) (lf 954865383637680186)) (node (lf 2214846487) (lf 40136939708425) (lf 3195179) (lf 1103489670912180246))) (node (node (node (lf 9463472261) (lf 7674728314962298044424) (lf 9463472261) (lf 9463472261)) (lf 1400875) (lf 48384216547396) (lf 102263910498362)) (node (node (lf 1302663) (lf 891809489148756016) (lf 1302663) (lf 1302663)) (lf 12550856883) (lf 141302345375905) (lf 819749698234925100)) (node (lf 10256632915856673923078) (lf 860289795624386718) (lf 8121139288) (lf 1008918473160097864)) (node (lf 12819095703) (lf 14698520779) (lf 3162443) (lf 1103512761596231716))) (node (node (node (lf 1237127) (lf 999900281742016524) (lf 1237127) (lf 1237127)) (lf 24741830492172) (lf 135254830006422) (lf 119856096542810)) (node (node (lf 5436088337) (lf 7674737351848366751806) (lf 5436088337) (lf 5436088337)) (lf 135802505339063) (lf 16040878251) (lf 1008905279020531764)) (node (lf 12416393367) (lf 4765294659) (lf 3350935) (lf 112158239916108)) (node (lf 123705863938193) (lf 936861435992506508) (lf 3285391) (lf 134703329247300)))) (node (node (node (node (lf 548869) (lf 7674521149379438624776) (lf 548869) (lf 548869)) (lf 15235113123) (lf 16040714439) (lf 981870490002604060)) (node (node (lf 80999653353768227677749252) (lf 909828290536620064) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 11745452199) (lf 122610245066907) (lf 8264979098121896673304)) (node (lf 12013723795) (lf 105015911276715) (lf 974947) (lf 954863184614424630)) (node (lf 1286173) (lf 117111747289221) (lf 3227927) (lf 1103496267042521096))) (node (node (node (lf 1335435) (lf 855785093397463048) (lf 1335435) (lf 1335435)) (lf 1368229) (lf 1008921229322190992) (lf 864791193341919286)) (node (node (lf 7527046286980775231620) (lf 101166210547750) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 11879686289) (lf 1843297) (lf 83570937610264)) (node (lf 14295474309) (lf 106115691405495) (lf 1728691) (lf 102262635282490)) (node (lf 4228112411) (lf 48933703852101) (lf 3211569) (lf 134700509888538))) (node (node (node (lf 1155205) (lf 8781541966586139164680) (lf 1155205) (lf 1155205)) (lf 102816082665643) (lf 14295916741) (lf 1008911878976176192)) (node (node (lf 1695903) (lf 891820490707484740) (lf 1695903) (lf 1695903)) (lf 12550824083) (lf 140752589553824) (lf 94566053642284)) (node (lf 12282175639) (lf 4362584096) (lf 2097396) (lf 116555078336584)) (node (lf 35736342749213) (lf 8043708269824413548682) (lf 3211601) (lf 1103490771497566246))) (node (node (node (lf 79791760533807327459983364) (lf 855785094336987158) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 96768634470564) (lf 53332287332377) (lf 8053882891)) (node (node (lf 11879456909) (lf 8191291221909447508030) (lf 11879456909) (lf 11879456909)) (lf 9076653869361651925158) (lf 15973761194) (lf 954862085102796852)) (node (lf 828750302635278472) (lf 13624713411) (lf 3260681) (lf 116556286427220)) (node (lf 123708011454617) (lf 5436465227) (lf 3219847) (lf 134706147819630)))) (node (node (node (node (lf 286739) (lf 8191047997842755108872) (lf 286739) (lf 286739)) (lf 11611185315) (lf 53331750412361) (lf 85771236081692)) (node (node (lf 95117487743109) (lf 7674701306558673305632) (lf 95117487743109) (lf 95117487743109)) (lf 16040583343) (lf 122060489179290) (lf 918817891968155672)) (node (lf 12147957907) (lf 104466155454634) (lf 811059) (lf 100063612026934)) (node (lf 1946370060) (lf 116561924366468) (lf 3178785) (lf 1103473177566429196))) (node (node (node (lf 1597603) (lf 101164197281800) (lf 1597603) (lf 1597603)) (lf 11879620745) (lf 14295916739) (lf 100064618659894)) (node (node (lf 1187979) (lf 7674737338654227218470) (lf 1187979) (lf 1187979)) (lf 1466419) (lf 53332287299617) (lf 1008892084880998428)) (node (lf 954848893111255172) (lf 106115691372703) (lf 2023543) (lf 918839885153534016)) (node (lf 6375858207) (lf 396360752573235268) (lf 3178821) (lf 1103478676735262756))) (node (node (node (lf 1613957) (lf 1071931485487562760) (lf 1613957) (lf 1613957)) (lf 12550791339) (lf 16577716423) (lf 123151745351691)) (node (node (lf 1140957193) (lf 936857586492899398) (lf 1140957193) (lf 1140957193)) (lf 434212) (lf 1859747) (lf 981879284820557868)) (node (lf 1253401) (lf 141300197744801) (lf 7919616062) (lf 123153356161096)) (node (lf 53330676293657) (lf 42336231399437) (lf 3178841) (lf 134702523875376))) (node (node (node (lf 684626317392527492) (lf 891795195497594902) (lf 684626317392527492) (lf 684626317392527492)) (lf 1433647) (lf 66526963769417) (lf 702645109585575960)) (node (node (lf 14026940553) (lf 936856480538820676) (lf 14026940553) (lf 14026940553)) (lf 9076653868811560468630) (lf 7449927727) (lf 98964100399156)) (node (lf 85232590831888008332066826) (lf 14161600707) (lf 3195149) (lf 123153356210272)) (node (lf 8265006124671624773784) (lf 5302214727) (lf 864774700399067160) (lf 1103496271069052996)))) (node (node (node (node (lf 1106053) (lf 828753600028393480) (lf 1106053) (lf 1106053)) (lf 12148056197) (lf 12396576851988690042896) (lf 819754097556504628)) (node (node (lf 112711552868493) (lf 828753601907441700) (lf 112711552868493) (lf 112711552868493)) (lf 1369121227842879504) (lf 6510338139) (lf 83570937364504)) (node (lf 14295670931) (lf 1564735) (lf 2007267) (lf 954865381221662778)) (node (lf 10537361549) (lf 12027736546106338197510) (lf 3211559) (lf 134699570364428))) (node (node (node (lf 2483101701) (lf 7674701293364533772296) (lf 2483101701) (lf 2483101701)) (lf 1515697) (lf 1728659) (lf 864793392365174842)) (node (node (lf 1695889) (lf 101166881636400) (lf 1695889) (lf 1695889)) (lf 12282405043) (lf 53332220182560) (lf 981870488727535644)) (node (lf 954862087519273092) (lf 864796144299327662) (lf 974951) (lf 981890279936835648)) (node (lf 14966595743) (lf 12175256455500821782538) (lf 3211591) (lf 1103492970386636836))) (node (node (node (lf 188423) (lf 855785093665898508) (lf 188423) (lf 188423)) (lf 26941055131685) (lf 135254830104774) (lf 116557293224020)) (node (node (lf 2214731785) (lf 999913478834339920) (lf 2214731785) (lf 2214731785)) (lf 34638307581975) (lf 6778552356) (lf 819754096281436212)) (node (lf 48930482233353) (lf 1153027620231119008) (lf 17248821441) (lf 954875279242330188)) (node (lf 87046201075363972919787536) (lf 114912724082829) (lf 3244383) (lf 134701986283568))) (node (node (node (lf 352267) (lf 101165405241370) (lf 352267) (lf 352267)) (lf 7449485359) (lf 12691792317210304249880) (lf 774702706844860440)) (node (node (lf 7674638256168252833928) (lf 8781587036667273412678) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12416622745) (lf 2105583) (lf 8265006136212335362102)) (node (lf 120407060603027) (lf 8338874188302428700867) (lf 3326221) (lf 1103466580228128776)) (node (lf 1335331) (lf 7449862223) (lf 83570936971271) (lf 1103496271203270726))))) (node (node (node (node (node (lf 90117) (lf 134705073340504) (lf 90117) (lf 90117)) (lf 15235063971) (lf 14966972619) (lf 837755301926486044)) (node (node (lf 1663115) (lf 855785095008075808) (lf 1663115) (lf 1663115)) (lf 11879702699) (lf 51683154018330) (lf 8264961083723387158552)) (node (lf 1466515) (lf 34088820293674) (lf 1712305) (lf 100063611781174)) (node (lf 8043492070650799079562) (lf 55531042086981) (lf 3293455) (lf 1103489669972656136))) (node (node (node (lf 1204359) (lf 7231916385199915925512) (lf 1204359) (lf 1204359)) (lf 12282290339) (lf 15101206735) (lf 98964099989515)) (node (node (lf 6346382602072256233604) (lf 891813892429758502) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 1450157) (lf 14967070927) (lf 1008889886260592664)) (node (lf 14295441541) (lf 4362592303) (lf 2023603) (lf 981886981401952314)) (node (lf 4228128799) (lf 48933703852103) (lf 3244331) (lf 134700241453078))) (node (node (node (lf 1122437) (lf 882780299661443080) (lf 1122437) (lf 1122437)) (lf 10994466657705893576714) (lf 5906276434) (lf 105557948628999)) (node (node (lf 1433735) (lf 936845485422542896) (lf 1433735) (lf 1433735)) (lf 12282388643) (lf 140752589668560) (lf 864785694508711980)) (node (lf 10256632915856606773254) (lf 1581121) (lf 991350) (lf 112158239719496)) (node (lf 14966579351) (lf 13893198019) (lf 3195211) (lf 1103478676869480486))) (node (node (node (lf 1368199) (lf 855760900920426508) (lf 1368199) (lf 1368199)) (lf 97318390292645) (lf 1108007568218308758) (lf 123154362990688)) (node (node (lf 5436219409) (lf 891817185730150462) (lf 5436219409) (lf 5436219409)) (lf 105015642841239) (lf 16040681643) (lf 98964100153396)) (node (lf 101715631349911) (lf 5033730115) (lf 3178761) (lf 981901275053113428)) (node (lf 123708011454621) (lf 114362968260748) (lf 3342703) (lf 134703463465030)))) (node (node (node (node (lf 548871) (lf 675614716802023432) (lf 548871) (lf 548871)) (lf 8338730055520019054755) (lf 16040845519) (lf 1008892087766876188)) (node (node (lf 81000833945388945089052676) (lf 936849888300892192) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 12819226795) (lf 122610245001371) (lf 837753101628162072)) (node (lf 12013756563) (lf 105015911276699) (lf 974931) (lf 981884782378696758)) (node (lf 18143888236557) (lf 116561924366530) (lf 3277079) (lf 134699301928968))) (node (node (node (lf 1597579) (lf 882806691161735176) (lf 1597579) (lf 1597579)) (lf 11879637129) (lf 6107603027) (lf 954863185889493046)) (node (node (lf 385055) (lf 999900283486847014) (lf 385055) (lf 385055)) (lf 12953460881) (lf 53332690018385) (lf 774704905868115996)) (node (lf 14295670941) (lf 106115691405487) (lf 1108019663920054450) (lf 954868679756546112)) (node (lf 6375596059) (lf 44535120437257) (lf 3244337) (lf 1103489671583268896))) (node (node (node (lf 11074117765) (lf 909801897425715208) (lf 11074117765) (lf 11074117765)) (lf 11745468587) (lf 134154714497220) (lf 105562176946240)) (node (node (lf 1695919) (lf 909834889216999492) (lf 1695919) (lf 1695919)) (lf 3557179428) (lf 1859683) (lf 918828890037256236)) (node (lf 12282159251) (lf 4362469408) (lf 7449862207) (lf 116556286296136)) (node (lf 53330676293663) (lf 1679437) (lf 3244369) (lf 1103492970520854566))) (node (node (node (lf 9740205138888510980100) (lf 101165136805910) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 96768634470540) (lf 66526426865737) (lf 9329115236)) (node (node (lf 14026940557) (lf 999903577189843006) (lf 14026940557) (lf 14026940557)) (lf 9076653869361651925142) (lf 15973564586) (lf 981883682867068980)) (node (lf 1269787) (lf 14161584323) (lf 3293449) (lf 1008926171352268890)) (node (lf 123708011454609) (lf 5436465223) (lf 100064618266635) (lf 134702925807678)))) (node (node (node (node (lf 548883) (lf 828750301493461000) (lf 548883) (lf 548883)) (lf 12148056227) (lf 53331750395977) (lf 94566053412871)) (node (node (lf 112709673787525) (lf 855771896036704288) (lf 112709673787525) (lf 112709673787525)) (lf 1450033) (lf 120410617757850) (lf 954846689523990552)) (node (lf 14295441555) (lf 104466155454618) (lf 679987) (lf 8265006138411358617658)) (node (lf 2147721228) (lf 1630279) (lf 3244321) (lf 134702523580428))) (node (node (node (lf 7158066364012550996100) (lf 999900281473581064) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1450149) (lf 14295916691) (lf 100064618807350)) (node (node (lf 1187975) (lf 891803991590617126) (lf 1187975) (lf 1187975)) (lf 3691421747) (lf 53332622901328) (lf 85769960620060)) (node (lf 954862087519273106) (lf 105015911309487) (lf 991351) (lf 8265096213702441074752)) (node (lf 10805829787) (lf 1663051) (lf 3195205) (lf 134702523777060))) (node (node (node (lf 13221798021) (lf 8781650052977196253192) (lf 13221798021) (lf 13221798021)) (lf 12550758563) (lf 14966907031) (lf 9060532296)) (node (node (lf 2214731789) (lf 108863999901766) (lf 2214731789) (lf 2214731789)) (lf 12416622757) (lf 6778798148) (lf 1008900882584829996)) (node (lf 18143619768329) (lf 141300197695649) (lf 7382745150) (lf 8053882952)) (node (lf 53330676293649) (lf 44535388872717) (lf 3227993) (lf 1103489672657010736))) (node (node (node (lf 1138699) (lf 7010483408616565243930) (lf 1138699) (lf 1138699)) (lf 3288719403) (lf 53332287234073) (lf 774702703623634968)) (node (node (lf 11879587985) (lf 1071964470836396100) (lf 11879587985) (lf 11879587985)) (lf 12416639157) (lf 1648378493358686254) (lf 8264979114614571089974)) (node (lf 102815008792731) (lf 15235342531) (lf 3244301) (lf 8053899364)) (node (lf 8265006124671624773776) (lf 6375989323) (lf 83572212432920) (lf 134703328460868)))) (node (node (node (node (lf 1138821) (lf 7305658325498614562824) (lf 1138821) (lf 1138821)) (lf 810742502000967812) (lf 12396644407632502292496) (lf 837768496066019380)) (node (node (lf 95118293049477) (lf 828755801064947750) (lf 95118293049477) (lf 95118293049477)) (lf 1369129474381430800) (lf 12913153249393756454942) (lf 8265060162915189489688)) (node (lf 10537345157) (lf 35738356244535) (lf 2007251) (lf 1008908577555415098)) (node (lf 10805813389) (lf 113263053914246) (lf 3260711) (lf 1103503963892465676))) (node (node (node (lf 4630585349) (lf 855758701897170952) (lf 4630585349) (lf 4630585349)) (lf 1450121) (lf 14698569923) (lf 981886982677020730)) (node (node (lf 1302667) (lf 855780692129726512) (lf 1302667) (lf 1302667)) (lf 12550840499) (lf 141302345490641) (lf 85769960849436)) (node (lf 1237015) (lf 864796144299327646) (lf 974903) (lf 1008911877701107776)) (node (lf 10671579287) (lf 120410416455883) (lf 3227975) (lf 1103496268921569316))) (node (node (node (lf 319495) (lf 882806691430170636) (lf 319495) (lf 319495)) (lf 26941055131661) (lf 122059885166742) (lf 116556286296075)) (node (node (lf 3288473609) (lf 7305793463174249873470) (lf 3288473609) (lf 3288473609)) (lf 531458844581576742) (lf 61029808136231) (lf 837768494790950964)) (node (lf 48380659310614) (lf 1153027620231053472) (lf 3195139) (lf 981896877006602316)) (node (lf 106113677910173) (lf 112713566560397) (lf 3318163) (lf 1103503966308384816))) (node (node (node (lf 614411) (lf 855768597501820954) (lf 614411) (lf 614411)) (lf 4228243499) (lf 1794139) (lf 810731502655930392)) (node (node (lf 1204243) (lf 999907975236354118) (lf 1204243) (lf 1204243)) (lf 12953526425) (lf 1958097) (lf 864791190858891318)) (node (lf 120409073885339) (lf 1613893) (lf 3162383) (lf 1103469878763061256)) (node (lf 2617548835) (lf 14027448523) (lf 83571944390680) (lf 134703462678598))))) (node (node (node (node (node (lf 155653) (lf 134706147213400) (lf 155653) (lf 155653)) (lf 11476983971) (lf 16040714443) (lf 864776899690758172)) (node (node (lf 1155085) (lf 882806692772347936) (lf 1155085) (lf 1155085)) (lf 12819243183) (lf 50033282596890) (lf 819738703118647320)) (node (lf 1728659) (lf 34088820293658) (lf 17248690353) (lf 8265096208204882935862)) (node (lf 8043618172539944263818) (lf 97926090784102505085681668) (lf 3326223) (lf 1103490769484300296))) (node (node (node (lf 1597575) (lf 7674638242969750470664) (lf 1597575) (lf 1597575)) (lf 12282355879) (lf 15101206733) (lf 98965375615028)) (node (node (lf 7526974222789667537028) (lf 909828290939273254) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 106114751766673) (lf 14967070879) (lf 1008889887468552216)) (node (lf 14295670937) (lf 4228341815) (lf 1859795) (lf 1008908579166224442)) (node (lf 6375612447) (lf 44535120453641) (lf 3309867) (lf 1103475377529241626))) (node (node (node (lf 11074084997) (lf 7674737322161552801800) (lf 11074084997) (lf 11074084997)) (lf 10994520702001000833034) (lf 5704925252) (lf 954868683447631936)) (node (node (lf 1695879) (lf 936853188446388286) (lf 1695879) (lf 1695879)) (lf 12282388627) (lf 123709957996704) (lf 954857684640268332)) (node (lf 100615985504407) (lf 35738356162593) (lf 991320) (lf 1008922871206674504)) (node (lf 14966841503) (lf 14698537163) (lf 3244363) (lf 134702523793446))) (node (node (node (lf 1630343) (lf 828750302432985110) (lf 1630343) (lf 1630343)) (lf 97318390292621) (lf 53332287332425) (lf 123153356161035)) (node (node (lf 9731940489) (lf 909831584239665214) (lf 9731940489) (lf 9731940489)) (lf 135802505322647) (lf 15235375275) (lf 918833288083767348)) (node (lf 10805780617) (lf 5033746499) (lf 3211529) (lf 1008922871475208276)) (node (lf 106113677861009) (lf 112713499443340) (lf 3252619) (lf 134704134553680)))) (node (node (node (node (lf 155659) (lf 8191029983444245594120) (lf 155659) (lf 155659)) (lf 1351717) (lf 8781650092566125297862) (lf 85770967646236)) (node (node (lf 81000834017446539126980612) (lf 101165807894560) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 16040452267) (lf 122060489244874) (lf 8043645190834743672856)) (node (lf 14161240211) (lf 105015911211163) (lf 974899) (lf 1008906380142968886)) (node (lf 17594132414476) (lf 112163408068740) (lf 3293463) (lf 1103512759717183496))) (node (node (node (lf 1335443) (lf 891813890416492552) (lf 1335443) (lf 1335443)) (lf 1515687) (lf 1745107) (lf 981884783653765174)) (node (node (lf 647199) (lf 1071957877524906022) (lf 647199) (lf 647199)) (lf 1581233) (lf 53332690018337) (lf 8043591149838238384156)) (node (lf 14295670917) (lf 106115691405471) (lf 2007253) (lf 1008911876090298432)) (node (lf 4228112407) (lf 48933166948361) (lf 3309873) (lf 134700912541728))) (node (node (node (lf 13221601413) (lf 936823495189987336) (lf 13221601413) (lf 13221601413)) (lf 102815948431523) (lf 14967005383) (lf 105561169854475)) (node (node (lf 7600842271574581133446) (lf 936856486981271620) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 434226) (lf 6913040483) (lf 8265096202707324796972)) (node (lf 12282224791) (lf 141300197744825) (lf 7919747166) (lf 119854821228616)) (node (lf 35736342732825) (lf 44535388921925) (lf 3260753) (lf 134701315194918))) (node (node (node (lf 9740205143287027277830) (lf 999900282413105174) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 95119165653132) (lf 48933972287513) (lf 9060679782)) (node (node (lf 10805715081) (lf 7674737355146901635140) (lf 10805715081) (lf 10805715081)) (lf 9076626847213796245654) (lf 15168258218) (lf 1008905280631341108)) (node (lf 50031738724379) (lf 15235326147) (lf 3326217) (lf 119854821310554)) (node (lf 7084274890716363292816) (lf 6376005711) (lf 819738704393715736) (lf 1103490773510832196)))) (node (node (node (node (lf 548899) (lf 7305631303900850290696) (lf 548899) (lf 548899)) (lf 12148121765) (lf 53331750363153) (lf 94566053412875)) (node (node (lf 95118293082253) (lf 8191210140623480274976) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622125) (lf 999919527894007962) (lf 981868287690866712)) (node (lf 12147990675) (lf 104466155389082) (lf 64877763379250) (lf 864793389882146874)) (node (lf 10805813403) (lf 12027628456416746422278) (lf 3277089) (lf 1103490769752735756))) (node (node (node (lf 1089541) (lf 7231979435594699227144) (lf 1089541) (lf 1089541)) (lf 1515685) (lf 1794259) (lf 100063611633675)) (node (node (lf 1302673) (lf 936839987864404006) (lf 1302673) (lf 1302673)) (lf 3959857203) (lf 53332622901280) (lf 918820093944234012)) (node (lf 954862087250788484) (lf 105015911309471) (lf 8121147495) (lf 954868680964603968)) (node (lf 10805829783) (lf 99739700883462732043010058) (lf 3342661) (lf 1103489671851704356))) (node (node (node (lf 1105927) (lf 828750301761896460) (lf 1105927) (lf 1105927)) (lf 6862972516324592599178) (lf 16577716375) (lf 9060679752)) (node (node (lf 3288473613) (lf 936859785516154954) (lf 3288473613) (lf 3288473613)) (lf 1098979476296319140) (lf 6778798116) (lf 94566053871660)) (node (lf 48930482233367) (lf 869299194036617376) (lf 2105569) (lf 8053899336)) (node (lf 87046200935750735069642768) (lf 43985633050636) (lf 3277145) (lf 1103490772168654896))) (node (node (node (lf 106507) (lf 828753601236353050) (lf 106507) (lf 106507)) (lf 3288719399) (lf 66526963769369) (lf 7822194189957278826520)) (node (node (lf 14027071633) (lf 936857580050448454) (lf 14027071633) (lf 14027071633)) (lf 12953526455) (lf 1958095) (lf 837769593094619190)) (node (lf 120407194837147) (lf 14161633475) (lf 3260685) (lf 1103458883646619656)) (node (lf 8265006124671624741008) (lf 7449731147) (lf 981868290979348504) (lf 1103503967650562116)))) (node (node (node (node (lf 1204357) (lf 7674593206973476683784) (lf 1204357) (lf 1204357)) (lf 10846928735012479320070) (lf 12396644407632502259728) (lf 864790093830291508)) (node (node (lf 112710479093893) (lf 828759099599880230) (lf 112710479093893) (lf 112710479093893)) (lf 11879702701) (lf 15101321435) (lf 8265096191712208519192)) (node (lf 12147990681) (lf 4362592315) (lf 2007219) (lf 102262635036730)) (node (lf 87971467575436) (lf 44535120453701) (lf 3309863) (lf 1103512759985618956))) (node (node (node (lf 2483134469) (lf 8191210127429340741640) (lf 2483134469) (lf 2483134469)) (lf 1515657) (lf 14698569875) (lf 1008908580441292858)) (node (node (lf 1433739) (lf 7674728336952530599984) (lf 1433739) (lf 1433739)) (lf 12148170915) (lf 123710025113761) (lf 85769960865820)) (node (lf 84022336846697872777953286) (lf 864796144299262110) (lf 7986798647) (lf 105561170149440)) (node (lf 12819095707) (lf 13893214411) (lf 3260743) (lf 134701180977188))) (node (node (node (lf 581639) (lf 909828289194442764) (lf 581639) (lf 581639)) (lf 26941055082509) (lf 135254830104726) (lf 1008926172627337306)) (node (node (lf 5435957257) (lf 7674728344649111994430) (lf 5435957257) (lf 5435957257)) (lf 531458844581576726) (lf 531485236082262086) (lf 864790092555223092)) (node (lf 10805780631) (lf 1153027619828400288) (lf 3252619) (lf 1008918473428697164)) (node (lf 123705863954589) (lf 114912724033677) (lf 3342687) (lf 1103512762401538096))) (node (node (node (lf 1155211) (lf 8191210137324945391642) (lf 1155211) (lf 1155211)) (lf 7449468971) (lf 52232909840411) (lf 810731503863889944)) (node (node (lf 1812127763) (lf 999910174259609674) (lf 1812127763) (lf 1812127763)) (lf 864792845495992472) (lf 17248936145) (lf 864791192066850870)) (node (lf 120409073901723) (lf 46734412161093) (lf 3211535) (lf 1103472077786349576)) (node (lf 2885984291) (lf 14027448519) (lf 83570936971275) (lf 1103503967784779846))))) (node (node (node (node (node (lf 286725) (lf 828744803935240200) (lf 286725) (lf 286725)) (lf 12013887651) (lf 14966972615) (lf 954848892238331932)) (node (node (lf 42334217805837) (lf 891813892027105312) (lf 42334217805837) (lf 42334217805837)) (lf 16040468655) (lf 122610245066955) (lf 7084387477402337886232)) (node (lf 10403111059) (lf 32438948806682) (lf 140753461969072) (lf 954863183406465078)) (node (lf 8043618172539877081226) (lf 117111747289283) (lf 3162391) (lf 1103492968507588616))) (node (node (node (lf 1204363) (lf 792708307113869320) (lf 1204363) (lf 1204363)) (lf 819750800901554310) (lf 14027432081) (lf 837769595577647158)) (node (node (lf 7527046280383705464964) (lf 936849888703545382) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12953460909) (lf 1008928926708908190) (lf 83570937593880)) (node (lf 12147990661) (lf 4228309039) (lf 1859763) (lf 102262635266106)) (node (lf 2080595991) (lf 48933166964745) (lf 3178801) (lf 1103492969715548186))) (node (node (node (lf 13221568645) (lf 891787498916200456) (lf 13221568645) (lf 13221568645)) (lf 10994520702000933650442) (lf 5906276420) (lf 981890281211904064)) (node (node (lf 1433759) (lf 104465953390654) (lf 1433759) (lf 1433759)) (lf 12550824099) (lf 140752589668512) (lf 1008900880974020652)) (node (lf 10671562903) (lf 4362584112) (lf 2105589) (lf 116554944118856)) (node (lf 1318945) (lf 14698504387) (lf 3178833) (lf 1103489671985922086))) (node (node (node (lf 9739988966106397196292) (lf 828753600967917590) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 95119232770189) (lf 66526963769429) (lf 123154631426144)) (node (node (lf 10805715085) (lf 936853182003937342) (lf 10805715085) (lf 10805715085)) (lf 7010591510958326464662) (lf 15973761226) (lf 8265096207105371308084)) (node (lf 12416458905) (lf 13356277955) (lf 3227913) (lf 1008922872817385556)) (node (lf 123705863905425) (lf 114362968211596) (lf 3187075) (lf 16443179096)))) (node (node (node (node (lf 548875) (lf 693629115311538184) (lf 548875) (lf 548875)) (lf 55528894341157) (lf 1712209) (lf 85769960259595)) (node (node (lf 81000834017453136398098442) (lf 999900283084193824) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (lf 12819226791) (lf 122060489244826) (lf 8265006119719660945432)) (node (lf 10537345171) (lf 102816351084699) (lf 811091) (lf 100063612010550)) (node (lf 2147721242) (lf 116561454579844) (lf 3326235) (lf 1103466580496564236))) (node (node (node (lf 1597587) (lf 936849886690279432) (lf 1597587) (lf 1597587)) (lf 1368201) (lf 14698586323) (lf 1008906381418037302)) (node (node (lf 81605370723245044590002182) (lf 855775194571587622) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1450129) (lf 53332689952801) (lf 810733702887145500)) (node (lf 810733705035399300) (lf 106115691372719) (lf 2007221) (lf 105561169920064)) (node (lf 6375596055) (lf 48933703852041) (lf 3350935) (lf 1103473179177041956))) (node (node (node (lf 1351813) (lf 8781587002582412951560) (lf 1351813) (lf 1351813)) (lf 12550774955) (lf 14967005335) (lf 123151745351687)) (node (node (lf 1187857) (lf 107764488273988) (lf 1187857) (lf 1187857)) (lf 3557179428) (lf 1859779) (lf 954857687056285740)) (node (lf 6715326495144419672198) (lf 106115691323553) (lf 7919747134) (lf 123152013983816)) (node (lf 53330676293661) (lf 44535388921869) (lf 3342673) (lf 134702523826218))) (node (node (node (lf 10268844169) (lf 855766398478565398) (lf 10268844169) (lf 10268844169)) (lf 96768634421388) (lf 66526426865689) (lf 9329115238)) (node (node (lf 11879456905) (lf 891820484265033796) (lf 11879456905) (lf 11879456905)) (lf 9076653869361651826838) (lf 1957999) (lf 98964100382772)) (node (lf 50031738740763) (lf 13624729795) (lf 3178765) (lf 123153356193888)) (node (lf 8264866511433774596240) (lf 7449747535) (lf 837753102903230488) (lf 1103492972534120516)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7674566185375712411656) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11611185285) (lf 101553310987325458780586000) (lf 94567329103916)) (node (node (lf 112710479126669) (lf 891800693055733792) (lf 112710479126669) (lf 112710479126669)) (lf 11215908654132681342992) (lf 1826911) (lf 1008889885857742872)) (node (lf 14295474323) (lf 102816283967642) (lf 2023669) (lf 864793391090106426)) (node (lf 88521223397517) (lf 12027736546106405347334) (lf 3326241) (lf 1103492968776024076))) (node (node (node (lf 872488965) (lf 7305766411889671651336) (lf 872488965) (lf 872488965)) (lf 1351817) (lf 1728707) (lf 100064887242806)) (node (node (lf 1433745) (lf 101166478983210) (lf 1433745) (lf 1433745)) (lf 3959873587) (lf 53332622835744) (lf 954848890963263516)) (node (lf 954862087519223940) (lf 7084410014100092207262) (lf 8121147447) (lf 954868682172563520)) (node (lf 12819112095) (lf 12175202411205714526218) (lf 3162439) (lf 1103490771363348516))) (node (node (node (lf 73735) (lf 828753600296828940) (lf 73735) (lf 73735)) (lf 1417261) (lf 16577519767) (lf 981901276328181844)) (node (node (lf 5435957261) (lf 114361558040656) (lf 5435957261) (lf 5435957261)) (lf 1499191) (lf 55531914428452) (lf 94566053888044)) (node (lf 48929945346057) (lf 1153027620231119024) (lf 2105537) (lf 8265096220299510841420)) (node (lf 87046201075363972919820304) (lf 114912724082885) (lf 3162463) (lf 1103492971191943216))) (node (node (node (lf 221195) (lf 855785094605422618) (lf 221195) (lf 221195)) (lf 4228259887) (lf 66526426767385) (lf 8264916047727113371672)) (node (node (lf 14027202705) (lf 8191291226307494019142) (lf 14027202705) (lf 14027202705)) (lf 12416639129) (lf 1958063) (lf 837769594302578742)) (node (lf 102814874558611) (lf 15235375299) (lf 3293453) (lf 1103464381204840456)) (node (lf 8265006124671490523280) (lf 7449731143) (lf 1008889888743620632) (lf 1103512763743715396)))) (node (node (node (node (lf 1597573) (lf 747672310840082440) (lf 1597573) (lf 1597573)) (lf 10847144907794593103878) (lf 123709085573325) (lf 981883684142137396)) (node (node (lf 112711552835717) (lf 855785095410728998) (lf 112711552835717) (lf 112711552835717)) (lf 12953460909) (lf 123710025195727) (lf 954846691940007960)) (node (lf 14295474329) (lf 35738356211759) (lf 2023651) (lf 8265096210403906191418)) (node (lf 2214846491) (lf 48933166964805) (lf 3162411) (lf 134702523662358))) (node (node (node (lf 4630618117) (lf 7305793433487435923464) (lf 4630618117) (lf 4630618117)) (lf 828759099600830600) (lf 1744981) (lf 102262634921995)) (node (node (lf 1695883) (lf 882802289893998640) (lf 1695883) (lf 1695883)) (lf 12148170899) (lf 141302345490593) (lf 810742498980167724)) (node (lf 10256524826167014998022) (lf 864796144030826654) (lf 2023607) (lf 105561170165824)) (node (lf 14966579355) (lf 13758980291) (lf 3342663) (lf 1103503965503078436))) (node (node (node (lf 1122439) (lf 936849886958714892) (lf 1122439) (lf 1122439)) (lf 26391299309580) (lf 135254024700054) (lf 119854821228555)) (node (node (lf 3288604689) (lf 882809986475393086) (lf 3288604689) (lf 3288604689)) (lf 105015777091735) (lf 16040878283) (lf 954862082686779444)) (node (lf 10268893321) (lf 1597507) (lf 3318163) (lf 1008918474770874444)) (node (lf 106113677893777) (lf 114362968260804) (lf 3162479) (lf 134702926594110))) (node (node (node (lf 1269899) (lf 828753601639006240) (lf 1269899) (lf 1269899)) (lf 4228243495) (lf 51683154083914) (lf 6863008534118911098904)) (node (node (lf 1237139) (lf 1071967769371279434) (lf 1237139) (lf 1237139)) (lf 1531963) (lf 17248936113) (lf 954863182198407222)) (node (lf 120409073868947) (lf 55530505183301) (lf 3244303) (lf 1103478674856214536)) (node (lf 11476967587) (lf 14966989007) (lf 810733704162213916) (lf 134703731114058))))))
set_option maxRecDepth 524288 in
private def p15835 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1006200897a8b5b06842d6814094070ca41608310872307a41c84a01899a13524ffc21505a904e60808180826704e400e813293fb0a2c19f49fb885e112a4bdc36f07350e4626484c706ba25ec1ac4261841e09821c5c38b003e0e424fcc2b3059527de1e089cc93eb0aec18b49f38a7e0baa4f8c5550a9127be29f814905d527b6127831693d7078c1ac49e986320c4a4f3c3c10919279629f814908b9278e0bd848e8907126424149e18aae0ab41ae49df8aae15222bfc17b053b10d424741e1853a15fa0eec1e103ba03324eec24f09d1276e2968548860f093c18842b5856a0c1a242c42b0909276603d83f50bb5275e03e80e7019926e602680a490fb03d44dc410d821a21f24eac5710b7125e64bc806893a7010405249d1894610d424649038376041c0c044898912240a4e7c10b057606024e6c435093a12324e5c101036606540c049c981ae00fc1e9808c821b06040c2810d09192626268898886e30dcc1b8852a938f10b422549bd833626f24e2c2b905a9270e1f685da938301a44b6808a937f070c0a749bd82ba07b24bfc06112fd141628285489377034401b8066937312f40f949b7867a0cfc4dac2c1062d0cb619680cc92f70a140e2897a91ff071447f49b3826204e408182d4936312c420b49af86c20e5248ac4f5019923fe148891491fb23fc1fc88fc935b0f4c04549ab896207524d4c3fd0851269e2808548934b0ad418149a3856e0c124d0c0090729254e2ed895292e7176c4b94955822a084c019458d92aa16324cfc203043526762ae806a93371024484497581b60ebc4ba49998382166a4cbc1a701fa04fa4cac5c7082d264e48d813e93230c641a4498f86ce0e3a4c6c36d06d614aa4bbc1ab0bb525d61f7841892af0a4419f49558ac6161c09f45e986fa1102177c53f05d10b9e173852305dd01b602b806c8bcf06844ab45e581ba25da008c3ed0021050e13f81428bc706844aa40078342001a2f0c07512e901ae02b806a80cf015c033406980ae01a210ec05b0439023603a808c848701e4121417180ee05c2044c07501110ede03d83b6872b01741ca439980ba0e621cbc05d072d04fe02c813e828301640a043b580f60ed21dcc07b0771022e03a808a811f01d4047424780f2091a122c0790489174e2f285d28bb7179c2ed45df8bce177a2e0c5e70b8116be2d785e28bbb16bc2ee45cf8b5e173a2dac5af0b6917562f085d48b2b17842ca45b38bd216ca1e4c083079102a603e80a8814f01f4053422780c6089a12ac08104a9053e030814e814b01f405240a380fa028a225c52d08950b5629782d4920701fc481418380fe060a0c0c07f030124662978918840b018c102498b82b20752036c4b1075e01b24c4c4cf0065261e0ae81b50b3701842cd4985894e260e21a8492930301d406a825d007a02224bfc1b5019916060af845e843f016c10f407180be01c2057c581015d25f60da845c92f703dc1ff80cc92f316dc2b145c38b7216ee2f485c28507020414180cc8aff0aa4066457b815e15ec2bf85e70bca158c2dd806900120e524bbc3ab082d01b603685678ace07620a1c1a900ee03f416c814292eb00dc04649738b8e10622c2c585015d25c6057857b0bce158c035495580ae054c09f4911895e24424a5c55d0b95176e2bd80ae8b5715742d5459d81b2163602b806c800f054c06c8275000d04f602b8946802312bc20e400780ae04f42ed859d043a0044003894a827b015c2b5858d0279254602b81530281156e057895103b1005e00b80af12aa156a2d2c5db0b4925be0ff826a8b7f16bc2df457d8afa02ba488c0af083a24442bd496d8aba15ca4b5c31d068d24f6299893c8ac315842e745838b0602ba4b4c2b50599259e11a826e86b7078c1ad4965856e258e1928304928b02d405d894485bf01840e082df029d167e15a82ca8b13179c2cf45678b2615762f2856682870164057857f0aba16240a1491d808624722b8c5e90ae125264a482988b4317a42d0496181aa097414c4561815e15842c2495f8afe02ba4aec5e50b7504f603380050279256e2b885e90b5116b62d680ae92b317942c445ad8b1217942bf455f8abe16b22c3c5e70b0d253e02c894e92af016401c80d902a6251e03380af128e158a2dbc5e70b6d25562f4857c92a716440ea4951928e16420c2c07f0309253e07e894d815e15fc2ae8589027d166e07f814e8b17162c2f0859a929704f403385870bce158a0c3c07f020e061a4a4c0af0b4e251e2f3857a928b01240514943816a02dc1a049418a72153a49fc40f07bd0cee03f818686730cec0638338927b11c42a0493b8a26120249cc14905d924de29a8540926b14cc2a8493385260d1a498c0f503e524be29c8550925b080c019492b88561202494c53b0aa1249e0e88348924b073c1a4492387820f7a230c36f08c124860ae80ff025d247e05a80b9094d0e6e032839a923b017c076816500e1246e2f0858a92330aec16a49178372129a101c201040614aa48ac40b0199244e28f852508b9175e2f385d683ef03fc09841f183ee02d40f849118bce171a230c08308020f2222dc4610a42116a260c4c10a9112ee25d8548921f07b40f7890d8ab21522485c3fd121301941b3839a920f0ffc25349058a66150a481c10d030510ce21884330065240615b831b060508161028289044d) (q (ReplayFast.packedGroup 6 0x9602a80250a42155402f80650f0a1522290c05f0a421e2c4f845218a42017c12380c3018201841d188090b7a156425f8239102e20940aa85c3120a192c1a282f7067e20e22e1c5f10bf60d1449a45bd80be1e242a4452180ca017c4168831074620ba25dc25d1291009602a8247004a12ec032805f0f161e141cf8782804b006402a84bb048d006601280190a5a0e3a1a9c17b10ed04fe28682cc80ab008c4828662801b16f44ae891b12be003409f402389520d4c02a806500be008c4228785134d008e02a8023096d0a06292851f08bd008e1a985210a020a0401185af8a5a269a011c023003221e409a428186a6148427d85af050211c423286588503018c02f8851103e136c14045af80c2017c0e38169023e0bec49e860d039e192a290c05500c6017c3c4881d109a11c433684db109e0e6627c854886a70d4c1d38545073110562dd859887330d4c1d383a100aa009400c866d073210541c78a0f0a62153220ac8f109f623ca1ccc3a700c6136c3e689a711690d4e1a9847108ca11cc32c85fb024a283c310853f0bfe18ca1a9c05500ca23d43fd89a68503151433640b38742233202ac06500be0154059882d075e234a059c28107560ebc02a839902a2284406080b303ea0d4c4ed8065004a00641c788ee88230f04273439985020eac1d78055082210541cc85450bf50e6603280250032059c4778897071e019403188b300c221c406180c1141e14fc2f582fb05e30cfc471428180aa019402f828108e211cc25885fb02ce2052140c05500be019442340c58916129a02ac415082610441d183a51432155c27c8055018a0a04031805f103d0a0621a847b00be0a0424588510286212a140c0c301820194030805f10a6118c26d853f067e20f4318414386ca0e642e183b4818b105420883a3074a28642ab84f900aa0a7406080c300c6018402f880b103e2674407853f02860cfc41d4055818a0304031806100be01542538821101a214c14084db05e2204403b81a70b0a16bc27942f1818a0304253805f00c6208442984db00ca018450e883d05e2118c29f863085e3018c03085210a520bc43184a1d8046030419d80c300ca0184186833f0a7e118c29284e89433286402f839d074a0e8c4214a1b86ca0ed24a7c1a7129d2866012801913b60e3a2f5c05505b209fc2f585ac942f23244164a15854e0d72464c3a507562322509c5630b6e0e524eac9d5011528460328061074a21c40a98896933b0314060806500c226742534a0f80ca0184216845e933b10d422f480790620554403488f82a6223a41ec06100be203416c883c92c70c84494487b8ad216f41d28395001201a243bc2c1062521ce1b0839f0729087e140821e90c7112c09a4859882e26742e5465d80820394038440988120e6a32bc3690791192613c80d512bd160e02c81af0b050dde21b83770a550eee1dd89d08c8f137c2954645833a040419d4639804a00642aa84c9084a0e32317c42d0c5b14fc29542cf8a220b3a315c4cd09a518a629f84588c4f126423f461f814209aa30ec3210691145626685148c33020c03f84908c23083c167460b83d20d7226ec4cd09b91826277854e8c0b14b44ef460180fa0204153826a866f01f403f83368bff0acc1664495841e167a19bc1e3033905b6041807f02d90c16106859e82db10bc249410d8bfe043431383370c6e184415b830502da1984041807f086a125424b89288bff0cdc08683250c6d14de192831d0c510d6629b854286830adc0b68962821b02ec05e8341021a189c4c380270176053c0b0833706b2180409286050c1219742ff4609856e2164166861c8c0b25a430c46018176009c3018609130e053c0b08627066e1814300862b0c5205b4215818f0902073c24b84c70c5d181609d82b70a6e182c302831b05b9182e42c8645085618e443b84428c13261c01380bb029e0584313862d0c3e1822086c10d0c15187e42c86468c17261c01380bb029e0584313861f0c921554305464990b2155c2aa86488c3f1554317410d804e02ec0a7898702c2180c31383370c3e0494086862b0c5a10ac23384428c0f1264240410d8952180c03e807f021a195c192860910f6224c0c588628c07020c03f8982821b0c94086816d0c0e119c301410d8952020c05f80bb00fe21ec43984ad130a043230fc4a90106009c05d8627066e02fc00d807f026e10b42498a0f0c32187c2ff816d130a0c9424c810c941f25a419b48b7806e01a44b685e08cbb0adc16646578cae119c32e48798a5e152243bc64508ce192231cc4c7092e0c9449a4603810201fc43c88b70602231a19bc3370c06189e4c3861b80fa01fc0ce43378c360cdc2ab80bb017a0d0430d8337130e0d6230dc64110ee186c31382b3004e02ec0a7813b0a6e0bec31c82dc90ef009c05d82f9029d18e631c83210c4d18ee24c863a866f18e431380bb017a0cdc4c3885980fa21dc19088590316220a43bc07f064221da506c207041214aa1ccc3f506ca136c1cc4a0b82ae0502504c1bd061a06024ecc1b7019925e607988cf837203321dcc8cf0756235a123c061048d09f64bc8394848f019422d416f806e0f3c0454015809e04d2005c3f504fa035c1e7808b0ade16242e083b70772002c00a89d902de091a503c08105160332502c30b0671253602c894c83fb09cc0fe82590485) (ReplayFast.packedGroup 6 0x223e29483128697038c1a5486d90da223c41943b38766139a404c9dd049e288a1bbc3eb1011030606a80c086eb0dd41bb43918ab20e42006c05900192a261d5803b00d109f60a98809074a246c2f18013000a09f24a7c077129d2186430834a950f010c0384287850e25e2542c14b08be29b422e4a8382960bb2438c74510e12a06170852a946301fc04080bb017a26dc51849e181ca029a0f1c1e313c119fe18e867e94ff071419e4705891a124c4e881bf01991a96352870494fb014409a4a7b806605dc4744437886e0de251ac53f146929de0ce811514ed29e612c834694ef01fc0194a7580fe020418b471b81061c6a539c4a7018a29c60e283128c5b1d143164a6f892e0a7252dc11d03e905e60bc8a5a8c5b10d43164a61930a124251bc0b5146d196601f86588e3f06ec083814e8e370da401947198e321c6c235871e8e33119c38c472b86ea0f22352c6a508e21caa494c55112522982536c407073529ae18e834894d30ae4316417582ea123a395c6ff0e02119c38146f78dee1caa38cc4710e3121c629f887094cf13b427b825494cb045401946c58d8e119c3624a63857a0afc019474585861d1251cc6c90da61194367493981920e6a3a2c2c500651a4e1ff842880b7016c34984750e89016e23784670d2d015602d80548e571c5c19286fc8d3f1cac34f8a390ecd0f5620983d48e5b14fc49c47058e0a1c22373c6e70e5e1cdc232873a8dcf1b9c23584670e59298629c87109173231c45c8345111915ee02e857a8def0c8418e86f694bf0c741814a5d820621c2322c1dd019a02543224a5b887a123a196c32b06590a9604a82a504d5296652c846b08de19ca52cc6c508ee19d252bc45f137e116252ac17b0925294e05b80b5067d294636b820f0de1293e1e6880c949b291416a4a4b87060e043a14a4982d624ea2a1c2f50aae150a523c17b0afe12944fe4a45842608640194a4388ea1502519c53f146515be2e0856e9483125c2a84a3f83a21872240c50b090104fe09f8550947b11941c082469477012409a4a3988e61d2a51bc0c9085124fe1d9893e896b11a425a4a35886e14aa25ac1d1096927f618b89fd062528ce17b8938901f07441a545e988ca17a2395c72b0d3d1cce233846b08de1a5a395c46908da1d42382c70d08ca1c0a373c7050e651b7e36f86e30dda119437446df8dce203c23886de8dcf1b8423586e68e0b11c439546a58e0a11ac380469f8d4a1a64232869e946301fc01088e8945f28b418848e986260c540408a2c912b01fc04083148c3702c405d81f50c35224644888e909622252448c4ad09562242475c89311ce12bc4754a2d858e0b2401944e1862213842954a2b88ee1502514c9050ed5289e4828766944b0c6443b486184ba0b421f3c4990aa10e26160886102020c5a04ec09d07120f9a511c52706212886160862e943f10bc2258a1d86d22866028838c93d305ac4f44a1586420d1a508c33f0621283e27782930a0d274e2328381088126f6029838e935b0e0c22048f381ce028a430c2c1062e23cc0c14087810e218235bc9050d6d24ce18c89328a870ab41ab453d8a7a150a4cec20f13f1262e0bd85490a36123a025c04b014925ce151826892ab03ac05243fb87f6101428348fb887a05fc24748119022111247bc3210aa123ce1608335062114ce29985390ee5064603b80750321235e08b80329183032419f42e785ea0b9a32ac0070ca922d60de833c916700bc00f8134912f10dc019487d8a760c842a7487b839e064a175c33505d521c621c852a90b308dc07c46278856189a429c49912512146071897287730ee441846078856181a425c04f04dd20f618e872690430a9c2f545ad80b216b240fc46508ce1d4a40bc101026d20560d981f285430a8413744438886204628982cc901f119423386e2901b037442c480b84322552036c0dd00d9202606e887a8c9301d4324466d86fe18aa331c0d91315030601e80c08c5f14b4317465981ae26b2008c0e100210ed61f483b4818b06fc062464b837e0a5a31cc557142918ce0dc887c8bc303442f04489837e1222318c17b091e14a418b462180ee01e415a460d88160a34066457b8af6000c007827c8bf7003c1ca458b8a7e114c17641418b1605022f8c0e513a504e60df81388a8314cc2a045eb8aae141a1dac363079a0ed22e1c1b501ce26f2062c403018916f626783bf09cd0dde00f836906ee0ae443145b3849e09a229ac04d014514861d483d3007e035c1f5836110e616e44ae85b30b960e142348416802f01dc07e81a7002d106e4ae83948763011c03842f18a6a150a10fc4db043d0a5e2458182839306840e44247885611020e4c0df1299030e0e482968183097404640658ac2106a030c5850bba126a02fc1cf0971001e0038497048d015606d82750bb625342b1800500cd00961d288d680330ebc4684007804a001c00c80548047083c168401987420e9c4f880190fe5001e02a80250aaa01940038023075e1fe42a4402380ca1fec2a44007804a0184032852110e2015402f84bd112e054c06c88d300460ec4477803b00ce01840328871097a225c0d0815301b2018c45980c3018215a42ca81d9068608e44608007068a0b5c17843b18a42103c1bd83b08a4300941d6805500be12f431c80650fda269a02fc06511f61ff41d789a711ed))) (q (q (ReplayFast.packedGroup 6 0xd841c2465382d626aa1e4c3eb07290bc623d83c8800f001c32982f10ca90c6e18d8a7912012a36050826e90d72a344354ae784a60c5a551c24f13da0c5429382c1038a255c4ee428d89ce13b41468aa295b710842138ad0946b0f3c2f0472b8eda12643b74487890e100c395433d817627d419e4871946a21c2567c43d087600ca50bc3ef0839163619f840513b90b660ab858c843b093c1354141835a0b640a0821c8c1b0204306497780ee25da489c1bd06162b3a363ca171225119e23584670d8d21461f7885095630ce451689fc95031d145404aad80f209cc4af453587c614d41ef4aab8a720f9a549c319124929ce0a482f713e5256e060895b12c129ae1b38a6c94d310b4557811306ce112a518c745006613443174a1b849613aa50bca6d050127ae230872b08bd085e029898e8423084410b803293570c6c4d1427f839e29aa13dc27f04f6226a091c4650e49044e0898123006516fe0cf85be843b09fc10e400d81c200324a8c1a112a1264e070899292ff01e4558493f87de2a4a49ac3f1143524b61e683b692530fac4bf484581a226aa144c0371555018e0318288805700ac42248ef833627aa476c19515b506ee2168aac830f06ec0c343758a7e0dd2468c40314e5211e49a8928802f016400b406d82b201b2422c01b146121062978a68907f013c49645bf81a616fa044c25b01111a76026836907b60e3225dc0d50975143e287869d074e0e8c1cf88408a1f143c41f83ad0752211241fc8ed075e20fa287c84711dd12ce50b88d088ff12cc49f847e8883110428784d295cb04ec22e48f58a5a27c2423c84711e90a9e2ab82a6851f0a3c102831090d321a4414470585de053a0bac705078a033425281748417094c105415390fe219c0a98818851f0a3c1134ae3886a279a304c4cb0a1218242744ad995b2149433b435d931213b2155c2ab06b909f61f5827c95c306840ea44ff89fe152256fc00f07d6284a4a3c0490339225e02b8275128d088e111872c888b0e0c22242e7820a225a115c22b05cd2b76080818292ab01244aa4adb820206cc0c149eb81ce029602480a485d7134456c426d849e09b20a2c14505820baa48ac4f71229233e017801f025d21960418403119d0d5e2ac89ea854f0a9c1ab48478d3a0eac42345a78b4e0a62403c80710c90d362ab8878867f093c27642e185c20d3419f4ad9878213b2051c3df07ca03ac05149d987da06c42ed46878522276233fc67f06420c9434349c381c2270a009c03b07561a7a007c3a50d3d00361f581a102aa0e8c006800f002500360aa83a30342003210ec2d9043921360d2884c959311ec24d49af81b20564034400d801a0e524bfc39d135d244606e897091e303cc4bf43b787d20d8c1db422b84560d52426c3ed1221210e0d182770bb51cce03c827b12bd1a7e06e806a872f0fdc1cb469d8d3a210c1d288f08d3b0e741d0884c80b71a7c02d873308ee11c434e483d85462b2237dc83d0e791bd637d8321063a1bd2432c88d1026055c4324ad785e21a8a237c6f9064a1c4a234c46f08d1264e1f584b10746107245bc0d1116d25360248136805300a413641a7834e264a4a5c0dd075e10744a5806880272534006801307292b5618b81bd062119fe33f868095a70a8c10685b28de70c7419086f295a3129c53080cc959f042c0c04a7781e22a1a4f2c49713c929d653a8527159900a600d8029159d00860b6802100fa00ac013801b005204c453b8134959f0a8c10d4a61817e02ec041807f14c1220e03e808104d521a6441815310d126d6040807f13692b36041808109d916fe0c581d48b0b16fc2c249f5810201fc4fa49078926241c246426584ca0a1418b81bd019923a6019817f11d12b2e12785b304da03a40524ac9842a09a2563c52d0fa6263c3ea4ac592da1782374c6e907061b92561c18913a91eee3dd85030f612b0648286e89407093c501467b85e219ea3f8c3ad075e1fc255fc09904dd16c62db85b093ab035c54883cf13a92a2606e8a88957b0f3c40644a18942131a3f6cabd0fda1f841d3823d0f052af61cf83ad0fc608f43c24abb852213a255cc52f0a5a1b7c51c820f103f1da440f876e8e9f11ac55c47478e9e207c3a34ab988e21d924bec52d131d138628b851b037225f2244c30f0912138255bc4930272123255ac24d062d22fe1d588be90e321c4019428788160a1a538c1bf14e12ace21a872a83af12bc0eb4ab180ae036c13980ae955f10b44f0c53f0292117a020c04113c1279621689e4955b01442254303864a0adc18149c585e6271238ac42507bd1bee38a83250df52aae068806a8b0b068c070858495531264240854c954f19ac30b820f0c492a9601c8068900f201c0ac815310d5022601b80889547283412a4aa18806122c32b4a9f8806195a54ec47b03052a6e2b485d508f126ae01b8068920f06fc0c041c38386241a475c0e11355224644888ea93630e8c4d84a9987f20fbc2594a978cba08fa33bc3c1092519d6088803288eb100c1e4446f88de19dc233867488d31b3c36984690cf111be23a846f0d9910e621c845e952b014c38d4a9381c610624b8c05712e121ce1f588728513020414480cc95230fc41b2839493830eb41e889c08413095410484e6895b12b40d28662951f041c325435186a21522546c8a905b2231a545c2570111) (ReplayFast.packedGroup 6 0x17bc19285f48153287c2174025804a085450b40878736102420080cb041100960818219004a021c02d8213069a07c40548033020203e4558893915b503e611b8807046608a434040a9805e04c2043c52f03ee14a429185270576291415f836f051900960818237020608641098a150866009410c80a9099e021c1e389db019313e427340a9870e2902043c34d005e0aec259894514e214bc267852b0a62084c147846303e228dc054836f06ce201c04381f1100e08cc07c80c906320ee423883e70d4103262d581f1100e1a04064889081f30f8434d866d0d4503260f8883301f20d1406440f98ab6204a064c68d09321a3a054c02f096629c4231845a804b040c1098219142a133c1a681f1053a03241e18025077e02a410984cf07860dbc1df834d053a00bc10c843306f202dc157825501f213ec40d43798672201c33f83788787299c2734379899e0de433883c308510326267802f029e031c05a80c904aa208c2768401085200942874681917221ac34044b3830627f2231c71f13320c4a081c2d5020614a429184630d22295a231c2d512320af450a88270a4e148c294834d0a5e0a341e183bf0a5e0b5429485270a462464146846102060a7423180b50965118e0a784a708c512ce16a82bd0a5e14a4293852312320a3401284b3085202ca413c3c7085d209656688708ebb100c275460d899e14aa1f0c3e10c1a1d723abc37f07021d5a1a0c6bb0eda1c9c1a0870e8247048c3904823877e13b2348c9b3003e29b41cd869108b91a5601d89c2810f021c34a84990d2d16ae2d58823075a0ebc45e4823904a0ea441145ab8b56209a338c85f0ce20e841d588e090bf237441a83a511b51d061e6874090732964367846d0cf11a46064859a8ce700bc1c74671906e0e7441c402581060da450a401980320092043c6730d22021c338481d903a2062418c083077e2932417c8a902ae219a068c91112e2034442f4699920a1a62012c8d3004a20c240ec8a3074a229a40dc4e909d6020c4c445ab917e230a2adca391115034e069855a85370a6c40e83a310350a6e1d383af1161019e06d829b0b56019a416c02f003e04c2415c0d903b112ce09680708557156415540b3896620ac059882e8033006441783a3105900661d38018906723641d78832905723241ce882a94730eac44241f785aa013c0fb41dd83ba251a014c08100fa00a41354a2f862e2b5456e4a178546285a102c205047d285e134826f040a2a5a4e0c0d113811b3615d8a7888ff27d423f424d8c320932224c0e3142d0226068808884fb038436641d781c2075a0dec0d904f904162248104830b06f40c24489861a12222d3c0d70b4d0dd60178374912f036c44b41a781fa069a428c27910a1099603e8264938300fc4e04175886a05d24e1c3a515bd08ae17a822a9087037c42149b1834a270a474c89511d11b361f589b083af06940eb446788ce28e2362c895145d119e362846708e21b32508cad514212be61ac86a4897701d425d433d817a0cf2526c2f9148a19d40168a4c94f30be453c42fb853e0bea4abc1bd12ad2bde0be8af5092214a45384af582fa124a0a3c14715e729c422d480b90162bca15fc529057e295a579c2d5024e291256dc1c50382116a025c04b04d129f604c83e2820b041453e4a858a7e2a12498ca371261012e025826a95a3109c21080cc83e702e406481f28c3f0a8c2d945438546093c30f43298652150a231c42d08c5082610484ea885f10bc55b4a8d809209ba537c333066a033250ac12d1429108e21180cc948f1d14541812e942b04640194a0f90fa283c50a42ab83d60aaa520c3bf0145182e1e3833e85f70bec305461d839a187223fc2bb024e27b40bb847e92cb0aec52348538a5e27c2329c29d120a1c0c1a685ff0dc50c161828a8c864b0c94429429d920a25943a8872f0e3a1c0c192853b07ce15443a684970ca60a724b2c9050aaa1cbc38e8703064a232e29d8349038e232a46ac555084a1322466c497027d232e52084c686b715641ad485d8dc617fc381460b8ab2182a42dc96502d629bc2a8460d8c1a21741e783cd10b5217646583d310b9183642f88d507a22332003c0070c192b3e0038ace90e3001c4384a69800e29a2518c007146120fe003883e8423001c1084113800e044a540c00715012ac60038ab082eb001c0ba435d800e0d72432c00710c90b9e00382e6922b001c48a4a95800e2a52343c0070d0d0996003826491d3001c4744a7b800e2b42517c007145d19d60038674850f001c1434a63800e29ea38dc0070e3518b6003862c865b001c19648d7800e235a522c00714c51d1600387448c8b001c3224a2d800e2912503c00714590a0e003828292f3001c4bc49d7800e281a1c8c0070721078600381e09247001c4eb41dd800e0772405c007101523fe00388fe819b001c0664033800e00ca219c00708651c5615d82f913fd11fe4c489dc848f091c1bd847e8cef001c33b817d13ce0f0438a8923084e2b6c48a825109d52bc6003867702fe279c1e0830d06ba13ac47f84270127024c1f14a23849e288c19f4aef89ca0c5a576c74b14961d4a575c9890a552ba616482bb025d2626003898894f30444526c0071499278e04a821c849b001c31889e3049a2b3a0d9c1b3032a07b2532c3870895061618681849357001c0938a648cab)) (q (ReplayFast.packedGroup 6 0x88e1618222852314141f1428f8b621952065c09d01960a361c383bf07bd0a0626884e884eb0efc01941e783ce1fea0f8c2a50659032e13a8a6280fb093c2d9826d042a01f404f8a070d8a032c0f842218562083411041bf8782298421a83bb1306279c0df828107c6026453d891514350a0627e8a1b15a109d612986c484cb0f042a4851b0a3212342498411037e13dc48a8ad114f908ce2e08994844f0f0419f8a230a4a2bc20f5c60110420a9c31c84f503d61a1a110c307126616ca10cc31907cd08562678822842710c4532420b8042267a102c0e1109907c6074826483cf0e843f941cb8b0a0e520e0c4ef0765069e1608a7282cb06ec21688cf150a04ba096c25311ad048e56289ba8243100420484ea823b149427341198ede1aec0e7873c82231d9c1c1875e821b093c51740af852202ba081c13115d9025e01982e701fe1172012cacb009209b2007c039001d008604b8021004a040c10c821305720d34297853f104a0bb417484cf02960cf451641038452025a062c91509d102be45a8a7f091d028e01983c706b9025e4e28020810f0d8434a402585e600864298021069a025c17c8087004a20f4120834d012e028c05787250e1a240439d40af869a008417c8097004a20f412080a3015e150408180c512021a0a081c09700420be41a68689018b11dc14e40af8e260c0c37c40a38042025c0518025107a09041a682f9018a02bc08689010d0a11cc14e40af821a249c0578684818b1bf4181871681470d3404b854508e20a72012c021069a025c17c8025010f021c379846e810f1bdc521867e804b009401082f9018a0084051834d012e0be404387250e1a1cec3b7877103821b4a043c103010e0434057c2b70a760d242a7834703a2074c0e58a9904f217f42fc80af05ba069c4d1410d924e1a2a081c6fd0e2e14ec1f3885b0e710316095805a810f1bf434289270e1900961a680970672008417c80a30dee021c14e852f018a009402d89db09f208b411e89a703ce0a6c26d88e1075e20da012c34d012e0a7405186f7010e0092062c1210d51028e1a6809700420a7417c80a308e211dc56b40a3812e021c1a68103004b0d3404b8339004214bc11e89a70049025e062812b0a5e27c401082f900b615140628097069a0464277811102ca1dcc0518940812f04341a682bb09ee2844271802105f214bc08e89f50a9213f41ef83e31336025c57989148233031429789f1069a259401082f9057604744fa8127022a262410284e6821b16f409140c5821a0d3401082f90a5e27c415d811d13ea031408c812d1036262412984e7142a0dbc38d81f0818b047441686c709ce100422d8a71018a27f2102c8d10802116a0fbc24114bd070618d8a0082470aec4fa8021069a0b4c093811513562624105825304422842090c73f0d7a1874388411d8e3e27f40e0831281471cf4190870e810f100404380310145031e48e80c68043214c01040c794ee1322010c0c7057600844fa880b023a118c267810d09ce0484468836f08b504860bd843b078e124a065c0cb1181044639b887d0e11031e010834d024604341a680210242007c01780310b7a028c40d83c704aa02dc06380a706760442091c80b023a186a090c215023a285a088ca5b0339043629783988147133c1e140218042043438a8205024627d4366811106ce048405141478e8e1d3c40f4111840a04344fa80210d9a00bc15d834d028e04420f3c1e707460ebc42441e7909e0e9c47c406f80de079c0b44147939a051c2594111821a27d401081210d9a0814092834d03ee147c298843706f6089c0af845b092e044435288f70dcd044648284470221089e1a680210242043438a89f50d9a048c0fb803105ce081401782bb028e12cc246845502d223cc31983e2840b048c0108121106107de4fa803105ce0aec297860c83e300bc140845b086e29c432589fc8247214c08689f500421b3415d812507160d3448c820d0a5e08dc0f881f707260dcc20083710a62115c0b4893109ce13bc27c820507721a94232846b0ede1d5c0914205840a1da449e8764840b137439a8a0f0e0d07de0f8838b134e143a0f8c1f703e21a943a3835914021d520fbc7490e9614f437f41f18a8a1d4c0b2ca4b088d048e26c854f06421cf2088c73712c61c22086c853021a00841a68111053a07c441e8241042a0a8c090812513fe0af4158834d0672054429788310496089c11f89a702ca057c0fb86e714be1c6409141f79176239c4728893115e21ac43780e304ea01ec1f485ac83e30d3448286f6826308cc09887688223043410a82a3107a09bc2f88204821b214c48281110432084c010810d10620f0c29284cf0cea2adc31b86670c820c94330410d920a0d3437b810d02220864109820d067200840f8838b069a0a74109852f078610044d382370ce107c626584cf09aa19ac33a411185aa0af429385230a52008408681f7022104c61be83810ec104461a686f7053a04840888339078604c40f884610e360d0411988db11be0e9c2c0883484670dfc1c0875883ef2be42a241f1920e020c1e38a4c826314bc418828c821b04940104103926e1bd207ccacd122a206a010c85300410096473883b074a238a010c34d03e2009405889f5067a2a1c010810d017e02ec0f884a701f221a443685370c7618f207cc5ed0bee) (ReplayFast.packedGroup 6 0xf2c1e984e309be228444d83690cae09cc06a85a30b4216942ae857d0b06211400781ab10ce05440298875020e0af206ac25b04e6017412181fd03f2226454a82bb01aa06ac0d78875020e219a101c07500ba022445383ed05ce033c0d282031362257c2e380f7082e20641e583cf07a6229445080470555080e0468089114e0fb41738203103203bc44e827311360b942e5895d09c62a4445242e585ce022445380cf082e0f3c102c4e31149080e0d28089114e0fb417380cf017203dc2e585d9082e0f2c1e783d3114a2284564865681ef00dc173855d05d90236456808d113a03bc079887f00ba0b9c04488a701ee00442e584f105ce25741cb40f7903200dc43f80750112229c17389b10ac60bb2046c07500ba022445383ed05ce033c05c80b50f8a09e422482050b9617242e3887f0aba15c42ed89d912ee03b400781af113e21d440c82e910ce00dc42288a5020e02340a883cb07a6053c45082e51566080c54a40098006228c4558009114a039440c8089114e22ac17382f301ee2282179c3ed0076293a07bc8a506ca039c43f81a501d2227402e8089114e0fb417380cf01ee226c20d8aac81ef013445280e50112229c07b800f030b099c0ff400f9032003c44c40f786ca022445383ed05ce284a004c0e710fe0694074889d00ba022445383ed05ce033c004856d0aba173c556844901ed0026073887f034a03a444e805d0112229c1f682e7019e061422488ad09c6226c556800912ba0bca004c0e710fe039440c82e700120bb2179c2e70112229c1f68394830b039c43f805d0112229c1f682e70b96171c4ae82f50bf626c2001c8ab0006061445282f310ae0bd607482f485e722ac0018185114a0bcc40c80ef05eb227413c827301ef03dc45642f38112229c1f682e700d6172c15dc55d0511061604488a707da0b9c15d85cb0b9215742dd8571030a227407480f301de215c43f8819006e0bb64d788a8830b0224453827704f209cc44f889b05da215c0c282ef114106161da865908f611f40c4818510e90bbe05c890885db039440c88ad0112229c4cd801311410aee1738089114e033c20b83cf079a215c45080e9113a09e417640038112229c45583ed00c2215c07280e700d6206443f8089114e0b9c06780c300ae172c2e3855d1362000c034406b85ce022445380cf0839018604488a711560fb417380cf00ea01ac4338059035e0182035c089114e22ac1f682e7019e02e405b80b1057621fc07688f11032227401b806b101a15b41e985cf11421124176c99b11590ba640c80370112229c1f682e715790aee45581a500ea022445383ed05ce033c17480618bb601842e3847b082e0f2c1e782ba85d3071c1738089098a193a173c089114e02e445483a90746228448488a285bb040445242bb88c22292155c36907190a5e4cd88a2830f114c45141018312062c43a8101052d022604484fb115903de271889a8187056445440899152030c45080f7113a09e4078881900ae03ac42b803700ea03d443f80cf075a26bc2b1808911560fe40d285da811303dc07880eb10ae03d443f80c31142206401b83ad135e15740ac8057113a02e404488750316067c4e08649114a0fdc4bd88a2811315942b885630186228407b889d04f203c440c805701d6215c01b807501ea21fc06782ab1086176c44f81a110ce041c04683d1114a122c547818703120224186889a811b0234045825b0312282444d42ab87ee0fd445184011149030e07b889d04f203c440c805701d6215c01b807501ea21fc06787c51216228c1fb88a9074e26bc2b185650ad616dc2ed85710abe06940cf81a1115621d443382ab1132260412e80c28557041c0588455089e0e541af883e8457166c0a94209882a24d208ac17b049e04520c9c74505dd03e60b58876804b00940c982ab04561ca407c820900f903e611587290326009407c866f049e089c1c44025832603e41158729004a0826106802105a21bc20c9c02105ba1bc2093c1cd10c2064a08acaa30c6103e610480f90dae008c3b940f984561ca433780f90de208ac394866f0c3e026c10689f90e2103e6127852f0576049c08a847f15aa262407c84ff13c50936466824c85bb1dcc52882d08483167c1068347134a0a4c120826885b725ac1498304855b092413540a382fe028a0e0c4990c4e07042a642ab80421bc415585ff0e210aae1948729045700844b486f08413008437841eb892e0fcc47e41e9891611d20b2c56f011504ce156816502660cc419782f503d207ac155842283d30bd40b2832902660cc41978559055608220b2c1650042006c0138337025d0596010832905f605944828641154e167c312416585ea0e42099c2f503d200841ab8165026507a617a814903d208ac0b442d583be0332169c1c513ad0afe29d82da857b18b40a742b78a56080c0858a94843703fc4c6883e809f013c0ffc1ff0042086a0fbc51103ee182206ac0d515590abe1f483cd0bc9036601d80691512036444042a7803a19ca152c8cf148d0a7629f829c84db2b441f142478856091a086c28d14610316267860b0219026e16082a3043a0c1c4f6824f012a0cd406284cf02ee2624108809b04d90a761628a828413033448a83fb04110596010816483c702e41de841f0a6905960f1816484cb04a446b41bf837e099214dc2c1060d)))) (q (q (ReplayFast.packedGroup 6 0x1d41f682e7019e16442cb85cf082e152c1e788ad114a138c13d80610bb60174451406b8112229c00288ab07da000c06780b501d2039c44e887f095e06940078047113e0d140eb85910bae126a023c109034a0b8c0a7849b02a217742cb81d4801f022445380051156039c43f84af01ca033c433815315c2164c2ae8046800b000c04488a7001e2284035806d10322a242b185690ada16dc2c385c10b2a173c49488a308a622a44338005132e227c43a81ad0216021c43f88ed08f6122c1da88a4810f12c433182af0312192c452406d80d6003c450800305ce022445380cf016a03bc07280ed00da227442b887f114601d41e984531152219c2588059034221444568043010e15cc2ba89590ba616544cb847915c221d421f8189139e205a043c0030a46022445387c50cb227240c4818b04b621d444d8489027101ae03580ed10fe01b4451845311520554433406d801e22840728857007e022445383d3125216e42dd8571035d01ae00788a10112229c40c806b010e228a035c453105d003e04488a7001e0fbc1f582971159011e40c82e70b39003e454800f0006011c40c806b02b220bc43f82e3130d011e00185230a5202c4023806d08be0d9c5038745128501b600185230a520b8c084845302be295a035c00f00060b9c04488a7103201ac43f84b100da219c171810908a6228c02883770b2a175423c843f015a067c43a830b128502b64758189004204da036c06b10fe0b9c002891b001315a42ce400580d621fc0d0800305ce022445380cf12a2178c4cb82d7000a21d45028343001101ae00182e7017202d405b892310ae21142b1858700d6219c4cb887512260c2c0ef88b480d7000c1718109137e0794529400f8006149c291852905ce022445380b9016e02c43e2889f00d6215c036887f01da25e440c889d04ee02b40d481ad10ea219c22988a3015e21142b185b707922a441af88a503d20adc1e5800e815f054438f82c1139502b640c803700ea0b9c067897080db227c0e3806d103203bc0238355115201b440c80ef113a0d1413b81a300d6215c03a800305ce022445380b5016212c4056815102aa219c229859b11461d1402e835f039502b603a864301a501b60d1806b10ae01d400182e70112229c0678057006e22a42588159001226bc2b185690b0e176c2ca827b063e16fc3318a0b10ea0624433830f120501ae04488a701ca03a40738819113a21fc1a281a300da22a2004c4b102b2159c4d740038112229c00180090f8a0fbc1f583e9115a228c452844d08a2191a004c00910ae22a407e881901ce21fc0ac8089114e12c44a5806b1142002442b80e710fe03f440c80030112229c05887c5000a00e444c80ad114606f44338455089e086a056c00910ae039c43f80fd103222a400182e7019e114c43381a105b101ae45480fd1032002442b80e710fe056404488a7096203a444e800305ce041c06c85690ada16542e7806b015a20ac1a18345113e162c529400981fa206445480030112229c00488a1015e20bc2908186815f002445080af016202e400180b7020221fc4bc889d01fa206445482e70112229c42288b70ac615b412d85c10b9e226c4ba88ad09c624b44524009815e02c405c8003016e040443f8979113a03f440c82e702e2002445b4171815e02c405c8003016e040443f897901fa206404488a70f8a20bc07f845508a6113c4c6883f001e228a057c0b10172000c05b810110fe25e444e80fd103201d402b849705ce022445380cf07960f3c1e988a511420da454f81e910ea02bc45683ef04f205c442285630bbe176c27981a9125d05c607e881901621f140a8882f00a205c407f8988815f0f2c0018089114e0f3c45283d311420da40f48875153e121c05880b9016e040443f8979113a138c44d827304b602bc12285890b4d05c605a80b100a203fc15e40af8f8a0bfc180889f06a202ba080c0fd103200dc454800305ce022445384b1135e05642b285690ada15c42ca85cf0b7e21d408088a102e20f2c1e781f882e30b9c04488a7019e02d4045841707d20b72080c0fd103222a401b82e7135e15b42e785650ae2022445384b1000602d432c82af05b903f6454800305ce022445380cf016a0394076885710fe12c40b888a107a603f40c4818b10ea040456e88a508f60fa411983b481fb039442b8089114e05c445083d301fa228c45480ed10fe12c400182e7019e19642ba85790b2a173c20b80ad11d60554229886682e303f417788a281fb039442b80ed10fe22a40018089114e02c43e281fd1142011c10183cb079e22941b48487153e07a423d88750316067c121817101f603f4575845510cd090e2c785cf1325080e04488a707d603b443f88a900060b9c13e85cb0b9225742dd8571134206be072885701da21fc06780b5011606bc0c4818b08f607fe56e887483fb03b443f80e510ae022445383d304fa172c4ae8872801f227444c800f12da03020fccaa1114906be06780b5011624d416e410781ca206445182e7019e00ec03485630112229c2db89288007022445388ab0006035625588a88013095c12e825b1132226c02981fe800722ac00188a30012215c101887f01da023417488a4811b03b440c8037011a022445383ed05ce2034079889d01da206403a805d0112229c1f682e7019e02e405a80b10f8a) (q (ReplayFast.packedGroup 6 0x228c0048867000210fc00188a113f62a242b18587002612c4022401380062a6c544400d8022229c454800b11460024433800100b2247443f80e1096206843288013114200341b782130e822292009c011114e22a400588a30012219c000891d10fe12c432881a101c201641b3800d8476102444e88ad08920fbc13c85608003016400083a9075e228440c82370476266c543891d11322274456811f10fe038c1f782790962068425d885713720f2c1ed806500f62292004c8a90022229c0008009075e20640af8a86801322a400888a70016228c22988ab0956000c34b815f103222a400888a7075e002c451843f0006114c45584ab0d2e11e40ae85d5001221fa005c8a90022229c21f800300020e8c216800d01fe00fc25884ab10fe22ac48e81b9002605744c384551032215c2f981ef006a00dc00581890252228400f88a50e8a006a006c03d085a22a400888a707460e4c000886708be14fc0238819123a010c038887f024a12c400686e10e020c9c15982be808f000c1bb81bd1236011643f899711da21d201ec8a90022229c1d183eb0726000c000816d007a219c22d84a509460334138800d10fe247440c80dd0af6253c0d68875113e065409c832b102900f64fd805102da22a400888a7000200fc25884ab10fe22ac48e81b9002605744c384a310ae07d401e80cd065e064a01fc8a90022229c1d1843f00061a5c23c815f0baa0ddc40c4035925200fc1e9828e80231f144d3400f84ba048a005c3a706ca0fc45098844800700040a8801110fe003c40c88a9105e06d400181f50c0a016a001c01110fe000c45387c50981000e00181510cba002a009c0490336170c1a6892080172064001801110fe00043e281510336243c0da882e8007002c00188a102a2000441783b11031002e008887f036a05442cd829d002221fc0da80130006228442b815100021f1402883b1007a00d403f8081010621d444d88a5001606240f6812f069e0ae4382400b903200dc06b840f02de002c2b988ad12ba266c451881d152100f640c803700a2103c1b5836d06d20d9c42088a5114620745618920806b014414e853f036a00cc0c98285069e00840d98105141a26da00fc7c506ea0d9c45289d51145006e04180510f8a2baa009c0031142054400083b100062284009802110ae035c008887f02a21f1440c823f006e1a7c02985650ae220bc4c38921020a14fc0c48a8b0415004e0a88001076220641d788a88007215c06b815100020f4c001839d0756228c40c823700e208ec44c801f113a097406084090aee22b42af82790531000e42b83d3007e00f402280030026020c4528363070a008421f80270036054409a401390320f4c06b801110fe00d4009856d0b9e1062001c03d1032215c2da8002808b00f440c889d10ae0aec1e985730b8a172c2f0893f04b622b444d84e3076e229201ec857007a007c022889907a608ec44e80c10ae615e44ae85cf127e22b42048929114500f60a8800100e100d61f783ed115a0a1c455401181862064007c15100022a1a002c0210269000e2b68288800302c405a80030a46015c000885701ca003c0c4800502a208ac15c804905490016000885701ca206400288ab00ae21fc04488a705ce16742b685cf0021003e000885701d222740728819000a22ac02b887f034a022445383ed05ce033c01e85930b2a15744bf889b001e2a940348899006a0612007c0030002215c072881901d2227404488a7000a22ac1f6805710fe069401e859512fe226c103800f021202d405b815104560b0415c804904aa0254097403d8002215c00780e9113a039400288ab00ae21fc0d28089114e12bc00180cf016a075c0ea834502a2227c171822a80030014455805710fe022445384af07da0b9c067807500ba105c2e485c70b9a15c42ca804703ae022c000803d006e26c444c88190462227414a808e808f015c43f8047016a06240c581fe80bb022445383d31142011c04488a701720f2c1e786571149015e0238005115623b443a81ab0006015c10080b5016e02e4491885700ea03b440c803701e6227404488a7000a22ac1f682e7051203442b2827704f209cc2b8889f115a226c184825509c6095c51a88a480af02d405b80b91246215c03a80ed103200dc079889d0112229c00288ab07da0b9c44c828901a209742b2827904e615c4456889b146a0812023c005000614a423d848f008e062404488a7000a22ac1f68003016a042c4898181113e0c3c16081b11136015c42b80e501d2039c40c889d10fe25fc25783450b2a20ac0a8822a80af000c02381891226227c08580b503020c3c44d8005115606c404488a707da033c02e889d01e603bc43f881900ae03dc399405d8006011c0c4810b016a0604187889b00f2244c44f827b000a22ac0d88089114e033c030881901da21fc257805d068a07640a8804315d1018604488a7000a22ac1f682e7006e2442023c089114e001445580d5008e21fc076806b10ae0014455806d0156018417488a3011a2292036c089114e0b9c00288ab07da01ac42b804710fe03b440c849b05761762023c089114e001445583ed0006033c05a84af034a01b444f804710ce126c2ee859703aa0554454406d800a22ac04488a700d6215c02e81d7068a22740778819095a22a202ec0051156069404488a7095e) (ReplayFast.packedGroup 6 0x28e28b851b08ba027c3c5801580a61dfc296852f01fe28ec00a877504de1df412e88390035027e0b087808133027c04c878a813f0264400801b00a6151c28380990a2e146c1d5809f0fe5026628b851b15ca02643c4854700a6141c28b851b00361fc404fc99b08b102662a384c301321ddc3c081610a5a016a04cc3af0035025e4828024812b01444be409380a61dfc1d687d2811f006c2968039157102363f083dd0f2500f6482803c80e3151c27084a080a708ec02940058a5a0012029c2390f02140c3f2801b075e1f9a009c3130622032c0b980128037241400d402793d20f9a00dc01b00a6009c3644053803601c40294087854609a4137824b010d022e4fb81be81130b1c5734087812a05d201cc46b007101364de804c81030aa455f407f920a1cda03dc70b13f21baa01cc471144d007600e803880f300744a94077803a225a03ac01d0391015600e805480e700744a4406b803a179a034c2cf09ad013e166822105a100f60278069004200f4035867900e32b4c168406b8d4e0084011803c809f00844b4803c803b241400e40278046013a00ec071003a01cc30a401d80d6007408a865f004e01dc03d848511ea196a013c66500fe009c31a80810c7e0d4c18c80730c2a007432680210c46199449385fd02360932039c0210c4601d403c8086804f009c33280730c2a188431f801d022a01fa043c2610cd101ce4ce8668803b0074038c1910c1d0076038807300ee01e404380890042188c4868519003a163412781f0811318540388669004204cc311899d0c69021e038835b053e1854038835b052601d403c825e8103188401340718cca01c403fc65f00ee01ec24140718322183c035817b00e601dc03d807500f2155c4ef898b0a3a1e943d3878f0806021c27180e901d617aa035c0210c46188431f40278042188a00ec2b50c7d006647a80070032261c4e3842d00d6117c291801d08b6287450c81f3122e031455b4019804e00641518966804f009c47a801d00e2241408c807f0cda009203fc6b50e62073c3af4071920a1d4435981cf0e5d009e0138a1d138d009e00c8855111216bc44583cf004e01c444383a3111901c6445806b110a0ea4446406b86ce2862013c9050e85006600e85f1000e23bc0528955016a009c035859b138e2864403836700321a62035c027003a25542f88007024a271c50c83670032241442e4027938e001c035801d02c2029450c869d06da0d9c47a845b003a247c19f80a8803b10b4225811f004e04a4038812b022e001c296860511ea00a4035890500fe020400e821306ce295c00c8523146e27f2040c3390dee231c41483af134e231203fc6990e5e1d4451f870280e3247403880e50339009e15181170c0a0664094811f000e0204135826f13b615540358089152a01fc019836f049e009c1e38653067602d451b8a8701650226094811700fe276c4c480c8810325bc137401d8066281c55a4007885a008400e82c3058a06ec00380830e3600cc1b78aaf10c5001e010801d0a4e0b0c16281bb058214fc216852d09ce13b4040824b0066271c1b389e10a9218a422f812f08160534003809501160a8429384e709da001c131808881171274322408988160b0427e898513962162013c08304e9007629f80210c5e1344267801d054610b4296888302262bac0948026803b10b400e844a804f220c467883f151a04ba00ec14b005e007401680270a7e10e45358096810f0cb4189404d871e0134137406d82ee08544c486c512ae13a2035c02105f901a6482868a80cb12642a9406388e611b4513400981ea0022030c2f704450176040812c807300e409e4057863a07da029c9690e39013e4828752808f29bc14d4045920a1bb201fc9050e4900f633d867c806b1a843b1846d0e99006e01086e28023004400d850107bd007e00d80110aaa298421a8676803700442aa8a610036094c00f804d159e2bc447484f90b79007e008855514c20f0400d8af707c6004e1288ad08023004c008804f0035004e009801b8782180c56c82eb09d6028c0be84f7122a2b44049401387821524040847b0796146c57a848d00260f8c1f28421084e2b440318283000e09c4485801b0f621f743eb87c30faa07ec104821e8037006c3e587910f921ebc49a856f0181006e00d801f12b61e5200fc1fb003e16642d4821f12c21e7200fc5bb0ae224d4060879680371f043dc87b707ee050a009c51b092605fc52a852d0a5e2532008c01307822bdc008887900520a8c00d826f04d20264124800715a2141a00dc3c10022152443c802915ee004c00d824904ce09b200dc2a30a3a00a424b826b0622026418c88ff0a0e108453788468023008400f854707821554530801115ee0eec0f082690142027c00d817f0422151c4d383df070e205a00fc3c10aaa29842a3801115ee026412489d10199006e2498529156a2b3a009c619044d004657b83e305220ab4568400d83a60d2c25c400b82d62892004c4bd0d25000600087c513e1001607f804302be0012000c0011152008436f805b059a17fc158872d0d49000e028898e8003000c21f8011114e22a400588a30012219c000800d1032004c34b811f02d21ac40e384790ba217542c38569132e21140c640138016228c00983670022229c45484ab14da22aa009c00d1032004445388a90016))) (q (q (ReplayFast.packedGroup 6 0x451e807f124a1ada051c023000324140004061920a0182050c9050dd1027e4828110813324143124095920a184a049c9050d95023e48286e4811b24143554085920a1b7203dc9050db501e648286d880ef24143674075920a1b4a038c9050d8501ae482861680cf24143864063920a1c8202dc9050d81015648286be80a72414357404f82f2000a017c2c1005d01365718002808f12440014015936a093c0238015042a04841de84f508421032002c21504210006000872712d20132000c0210dde014c0268001038e013c031876911aa0182000c0010d76001402a404f80021aec02786d50686016a031c04f0daa000435d834300c6016e3b7811900b5018e2aa80630e1e0c84465406380021aec02786d5024e1a9c4f2804f00aa000435d86d5024e1a9c1608a73063204fa027c04f00a9000602a800f00010186081881080b7218443d40538e7a17fc194870e800b17fc3878005069100063b78053000214cc2a8400186320d0c37d83210e1e0b0418981770cd614fc02d842d0252000202dc31906861bec190870f05820c4c0b5835300061dbc029892b0ed1016624c848107cd01564b4872680a712a424b857f0e55013601086ee8093143c00d400180022baa01dc001150100e600084fe806f000452e40358002277a017c0010a5500564da829b049e011c47f875c802700044864011863a0902004c319034d000e48280030036083400882a304de0214004875b0eda0dfc00783d50ed5003e00089f08007003c01086eb0b3e1c8c00880030cc2026a004c76d0002277c00987230e72000c00a86d105b6002200ac013002a1c8a009c001000627c43b5876d0a861b4401086eb041e004c3b182cb0a26274c00d4013800619843b685430da20084375820f00f60b04009833506662b44012c28d013a007646b802d0219003e38589f9001300843754003920a0084375890500061db4330800900c229a43b1800b1021000e001803c80170e0400d40038006006a002c00b031d000e00288f500050016010800514561baa002c151120a00d422187628007000c00289050e71001651489050eda009439180210dd6003c35c80210dd6073c00e8004804b00844b4827f0d5900764c8829a802f00042a44003920a0084375800312d21c8a001c0111406000a00ac021092a1baa008c6d100421bac3b6820f14020092007c0230da1000e0018009920a00162ff870a8007008448286ea8003003c00d80110012000c029852d0fd21f4413c80170fca00043f1839f0fc208dc1c587b30796256c04640018006005c3f280f1002a006c04a83fd0fc208dc02987d10f66000c117800103f6054428b852d0a3600143cf845d02821f7c0e289d704d21f3c48282590daa0e043674017803600441d183a90fc602543f040158022000c2a3852d018e016a008c003047a1f9a004c009001f08f4001400989f61f943f3800f00121f8a007c99b0fc20ea400d40098746006a001c00f0006114c00a40038012004400d8003074e0ebc01b84250ff10056008801b00060eb42968009002a10941c587a1001e12f43d581a1012613ec3fb827902ae036c2038517093a27ac3f783f500aa00743e382290f6900560298547002d0026008801b00060e9c00780530a2e151c28d801508be002400bc50713361fc2004c517002214b428d800f0036000c1d3801508be051c29786df00b6005c00489a902d203ac011803b08cd005e008801b0006003c1d38015075a13ec28b852d0a36117c0a3852f0dbe006c031805b00a6008c233802f158e25f43d087f70fc209e40b3803b0f560f6405080490fdd0056296805b08a605843f140038022000c3bb809f0029000e029877f002e004409d84fb0f1a09e402c800f07fe145c00184a9097a01c424e84250ef627ac06f815503421e1c1fa8075129e01e407d804d0ef1000e00880530efe005c00d813b00061e0c27d878d04f21e04296852f00b6018c36f81470072059c098877b0046119c017803b07b202843c38049826e0fd407d80748077014c4b3402f80a6012442540038a2e14b428d800308bd005e008801b00a6151c283878907460ea43c2899b0f0500463c5852d0022005c00187f2802f014c3ec80110802003c008801b0756200427d880504f200ec296852f002e0d0c536806702a222ca00bc00f0022006c1d58801005e13ec40287ff07ea0d8c1bd83e501b6114c3d1827900761f9c11a822d0f7a1f3403581fb0f5a005c31981970f5100be017801a809b06240c1402f8a5a15140984011803614b4008802e806f006c296802f871600ba008c01b005e1fec29682a700360e941e5800f00a6145c28d88010fb210941eb83dd01b61ffc3cc803708be070c23d8011120e24d40c48164801f145c28d800f08b100be3f681e6801f029404c83fd001e151c26385170a5a14bc28d845d02c622cc1cd400f809a0264051809509f6029404788050fe600ec00783fd07360dbc0f5802f0a2e146c22e822d0f9a01dc16f854b0fd501de0a8816300ee06943d6408f8a2e14b428d805b02c21172026c01b0146026420780530a5a1f641d380930faa0e2c1b382170f761094026808e801f200c02987db0036028c04c852d075a0e9c3fa87fd07160f7410b83cb084a1e6c00787be814b006c051852d0fce0eb41d387e100061f8a007c063001d) (ReplayFast.packedGroup 5 0x10141784009801e00d400c806b0002002420780430042015402480250032002403a80290125012601b80130081011e04e828d11ae017403680888013006403a8003093201c402184b703a200f404b80091555010e00c805b0bfe008402a40418032000c2158023088a024a01dc4cb0a12070201bc01900ee00845608003001e289c0008499007629243084013803200bc0008013004601d2009c001006e00bc001803b0932004a01dc019000601dc30882b10a1a08641894037805e0064001816b000200dc01d80770c22126449d403b8c0e000a01bc075144e083c005806880070194001402f80420114560802f02d6181c032402f800200845608003085600bc0478021008a2b0404c89ac805f008402284991582004e04c82468007000c04180b1017602f405f802b008e004c53d4003802e00bc00980370112015c001852900a60c4c18b803305160772001c04300ae022400c8003011612fc043819d128e01040538a630066294c07f810f0076201c01e40438a4a149c577808a806f01ec026402f802e00dc0178081008e022c205811c806f094418b83150a4e2aea017c057011200bc0ce894714c6281c0198317009e014c07f810f05a60714045803d01ca139401b82e1100d00be017804703722612017c05900ae022403380b501ea010c531803314a626dc02984e5005d010e028804307360122033c0cd10ca06dc447800280b3076c16a405780ae01f40454019801e006403280588033006402cc24f002a0c5200cc09f00b20064033405982d6016440484ef155101660b5831900b1027e0108006808f019402340678bfe019a04dc62b000100be29f802e809b0134001401b88da006a04cc4650035000e24780028117124c00140878782000a040c3c5000501f61e3800280f7127c001406582f6000a02bc43b0005014e21e8002809b10d40014019936a026a003c06509de001c00a8808800f00d4042807b001e011403e8003000e0c7400080990aa2013402b80190142135c1068087124a014a03ec31d01020f9a032c065001e0112032c07d000600d4042806506320c8418e8aa900f203e403d407d800e00d403e40078132142c29d80790116001c00d800f011e2b042f4804480fb021403e854e810314e404b404d892e1264026407d86320c7443e807b053601e200fc00b0c55005600f8035003200d404b8015041a2804000401f849e007c4b940298826006a00fc021003e003c18c80010052025c29c84cd041a135c2a8854f013e125c2778aab13ba000c26788fb0421007e2a180010036007c001800f006a029404b40158102005403e40a5863213342698381144e)) (q (ReplayFast.packedGroup 4 0x2a000c09908820002006c00500160044031400b801e01fc00380010dce1102003c00b000e008456089690006018a003c021000a001c005896900c5001600a88950032093c40483070592004c00680b5000a0a8c025400d901213d444a891503c2003410e4013849e00e4134400d849e0c441648315144602d40488a9d00fa281a001c003002600342ff80010046016a006c3290582004c0048017011a01c400e801b00ea003454989ee80370024009853f0652005c00e807100ee023403582c1003605245198061028a01bc11281e30199006e160803d039a0d2418c89f30276006c0ad401d80ee0bdc01e801b0885003601e81cd00ee025403a846902b60034493880f00be12d40d6832307da01ca00bc0a30025002e0058000802700840048ac1012e007c0004009938e0dec04d80968007005c09480210006003c0048001006e0094009803b09ae083c0174013806e008400980010082028200bc097002600d400080210056000c00e8017006e10ac29c8515004a181c1588026804b003c00080090046011200ec02d006213440124017801e000400480350056235c2678023008a00d40018aab144200a2009c00f002600d400b8a75025200cc27e8047051a0072019c1290b7a099402e8280805301e41908084804b00cc129881b09da) (ReplayFast.packedGroup 1 0x9006a0084003800f00022b0436f8446800325a40008003000e20440314001801e001c006800b000a000401f400b8022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15835 : (runProg 6 (evenMask 217) (s15835,get4 s15835 0) p15835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h74 h84 h94 h100 h107 h108 h110 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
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
  have u191 := (R Z3882 u208 208)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s15835 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6674 u108 108),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u65 Z845 65),(R u71 Z2016 71),Z4064⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z7418,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u7 Z1148 7),(R (R (R Z2318 u46 46) u61 61) u173 173),Z4800⟩,⟨(R u74 (R u65 Z418 65) 74),Z1461,(R u120 (R u116 Z2921 116) 120),(R Z5447 u100 100)⟩,⟨Z646,Z1726,Z3386,(R Z5990 u28 28)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z6815,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u84 Z944 84),(R u120 Z2059 120),(R Z4306 u124 124)⟩,⟨⟨Z293,(R Z7589 u28 28),Z293,Z293⟩,(R u84 Z1220 84),(R u107 Z2434 107),(R Z4881 u124 124)⟩,⟨(R u74 Z480 74),(R u63 Z1560 63),(R u121 Z2956 121),(R Z5549 u124 124)⟩,⟨(R u7 Z710 7),Z1822,Z3519,Z6202⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6858,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1023,(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z4416 u124 124)⟩,⟨⟨(R u71 Z327 71),(R Z7714 u108 108),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 Z1274 121),Z2500,(R Z5220 u124 124)⟩,⟨(R Z518 u43 43),(R Z1605 u127 127),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z5656 u100 100)⟩,⟨(R u71 Z748 71),(R u117 Z1905 117),Z3661,Z6398⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6998 u28 28),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R u107 Z2240 107) u108 108),(R Z4644 u124 124)⟩,⟨⟨(R u7 Z343 7),Z7777,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1374,(R u117 Z2758 117),(R Z5356 u100 100)⟩,⟨(R u74 Z575 74),(R u1 Z1663 1),Z3328,(R (R Z5741 u114 114) u124 124)⟩,⟨Z799,(R Z1972 u110 110),Z3823,(R Z6538 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z6759,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u65 Z856 65),(R u71 Z2022 71),Z4092⟩,⟨⟨Z268,(R Z7447 u28 28),Z268,Z268⟩,(R u71 Z1167 71),Z2334,Z4819⟩,⟨(R u65 Z427 65),Z1484,(R u57 Z2939 57),(R Z5471 u124 124)⟩,⟨Z652,Z1756,Z3425,Z6010⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z6839 u28 28),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u116 (R u84 Z1000 84) 116),(R Z2078 u100 100),Z4320⟩,⟨⟨Z298,(R (R Z7593 u28 28) u108 108),Z298,Z298⟩,(R u120 Z1224 120),Z2454,(R (R Z4896 u115 115) u124 124)⟩,⟨(R u74 Z484 74),Z1580,(R u121 Z2963 121),(R (R Z5579 u115 115) u124 124)⟩,⟨(R u7 Z719 7),Z1829,Z3546,(R Z6278 u108 108)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z6868,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1051,(R u74 Z2171 74),Z4444⟩,⟨⟨(R u71 Z331 71),(R Z7741 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1280 121),(R (R Z2506 u108 108) u110 110),(R (R Z5256 u100 100) u124 124)⟩,⟨(R u107 Z529 107),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u118 118) u125 125) 126),(R (R Z5667 u100 100) u115 115)⟩,⟨Z761,Z1919,Z3690,Z6422⟩⟩,⟨⟨⟨Z163,(R Z7248 u28 28),Z163,Z163⟩,(R (R Z1124 u94 94) u118 118),Z2255,(R (R Z4687 u114 114) u124 124)⟩,⟨⟨(R u71 Z363 71),Z7788,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1389,(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z5380 u124 124)⟩,⟨(R Z597 u108 108),(R u65 Z1692 65),Z3355,(R (R Z5777 u114 114) u124 124)⟩,⟨Z803,(R u7 Z1981 7),Z3868,(R Z6566 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6776,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u84 Z891 84),Z2035,(R Z4116 u124 124)⟩,⟨⟨Z285,Z7456,Z285,Z285⟩,(R u71 Z1175 71),(R (R Z2345 u110 110) u125 125),(R Z4838 u100 100)⟩,⟨(R u74 Z469 74),(R (R Z1495 u94 94) u125 125),(R u57 Z2946 57),(R (R Z5501 u115 115) u124 124)⟩,⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R Z1764 u100 100) u114 114),Z3469,Z6050⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z6844 u28 28) u108 108),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z1008 84),(R u121 Z2117 121),(R Z4350 u115 115)⟩,⟨⟨(R u71 Z318 71),Z7613,(R u71 Z318 71),(R u71 Z318 71)⟩,Z1235,Z2472,(R Z4995 u100 100)⟩,⟨(R u74 Z488 74),Z1585,Z3018,(R Z5606 u124 124)⟩,⟨(R u7 Z725 7),(R (R Z1839 u52 52) u164 164),Z3632,Z6358⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z6880 u108 108),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u117 Z1064 117),(R u107 Z2232 107),(R Z4487 u100 100)⟩,⟨⟨(R u7 Z335 7),(R Z7749 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R u121 (R u117 Z2551 117) 121),(R Z5290 u124 124)⟩,⟨Z546,Z1642,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R Z5691 u100 100) u124 124)⟩,⟨Z777,Z1931,Z3725,(R Z6494 u28 28)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z7274 u108 108),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1129,Z2259,(R Z4739 u100 100)⟩,⟨⟨(R u71 Z367 71),(R Z7808 u108 108),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1393,(R u63 Z2843 63),(R (R Z5410 u115 115) u124 124)⟩,⟨Z621,(R u65 Z1700 65),Z3373,(R (R Z5845 u115 115) u124 124)⟩,⟨Z807,(R u7 Z1990 7),Z3998,Z6610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6808 u28 28),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z904 84),(R Z2053 u56 56),Z4256⟩,⟨⟨Z289,(R Z7491 u28 28),Z289,Z289⟩,(R (R Z1205 u20 20) u56 56),(R u63 Z2404 63),(R (R Z4847 u100 100) u124 124)⟩,⟨(R u74 Z476 74),Z1553,(R u121 Z2951 121),(R Z5522 u100 100)⟩,⟨(R u74 Z683 74),(R Z1791 u43 43),Z3500,(R Z6086 u108 108)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6851,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u116 (R u84 Z1014 84) 116),(R u121 (R u107 Z2125 107) 121),Z4372⟩,⟨⟨(R u71 Z322 71),(R (R Z7693 u28 28) u108 108),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 Z1265 121),(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z5034 u124 124)⟩,⟨(R u74 Z492 74),(R Z1601 u127 127),(R u63 (R u57 Z3029 57) 63),(R Z5630 u124 124)⟩,⟨(R u71 Z740 71),(R Z1895 u53 53),Z3644,Z6378⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6992 u28 28),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1077,(R (R u107 Z2236 107) u108 108),(R Z4582 u124 124)⟩,⟨⟨(R u7 Z339 7),(R Z7760 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1358,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z5325 u124 124)⟩,⟨Z564,(R Z1655 u94 94),(R u126 Z3306 126),(R Z5715 u124 124)⟩,⟨Z783,Z1954,Z3753,(R Z6518 u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z7358 u28 28) u108 108),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u7 Z1139 7),(R Z2264 u43 43),(R Z4782 u124 124)⟩,⟨⟨Z386,Z7826,Z386,Z386⟩,(R u84 Z1434 84),(R u120 (R u116 Z2909 116) 120),Z5436⟩,⟨Z632,Z1706,Z3380,Z5966⟩,⟨Z811,(R u7 Z1997 7),(R Z4041 u124 124),Z6634⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6690 u108 108),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u65 Z847 65),(R u71 Z2018 71),Z4068⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7444 u28 28),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u71 Z1158 71),(R (R (R Z2319 u46 46) u61 61) u173 173),Z4806⟩,⟨(R u74 (R u65 Z421 65) 74),(R (R (R Z1469 u30 30) u61 61) u157 157),(R u120 (R u116 Z2923 116) 120),(R (R Z5452 u100 100) u124 124)⟩,⟨Z647,Z1729,Z3388,Z5998⟩⟩,⟨⟨⟨(R u65 Z25 65),Z6831,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z945 84),(R u120 Z2064 120),(R Z4307 u124 124)⟩,⟨⟨Z294,(R Z7590 u28 28),Z294,Z294⟩,(R u120 (R u84 Z1221 84) 120),(R u107 Z2438 107),(R Z4884 u115 115)⟩,⟨(R u74 Z481 74),(R u63 Z1562 63),(R u121 Z2957 121),(R Z5564 u124 124)⟩,⟨(R u7 Z713 7),Z1823,Z3521,(R Z6218 u108 108)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z6859 u108 108),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R Z1046 u53 53),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R Z4421 u100 100)⟩,⟨⟨(R u71 Z328 71),(R Z7723 u108 108),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1276 121),(R (R Z2501 u108 108) u110 110),(R Z5245 u124 124)⟩,⟨(R Z519 u43 43),Z1606,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R Z5661 u100 100) u124 124)⟩,⟨(R u71 Z749 71),(R u117 Z1909 117),Z3663,Z6406⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z7005 u108 108),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1103,(R u107 Z2241 107),(R Z4666 u124 124)⟩,⟨⟨(R u7 Z344 7),(R Z7778 u108 108),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1379,(R u117 Z2761 117),(R (R Z5361 u100 100) u124 124)⟩,⟨Z578,(R u1 Z1666 1),Z3351,(R Z5766 u124 124)⟩,⟨Z800,(R (R Z1974 u110 110) u118 118),Z3825,(R Z6542 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z6760 u108 108),(R u1 Z11 1),(R u1 Z11 1)⟩,Z859,(R u71 Z2023 71),Z4096⟩,⟨⟨Z269,(R Z7448 u28 28),Z269,Z269⟩,(R u71 Z1169 71),Z2336,(R Z4824 u124 124)⟩,⟨(R u65 Z430 65),Z1485,(R u57 Z2940 57),(R Z5486 u124 124)⟩,⟨Z654,(R (R Z1759 u100 100) u114 114),Z3427,(R Z6014 u108 108)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z6840 u28 28),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u84 Z1002 84),(R u57 Z2089 57),Z4332⟩,⟨⟨(R u7 Z314 7),(R Z7594 u28 28),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u84 Z1225 84),Z2459,(R Z4935 u124 124)⟩,⟨(R u74 Z485 74),Z1581,(R (R u121 Z2964 121) u125 125),(R Z5588 u100 100)⟩,⟨(R u7 Z720 7),Z1831,Z3547,Z6318⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6870 u108 108),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u117 Z1053 117),(R (R Z2183 u108 108) u110 110),(R Z4462 u124 124)⟩,⟨⟨(R u71 Z332 71),(R Z7742 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2507,(R Z5266 u124 124)⟩,⟨(R u107 Z535 107),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u63 Z3231 63),(R (R Z5670 u100 100) u124 124)⟩,⟨Z768,Z1924,Z3691,Z6426⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z7253 u28 28) u108 108),(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R Z1126 u94 94) u118 118),Z2256,(R (R Z4688 u114 114) u124 124)⟩,⟨⟨(R u71 Z364 71),(R Z7791 u108 108),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1390,(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z5395 u124 124)⟩,⟨Z599,(R u65 Z1694 65),Z3357,(R Z5821 u124 124)⟩,⟨Z804,(R u7 Z1984 7),Z3915,(R Z6586 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6783 u28 28),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u84 Z892 84),Z2041,(R Z4245 u124 124)⟩,⟨⟨Z286,(R Z7457 u108 108),Z286,Z286⟩,Z1182,(R (R Z2346 u110 110) u125 125),(R Z4839 u100 100)⟩,⟨(R u74 Z470 74),(R (R Z1496 u94 94) u125 125),(R u57 Z2947 57),Z5514⟩,⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),Z1765,Z3471,(R Z6062 u28 28)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6845 u28 28),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u116 (R u84 Z1009 84) 116),(R u121 Z2119 121),(R Z4362 u124 124)⟩,⟨⟨(R u71 Z319 71),(R Z7614 u108 108),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1239 57),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z5000 u100 100) u124 124)⟩,⟨(R u74 Z489 74),Z1590,(R u63 (R u57 Z3019 57) 63),Z5610⟩,⟨(R u71 Z733 71),Z1871,Z3633,(R Z6362 u28 28)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6882,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u117 Z1067 117),(R u107 Z2233 107),(R (R Z4494 u100 100) u115 115)⟩,⟨⟨(R u7 Z336 7),(R (R Z7750 u28 28) u108 108),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u74 Z1328 74),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z5296 u124 124)⟩,⟨Z551,Z1651,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R Z5696 u100 100) u114 114) u124 124)⟩,⟨Z778,Z1937,Z3727,Z6502⟩⟩,⟨⟨⟨Z194,Z7298,Z194,Z194⟩,(R u7 Z1132 7),Z2260,(R Z4772 u100 100)⟩,⟨⟨(R u71 Z368 71),(R Z7814 u108 108),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1422 84),(R (R Z2848 u53 53) u56 56),Z5424⟩,⟨Z628,(R u65 Z1701 65),Z3375,(R (R (R Z5855 u114 114) u115 115) u124 124)⟩,⟨Z808,(R u7 Z1992 7),(R Z4004 u100 100),(R Z6614 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6811,(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z915 u114 114),(R Z2054 u56 56),Z4260⟩,⟨⟨Z290,(R Z7568 u28 28),Z290,Z290⟩,(R (R Z1207 u20 20) u56 56),(R Z2423 u43 43),Z4852⟩,⟨(R u74 Z477 74),Z1554,(R u121 Z2952 121),(R Z5525 u100 100)⟩,⟨(R u74 Z689 74),(R (R Z1814 u100 100) u115 115),Z3503,Z6090⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6852 u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u116 (R u84 Z1015 84) 116),(R u121 Z2126 121),Z4392⟩,⟨⟨(R u71 Z324 71),(R Z7701 u108 108),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u121 Z1268 121),Z2488,(R (R Z5045 u114 114) u124 124)⟩,⟨Z493,(R Z1602 u127 127),(R u63 (R u57 Z3031 57) 63),(R Z5636 u124 124)⟩,⟨(R u71 Z742 71),Z1899,Z3645,Z6382⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6993 u28 28),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1079,(R (R u107 Z2237 107) u108 108),(R Z4583 u124 124)⟩,⟨⟨(R u7 Z340 7),Z7769,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1363 u28 28) u155 155),Z2632,(R Z5338 u124 124)⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R Z1656 u94 94),Z3319,(R Z5730 u124 124)⟩,⟨Z787,Z1957,Z3756,Z6522⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7366 u108 108),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u7 Z1143 7),Z2295,(R Z4794 u115 115)⟩,⟨⟨Z387,(R Z7827 u108 108),Z387,Z387⟩,(R u84 Z1437 84),(R u120 (R u116 Z2910 116) 120),(R Z5438 u115 115)⟩,⟨Z635,Z1712,Z3382,Z5970⟩,⟨(R u1 Z814 1),(R u71 Z2007 71),(R Z4042 u124 124),(R Z6638 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6698 u108 108),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z849 65),(R u71 Z2019 71),Z4072⟩,⟨⟨Z247,(R Z7445 u28 28),Z247,Z247⟩,(R u71 Z1163 71),(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4811 u124 124)⟩,⟨(R u74 (R u65 Z422 65) 74),(R (R (R Z1470 u30 30) u61 61) u157 157),(R u120 Z2924 120),Z5466⟩,⟨Z649,Z1734,Z3390,Z6002⟩⟩,⟨⟨⟨(R u65 Z27 65),Z6834,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u84 Z948 84),(R u120 Z2070 120),(R Z4308 u124 124)⟩,⟨⟨Z295,(R Z7591 u28 28),Z295,Z295⟩,Z1222,(R u107 Z2440 107),(R Z4887 u124 124)⟩,⟨(R u74 Z482 74),(R u63 Z1566 63),(R u121 Z2961 121),(R Z5570 u124 124)⟩,⟨(R u7 Z714 7),Z1825,Z3524,Z6246⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6864,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1047 u53 53),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),Z4432⟩,⟨⟨(R u71 Z329 71),(R Z7736 u28 28),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u121 Z1277 121),(R (R Z2502 u108 108) u110 110),(R Z5248 u100 100)⟩,⟨Z525,Z1614,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z5665 u100 100)⟩,⟨(R u71 Z751 71),(R u117 Z1911 117),Z3665,(R Z6410 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z7192 u28 28),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1105,Z2253,(R Z4667 u124 124)⟩,⟨⟨(R u71 Z361 71),(R Z7783 u108 108),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1386,(R u117 Z2764 117),(R Z5371 u124 124)⟩,⟨(R u74 Z583 74),(R u1 Z1672 1),Z3352,(R Z5768 u114 114)⟩,⟨Z801,(R (R Z1975 u110 110) u118 118),Z3854,(R Z6550 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6761,(R u1 Z12 1),(R u1 Z12 1)⟩,Z864,Z2024,(R Z4114 u124 124)⟩,⟨⟨Z270,(R (R Z7449 u28 28) u108 108),Z270,Z270⟩,(R u71 Z1171 71),(R (R Z2342 u110 110) u125 125),Z4830⟩,⟨(R u65 Z431 65),Z1487,(R u57 Z2941 57),(R Z5492 u124 124)⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),(R (R Z1761 u100 100) u114 114),Z3428,Z6026⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6841 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u116 (R u84 Z1005 84) 116),(R u121 (R u107 Z2112 107) 121),Z4340⟩,⟨⟨(R u7 Z315 7),(R Z7596 u28 28),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u120 (R u84 Z1226 84) 120),Z2461,Z4944⟩,⟨(R u74 Z486 74),Z1582,(R u126 (R u121 Z2997 121) 126),(R Z5591 u100 100)⟩,⟨(R u7 Z722 7),Z1833,Z3550,(R Z6334 u108 108)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6874 u108 108),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1054,(R u107 Z2226 107),(R Z4463 u124 124)⟩,⟨⟨(R u71 Z333 71),(R Z7743 u28 28),(R u71 Z333 71),(R u71 Z333 71)⟩,(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R u57 Z2509 57),Z5270⟩,⟨(R u107 Z538 107),Z1639,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R Z5685 u100 100) u124 124)⟩,⟨Z770,Z1925,Z3692,(R Z6434 u108 108)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z7254 u28 28),(R Z166 u20 20),(R Z166 u20 20)⟩,(R (R Z1127 u94 94) u118 118),Z2257,(R (R Z4702 u115 115) u124 124)⟩,⟨⟨(R u71 Z365 71),Z7798,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1391,(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z5401 u124 124)⟩,⟨Z609,(R u65 Z1695 65),Z3359,(R (R Z5826 u114 114) u124 124)⟩,⟨Z805,(R u7 Z1986 7),Z3992,Z6602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6786,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u84 Z901 84),Z2048,(R Z4247 u124 124)⟩,⟨⟨Z287,Z7458,Z287,Z287⟩,Z1184,(R Z2347 u125 125),(R Z4841 u100 100)⟩,⟨(R u74 Z472 74),(R (R Z1497 u94 94) u125 125),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5516 u115 115)⟩,⟨(R u74 Z679 74),(R Z1787 u43 43),Z3472,Z6074⟩⟩,⟨⟨⟨Z35,Z6848,Z35,Z35⟩,(R u116 (R u84 Z1011 84) 116),(R u121 (R u107 Z2121 107) 121),(R Z4363 u124 124)⟩,⟨⟨(R u71 Z320 71),(R Z7623 u108 108),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1242 57),(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z5010 u124 124)⟩,⟨(R u74 Z490 74),Z1591,(R u57 Z3020 57),(R Z5612 u115 115)⟩,⟨(R u71 Z736 71),Z1893,Z3641,Z6370⟩⟩,⟨⟨⟨Z88,(R Z6936 u28 28),Z88,Z88⟩,Z1070,(R u107 Z2234 107),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R u7 Z337 7),(R Z7754 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1336 u94 94),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z5301 u114 114) u124 124)⟩,⟨Z553,(R Z1653 u94 94),(R u126 (R u120 Z3304 120) 126),(R (R (R Z5700 u100 100) u115 115) u124 124)⟩,⟨Z780,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3729,Z6506⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7322 u28 28),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u7 Z1135 7),Z2261,Z4774⟩,⟨⟨(R u71 Z369 71),(R Z7823 u108 108),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1425 84),(R u120 (R u117 Z2854 117) 120),(R Z5426 u115 115)⟩,⟨Z629,(R u65 Z1703 65),Z3376,Z5954⟩,⟨Z809,(R u7 Z1993 7),Z4020,Z6618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6813,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z938 u20 20),(R Z2055 u56 56),Z4264⟩,⟨⟨Z291,(R Z7578 u28 28),Z291,Z291⟩,(R u120 Z1212 120),(R u107 Z2428 107),Z4861⟩,⟨(R u74 Z478 74),(R u63 Z1557 63),(R u121 Z2953 121),(R (R Z5530 u100 100) u124 124)⟩,⟨(R (R Z702 u94 94) u110 110),Z1819,Z3505,Z6098⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6853,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u116 (R u84 Z1016 84) 116),(R u121 Z2128 121),Z4396⟩,⟨⟨(R u71 Z325 71),Z7707,(R u71 Z325 71),(R u71 Z325 71)⟩,(R u121 Z1270 121),Z2489,(R (R Z5049 u115 115) u124 124)⟩,⟨Z514,(R Z1603 u127 127),(R u57 Z3033 57),(R (R Z5641 u114 114) u124 124)⟩,⟨(R u71 Z745 71),(R u117 Z1900 117),Z3647,(R Z6386 u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6995 u28 28),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1088,(R (R u107 Z2238 107) u108 108),Z4624⟩,⟨⟨(R u7 Z341 7),Z7771,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1364 u28 28) u155 155),(R (R Z2634 u52 52) u179 179),(R Z5350 u124 124)⟩,⟨(R u74 Z573 74),(R Z1658 u94 94),Z3322,(R Z5732 u114 114)⟩,⟨Z788,Z1963,Z3757,Z6530⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z7367,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u7 Z1145 7),Z2310,(R Z4797 u124 124)⟩,⟨⟨(R u1 Z398 1),(R Z7837 u108 108),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1443 u124 124),(R u120 Z2912 120),(R Z5441 u124 124)⟩,⟨Z641,Z1723,Z3384,Z5974⟩,⟨(R u1 Z817 1),(R u71 Z2010 71),(R Z4043 u124 124),Z6642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6754 u28 28),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z854 65),(R u71 Z2021 71),Z4084⟩,⟨⟨Z267,(R Z7446 u28 28),Z267,Z267⟩,(R u71 Z1165 71),Z2332,Z4813⟩,⟨(R u65 Z424 65),(R (R (R Z1472 u30 30) u61 61) u157 157),(R u120 (R Z2928 u118 118) 120),(R Z5468 u115 115)⟩,⟨Z651,Z1743,Z3422,Z6006⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z6835 u108 108),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z969 u115 115),(R u120 Z2072 120),Z4316⟩,⟨⟨Z296,(R Z7592 u28 28),Z296,Z296⟩,(R u120 Z1223 120),(R Z2451 u127 127),(R (R Z4892 u114 114) u124 124)⟩,⟨(R u74 Z483 74),(R u63 Z1571 63),(R u121 Z2962 121),(R (R Z5575 u114 114) u124 124)⟩,⟨(R u7 Z716 7),Z1827,Z3545,Z6270⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6865 u108 108),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1049 u53 53),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),Z4440⟩,⟨⟨(R u71 Z330 71),(R (R Z7737 u28 28) u108 108),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1279 121),(R (R Z2503 u108 108) u110 110),(R Z5251 u100 100)⟩,⟨(R u107 Z526 107),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u126 Z3200 126),(R (R Z5666 u100 100) u114 114)⟩,⟨Z758,(R u117 Z1914 117),Z3689,Z6418⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z7217 u28 28),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1108,Z2254,(R Z4668 u124 124)⟩,⟨⟨(R u71 Z362 71),(R Z7787 u108 108),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1388,(R (R (R u117 Z2766 117) u118 118) u125 125),Z5375⟩,⟨(R u74 Z584 74),(R u65 Z1689 65),Z3353,(R Z5772 u124 124)⟩,⟨Z802,(R (R Z1976 u110 110) u118 118),Z3866,(R (R Z6554 u28 28) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z6775 u108 108),(R u1 Z14 1),(R u1 Z14 1)⟩,Z882,Z2030,(R Z4115 u124 124)⟩,⟨⟨Z271,(R Z7450 u28 28),Z271,Z271⟩,(R u71 Z1172 71),(R (R Z2344 u110 110) u125 125),Z4831⟩,⟨(R u74 Z467 74),Z1490,(R u57 Z2945 57),(R (R Z5497 u114 114) u124 124)⟩,⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R Z1762 u100 100) u114 114),Z3449,Z6038⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6843 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u116 (R u84 Z1006 84) 116),(R u121 Z2115 121),Z4344⟩,⟨⟨(R u7 Z317 7),(R Z7601 u108 108),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u120 (R u84 Z1227 84) 120),Z2463,(R Z4950 u124 124)⟩,⟨(R u74 Z487 74),Z1584,(R u126 (R u121 Z2998 121) 126),(R (R Z5596 u100 100) u124 124)⟩,⟨(R u7 Z723 7),Z1836,Z3613,Z6350⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z6877,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u117 Z1058 117),(R u107 Z2228 107),(R Z4485 u100 100)⟩,⟨⟨Z334,(R (R Z7744 u28 28) u108 108),Z334,Z334⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u121 (R u117 Z2550 117) 121),(R Z5275 u124 124)⟩,⟨Z540,Z1640,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R Z5687 u100 100) u114 114)⟩,⟨Z774,Z1928,Z3696,(R Z6454 u28 28)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z7261 u108 108),(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R Z1128 u94 94) u118 118),Z2258,(R (R Z4704 u115 115) u124 124)⟩,⟨⟨(R u71 Z366 71),(R Z7799 u108 108),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1392,Z2825,(R (R Z5406 u114 114) u124 124)⟩,⟨Z615,(R u65 Z1698 65),Z3372,(R (R Z5841 u114 114) u124 124)⟩,⟨Z806,(R u7 Z1987 7),Z3996,Z6606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6788,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u84 Z902 84),Z2052,(R Z4248 u124 124)⟩,⟨⟨Z288,(R Z7470 u108 108),Z288,Z288⟩,(R Z1203 u20 20),Z2401,(R Z4842 u100 100)⟩,⟨(R u74 Z473 74),(R (R Z1498 u94 94) u125 125),(R u121 Z2949 121),(R Z5519 u124 124)⟩,⟨Z680,(R Z1790 u43 43),Z3475,Z6078⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6849,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u116 (R u84 Z1012 84) 116),(R u121 (R u107 Z2123 107) 121),(R Z4364 u124 124)⟩,⟨⟨(R u71 Z321 71),(R (R Z7648 u28 28) u108 108),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1248 57),(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z5019 u124 124)⟩,⟨(R u74 Z491 74),Z1600,(R u57 Z3022 57),(R Z5615 u124 124)⟩,⟨(R u71 Z739 71),(R Z1894 u53 53),Z3642,Z6374⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6961 u28 28),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1076,(R u107 Z2235 107),Z4560⟩,⟨⟨(R u7 Z338 7),(R (R Z7759 u28 28) u108 108),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1341,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z5305 u115 115) u124 124)⟩,⟨Z555,(R Z1654 u94 94),(R u126 (R u120 Z3305 120) 126),Z5710⟩,⟨Z782,Z1951,Z3750,Z6510⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7353 u28 28),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u7 Z1137 7),Z2262,Z4777⟩,⟨⟨(R u71 Z370 71),Z7824,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u84 Z1428 84),(R u120 (R u117 Z2855 117) 120),(R Z5429 u124 124)⟩,⟨Z631,(R u65 Z1704 65),Z3378,Z5962⟩,⟨Z810,(R u7 Z1996 7),Z4024,Z6626⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6814 u108 108),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z940 u20 20),Z2058,Z4284⟩,⟨⟨Z292,(R Z7588 u28 28),Z292,Z292⟩,(R u84 Z1219 84),Z2429,(R Z4866 u124 124)⟩,⟨(R u74 Z479 74),Z1558,(R u121 Z2955 121),Z5544⟩,⟨(R u7 Z707 7),Z1820,Z3517,(R Z6194 u28 28)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6856,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z1017 84),Z2136,(R Z4415 u124 124)⟩,⟨⟨(R u71 Z326 71),(R Z7708 u108 108),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u121 Z1271 121),Z2490,(R Z5206 u124 124)⟩,⟨(R Z515 u43 43),(R Z1604 u127 127),(R u121 (R u107 Z3060 107) 121),(R (R Z5645 u115 115) u124 124)⟩,⟨(R u71 Z746 71),(R u117 Z1903 117),Z3651,Z6390⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6996 u28 28),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R u107 Z2239 107) u108 108),(R Z4643 u124 124)⟩,⟨⟨(R u7 Z342 7),(R Z7772 u108 108),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1373,(R u117 Z2757 117),(R Z5353 u100 100)⟩,⟨(R u74 Z574 74),Z1659,Z3326,(R Z5736 u124 124)⟩,⟨Z798,(R (R Z1971 u110 110) u118 118),Z3818,(R Z6534 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z7413 u28 28),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u7 Z1146 7),(R (R (R Z2316 u46 46) u61 61) u173 173),Z4799⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z7839 u108 108),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1447,(R u120 Z2913 120),(R Z5444 u100 100)⟩,⟨Z644,Z1724,Z3385,Z5986⟩,⟨(R u65 Z843 65),(R u71 Z2012 71),Z4060,(R Z6658 u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15835 ok15835)
