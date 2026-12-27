import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s36652 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 999903581618815008) (lf 57349)) (node (lf 368677) (lf 1035913684658733084) (lf 368677) (lf 368677)) (node (lf 15638077641) (lf 134701180551176) (lf 15638077641) (lf 15638077641)) (node (lf 136355080077512) (lf 122056796831752) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 10537279629) (lf 954848891969896476) (lf 130854232637478) (lf 10537279629)) (node (lf 103915460059301) (lf 11543756844) (lf 103915460059301) (lf 103915460059301)) (node (lf 1728595) (lf 1103469879971020826) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 828743704692031500) (lf 1859763) (lf 1859763))) (node (node (lf 10537312389) (lf 954873081225707592) (lf 1071971072872398928) (lf 10537312389)) (node (lf 11585104751532957843482) (lf 128655746220096) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 121510733373595) (lf 138004682096678) (lf 121510733373595) (lf 121510733373595)) (node (lf 1810621) (lf 999883789603913748) (lf 1810621) (lf 1810621))) (node (node (lf 103914386186381) (lf 1053965467167572064) (lf 103914386186381) (lf 103914386186381)) (node (lf 1597507) (lf 119855223881814) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 693631310173929480) (lf 15504023779) (lf 15504023779)) (node (lf 3195179) (lf 8560081966206000955414) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204359) (lf 3391851) (lf 828759099465662500) (lf 1204359)) (node (lf 6912598055) (lf 8633941012189639344172) (lf 6912598055) (lf 6912598055)) (node (lf 129207314800843) (lf 134704670638088) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234301610) (lf 891806189405683720) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1433739) (lf 85770362912779) (lf 1071984262045827110) (lf 1433739)) (node (lf 8707709976289488437388) (lf 8634031091878768312378) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12544200349672429731860) (lf 1103472079396962336) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 974935) (lf 6493947545257412608012) (lf 974935) (lf 974935))) (node (node (lf 12416458901) (lf 981901276059746388) (lf 999910181238816838) (lf 12416458901)) (node (lf 12953559213) (lf 8412724213885960978504) (lf 12953559213) (lf 12953559213)) (node (lf 15101305051) (lf 1130517867491098672) (lf 15101305051) (lf 15101305051)) (node (lf 3326211) (lf 999892585697067028) (lf 3326211) (lf 3326211))) (node (node (lf 2080595991) (lf 15435874315) (lf 2080595991) (lf 2080595991)) (node (lf 1745097) (lf 8412724223781565628506) (lf 1745097) (lf 1745097)) (node (lf 15638241507) (lf 81366410756104) (lf 15638241507) (lf 15638241507)) (node (lf 3424567) (lf 999913476552523798) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 999903581887250468) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 9150539918246993887276) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 134702523580428) (lf 1695823) (lf 1695823)) (node (lf 61030076833839) (lf 127555697704968) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5435957257) (lf 94567329153068) (lf 7305766433879904206896) (lf 5435957257)) (node (lf 16040452267) (lf 126456320278586) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348821) (lf 1103475378200330276) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956054201) (lf 936825693676027916) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85232590831888008332066826) (lf 119852807929867) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405487) (lf 1053958868151484500) (lf 106115691405487) (lf 106115691405487)) (node (lf 123160269275294) (lf 16846143672) (lf 123160269275294) (lf 123160269275294)) (node (lf 3293453) (lf 8560262109091584475156) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293661) (lf 136348502573176) (lf 53330676293661) (lf 53330676293661)) (node (lf 98530627489893313900199942) (lf 125359358771296) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108608643271) (lf 909809593067159560) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227975) (lf 7305703371390492999706) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1138699) (lf 3539325) (lf 936842186350477350) (lf 1138699)) (node (lf 26941055131685) (lf 8412724198492798189612) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 134702523645972) (lf 16040845519) (lf 16040845519)) (node (lf 1007699) (lf 972888576092618760) (lf 1007699) (lf 1007699))) (node (node (lf 10403094675) (lf 12482723851) (lf 936853188446388286) (lf 10403094675)) (node (lf 102266595197074) (lf 116561118134336) (lf 102266595197074) (lf 102266595197074)) (node (lf 16711885013) (lf 138000118136870) (lf 16711885013) (lf 16711885013)) (node (lf 1007709) (lf 7305766414088694906892) (lf 1007709) (lf 1007709))) (node (node (lf 8043618171440365453450) (lf 1008926172627337306) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691389105) (lf 9150611997831264501844) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709890961617) (lf 1130534361642156102) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244315) (lf 8560027923010472411158) (lf 3244315) (lf 3244315))) (node (node (lf 15100813457) (lf 116558702215196) (lf 15100813457) (lf 15100813457)) (node (lf 48933166964745) (lf 128658296356966) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500755017) (lf 792721498568917000) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424597) (lf 999889287967440928) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 8560226086891635212320) (lf 155659)) (node (lf 125905692565667) (lf 10470015004) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 138000118136840) (lf 1663051) (lf 1663051)) (node (lf 59930565173291) (lf 12348342280) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 11610988677) (lf 981870486713761803) (lf 936857579513495590) (lf 11610988677)) (node (lf 103915728511141) (lf 8043645209526441345082) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107619411) (lf 137999044362266) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 7674512144379207122956) (lf 2007269) (lf 2007269))) (node (node (lf 954848892909928580) (lf 1008916276754251848) (lf 127558248497256) (lf 954848892909928580)) (node (lf 103916399583387) (lf 1116998269160849472) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675210) (lf 1130512369530224682) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1720444884832141374) (lf 738671705299648532) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 103914386137229) (lf 15033524320) (lf 103914386137229) (lf 103914386137229)) (node (lf 1728707) (lf 123153758814294) (lf 1728707) (lf 1728707)) (node (lf 15504007363) (lf 765688905285599240) (lf 15504007363) (lf 15504007363)) (node (lf 3457325) (lf 936849887629803542) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335435) (lf 3539307) (lf 7969786163542802956324) (lf 1335435)) (node (lf 3288653833) (lf 900814489246040108) (lf 3288653833) (lf 3288653833)) (node (lf 14027415693) (lf 138004279394312) (lf 14027415693) (lf 14027415693)) (node (lf 7315742821) (lf 909823886718533640) (lf 7315742821) (lf 7315742821))) (node (node (lf 1695879) (lf 94567060389932) (lf 909828291207708714) (lf 1695879)) (node (lf 4228259887) (lf 1053944574500323386) (lf 4228259887) (lf 4228259887)) (node (lf 14564368595) (lf 1130500274231050272) (lf 14564368595) (lf 14564368595)) (node (lf 1693419988264484952) (lf 7453178237092054122508) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 101165808402580) (lf 1026937272333533268) (lf 999917877820325958) (lf 101165808402580)) (node (lf 1564735) (lf 8486529204579442917448) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1130531061630828592) (lf 15101305045) (lf 15101305045)) (node (lf 3514795) (lf 936849887495585812) (lf 3514795) (lf 3514795))) (node (node (lf 10805829783) (lf 126453166358630) (lf 10805829783) (lf 10805829783)) (node (lf 14295834757) (lf 8634103167064992415834) (lf 14295834757) (lf 14295834757)) (node (lf 9003074085041039229092) (lf 891794094777597960) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440955) (lf 6272613645666841002010) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1220741) (lf 3449251) (lf 999907979933827108) (lf 1220741)) (node (lf 102815948431523) (lf 1026915279752052780) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 1130514566540247052) (lf 5302214727) (lf 5302214727)) (node (lf 110621361574202983892762670) (lf 936853181466918920) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10805715085) (lf 900822184887795723) (lf 7453376415266868084784) (lf 10805715085)) (node (lf 4362477613) (lf 1053944575842664506) (lf 4362477613) (lf 4362477613)) (node (lf 66526963769431) (lf 134702523777060) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302812229816) (lf 7453250294686092181516) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102815008792731) (lf 125353386082390) (lf 102815008792731) (lf 102815008792731)) (node (lf 105565935583390) (lf 8412697198885266473044) (lf 105565935583390) (lf 105565935583390)) (node (lf 1585320401323098192) (lf 1130517868430622782) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260687) (lf 7674539171474529533974) (lf 3260687) (lf 3260687))) (node (node (lf 87046201075363972919820304) (lf 7084387479601361141788) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 113812943986883) (lf 128657893703776) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407143526599) (lf 1044917583901540360) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457353) (lf 999903581216161818) (lf 3457353) (lf 3457353)))) (node (node (node (lf 614411) (lf 3441023) (lf 891809487940616230) (lf 614411)) (node (lf 59926403964941) (lf 9150593961442522431532) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750363153) (lf 1130491477466808342) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056437) (lf 122059749982216) (lf 2056437) (lf 2056437))) (node (node (lf 12013723795) (lf 954868683179196480) (lf 1071961177267748926) (lf 12013723795)) (node (lf 20669825044) (lf 12885606464) (lf 20669825044) (lf 20669825044)) (node (lf 16711885001) (lf 16845832230) (lf 16711885001) (lf 16711885001)) (node (lf 2056429) (lf 999907978323214348) (lf 2056429) (lf 2056429))) (node (node (lf 18143888236557) (lf 1053962166686400523) (lf 18143888236557) (lf 18143888236557)) (node (lf 141300197744817) (lf 1035944470984310868) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345375905) (lf 1103500669920936016) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440925) (lf 936831191234166806) (lf 3440925) (lf 3440925))) (node (node (lf 2617548835) (lf 10469687324) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874249) (lf 15704506474) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032805) (lf 972865486348091400) (lf 8121032805) (lf 8121032805)) (node (lf 3408215) (lf 891800691847512096) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548899) (lf 3424613) (lf 101166075920420) (lf 548899)) (node (lf 1026915284114751620) (lf 8043618180232095678508) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175328513094792527882) (lf 16845832200) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 109412288176133265261609002) (lf 114354578309128) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 647215) (lf 1026906486276390940) (lf 972891874627551270) (lf 647215)) (node (lf 130304007577741) (lf 8633941019886220738618) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916691) (lf 138001058578458) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 8781316788803793485836) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256777031044682629126) (lf 1053952273296474184) (lf 999907981678657598) (lf 10256777031044682629126)) (node (lf 9224227824150620029098) (lf 8634031099575349706824) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956382669815962) (lf 1130534359763107882) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018049) (lf 8560027921910960783380) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117414157133615939732) (lf 1035953267949748324) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15235342531) (lf 125352782102614) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 909804095508938760) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 999903580947726358) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597603) (lf 3342703) (lf 891813892295540772) (lf 1597603)) (node (lf 7046832165) (lf 9150485875051465343020) (lf 7046832165) (lf 7046832165)) (node (lf 15906463885) (lf 1103466580496564236) (lf 15906463885) (lf 15906463885)) (node (lf 15906726117) (lf 1044931877552914440) (lf 15906726117) (lf 15906726117))) (node (node (lf 7600842271574581133446) (lf 1008900880973791243) (lf 855785096081817648) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 119859250413626) (lf 7449468971) (lf 7449468971)) (node (lf 14564368533) (lf 1130512368859136032) (lf 14564368533) (lf 14564368533)) (node (lf 141303956300009) (lf 7010483400919983849484) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 118759605141654) (lf 14227767303) (lf 999913480042184778) (lf 118759605141654)) (node (lf 4362592303) (lf 1035937873914544200) (lf 4362592303) (lf 4362592303)) (node (lf 14832803997) (lf 138001998348358) (lf 14832803997) (lf 14832803997)) (node (lf 3211529) (lf 7969885233938512265236) (lf 3211529) (lf 3211529))) (node (node (lf 12819095707) (lf 128651921178730) (lf 12819095707) (lf 12819095707)) (node (lf 1876101) (lf 126458467762266) (lf 1876101) (lf 1876101)) (node (lf 57731273252903) (lf 1044916484389896200) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 6493992588950267789338) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3187075) (lf 999913477492047908) (lf 188423)) (node (lf 129205167055019) (lf 94566456410156) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027448519) (lf 1130534357749841932) (lf 14027448519) (lf 14027448519)) (node (lf 131407344877742) (lf 1071961172301299720) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14027071633) (lf 981886982408585274) (lf 8560181059691454447664) (lf 14027071633)) (node (lf 864788446912544912) (lf 7822320312737077985344) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426865737) (lf 1130514568150859812) (lf 66526426865737) (lf 66526426865737)) (node (lf 1040507) (lf 7305703363693911605260) (lf 1040507) (lf 1040507))) (node (node (lf 120409073885339) (lf 128652189450326) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581121) (lf 981901275455766612) (lf 1581121) (lf 1581121)) (node (lf 123710025212113) (lf 1130531062570352702) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195157) (lf 7674566193072293806102) (lf 3195157) (lf 3195157))) (node (node (lf 123705863954589) (lf 102265050841116) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035937878814244998) (lf 15033417824) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1071984270166999238) (lf 792718200033984520) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3293515) (lf 8560181047596826542106) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1663115) (lf 94567060045835) (lf 1071953475719790630) (lf 1663115)) (node (lf 11068262641749675245580) (lf 125355869110316) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12396644407632502259728) (lf 1130500273559961622) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056439) (lf 127558247841800) (lf 2056439) (lf 2056439))) (node (node (lf 7748434236364146507923) (lf 1008911878707740736) (lf 1044943977549987910) (lf 7748434236364146507923)) (node (lf 170432221659158) (lf 8412724209487914467392) (lf 170432221659158) (lf 170432221659158)) (node (lf 50033349713947) (lf 134703730999334) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105581) (lf 8560226075896518934540) (lf 2105581) (lf 2105581))) (node (node (lf 10478164982626875817996) (lf 1117012563415990362) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115288670369) (lf 136353669906516) (lf 106115288670369) (lf 106115288670369)) (node (lf 9445746397716005126304) (lf 138003609223256) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3178785) (lf 828755799991205910) (lf 3178785) (lf 3178785))) (node (node (lf 11476967587) (lf 8412697168098940895260) (lf 11476967587) (lf 11476967587)) (node (lf 99135754527527676485877768) (lf 134700106678280) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108608659657) (lf 765702099425329160) (lf 128108608659657) (lf 128108608659657)) (node (lf 3277145) (lf 7305676353091263610912) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 3359079) (lf 972867685371396132) (lf 1204357)) (node (lf 319523) (lf 837764097147093036) (lf 319523) (lf 319523)) (node (lf 15772278987) (lf 134703730999304) (lf 15772278987) (lf 15772278987)) (node (lf 131407411765419) (lf 130849265991688) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302673) (lf 10470088732) (lf 122060286918694) (lf 1302673)) (node (lf 8707709976289488486564) (lf 8633977048683239768122) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1744981) (lf 1130514567479771162) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 999881590043754508) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563860629) (lf 109960223506504) (lf 999917877283455038) (lf 14563860629)) (node (lf 9224227823600260169882) (lf 13422477384) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241869853) (lf 1130512369932877872) (lf 6241869853) (lf 6241869853)) (node (lf 3187075) (lf 936830091722539028) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 15301959780) (lf 1302559) (lf 1302559)) (node (lf 14295834819) (lf 128651317035094) (lf 14295834819) (lf 14295834819)) (node (lf 13134568226422340206628) (lf 1044912086343319560) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3506485) (lf 999907978994302998) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483101701) (lf 3424627) (lf 1044936279626416164) (lf 2483101701)) (node (lf 1333122667527831560) (lf 8265096202707324796972) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 15906513037) (lf 1130493675819008012) (lf 15906513037) (lf 15906513037)) (node (lf 15906676909) (lf 111063023042568) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473613) (lf 11543830572) (lf 972878686393663536) (lf 3288473613)) (node (lf 11879702699) (lf 1008908579568877626) (lf 11879702699) (lf 11879702699)) (node (lf 65426780905495) (lf 138003608764448) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775456441) (lf 8560027917512914272268) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 50031738724379) (lf 1117009264881107028) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341883) (lf 13422805064) (lf 8523341883) (lf 8523341883)) (node (lf 123160269373646) (lf 134704671424600) (lf 123160269373646) (lf 123160269373646)) (node (lf 3178765) (lf 7969930269934786052116) (lf 3178765) (lf 3178765))) (node (node (lf 14966841503) (lf 16644137080) (lf 14966841503) (lf 14966841503)) (node (lf 47834058006599) (lf 1053962168028708954) (lf 47834058006599) (lf 47834058006599)) (node (lf 108203214782563847118798918) (lf 765694402843820040) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522881) (lf 936833390257422362) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1630343) (lf 3416479) (lf 1044957170347343908) (lf 1630343)) (node (lf 8633913991695816810634) (lf 8634058105779951190060) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966972619) (lf 134700106825748) (lf 14966972619) (lf 14966972619)) (node (lf 1076488969238724782) (lf 122059078811656) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1543675923) (lf 1035930177937129530) (lf 999917876343930928) (lf 1543675923)) (node (lf 105564995960976) (lf 954868679890862144) (lf 105564995960976) (lf 105564995960976)) (node (lf 136904298930389) (lf 138003608797220) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056427) (lf 936849886958714892) (lf 2056427) (lf 2056427))) (node (node (lf 120409073868947) (lf 136348502523990) (lf 120409073868947) (lf 120409073868947)) (node (lf 1441187619047604256) (lf 9150593983432754987092) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025179297) (lf 1130517868967493702) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227927) (lf 6493992586751244533782) (lf 3227927) (lf 3227927))) (node (node (lf 15100813469) (lf 864776898818342940) (lf 15100813469) (lf 15100813469)) (node (lf 48933703852103) (lf 9150639028225121796196) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908841) (lf 972862187813158920) (lf 1908841) (lf 1908841)) (node (lf 3244369) (lf 828752502127362080) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9887580933094851559428) (lf 774704906874748956) (lf 114361557975078) (lf 9887580933094851559428)) (node (lf 97318390292645) (lf 128654404042796) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399313) (lf 1130512368188047382) (lf 14027399313) (lf 14027399313)) (node (lf 2056419) (lf 6051198665889813790732) (lf 2056419) (lf 2056419))) (node (node (lf 5704425477) (lf 12886007872) (lf 1044946176573243466) (lf 5704425477)) (node (lf 1531963) (lf 125357211287616) (lf 1531963) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 134704670638118) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2007261) (lf 999881590580625428) (lf 2007261) (lf 2007261))) (node (node (lf 88521223397517) (lf 119856096591962) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602264933595545776) (lf 1026940568519524438) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913040483) (lf 1103512766159634536) (lf 6913040483) (lf 6913040483)) (node (lf 3326241) (lf 7305703369191469744150) (lf 3326241) (lf 3326241))) (node (node (lf 15235113123) (lf 8486529180390187106332) (lf 15235113123) (lf 15235113123)) (node (lf 119311039013063) (lf 134700509380616) (lf 119311039013063) (lf 119311039013063)) (node (lf 136355080093924) (lf 891802890870751240) (lf 136355080093924) (lf 136355080093924)) (node (lf 3440987) (lf 936849888300892192) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 7969885240535582031904) (lf 90117)) (node (lf 6778363941) (lf 128653330300956) (lf 6778363941) (lf 6778363941)) (node (lf 15638143177) (lf 137999715434504) (lf 15638143177) (lf 15638143177)) (node (lf 1925227) (lf 1044925280483049480) (lf 1925227) (lf 1925227))) (node (node (lf 11611021453) (lf 954848892238331932) (lf 936853181466918950) (lf 11611021453)) (node (lf 95119232770189) (lf 1116987274044571692) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839167571) (lf 1130491477735243802) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 7010429357724455305228) (lf 1728691) (lf 1728691))) (node (node (lf 14295474325) (lf 109960223178824) (lf 122060287705176) (lf 14295474325)) (node (lf 1414197357163397146) (lf 1053947874377547840) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 122610245066907) (lf 1130500274902138922) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445858999802391134396) (lf 6272613642368306118676) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 88521223348365) (lf 1053965467436007520) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 1026943867054456918) (lf 5033746499) (lf 5033746499)) (node (lf 15772459235) (lf 720652908340805640) (lf 15772459235) (lf 15772459235)) (node (lf 3244331) (lf 855785094336987158) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335431) (lf 3441003) (lf 7010555471708161441828) (lf 1335431)) (node (lf 3288653861) (lf 105564659515436) (lf 3288653861) (lf 3288653861)) (node (lf 129207314768067) (lf 138003205521416) (lf 129207314768067) (lf 129207314768067)) (node (lf 9224435015574619766954) (lf 101166881308680) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1695883) (lf 85771236130844) (lf 828759099868315690) (lf 1695883)) (node (lf 1433647) (lf 116560715481146) (lf 1433647) (lf 1433647)) (node (lf 1531272257522515988) (lf 1130493677161185312) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130791) (lf 828747003226963980) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563942549) (lf 981901273039798283) (lf 7969930297422576746566) (lf 14563942549)) (node (lf 12953559197) (lf 8634085142770878251080) (lf 12953559197) (lf 12953559197)) (node (lf 14832853205) (lf 1103500667773452336) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 7674638249566820237332) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 15436177510) (lf 4228112411) (lf 4228112411)) (node (lf 1876169) (lf 8634085152666482901082) (lf 1876169) (lf 1876169)) (node (lf 15369789605) (lf 792714901499052040) (lf 15369789605) (lf 15369789605)) (node (lf 3522871) (lf 8560226081394077073430) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074117765) (lf 3375481) (lf 8560145024297365651492) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 954857687458938924) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 1130507969470382092) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324303) (lf 130854232637448) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288604689) (lf 864793387331960843) (lf 7969849220534656024624) (lf 3288604689)) (node (lf 16040583343) (lf 1035930177333149754) (lf 16040583343) (lf 16040583343)) (node (lf 48934106603593) (lf 1103478676735262756) (lf 48934106603593) (lf 48934106603593)) (node (lf 136904835801273) (lf 122055186235404) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85232590957989897477251082) (lf 119856096297046) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691405471) (lf 14227783764) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610177917086) (lf 134705745166440) (lf 122610177917086) (lf 122610177917086)) (node (lf 3162383) (lf 1044957169273602068) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293649) (lf 7084324429206577840156) (lf 53330676293649) (lf 53330676293649)) (node (lf 98531217785703672605851654) (lf 9150612004428334268512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726957799) (lf 936831191234035720) (lf 135805726957799) (lf 135805726957799)) (node (lf 3260743) (lf 891813891624452122) (lf 3260743) (lf 3260743)))) (node (node (node (lf 106507) (lf 3359103) (lf 122057199534118) (lf 106507)) (node (lf 26941055131661) (lf 8486511174787770613804) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297862) (lf 138001058529300) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811091) (lf 122059347279880) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 12483387450) (lf 972881985465417790) (lf 12013707411)) (node (lf 2523172) (lf 9150539929242110165056) (lf 2523172) (lf 2523172)) (node (lf 136904298930377) (lf 134701985955878) (lf 136904298930377) (lf 136904298930377)) (node (lf 893021) (lf 999903580276637708) (lf 893021) (lf 893021))) (node (node (lf 8043618172539877081226) (lf 1026940568519524363) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691389089) (lf 1026937271729553492) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709890896033) (lf 1130517869235929162) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277083) (lf 792716001010827286) (lf 3277083) (lf 3277083))) (node (node (lf 15101075617) (lf 954848891365916700) (lf 15101075617) (lf 15101075617)) (node (lf 57729259986953) (lf 136354877866086) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032807) (lf 101165807435784) (lf 8121032807) (lf 8121032807)) (node (lf 3490133) (lf 8560027928508030550048) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548875) (lf 3539297) (lf 999917875270189088) (lf 548875)) (node (lf 125905692565637) (lf 1116978477951549468) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979639883) (lf 134701985955848) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076801099) (lf 104457765699592) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 11611119757) (lf 981870490002604060) (lf 972886377069330470) (lf 11611119757)) (node (lf 97318390243469) (lf 8265006138411358617658) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586627) (lf 1130496975293464602) (lf 6107586627) (lf 6107586627)) (node (lf 2007253) (lf 7969660049559096819724) (lf 2007253) (lf 2007253))) (node (node (lf 1237015) (lf 1026930675263766600) (lf 1071984267011932264) (lf 1237015)) (node (lf 105015911276715) (lf 954873077937373256) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029675162) (lf 1130514568553513002) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1720444884832075838) (lf 7305649324896429572116) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 121506572181645) (lf 1117015861950873696) (lf 121506572181645) (lf 121506572181645)) (node (lf 1859779) (lf 1053967664244621398) (lf 1859779) (lf 1859779)) (node (lf 15504007331) (lf 792710503452475400) (lf 15504007331) (lf 15504007331)) (node (lf 3522861) (lf 972878684648833046) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597579) (lf 3178861) (lf 8560081973902582349860) (lf 1597579)) (node (lf 7046832167) (lf 8265042159511796252716) (lf 7046832167) (lf 7046832167)) (node (lf 1810635) (lf 138004682096648) (lf 1810635) (lf 1810635)) (node (lf 7315742765) (lf 936845484885409800) (lf 7315742765) (lf 7315742765))) (node (node (lf 1433759) (lf 94563771711499) (lf 936849888971980842) (lf 1433759)) (node (lf 7449485359) (lf 12482953274) (lf 7449485359) (lf 7449485359)) (node (lf 14832804051) (lf 138001058627616) (lf 14832804051) (lf 14832804051)) (node (lf 206716307161192) (lf 999883789067042828) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 118757994446996) (lf 1035944471588290644) (lf 8560262136579375169606) (lf 118757994446996)) (node (lf 4362592315) (lf 125357748158536) (lf 4362592315) (lf 4362592315)) (node (lf 1843421) (lf 1130534360165761072) (lf 1843421) (lf 1843421)) (node (lf 3547567) (lf 122058139926548) (lf 3547567) (lf 3547567))) (node (node (lf 12819112095) (lf 15704580202) (lf 12819112095) (lf 12819112095)) (node (lf 15369576581) (lf 125358956118106) (lf 15369576581) (lf 15369576581)) (node (lf 1892455) (lf 936830091722391560) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 7010483408616565243930) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1351813) (lf 3473785) (lf 8560181053094384680996) (lf 1351813)) (node (lf 129204227498147) (lf 1053936877918928940) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731147) (lf 1130517865075179532) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994831) (lf 972881979022753800) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 11879456909) (lf 954865381221548043) (lf 7674737344151785357360) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 136351925076026) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426882121) (lf 138001058660388) (lf 66526426882121) (lf 66526426882121)) (node (lf 9187586568371679461560) (lf 999892585160196108) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 120407194837147) (lf 125353654517846) (lf 120407194837147) (lf 120407194837147)) (node (lf 864796144299262110) (lf 8634058127770183745620) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585320401323098144) (lf 1103500668712976446) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3293455) (lf 999883789738131478) (lf 3293455) (lf 3293455))) (node (node (lf 10625756967207516225552) (lf 837755298369716252) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 127007486189767) (lf 9150639026026098540640) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805726941383) (lf 720660604922314760) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162443) (lf 7674737332057157451802) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1155211) (lf 3473791) (lf 936845484885409830) (lf 1155211)) (node (lf 26941055082509) (lf 1008900882987483180) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502259728) (lf 1130493676490096662) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007267) (lf 1044949469739221000) (lf 2007267) (lf 2007267))) (node (node (lf 14161207443) (lf 954868679756480523) (lf 936857586492899398) (lf 14161207443)) (node (lf 4228177943) (lf 105561572687936) (lf 4228177943) (lf 4228177943)) (node (lf 1117015867454554312) (lf 138001460477990) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2056413) (lf 8560181039900245147660) (lf 2056413) (lf 2056413))) (node (node (lf 15944730714125) (lf 1053962168901124186) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557171377) (lf 128657088397396) (lf 106115557171377) (lf 106115557171377)) (node (lf 9445746397716005191888) (lf 138003609157712) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3473693) (lf 972859988790001686) (lf 3473693) (lf 3473693))) (node (node (lf 2885984291) (lf 1116978477548617756) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745161) (lf 1117021358905032810) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047258185) (lf 122056528363528) (lf 7047258185) (lf 7047258185)) (node (lf 3424599) (lf 936836688792305696) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 855774093314932772) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 8412553061706957799468) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175328519692063694858) (lf 138001460477960) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 109412288167125515646877738) (lf 118753161691144) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 81605370723245044590002182) (lf 1035913685262712860) (lf 122059749982246) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 105565599039546) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569923) (lf 1130507970409906202) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 5682272791614206427148) (lf 8121147479) (lf 8121147479))) (node (node (lf 86871553228934) (lf 13422878792) (lf 8560181067388035842110) (lf 86871553228934)) (node (lf 9224227824150620029082) (lf 116561655005256) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 138001058758704) (lf 1810525) (lf 1810525)) (node (lf 17248821441) (lf 792714901499199508) (lf 17248821441) (lf 17248821441))) (node (node (lf 8117414157133615939724) (lf 1053967666459263076) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14161633475) (lf 15435874390) (lf 14161633475) (lf 14161633475)) (node (lf 59930430972003) (lf 936825693675814920) (lf 59930430972003) (lf 59930430972003)) (node (lf 3391797) (lf 8560145016600784257046) (lf 3391797) (lf 3391797)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 936849888569327652) (lf 7158066364012550996100)) (node (lf 7046733833) (lf 900814491930394668) (lf 7046733833) (lf 7046733833)) (node (lf 1810641) (lf 1130488178260787212) (lf 1810641) (lf 1810641)) (node (lf 1941739) (lf 1071953475719790600) (lf 1941739) (lf 1941739))) (node (node (lf 1187857) (lf 1035922481355735084) (lf 891813893100847152) (lf 1187857)) (node (lf 4228243495) (lf 981886981804605498) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406036) (lf 1130514567882424352) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303956299993) (lf 7305631306099873546252) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 118759605141652) (lf 14228185172) (lf 999917878491414608) (lf 118759605141652)) (node (lf 8523358271) (lf 128656283091016) (lf 8523358271) (lf 8523358271)) (node (lf 1810589) (lf 138002266783818) (lf 1810589) (lf 1810589)) (node (lf 3227913) (lf 999907978860085268) (lf 3227913) (lf 3227913))) (node (node (lf 14966579355) (lf 128652189614186) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276696379524) (lf 1035947769519194202) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 61029808365639) (lf 720658405899026440) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375425) (lf 765696601867206682) (lf 3375425) (lf 3375425)))) (node (node (node (lf 319495) (lf 3219847) (lf 8560226089090658467876) (lf 319495)) (node (lf 129205167022243) (lf 8265123224305089069100) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966989007) (lf 1103466581033435156) (lf 14966989007) (lf 14966989007)) (node (lf 1076488969238724782) (lf 909835981346619400) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14027202705) (lf 981886979388424203) (lf 7969930285327948841008) (lf 14027202705)) (node (lf 105564995961004) (lf 900825484362317888) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526963769417) (lf 1130517866685792292) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007723) (lf 999895883695128588) (lf 1007723) (lf 1007723))) (node (node (lf 102815008776339) (lf 1106006) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738356162593) (lf 8412724220483030745172) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025212065) (lf 1130534361105285182) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227925) (lf 999887088273063958) (lf 3227925) (lf 3227925))) (node (node (lf 15100813471) (lf 837755301054070812) (lf 15100813471) (lf 15100813471)) (node (lf 1035941177416278150) (lf 126459138850916) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1108013067185963206) (lf 891797393312530440) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3342667) (lf 999917874867535898) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1155085) (lf 109960223064075) (lf 104465953177638) (lf 1155085)) (node (lf 11068532859376786292772) (lf 9150611975841031946284) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14027448521) (lf 138001058545686) (lf 14027448521) (lf 14027448521)) (node (lf 2023651) (lf 5534689831825006821388) (lf 2023651) (lf 2023651))) (node (node (lf 1220629) (lf 1008911876090232843) (lf 1071965575314260038) (lf 1220629)) (node (lf 170432221462550) (lf 123158187999296) (lf 170432221462550) (lf 170432221462550)) (node (lf 12765696388745191374922) (lf 138002265882662) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2105565) (lf 999917873928011788) (lf 2105565) (lf 2105565))) (node (node (lf 10478164980977407000588) (lf 1117012563684425818) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197695665) (lf 14228111444) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746397715736690848) (lf 1103509466550960216) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3211553) (lf 7305676347593705472022) (lf 3211553) (lf 3211553))) (node (node (lf 12013838499) (lf 119857237147676) (lf 12013838499) (lf 12013838499)) (node (lf 14027399367) (lf 137998641561608) (lf 14027399367) (lf 14027399367)) (node (lf 136904835915977) (lf 792723697592205320) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342681) (lf 7305703374689027883040) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1044925280483065892) (lf 1335429)) (node (lf 385063) (lf 7822284272944942678060) (lf 385063) (lf 385063)) (node (lf 14698504387) (lf 138002265882632) (lf 14698504387) (lf 14698504387)) (node (lf 129207851638955) (lf 792726996127137800) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433745) (lf 10469212171) (lf 1044953867785797670) (lf 1433745)) (node (lf 8707655931444491223180) (lf 109963645616186) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132995624981) (lf 1130517866014703642) (lf 51132995624981) (lf 51132995624981)) (node (lf 1040503) (lf 6051225687487578062860) (lf 1040503) (lf 1040503))) (node (node (lf 12416458903) (lf 116557292945492) (lf 8560262132181328658494) (lf 12416458903)) (node (lf 12953559227) (lf 1117002666804428872) (lf 12953559227) (lf 12953559227)) (node (lf 6510321749) (lf 1103492971191943216) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 122055723106324) (lf 3195139) (lf 3195139))) (node (node (lf 2214846491) (lf 125353386295396) (lf 2214846491) (lf 2214846491)) (node (lf 15369576643) (lf 16643981398) (lf 15369576643) (lf 15369576643)) (node (lf 1603338648727339044) (lf 675621309442588680) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3522869) (lf 8560181045397803286550) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409392645) (lf 3473779) (lf 1071957877390688292) (lf 1409392645)) (node (lf 1400875) (lf 8412670155297269645356) (lf 1400875) (lf 1400875)) (node (lf 1810573) (lf 137998104838156) (lf 1810573) (lf 1810573)) (node (lf 1941677) (lf 114361557975048) (lf 1941677) (lf 1941677))) (node (node (lf 5435957261) (lf 11543085067) (lf 122058140155952) (lf 5435957261)) (node (lf 12819243183) (lf 125356808634426) (lf 12819243183) (lf 12819243183)) (node (lf 12618104419557713788998) (lf 1130534359092019232) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 136905775325369) (lf 792710503452688396) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 50031738740763) (lf 116557293273172) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216705567) (lf 981901273039814740) (lf 69823216705567) (lf 69823216705567)) (node (lf 1008928926708908190) (lf 118759604838488) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195149) (lf 999913476418306068) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140627843104918) (lf 1106046) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 56630151028807) (lf 136354072559706) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563847118798886) (lf 792716001010696200) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 122056125759514) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899020805) (lf 3441021) (lf 8781695104366632828964) (lf 4899020805)) (node (lf 8633913990596238000266) (lf 119858310889516) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040714443) (lf 137998641709076) (lf 16040714443) (lf 16040714443)) (node (lf 1007735) (lf 1044943972181000200) (lf 1007735) (lf 1007735))) (node (node (lf 1812111379) (lf 1035930178205564986) (lf 8560262124484747264048) (lf 1812111379)) (node (lf 105564995944592) (lf 8265096213702441074752) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101272277) (lf 1103509463061299236) (lf 15101272277) (lf 15101272277)) (node (lf 2056411) (lf 972878683977744396) (lf 2056411) (lf 2056411))) (node (node (lf 6862900449933387776138) (lf 9060728918) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926222913568) (lf 8486529211176512684116) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345490641) (lf 1103500669249847366) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277079) (lf 828752501456273430) (lf 3277079) (lf 3277079))) (node (node (lf 106113677893777) (lf 109961632350236) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729796874311) (lf 1053967665586847844) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755045) (lf 1044919782924828680) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342673) (lf 7305649331493499338784) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9887652990688889487364) (lf 864776894657298443) (lf 118759604551718) (lf 9887652990688889487364)) (node (lf 103915728511147) (lf 9150638997438796218412) (lf 103915728511147) (lf 103915728511147)) (node (lf 15101206673) (lf 1130514567211335702) (lf 15101206673) (lf 15101206673)) (node (lf 2056403) (lf 666609713215078412) (lf 2056403) (lf 2056403))) (node (node (lf 10182981046450943836164) (lf 12885426187) (lf 972891881070067792) (lf 10182981046450943836164)) (node (lf 34638576050203) (lf 1026926276613275712) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696388194831515674) (lf 138003205521446) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2007229) (lf 693635709025861652) (lf 2007229) (lf 2007229))) (node (node (lf 103914654638235) (lf 1026943869403299936) (lf 103914654638235) (lf 103914654638235)) (node (lf 9445602264933595545760) (lf 1053962166686400598) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7181475939) (lf 1130534363923857512) (lf 7181475939) (lf 7181475939)) (node (lf 3408169) (lf 7674638250666331865110) (lf 3408169) (lf 3408169))) (node (node (lf 1017911383730454691) (lf 125354795368476) (lf 1017911383730454691) (lf 1017911383730454691)) (node (lf 128107132035271) (lf 137999044263944) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108541542600) (lf 909817289648668680) (lf 128108541542600) (lf 128108541542600)) (node (lf 3490139) (lf 122058140024864) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 999907979665391648) (lf 155653)) (node (lf 827429) (lf 1053928083168247836) (lf 827429) (lf 827429)) (node (lf 128107668971721) (lf 16441982984) (lf 128107668971721) (lf 128107668971721)) (node (lf 61030211084363) (lf 93461307244552) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 95118293049477) (lf 85770967367708) (lf 122058541875238) (lf 95118293049477)) (node (lf 130303739125925) (lf 7379562422871689527354) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107603027) (lf 1103472078994309146) (lf 6107603027) (lf 6107603027)) (node (lf 9224480056518695862450) (lf 7305577262904345001996) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14295408773) (lf 981894678989979720) (lf 1044953873154637912) (lf 14295408773)) (node (lf 105016045559979) (lf 136352327729216) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245001371) (lf 138001058709546) (lf 122610245001371) (lf 122610245001371)) (node (lf 1720444884832141422) (lf 7010483405318030360596) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 103914654638221) (lf 15033491552) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630403) (lf 15033172054) (lf 1630403) (lf 1630403)) (node (lf 15369789603) (lf 738667307118723080) (lf 15369789603) (lf 15369789603)) (node (lf 3260715) (lf 891813891356016662) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597575) (lf 3457387) (lf 7305703376888051138596) (lf 1597575)) (node (lf 2617548809) (lf 864785694911365164) (lf 2617548809) (lf 2617548809)) (node (lf 8634058124478159274122) (lf 16846143496) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444022773874507946) (lf 855780690384781320) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1302663) (lf 837764092583575563) (lf 7305703380186586021930) (lf 1302663)) (node (lf 3288719403) (lf 954865384040333370) (lf 3288719403) (lf 3288719403)) (node (lf 1531274456545771540) (lf 137999447015456) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 16645021926) (lf 7010456379322219577356) (lf 16645021926) (lf 16645021926))) (node (node (lf 14564139157) (lf 1008922873824018516) (lf 999913479773749318) (lf 14564139157)) (node (lf 12684992669) (lf 123158724870216) (lf 12684992669) (lf 12684992669)) (node (lf 1810651) (lf 138003608895536) (lf 1810651) (lf 1810651)) (node (lf 3416479) (lf 8560081965106489327636) (lf 3416479) (lf 3416479))) (node (node (lf 4228112407) (lf 1117019160754192486) (lf 4228112407) (lf 4228112407)) (node (lf 1646725) (lf 123159932829786) (lf 1646725) (lf 1646725)) (node (lf 15906709733) (lf 101165002031112) (lf 15906709733) (lf 15906709733)) (node (lf 3359035) (lf 999917874599100438) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1155205) (lf 3408249) (lf 7674737337554715590692) (lf 1155205)) (node (lf 102816082665643) (lf 981879282807259180) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 1103490769752735756) (lf 5436465223) (lf 5436465223)) (node (lf 13503516619794991923246) (lf 891817184522125320) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5436088337) (lf 864793392365174842) (lf 999903582692556848) (lf 5436088337)) (node (lf 1450033) (lf 128655343566906) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 792723702625468452) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812360920) (lf 1044912086343532556) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85232590957989897410068490) (lf 123154362794070) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144299262110) (lf 1117009263874195540) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1843297) (lf 1130512370872401982) (lf 1843297) (lf 1843297)) (node (lf 3211535) (lf 5903651740395191353366) (lf 3211535) (lf 3211535))) (node (node (lf 10625612834976808796176) (lf 8633850931400998748188) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217821732469624815622) (lf 1026943868799320160) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777095) (lf 972859988789870600) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342663) (lf 936849887898239002) (lf 3342663) (lf 3342663)))) (node (node (node (lf 221195) (lf 3383707) (lf 101166881308710) (lf 221195)) (node (lf 24741897609229) (lf 8634085127377715462188) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 1130534358286712852) (lf 1712209) (lf 1712209)) (node (lf 1666398940256026706) (lf 1044946171204288520) (lf 1666398940256026706) (lf 1666398940256026706))) (node (node (lf 14161191059) (lf 102263910547514) (lf 122058542874686) (lf 14161191059)) (node (lf 2523156) (lf 954868682575216704) (lf 2523156) (lf 2523156)) (node (lf 15101272265) (lf 138000520839206) (lf 15101272265) (lf 15101272265)) (node (lf 208915397443676) (lf 7674737324360576057356) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1286173) (lf 1026940571136852058) (lf 1286173) (lf 1286173)) (node (lf 141300197744825) (lf 8634112170965712289876) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345441489) (lf 138003609108554) (lf 141302345441489) (lf 141302345441489)) (node (lf 3375389) (lf 101165136396310) (lf 3375389) (lf 3375389))) (node (node (lf 8265006124671624773776) (lf 981870486714236956) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57730333810761) (lf 15436071014) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274569) (lf 891800691847462920) (lf 7047274569) (lf 7047274569)) (node (lf 3539285) (lf 792721498568966176) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286739) (lf 3375461) (lf 765702099425345572) (lf 286739)) (node (lf 94569074278532) (lf 7084387488397454164012) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979607107) (lf 138000520839176) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076604459) (lf 108856349081608) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 6346382602072256233604) (lf 1008892087498440732) (lf 122059078811686) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 8412580091001303466042) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698586323) (lf 1130500273828397082) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 999880490532110348) (lf 2023543) (lf 2023543))) (node (node (lf 5838659603) (lf 1035937874518523976) (lf 7674737351848366751806) (lf 5838659603)) (node (lf 105015911211163) (lf 8265096218100487585864) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029609626) (lf 1130517867088445482) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093884496544902529086) (lf 7674584206371291693076) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6936696433977169445004) (lf 123154363039840) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13624729795) (lf 15301640278) (lf 13624729795) (lf 13624729795)) (node (lf 15772442819) (lf 101164465094664) (lf 15772442819) (lf 15772442819)) (node (lf 3178801) (lf 122058139942934) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3285391) (lf 8781442902787499622436) (lf 1335443)) (node (lf 7046750217) (lf 8633977040986658373676) (lf 7046750217) (lf 7046750217)) (node (lf 1941707) (lf 1103463281961631756) (lf 1941707) (lf 1941707)) (node (lf 7315693613) (lf 972874282441244680) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695903) (lf 981879282806915083) (lf 1044936280029069354) (lf 1695903)) (node (lf 3154468903) (lf 8486484160886587736122) (lf 3154468903) (lf 3154468903)) (node (lf 14295916693) (lf 1130507970812559392) (lf 14295916693) (lf 14295916693)) (node (lf 206716307161176) (lf 6272613637970259607564) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 972878685320429716) (lf 1053958870097805396) (lf 1044957172629045318) (lf 972878685320429716)) (node (lf 35738356244527) (lf 9150611991234194735176) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101304989) (lf 134702926594110) (lf 15101304989) (lf 15101304989)) (node (lf 3383707) (lf 999903580813508628) (lf 3383707) (lf 3383707))) (node (node (lf 14966595743) (lf 15704342539) (lf 14966595743) (lf 14966595743)) (node (lf 1876181) (lf 1026940570264436826) (lf 1876181) (lf 1876181)) (node (lf 61029942616135) (lf 972858889278226440) (lf 61029942616135) (lf 61029942616135)) (node (lf 3506491) (lf 7305631313796454940698) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3506553) (lf 8560199067492894195748) (lf 1105927)) (node (lf 129205167038635) (lf 11543429164) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731143) (lf 1103500665357533196) (lf 7449731143) (lf 7449731143)) (node (lf 131407411994799) (lf 122058541875208) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14026940557) (lf 102263641784378) (lf 7969885249331675054128) (lf 14026940557)) (node (lf 106114751783085) (lf 12483280954) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287332425) (lf 1130507971080994852) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445854496202495295672) (lf 828759097855049740) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 102814874558611) (lf 126452897726550) (lf 102814874558611) (lf 102814874558611)) (node (lf 105565935485086) (lf 119860995244116) (lf 105565935485086) (lf 105565935485086)) (node (lf 1585320401323032608) (lf 1130522266477199422) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3326223) (lf 720658406301761558) (lf 3326223) (lf 3326223))) (node (node (lf 10805829789) (lf 8412553052910864777244) (lf 10805829789) (lf 10805829789)) (node (lf 927851487757353094) (lf 1053965466563592288) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870068535266394310) (lf 738675003700232200) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195211) (lf 7969885237237047148570) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1269899) (lf 3506559) (lf 972874282441244710) (lf 1269899)) (node (lf 59926672416781) (lf 8486529189186280128556) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513254010252492816) (lf 137998775926806) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007251) (lf 122060286918664) (lf 2007251) (lf 2007251))) (node (node (lf 12013756563) (lf 105562176667712) (lf 972886383511928902) (lf 12013756563)) (node (lf 7986470935) (lf 119859653066816) (lf 7986470935) (lf 7986470935)) (node (lf 1794139) (lf 134703462531110) (lf 1794139) (lf 1794139)) (node (lf 2056381) (lf 999910177346502668) (lf 2056381) (lf 2056381))) (node (node (lf 18143888187405) (lf 14630469643) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171361) (lf 9150639019429028773972) (lf 106115557171361) (lf 106115557171361)) (node (lf 8302034753247350751392) (lf 1103509466014089296) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3490077) (lf 122055857324054) (lf 3490077) (lf 3490077))) (node (node (lf 2886000675) (lf 85770363387932) (lf 2886000675) (lf 2886000675)) (node (lf 12101532535098593321030) (lf 16644030584) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 8121032777) (lf 1044923081459761160) (lf 8121032777) (lf 8121032777)) (node (lf 3490135) (lf 1044923081459810336) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1106053) (lf 3506533) (lf 891802890870767652) (lf 1106053)) (node (lf 1026915284114751620) (lf 8633913990591875072044) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 134703462531080) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176132714901618730) (lf 14898479112) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1187979) (lf 1053928084040663068) (lf 1044949469739221030) (lf 1187979)) (node (lf 130303739076749) (lf 9150449853951027707962) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 1103490770692259866) (lf 14698569875) (lf 14698569875)) (node (lf 991351) (lf 7305586270103599759372) (lf 991351) (lf 991351))) (node (node (lf 10805764245) (lf 13422911560) (lf 7969930293024530235454) (lf 10805764245)) (node (lf 9224227824150619963546) (lf 9150539933640156676168) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510321755) (lf 1130507971886301232) (lf 6510321755) (lf 6510321755)) (node (lf 141303889002688) (lf 101165002178580) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 8117414155484147122316) (lf 15301640199) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235375299) (lf 126452293746774) (lf 15235375299) (lf 15235375299)) (node (lf 57731139264549) (lf 972854491231649800) (lf 57731139264549) (lf 57731139264549)) (node (lf 3424565) (lf 7674737329858134196246) (lf 3424565) (lf 3424565)))) (node (node (node (lf 872488965) (lf 3359091) (lf 972878685588357156) (lf 872488965)) (node (lf 7046832137) (lf 954857684774584364) (lf 7046832137) (lf 7046832137)) (node (lf 1941713) (lf 1130491476795719692) (lf 1941713) (lf 1941713)) (node (lf 15906726061) (lf 104465953177608) (lf 15906726061) (lf 15906726061))) (node (node (lf 1140957193) (lf 1035922481624170540) (lf 909828291610361904) (lf 1140957193)) (node (lf 7449468967) (lf 8634085135074296856634) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 1130517866417356832) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956299961) (lf 7010501415318493364236) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1269787) (lf 14227767307) (lf 8560262142076933308496) (lf 1269787)) (node (lf 4228341807) (lf 1053952272424058952) (lf 4228341807) (lf 4228341807)) (node (lf 123710025195727) (lf 134704134553680) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260681) (lf 8560181044298291658772) (lf 3260681) (lf 3260681))) (node (node (lf 12819095703) (lf 16644104312) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 128657491050586) (lf 1630279) (lf 1630279)) (node (lf 56631493189671) (lf 738672804676943880) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408193) (lf 101165404831770) (lf 3408193) (lf 3408193)))) (node (node (node (lf 581639) (lf 3375485) (lf 999917875538624548) (lf 581639)) (node (lf 6862972516324592599178) (lf 8412697176895033917484) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040730831) (lf 1130488178797658132) (lf 16040730831) (lf 16040730831)) (node (lf 131407344681134) (lf 936857579513495560) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 936845490254913676) (lf 981886982677020730) (lf 999913478297354288) (lf 936845490254913676)) (node (lf 97318457409680) (lf 109964048269376) (lf 97318457409680) (lf 97318457409680)) (node (lf 12691900403601495457864) (lf 1103500666968145956) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1007707) (lf 8560081960708442816524) (lf 1007707) (lf 1007707))) (node (node (lf 120407194820755) (lf 704523) (lf 120407194820755) (lf 120407194820755)) (node (lf 175926223028272) (lf 8634085149367948017748) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025179345) (lf 1130514570432561222) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162391) (lf 738672804811276310) (lf 3162391) (lf 3162391))) (node (node (lf 10805813393) (lf 8633941003393546321948) (lf 10805813393) (lf 10805813393)) (node (lf 1035941177349128326) (lf 1035953267077333092) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108016365787996358) (lf 909811792090447880) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3178833) (lf 738678302369415200) (lf 3178833) (lf 3178833)))) (node (node (node (lf 24740957921293) (lf 9060401163) (lf 108863999754278) (lf 24740957921293)) (node (lf 11068532857727317475340) (lf 1026915281496997932) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15101206735) (lf 1130507970141470742) (lf 15101206735) (lf 15101206735)) (node (lf 2023635) (lf 5682263784414951669772) (lf 2023635) (lf 2023635))) (node (node (lf 5704425491) (lf 1035933476472012864) (lf 936859785516154954) (lf 5704425491)) (node (lf 16711688377) (lf 1008911878103760960) (lf 16711688377) (lf 16711688377)) (node (lf 12765696388745191374874) (lf 134704133701670) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2105533) (lf 1071978766501003276) (lf 2105533) (lf 2105533))) (node (node (lf 10478164982626875768844) (lf 119855828156506) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 141300197695649) (lf 1117009264277127252) (lf 141300197695649) (lf 141300197695649)) (node (lf 9445746396616225063072) (lf 134705745477736) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3244321) (lf 828759098526138390) (lf 3244321) (lf 3244321))) (node (node (lf 15235063971) (lf 8412724189696705167388) (lf 15235063971) (lf 15235063971)) (node (lf 14564270279) (lf 134700240912392) (lf 14564270279) (lf 14564270279)) (node (lf 136904835899593) (lf 101166075904008) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359067) (lf 8560081971703559094304) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3539303) (lf 6494019616045590200356) (lf 1597573)) (node (lf 843815) (lf 8265006130714777223212) (lf 843815) (lf 843815)) (node (lf 15772246211) (lf 134704133701640) (lf 15772246211) (lf 15772246211)) (node (lf 9224444023324234498250) (lf 101166478606344) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1695889) (lf 10470121500) (lf 1071975465952673830) (lf 1695889)) (node (lf 8707709976289488486540) (lf 900822188511789114) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51133264076821) (lf 138003608715290) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986798679) (lf 693631310979350540) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942551) (lf 116554004594699) (lf 1044957172092174398) (lf 14563942551)) (node (lf 12685107373) (lf 8634058121173113978952) (lf 12685107373) (lf 12685107373)) (node (lf 6510321693) (lf 1130514568956166192) (lf 6510321693) (lf 6510321693)) (node (lf 3227907) (lf 1044916484390043668) (lf 3227907) (lf 3227907))) (node (node (lf 2214846487) (lf 1053968765970890854) (lf 2214846487) (lf 2214846487)) (node (lf 1745091) (lf 1032278) (lf 1745091) (lf 1745091)) (node (lf 1603340847750594596) (lf 720657306387382280) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3359031) (lf 7674755344256643710998) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3506547) (lf 7305766427282834440228) (lf 2483134469)) (node (lf 58827831877675) (lf 8634031084182186917932) (lf 58827831877675) (lf 58827831877675)) (node (lf 1941645) (lf 1130496974353940492) (lf 1941645) (lf 1941645)) (node (lf 1957999) (lf 118759604551688) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 11543863340) (lf 1044936280431722544) (lf 2214731785)) (node (lf 16040468655) (lf 1026922978078392378) (lf 16040468655) (lf 16040468655)) (node (lf 12618104419557713788950) (lf 134701180567588) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141303956185305) (lf 101164465307660) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 50031738707987) (lf 116556688949259) (lf 50031738707987) (lf 50031738707987)) (node (lf 8523341871) (lf 1008922871206690900) (lf 8523341871) (lf 8523341871)) (node (lf 123160269373598) (lf 138003206307928) (lf 123160269373598) (lf 123160269373598)) (node (lf 3244301) (lf 8560226080294565445652) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 1032203) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 14630764634) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214755541699262988326) (lf 101165136265224) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3162439) (lf 6494019610548032061466) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4899086345) (lf 3473789) (lf 792726996127137830) (lf 4899086345)) (node (lf 8633913991695749628042) (lf 9150566939844758159404) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966972615) (lf 1130496974890811412) (lf 14966972615) (lf 14966972615)) (node (lf 974947) (lf 1071965570347876360) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 1053944576715079738) (lf 891817192172601406) (lf 1812127763)) (node (lf 12550824099) (lf 8412670166292385923136) (lf 12550824099) (lf 12550824099)) (node (lf 136903762026697) (lf 1044925281758674980) (lf 136903762026697) (lf 136903762026697)) (node (lf 2056379) (lf 122058139861004) (lf 2056379) (lf 2056379))) (node (node (lf 8043492070650799079562) (lf 8456421387) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691421881) (lf 8634103163766457532500) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025113761) (lf 138003609075782) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162395) (lf 7305649325995941199894) (lf 3162395) (lf 3162395))) (node (node (lf 123705863938193) (lf 954848888681562140) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535120453641) (lf 136354743648356) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273498697) (lf 738678302235164680) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375445) (lf 7674584212968361459744) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9887652997285959254020) (lf 900805696441352220) (lf 14899675174) (lf 9887652997285959254020)) (node (lf 97318390292621) (lf 1053936879261270060) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085524113) (lf 138003608682518) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056371) (lf 6272559594774731063308) (lf 2056371) (lf 2056371))) (node (node (lf 10537312403) (lf 12886040640) (lf 122059750834256) (lf 10537312403)) (node (lf 1414197357364863018) (lf 126456722931776) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 122610379350171) (lf 16846143526) (lf 122610379350171) (lf 122610379350171)) (node (lf 1941725) (lf 6272586620770541846548) (lf 1941725) (lf 1941725))) (node (node (lf 86322065875085) (lf 1026943869671735392) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602264933595480224) (lf 14630469718) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6778806307) (lf 666609712007053320) (lf 6778806307) (lf 6778806307)) (node (lf 3457321) (lf 7969786155846221561878) (lf 3457321) (lf 3457321))) (node (node (lf 1351717) (lf 1026906485403975708) (lf 1351717) (lf 1351717)) (node (lf 128107668906183) (lf 134700912082952) (lf 128107668906183) (lf 128107668906183)) (node (lf 1117020816129425608) (lf 936838887815544840) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539291) (lf 1044936279357980704) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 8560181050895361425440) (lf 548869)) (node (lf 6778363941) (lf 136349911810076) (lf 6778363941) (lf 6778363941)) (node (lf 1044953874766045382) (lf 16844636168) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 61030211084331) (lf 96760244781064) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 10537246853) (lf 85767678558219) (lf 1044939574134423590) (lf 10537246853)) (node (lf 103915460059277) (lf 7822284280641524072506) (lf 103915460059277) (lf 103915460059277)) (node (lf 5704933443) (lf 1130493676758532122) (lf 5704933443) (lf 5704933443)) (node (lf 2040053) (lf 7453151215494289850380) (lf 2040053) (lf 2040053))) (node (node (lf 117108525670533) (lf 981894675969933323) (lf 1071975470918910040) (lf 117108525670533)) (node (lf 105016045559963) (lf 12885934144) (lf 105016045559963) (lf 105016045559963)) (node (lf 120410684874907) (lf 1130507971483648042) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093884496544902529086) (lf 999887088138846228) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 121506840682637) (lf 15033171979) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663171) (lf 1117015860944044118) (lf 1663171) (lf 1663171)) (node (lf 15772475619) (lf 76968364179464) (lf 15772475619) (lf 15772475619)) (node (lf 3309867) (lf 909828289865531414) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3506539) (lf 7674638258362913259556) (lf 1204363)) (node (lf 7046750245) (lf 7822320301741961707564) (lf 7046750245) (lf 7046750245)) (node (lf 1712331) (lf 134705744510984) (lf 1712331) (lf 1712331)) (node (lf 1941613) (lf 891809487940616200) (lf 1941613) (lf 1941613))) (node (node (lf 1433735) (lf 864785690750451723) (lf 855785095679164458) (lf 1433735)) (node (lf 3288719399) (lf 1026922976333447226) (lf 3288719399) (lf 3288719399)) (node (lf 1531274456747122708) (lf 1130496975696117792) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 2039929) (lf 7305604284502109274124) (lf 2039929) (lf 2039929))) (node (node (lf 14564139169) (lf 1008922874092453972) (lf 8560226107782356140102) (lf 14564139169)) (node (lf 864795044787617948) (lf 9150593976835685220424) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 14832853149) (lf 1103509463866605616) (lf 14832853149) (lf 14832853149)) (node (lf 3449251) (lf 891813891221798932) (lf 3449251) (lf 3449251))) (node (node (lf 10805829787) (lf 126452897923174) (lf 10805829787) (lf 10805829787)) (node (lf 15369674953) (lf 9150593986731289870426) (lf 15369674953) (lf 15369674953)) (node (lf 15638241445) (lf 855765297221763080) (lf 15638241445) (lf 15638241445)) (node (lf 3391803) (lf 720660605325017114) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 7969885242734605287460) (lf 11074183301)) (node (lf 129204361732267) (lf 1008900880974135340) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449747535) (lf 1130512367516958732) (lf 7449747535) (lf 7449747535)) (node (lf 13503584176538181550126) (lf 909831583300042760) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5436219409) (lf 900822189115768890) (lf 8560145030894435418160) (lf 5436219409)) (node (lf 4362477615) (lf 9150639005135377612858) (lf 4362477615) (lf 4362477615)) (node (lf 53332287348809) (lf 1130500274499485732) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445854497302812360888) (lf 828755799320117260) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 87421711769747) (lf 123154631229526) (lf 87421711769747) (lf 87421711769747)) (node (lf 105565935583406) (lf 116556688965716) (lf 105565935583406) (lf 105565935583406)) (node (lf 53332287299617) (lf 1130514569895690302) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244303) (lf 828747003898052630) (lf 3244303) (lf 3244303))) (node (node (lf 10625756950164884652048) (lf 94568469331996) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217821735768226848774) (lf 126458870415456) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805324288199) (lf 122055857192968) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408201) (lf 122058139975706) (lf 3408201) (lf 3408201)))) (node (node (node (lf 352267) (lf 3408255) (lf 855780690384781350) (lf 352267)) (node (lf 59926403964965) (lf 123156845821996) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412361) (lf 1130488178931875862) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023669) (lf 972891874627551240) (lf 2023669) (lf 2023669))) (node (node (lf 10403111059) (lf 900825487650652224) (lf 1044939579503476798) (lf 10403111059)) (node (lf 20669825044) (lf 1008911876090413120) (lf 20669825044) (lf 20669825044)) (node (lf 16711950553) (lf 16443179046) (lf 16711950553) (lf 16711950553)) (node (lf 2105595) (lf 7969885229540465754124) (lf 2105595) (lf 2105595))) (node (node (lf 18143888236565) (lf 1035947770123173978) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691323553) (lf 126458065109076) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709622460577) (lf 1130534361910591562) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391773) (lf 891795194289373206) (lf 3391773) (lf 3391773))) (node (node (lf 1335331) (lf 1026906483659030556) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 136355146301546) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500738633) (lf 936836688792256520) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359063) (lf 101165807484960) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548883) (lf 3391845) (lf 792723697592221732) (lf 548883)) (node (lf 125355869642914) (lf 7822257251347178405932) (lf 125355869642914) (lf 125355869642914)) (node (lf 12175256455500754599946) (lf 16443179016) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 109412288176133265261609034) (lf 111055640772616) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 253969) (lf 1008892087766876188) (lf 1044943972181000230) (lf 253969)) (node (lf 103915728511117) (lf 8486367067296275890234) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916739) (lf 134702523695130) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 8559955859918876213260) (lf 8523817079) (lf 8523817079))) (node (node (lf 5838725143) (lf 1053952273028038728) (lf 7969885257028256448574) (lf 5838725143)) (node (lf 102816351084699) (lf 8412670170690432434248) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224362949183415074970) (lf 138003608846378) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17249018081) (lf 999889287162134548) (lf 17249018081) (lf 17249018081))) (node (node (lf 8117288054694580748428) (lf 123153758814219) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14161600707) (lf 1117018059967332438) (lf 14161600707) (lf 14161600707)) (node (lf 15772442787) (lf 891789696731021320) (lf 15772442787) (lf 15772442787)) (node (lf 3309873) (lf 1044936278686892054) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597587) (lf 3309935) (lf 855785095276511268) (lf 1597587)) (node (lf 3288637449) (lf 109962706092076) (lf 3288637449) (lf 3288637449)) (node (lf 1663117) (lf 1130484879725854732) (lf 1663117) (lf 1663117)) (node (lf 1639370194860933164) (lf 122057602236424) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1695919) (lf 1008900883591462956) (lf 7674737340853250474026) (lf 1695919)) (node (lf 4228243499) (lf 8634058113476532584506) (lf 4228243499) (lf 4228243499)) (node (lf 14832836821) (lf 1103490771094913056) (lf 14832836821) (lf 14832836821)) (node (lf 206716307046488) (lf 828750301761896460) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 118759605059732) (lf 1053958870366240852) (lf 8781695123058330501190) (lf 118759605059732)) (node (lf 69823350956091) (lf 126457259802696) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810645) (lf 138001461477438) (lf 1810645) (lf 1810645)) (node (lf 3178761) (lf 7674737328758622568468) (lf 3178761) (lf 3178761))) (node (node (lf 10671579287) (lf 15704612970) (lf 10671579287) (lf 10671579287)) (node (lf 1745029) (lf 8634112174264247173210) (lf 1745029) (lf 1745029)) (node (lf 61029942616103) (lf 122055722958856) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522875) (lf 6272631660065350516762) (lf 3522875) (lf 3522875)))) (node (node (node (lf 73735) (lf 3539321) (lf 7969930278730879074340) (lf 73735)) (node (lf 102816082649251) (lf 1116987273641639980) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448523) (lf 138003608600588) (lf 14027448523) (lf 14027448523)) (node (lf 131407344877774) (lf 1044939574134423560) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 11879587985) (lf 102260353220619) (lf 999907980739133488) (lf 11879587985)) (node (lf 106114751766673) (lf 1116994970625966138) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769429) (lf 1130512369127571492) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056315) (lf 7010555458514021908492) (lf 2056315) (lf 2056315))) (node (node (lf 120407060603027) (lf 128649974693899) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015844126878) (lf 9150566961834990714964) (lf 105015844126878) (lf 105015844126878)) (node (lf 123710025212121) (lf 138003609010238) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178773) (lf 7305631311597431685142) (lf 3178773) (lf 3178773))) (node (node (lf 106113677910173) (lf 8633913981795782049820) (lf 106113677910173) (lf 106113677910173)) (node (lf 8486430125394151096454) (lf 136354475212896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365787996386) (lf 765696601867108360) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3244363) (lf 999907979262738458) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1400971) (lf 3539327) (lf 1044931877552914470) (lf 1400971)) (node (lf 59926403915789) (lf 8634103141776224976940) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513262256791076880) (lf 1130496975025029142) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2007219) (lf 1044953867785797640) (lf 2007219) (lf 2007219))) (node (node (lf 14161240211) (lf 981890277923356683) (lf 122059079745606) (lf 14161240211)) (node (lf 170432221659174) (lf 981890280339488832) (lf 170432221659174) (lf 170432221659174)) (node (lf 51133398212635) (lf 138001997414438) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105589) (lf 7969930265536739541004) (lf 2105589) (lf 2105589))) (node (node (lf 10478164982626875818004) (lf 14630871130) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115557105825) (lf 1053958869493825620) (lf 106115557105825) (lf 106115557105825)) (node (lf 9445746397716005191840) (lf 1130534362313244752) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3522845) (lf 1044917583901671446) (lf 3522845) (lf 3522845))) (node (node (lf 6644097059) (lf 8265123215508996046876) (lf 6644097059) (lf 6644097059)) (node (lf 12101532530700077023240) (lf 137998104625160) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 136904835916005) (lf 90162503909384) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178841) (lf 828755800662294560) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138821) (lf 3539301) (lf 936838887815561252) (lf 1138821)) (node (lf 125355869642884) (lf 102266124582956) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698537163) (lf 138001997414408) (lf 14698537163) (lf 14698537163)) (node (lf 131407411962027) (lf 127550328455176) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1187975) (lf 10469212167) (lf 1071971067906097190) (lf 1187975)) (node (lf 6936768500368374268044) (lf 8043681238323460374586) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 981901281160872082) (lf 1130512368456482842) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8523800679) (lf 7674521151578461880332) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416376981) (lf 1117002667811340360) (lf 999913479236878398) (lf 12416376981)) (node (lf 9224218816401005428890) (lf 1026930672914841672) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241869909) (lf 1103490772168654896) (lf 6241869909) (lf 6241869909)) (node (lf 3162371) (lf 891794094777745428) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615890572) (lf 15301640203) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1646787) (lf 1117021358502264918) (lf 1646787) (lf 1646787)) (node (lf 1603340847951945826) (lf 122055186022408) (lf 1603340847951945826) (lf 1603340847951945826)) (node (lf 3473717) (lf 7969885235038023893014) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409359877) (lf 3391859) (lf 122058140057636) (lf 1409359877)) (node (lf 1333122667527847972) (lf 8043735273822407524396) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1712269) (lf 1103472078054785036) (lf 1712269) (lf 1712269)) (node (lf 1941733) (lf 108863999754248) (lf 1941733) (lf 1941733))) (node (node (lf 2214731789) (lf 1053936880133685292) (lf 936849889374634032) (lf 2214731789)) (node (lf 7449600047) (lf 123157785346106) (lf 7449600047) (lf 7449600047)) (node (lf 47834326425623) (lf 1103500666699710496) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775456473) (lf 7305649320498383061004) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 50029725442067) (lf 14228217940) (lf 1044957173837004888) (lf 50029725442067)) (node (lf 4228341791) (lf 136352864600136) (lf 4228341791) (lf 4228341791)) (node (lf 123710025195679) (lf 138002669437008) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326217) (lf 999910177883373588) (lf 3326217) (lf 3326217))) (node (node (lf 14966579351) (lf 16643981323) (lf 14966579351) (lf 14966579351)) (node (lf 47833655337027) (lf 9150639022727563657306) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029808136231) (lf 82465922400264) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440961) (lf 891797393312628762) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1237127) (lf 3391869) (lf 8560262117887677497380) (lf 1237127)) (node (lf 8633859947400709554314) (lf 8486484153190006341676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893198023) (lf 1103472078591655956) (lf 13893198023) (lf 13893198023)) (node (lf 131407076245678) (lf 972886377069330440) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1204243) (lf 1026922976333217803) (lf 8560226095687728234544) (lf 1204243)) (node (lf 864788446912544912) (lf 900825487046672448) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12691900407449987498056) (lf 134705073913892) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1007675) (lf 891813890684928012) (lf 1007675) (lf 1007675))) (node (node (lf 120409073901723) (lf 1138774) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926223028256) (lf 123159530176596) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345490649) (lf 1103496271203270726) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211543) (lf 6272631657866327261206) (lf 3211543) (lf 3211543))) (node (node (lf 12953329821) (lf 105563585773596) (lf 12953329821) (lf 12953329821)) (node (lf 1646665) (lf 128658162139236) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846534) (lf 936833390257324040) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3211601) (lf 6493992592248802672672) (lf 3211601) (lf 3211601)))) (node (node (node (lf 80999653353768227677749252) (lf 123154362793995) (lf 111063023042598) (lf 80999653353768227677749252)) (node (lf 11068532859376786243596) (lf 126455380754476) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15101206729) (lf 1103490770423824406) (lf 15101206729) (lf 15101206729)) (node (lf 2023603) (lf 5903624713299868942348) (lf 2023603) (lf 2023603))) (node (node (lf 5704491029) (lf 1035933476740448320) (lf 122059348181066) (lf 5704491029)) (node (lf 16644571321) (lf 8486529200181396406336) (lf 16644571321) (lf 16644571321)) (node (lf 12765696388745191309338) (lf 138002668584998) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2007277) (lf 5682272796012252938260) (lf 2007277) (lf 2007277))) (node (node (lf 88521223397525) (lf 119855223881739) (lf 88521223397525) (lf 88521223397525)) (node (lf 141300197630113) (lf 1008926169741606998) (lf 141300197630113) (lf 141300197630113)) (node (lf 1859683) (lf 138004683014254) (lf 1859683) (lf 1859683)) (node (lf 3277089) (lf 7010555464011580047382) (lf 3277089) (lf 3277089))) (node (node (lf 12013887651) (lf 123155772080156) (lf 12013887651) (lf 12013887651)) (node (lf 15638012103) (lf 137998775795720) (lf 15638012103) (lf 15638012103)) (node (lf 1117020816129425608) (lf 855774093314916360) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391835) (lf 891813892027105312) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138823) (lf 3359083) (lf 7010528450110397169700) (lf 1138823)) (node (lf 3154436131) (lf 8412580083304722071596) (lf 3154436131) (lf 3154436131)) (node (lf 15772377291) (lf 138002668584968) (lf 15772377291) (lf 15772377291)) (node (lf 9224444023324234498218) (lf 855777391849848840) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1302667) (lf 1116978478555529244) (lf 127558247841830) (lf 1302667)) (node (lf 8707709974640019669132) (lf 8412670162993851039802) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1531274456747122770) (lf 1130534358689366042) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 974951) (lf 6272586616372495335436) (lf 974951) (lf 974951))) (node (node (lf 14564139159) (lf 116557561380948) (lf 7969903275824812474438) (lf 14564139159)) (node (lf 12685107357) (lf 119860189937736) (lf 12685107357) (lf 12685107357)) (node (lf 6241820701) (lf 1103496269726875696) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 1071938082556919828) (lf 3318163) (lf 3318163))) (node (node (lf 4228128799) (lf 15436144742) (lf 4228128799) (lf 4228128799)) (node (lf 1876163) (lf 136347898544214) (lf 1876163) (lf 1876163)) (node (lf 1603340847951945764) (lf 738671705165299720) (lf 1603340847951945764) (lf 1603340847951945764)) (node (lf 3408183) (lf 7969930271034297679894) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483200005) (lf 3539315) (lf 7674701308757696561188) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 116559775957036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062970472298791052) (lf 1130500272888872972) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 69826438324327) (lf 14899675144) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288473609) (lf 94566456066059) (lf 1071957878195994672) (lf 3288473609)) (node (lf 12819226795) (lf 8634112156672061128762) (lf 12819226795) (lf 12819226795)) (node (lf 1777753) (lf 137999715450916) (lf 1777753) (lf 1777753)) (node (lf 141303956185273) (lf 891789696731234316) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85231410240267290920763402) (lf 119855827861590) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8523341855) (lf 1026937269984608340) (lf 8523341855) (lf 8523341855)) (node (lf 1008928926708908190) (lf 16443490488) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260685) (lf 999917874464882708) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293663) (lf 1138814) (lf 53330676293663) (lf 53330676293663)) (node (lf 56630687883331) (lf 8486529217773582450784) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777123) (lf 891795194289242120) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211591) (lf 828755800259641370) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205138888510980100) (lf 3506557) (lf 101166478606374) (lf 9740205138888510980100)) (node (lf 1417261) (lf 981879285223211052) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 1103478675661520916) (lf 16040714439) (lf 16040714439)) (node (lf 974931) (lf 936859778536783880) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 12483354682) (lf 909831590682116158) (lf 10134659219)) (node (lf 12550824083) (lf 8486457142587358347328) (lf 12550824083) (lf 12550824083)) (node (lf 14564368585) (lf 1130534359360454692) (lf 14564368585) (lf 14564368585)) (node (lf 1007725) (lf 1044936278015803404) (lf 1007725) (lf 1007725))) (node (node (lf 8043618172539944263818) (lf 9329164374) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691421873) (lf 125358553464916) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345490593) (lf 1103509465343000646) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195163) (lf 7674584207470803320854) (lf 3195163) (lf 3195163))) (node (node (lf 123708011454621) (lf 8412670146501176623132) (lf 123708011454621) (lf 123708011454621)) (node (lf 57730333745223) (lf 15301853284) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274597) (lf 87963480621064) (lf 7047274597) (lf 7047274597)) (node (lf 3391829) (lf 7969732118148251156512) (lf 3391829) (lf 3391829)))) (node (node (node (lf 95118293082253) (lf 900805696709787676) (lf 127555697704998) (lf 95118293082253)) (node (lf 130304007577771) (lf 136350985551916) (lf 130304007577771) (lf 130304007577771)) (node (lf 1008921229322158224) (lf 1130534358420930582) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1859795) (lf 6493920523659648335884) (lf 1859795) (lf 1859795))) (node (node (lf 14295408787) (lf 1116998269764829248) (lf 1044949475108126800) (lf 14295408787)) (node (lf 1414197357364863002) (lf 1035933475868033088) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 121510733439131) (lf 134705744511014) (lf 121510733439131) (lf 121510733439131)) (node (lf 1941693) (lf 7010456383720266088468) (lf 1941693) (lf 1941693))) (node (node (lf 103914386186389) (lf 1035951068658057312) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602263833815416992) (lf 1117012562409111638) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7181492323) (lf 675616911396012040) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 999895884366217238) (lf 3162411) (lf 3162411))) (node (node (lf 303139) (lf 126454307012636) (lf 303139) (lf 303139)) (node (lf 14564335817) (lf 137999446966280) (lf 14564335817) (lf 14564335817)) (node (lf 136355080093896) (lf 972867685371379720) (lf 136355080093896) (lf 136355080093896)) (node (lf 3318163) (lf 7305766425083811184672) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p36652 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4872165c2cb244f0b0c36e834f05861b64641c0ad0ca90b2e1658199244e4a44641920f005a0064106929a9907320c633819b18d14a46165922703321b6c36e9221069e02bc919819b0a8632e23c6c199194e066c0ce8c8b244231ba165ca81242e1b741a3836306a248ac11482192522302403382a700a61c7c16586430f1a09043bfc8510efd4a8e36d86d91a1646cc68452a1806a01e294dc2230452300a935c775247b2104399523384522fea912c6db0db2306c8d98c168e33485c15586dd253a4a6c9128719036a48849138c89068e32941a8819b022e301c62d804f02ce48f238cd2252536485c36d86d918da1c640cc819d03423294644923300da483c92680af057e00bc9248c3b19c210941318cf30c1a29e2912c6dd0db201840328067191233840d8926a8e3331b40289217253a0aac36e80930e861c643b892a1244a3292950c6dd0db60d1c1a881cb0a8a14e467e529f8c1a33ca94ec6db0db2112c2268cf3236633ba94dc0bf180d4a6636d854319f94a5e0638092a52b0b8c8f182fea52721943d25291818602fc5ff528f85c64a3690086aa990706740d08c82a5171e4c171528999e616dc6aa528790a61cea8aec6650dca457441a472d8e5a1c22942cd5924fa35aa916c665245a2032941c0cd2503010c046527f90a61e0293ec45d24d949ee0cd8169012601e493cc74310a21ce293bc44b089a355293ac7c50e47024c391874ca4e71d1c049527190821f02937c05300aa33ba92dc6ed0dce1b7492d526d8db6150a935d20f057e49a6016825ca4cf493465452658db61b64225844d24c734748d98d18a44301b49105261a366357292fc6dd03560d3a92ec0c7088e1c7a3c7c78f088e307a92dc37f068d49664208758a4af1b645838b010c7e2bf2929c75910821d1a3c7c2ab24a61c7e049874b05961c7c3c7525580ca019c6455253818e02fc60f525190a21d523b1c82d0ec5493e36e8361068d488e15d9230a42f485c911524d82f248ea911d231015e1b6c911524b90a61d7a924c6ed0dd21b7436c829d054201bc15f9244a48f0a84922c1f104b9490e22c85428f7b21443de524190a61d1291fc1ab0dba0aec1b3834aa47b071490fc093243e1dc291dc6dd0db648e6036815ea46f1bb437386dd068e48d61a782bb06fd48ce36e81ab06c60d2a918c6dd069d48be0d8920e8ea31dcc4298750a45b219441a522b8dba1b6410bc06f042d464e0389192a453219c410c8591041488636e86db2441085e15f8258841f083c00d8216a44f1b74912c363068d488e2a18d76a443039c0b1521f90a21d0a90ec0410119486e6b091b31acd486636e80a5014e0d3a90bc1b91aed48568a686a8a42701641c283d0a4230074018820c8e0f1a5c383872d90c61cb442ac8550dc9483e36e86db241b01b40b1520b88ba150a904c4cb14a1453e347914e869311742b54347869202ac1a347a3815a0d2a395c72b0f451c9617f87a50f4e1cb4392879110861e7c17186ab044e0bba8f1d1e30f49472619185332391481e34384dd0be61b12394c72910994816079812aa4071a3c8f351d9a3b21e92900c84523ff21643c94727908e1c9c3db8354a3fb0b141aa51fb8e321f5423651f98d3a0ef425d51f7815e15028fad199006547ce39687b2a3e3152c241880523df1f8425051ed8d361c228f5c8650f3947a60818190a3cf1b4438451e590c6478e4328790a3370b943cac6e523361e528f0c21d05dd20e641c86648fc321243f047f58fea21943b251df8ff620243d651dd8fba476e43287f4a3b3219442151d783be15d28eac7270f420bc28e9c6650ff2212441c51d18fba1f9e43287e6a39f1b74189831505ba095a3b4c769239b21243ca51cb8a6602040ee8192a393076c8e3c081032547161918702a3870afc12a51c18a9246fe4238849100946f634d833305dd46ee26191b98906127a8dbc1f303e246ba8dac313235e01bc0f882bf04ad46ce0388457071a10928d8d1b11cce0f6c72b46cd8e1e1b328d8d1a91cd60f7c72a43178dba0c7418b51af8dba0c5a8d6c099013a14ea8d5c3210e0546a61f283d91cb5469e02c83cc8003001c0028001088a0f6425a83c102221f0c3adc82d0eb5469602c8457079e17062e085c70d09468e0db8112a343028c0548032a33f167c8cec6e51022466e424885aa33307cc0fa8684a32f016422b83cca32b01c436c8c2523271164212519180b21b1435183d4a31f1184058518d8a5610fa8c5cf3f1df212d47995189835a14ea8c3c7110d99461635186caa307110c2375181812e02940f2517f89c61b328bec6870d9945ee2ae917988a611fa8bbc2d922eb02ac0f251738db21b745645171819e0dc416c4569857a195a2b1c5690ac61c0a8b7c55b0aa21c0a8b6c45308fe026429f453d88a201641f98385079d14e629e80ad0a7145ae0d6855d08a614fa8b4c85b0e4e1e5417151678c7619ec33691658a660c9438151638a661c0a8b0c4f322bf1b943fa915d90ca21528adc6ab0b324566422880f90b2203a8abc67b0cda18ec8aac52b0e05454e36a84fb08961c128a8c51509e9453e3558707229b210c8a5c86510c54526077815ca28f451c5ab84c51709451e26484cf168545162f684d30d5d450e34a86aca283123c2488032a27f1b5c19582fca27b145489dc6d5091213ca89cc21d046d) (ReplayFast.packedGroup 6 0x17c39788510e2e004c1c084250a72351c2ba83831a8a0fd41e652a18eaa2aa40de810b03761b6c95f85390a8a4a8295fc03526194a865548c93017a0664027805f0e6621043ba9317038d3536055809f0db21b740f381ed257d1d561eb93191a922aa464980dd00ca06f408581bb017a06640278d4d02221d544288739262e10dc9508c42a62f05a4986c4371885353605680a50db6353429c523395521b741a382eb192603740de810b037602f40cc80ad014a013c36d8165262e071c3ba88410e661d64986811107ae14e498c8d491a9b15546a684b524654c661eb80ad014a0f74919d2331a894c5e0de8aa90dba0d1c08581bb0db61c92986c6ed0dd606f455481930dba0d1c08580bd009e017c01c8229261a4bf298ac6db0ebe214c3b98725038d33ee1a886dd068e02f40de8aa90332013c37686eb191233ac03280dd06560ccc674931502ca064409f8103024a1d843af8aa519f6210442987590ee6044426081c6a62b2aa464481bd0dd61b9c36e89d302ce05a40e08c5b18762ae40929313886e15d2988c5ab0cb14c3e68892e919bd4c36055917319b206e41758ccca6170abc1528d14955306cc5548cfca61335dc983c60d1ac94abe01a803718764abc62d5305856e3442981c6db0db24c061c38424a59f08a46924aa9a59e2aa297fc25f05a14b3e17581b1259d4bf668a82eb18e1491692c8760a483004c04992410e351e1e3ff8786998f1b6436e8cc71a0601bc92252fb857a1962974c1f125d14be6057847ea5ef07c414e47c58f621f1297ac06b0db21b7413e8258a5e70af432a52f1a4f2024a977c1f104194bb63a28092a5d7340c17d8d14a5d31b6436e806f04f2096a973d26b03894b9602780b500ee017c971d23d0e794b8617d823ea5bf145424484f4a5bb0aec1a552db81564aca96cc067047d4b5e90780e1032d4b56164835aa59b01b437686eb0db61b7400c8047008605840b181a7032d4b161978354992303cc64852c390ce1e9e42c87a6a567026416c528b81963152940c0cf05b148de02c845124670e141e651bf8f0e1ffc3a0517381960a2c1684d2f80d6032c145928098e7078c2ba4aa1908e1eda391c7230fb51c962a2853882bf1c94550815e955348845544c5585160b52563c6ab156b1b94422885910ad2a8619c86d917d1273e11b87f78f2e1df6419877c8f3b022c0cb41c9a43e07220afc72525764af419487f702be319c3ce86ed0dce045c08a837a8f3b057c39292bb257a1b6c62a8c9d0a721b7436c86eb0cd219ec3ce8aa109b612ca3cec6ed0dd61b6436e81e3032203dc4e7415f8fee1b6436e88dd0db648843ce8aa902bd1e7691087f70f3a03849078aa9836631f23cec7f724421b6436e91730d361bac334867b0f3a12cc55a8aa9158d2ad636d84d90a7231f23ced2210fee1b6436e91730d361c9495d92bd0f3a31cc0eb82f5158e2ad4648c4bf02552ad6356884517ee2164112928a8f3b1b7436c8aa10fee1b6436e91730d361c9495d92bd05e631cc3ce82f510ca2b1c4218d2f0d591fde36c86dd22e61a6c46e86db155e1c9495d92bd06521b3c8df8c9105ea2b1c5548aa1090a145c69786ad108a21643fb84f495531b6c36c86dd155e1bac33486cf0cf612cc25f84db15521ab455a8489108a1e948a84c918dda1b6c37386dd19224b341bd51bf8db21b7439288dd25764af419486ed0db61b9c8df8ac705ea3244959837aa37f1c9436c86dd05d645cc34d88dd0db6344c6978aa1020603fc0b08c889a5f1b7436c84c51551344e3568793908a21643c98ccb81e60b92394c7290fc52a668df854a8e4b1c9466592c519261b6c36e86d911ba042c68992cf02be1bac334867b153235342598aa11a5e2ad40ec812a9a5f1b6436e84c115512a6636d8d2f153214e46a74a998db21b7427384e505ee2b1c54c85ed25a9344e07092cf241d332e39286dd068e48cc96181b1069e0aec96b923719d2344c1118ccaa5af1b7439286d9068e48cc96181b1069e0aec16186790ce24b2410e8abf0b9e176496ac6d90dba45cc17a92d3158d4b0e36d86d90dba1bb437586690cf6324462a83630322273c07b8aa10966136c9615233a44e3244913924f191a48cc64452d3a5a2218e4318842a5a31a3c3555237a46e32440d5923f245e493401680192492083291bd23703623242967c1b31a9d4b360d381d702bd4b2638c8ce4a573219c3d2c8590fed1c9639286cf23da219c42c87a725591c9636786d90f4a2fac34a87248f4b1b6495c8b030d9e1b7417f87a510ca1e4417a8d2f192206c41a782bb19d24b2468952b98db22fa436782ff0f5221243d087a510ca1e4495c92cba37a4b2611182e2908f212442352c78e96024a962cc93244231d2961c539193931ce639922119214b063f6880910d91f7e42c87dea57f097468352bb86a24aec1999172a57b1b6436e8a9125771b64195833916054ae695691f386aa47cc3d247098d321c2295ac06d0db21b7495a52b783620d3a95ac25b04b200b4055920ea567069c0708162a2d345a437252b1834e4932910c1af24414abe03686db0dba03840be8160a55b0ce417f486390ca218c90152ab9916183464c52a9890a4572165c2cb19d208a46084c8399060d3a953c22f197d4a9616192918db21952913c0e1245d0b2e16282cb244e1c6290ec099013e)) (q (ReplayFast.packedGroup 6 0x4a429a8c2b703463346668934f99e608a468e4cd180ca1c6436d8c3919ca33449a6c0af0a85334603786d90dba09740f892a69873013c049874710821f0438c86db0b6e4ca42a184530e3708a4690413780de0194027809319721c6436c86dd05724ba497a825904ba097c0f3813724fa1d0c428873900ca4cbc623413780ca013c049874510a61c6c3a188510e7230e401c822519e630ec1c1813698731d14429871b0e86214439c8065009e334461c8383006a04de09b8076a6970adc03281a3009e024c3a388410f821c6436d8d0b19c24d249058d08a6931c6436d85b7265234349a2c4530a854cce65c925f26654cf693e8c66a6673404999930f9a02089498752cf85520acc67252918452346292fc6db0e323506230854299734a4465c92cf1a82497c03281a32679497e05a80c124bd4cf66bb82b1268a1b6436d91b31aba113402780930e861d1c42888410e5e1f0499e53478db21b74566863f15894cf66bb8d5d089a013c67e85b724b60f0a967ccb91a1e33f499e92cea68b1b6436d91b31aba0f742138d6aa67b01c415c8c6a99734a446bb8d65267a02f405f80b519723494627923f1a9e4bd4687860d05f61b6436e8ac4a687175c55fc5b7157d4bd615c92f4a67b359499e8d419a9e33f496787190dba0aec6a0834aa67b4a446bb844b00ca068c02782b701261d14429878119fa4cf4687860d05f607b4121533d99fa4a446bb844b00ca068c02782b701264cf496753418c16457299fc6a122b94cf6037874310a21ce403286d90dba0ae497a8259189e097c9974137826e004a99dc04f01261d0c42887d526730f7423652c9a59233a299bcd4506960d84698531b80e21b6c36c844f01a64c6c2124d53a42e354a99acd01266708a469551fb812647ec3a1532f806a01ea990c0bd017e4c846595325813a0b62948d325265e4a42998d23d0f054a4622d9290a64b4cbc98e9325265f0af4692932d845233f2992c6d9264a1952994c443009e0e0c994532b809e4ca61ee83c2a64b35946b59325264e353a6a0c3611a814c9e38c9230a64b117c6ae83dd0706028c22180c100ca013c36c81a318d6343c15780930e8e21043e083c3264716ac3284c6b8db21b746354c3f817e02d461f5321a47e347298ac6d90dba01bc12e80230dda1ba436c86dd00de096412e80b103e24c52002c00500bd4c7e37586e9087d4c7622a9290a6370094058531984c20b2a635c25d18d633f298bc2c30ca94c5606682a0a61b1b7403786d90582097401886db08b61092950c6d90dba342c03782c125414c1622a86d9257f0b0432a52a184ba33cc0f89277844a3342930c56708fd497e62784291ad5496e003805e8e9b1d34049440d8022103290dc6db0db2486a92ad25524b6051406e8c7ca4b70bec6874c5d994e059c62e5233809e044290ec09901560b526a6c15f2556327a20ac60d0829333615793048e4b1c942384c75a47a1f62206c60d0821004615782fb001e00440a2840d04850bb6176915c98cf49dc6b084491acd2aa63a180928e3302b405586d90caa1c640da8aa918ab315415a82b719d5315668082b31aa52aa662a8d7718ce1c640da8c5515521b6c36c8cfd1a9e327463a8d0f05f6333467dc44b089a33669308d64999b31d468781ed155232740328199015a027c02786db0db2024c3a288530f02090c30693011ac931d6055809f0db21b7412e8c6b83e2089466c4c678e3206a462a80bd19711c6662a871918f9315638c81b718da087438c81b718da08a46388d4d1552319c0dc8c75044a31ac9748c6f05f6315403282b3035a31a405e8199009e333463f86db0cf219c436c86dd04862afc3c085d710a646cc3a28c7b0896024a666c1b70e3231b41148c711a9a2aa463381b918ea089463592e918de0bec36e8ac10db619e433886d918fe175c30691b318f53156055809f0db21b740f381ed04ba31ba3acc0ab0ca91c6638c875918aa06b40dc8cac98ab02ac38c875918a920de42c88370cc931566a7925f19711d661758719194a06b467e47558db61b74195833315651cce36d86dd15de0ce454447198e661d5438c924f19d11c663998755037a02b405586d919ca496c32a87188eab1d540dc92ce8eab06e49278d408e6706f40858aa9037633ec05e80ab009e1ccc6448ceb18aa30ec3aa816502ce316c90e8ccd0eb22aa46448ceb19c20abc12f80650332013c6728d4d1a024a7438f4d4d815a02ac9484ccda5ea0a0c666475598aa30ec5548c89017a0664055809f0db21b743aa82fb19c2097497a81f1199b4a9c6724c55955232240328cfb017a0664055809f0db21b740b481c50eaa1ddc17d882d19c21cfc12c825f006a01da3acc065033202b405586d925ea34bc6708cbf055e0bec0f5875502ce316c90e825f047e19543c08d0110a64a74976475581ba019498a813e8e6706f455480bd033202b405580a5009e1bb437586e705d6324c6a6806501ba1d540b28193246607141be87750eee4bd4420882d1a0e1c7439987590e920ab4088809318aa017c00983d707720e041e68d4498ab0264055803918aa33323aac2eb1a9a042c3aa92a099f7042c36e8351068e33ec17592330eaa3534950d2a1257e00d401c8c43199a34bc11492fca57f2aa464980dd00ca06f408581bb017a02b4052809f009e1bac36d86e70db2) (q (ReplayFast.packedGroup 6 0x103a323c141070311546b5414182820e04220933287030e0467581410e321b6c2a1813700ca117423084591a8a354c6a385b70706316c994441590a61f321c0c38108821114223844325e6486a1c0c1410e321b6c1c08542882701bc15c80b08703068c0a08065009e11742308c5501261d0c42887d507021c94677438180ca068c02780930e8a214c3e6874310a21ce422c845d015e028c09b86d90dba0e041ee8d611aaa104c207860d000e311a1c0c0650346013c049874510a61f343c0875f08c2117422c813707023554632840e870301940d1804f01261d14429875f0e8621443978137199e01940d1804f01261d1c42087c1261e4d2c2db92e9265249da0a0c141079a0e046a743cd8db61b642218cd88703191c0a092f318aa357436c86db236601940d1804f01261d1442987cd026e1d2c1c083cd082a35da1e6c74510a61f3409b806518d50e061eb805907020f323a5d25b0e95333e17d8005800a05123a5c6d90db646cc3a288530f9a04dc032874a9973032c05846479a9e11040a0813700ca013c36d86d90346333c62a80930e8a214c3e68d5d23664a843238c6b082b10546b24c6b88ca1bac374840f19724a8a3a5c40f1ac9191e0a0804f026e333c22080650346315404992a11aba1d14429875f18d60f5c3a587ff105e02a41c0800f028a0f442d583390c8d4a863a288530f021d7c0d1806524364c3c00892a098d71b6436d91b30e8a214c3e6925b2542110405780a3026e019463552a18e8a214c3e68441026e0194207921a98d731ac6b284151a1d496e3a188510e5e3172667c1a3088202bc05180650db21b7422d845f1aaa33bc15980930e861d1442888530e721d7c3c087cd081e001c0088c479a124bd412c8c4704be01ea632c1a300ca0044684822525d2333a0a0cd4f02824bcc62a844500ca013c0d18c650125495667092f518753196979874710821f043a188510e5e35dc1ee844518ba4cac2db8cfc98bb013c92d41418282353a62dc7bf10a61f34207414187ba1114032804f0346317462a80930e861d143a3885110a62104397875f0f8249540a0811500be001c01b932b18ca16dc62d4141815204dc38c8140a4ab01940d1804f01261d14429875f015e028c09b813518d64952944c04f2511317622d81a3088a1194032804f0dd61ba462e8093055e0acc6708cb9a5ea10fa62ec45b015e111436c87450e8e214c420875f0f821034991932a8283044c0d180af0146019436c86dd005a035c06f825d028a050417d8c5c881b068c09b8065001e0e0c0a282fb254104de38c8cb9081a04dc05980bd017e02d40608cad26b64c0415d923f00d632d42298cbaa4a7024c9298110826f32e436d8719026e150a944c05f000e0f02656c6db1a9245ac65652858db61b6490cc071084932ee90c80b0826f32e422e8137197634ce68c8d05845233ba65dc719015e1b742068cb908ba4cdc09bccb908a604dc65d871a99a308a467b4cbb8e3202bc36e840d1972114c09b8d4906960d8469b413799721184668840d1aa604dc15884590882019402786d90dba4d3c3068cbb012604ec5624cd1881a32e422c8cd11a8e493c6994cd199a2103465c84611aa604dc36c86dd268533462208065081a32e42308d53026e0ac4027813b012632ee3a188510faa1c9209bccb908c204dc2068d5308b2117422086790ce2175c3c68cbb02764d1c560c6dd158132ee6688c3585560ad4672478d9a061cee1148ce0826f103465c84611aa6116422e84530882019402786790ce2175c39d8cbb1a0a04dc97a8d0719c248fc15a93490f1a49d209bc40d188604dc91f819b1869341637586e900e610fa65dc6dd25111cee2068cb9088202bc03287190dba04ec09c873b026e4bd4683834b06c2341209bc40d197211846a98459088230f461d82b5026d1cee01a80790e76214c3eb8724881b32e438c86db081a02f40608cbb250a45ac658d27d19614d56229845d1ab132ee65c840d017a02d40609301017e4d6c65382fb26aa10bc65d5355997211649aa53018db6312c8b58c3499770ed436d86790ce21b6436e92f30bae4c048b58cb3197632943068abea603358c6b7860d26014d6e36d8ca922d63482653c6db26b245ac65392f518694d6662592f51a19314668892f518a14d5620680c1016a02fc65c86d90dba114c99e8d631a42312c97a8d0d26a30bec9a1c60d15894c061da86790ce21b6436e934319ed490e03886db0db21164980471b8e3633da206c6db19721c64921840ca60701c4981440d99721c6436d840d0882150a99cc35315214bce36c92f2a63b0ed4224844518ce358c98e82bd269d4a461148cf2881b4a4415781a31972019438c804f0db6024c3a288530ebe1e043e6933926a210349aa5351a67232e438c86db0a86358622e84611ac14ce665c87190db6150c94882af00ca068c02780930e8a214c3af87810f9a4d44206874310a21f5465c84532672358a9abc09d015e0b52944d289158110360d1806508194d4694882af00ca068c02780930e8621443ea8cb90e4a1c6436d8543267b114c2308d6e8e4b1b6c392529199724a4436d871924854a4665c871924be4cf494853338e3249b2392c3dd0e494a4699982b7034632e49a5813726a24a429aad20b1aa94a4665c929126a71c6436d920b19dd4a4638c86db2416) (ReplayFast.packedGroup 6 0x28c002815f009e1b6c36c86dd192e327c8d992ab19324ba497a825900d2321c619825f012600e493c807a8f9b00443e681438dba02bc36c80a30db61c640b1802d04ba4884002815f11a211640a181a518fe31ec429c60d18dd050e666800502be284442981430b6e0bac63f4a1181821104006896799e623561758c7a91a3488467e82eb18f9214e68885b719c11f360028c9f02be32243e692ab08b232723e6c0050f834ba41128c868ebf001464e4011800a1c6437686eb0db61b7415e875f0db20af40088654870301ac038843e80231f0400883808f83001422f8c9724421e0663c82eb19dd0046230845b1aca001423083cd0882028c15e87190db61b6436e801102c600b412e8781055e0acc67047818e761d2c15e81368023001423083cd08821cec3a582bd0db2322415980108ebf324c036923b02c60084070874708c2353a3aac06d2476058c01080e10e8f1d1c058474b800a1c6405e80b5018232d4625924d19351d1e06580cf032d1d163de872e8e7711549794647800a1c6436d86d90dba324c683806d0c8d1cce00287190db61b6436e8c971a12191e9348162879b069463e9221193904de36c8011a6460036027806924ea4ca2002c7190db61b6409b8005016602fc060800d002230fc690806b08524c84323921714ae339468c845118ca340c306805d045a0f3458e46478586115465d4011801a001405e8646801b004409b8005017e02d4060800d0e661cec6218d5319d610a46a3860d0e8a00440068d53026e001405f80b501821ccc62184291a8e183436d86d900ba08b458e83fb1aa11d166758d530db619e433886d90bae35142db8bae8e77004411d8137000a02fc05a80c1001a1ccc05e86db0db21b7417d8aaf0e760ed48d987450c1a1f048b58cb28e8b1cec00882fb001a340409b8005017e02d4060800d0e661b6c36e805d045a2a5c1fd8d7a8e771b7436d813700220bec00686790ce2175c556800d0db604dc36c86dd155e2acc31f821d1a01004600280bf018202f40088005016a495405e80c1194e00346288719026e1cec3a28d5d00b21f323a2c6db0cf219c41da85b70bae259c3e6473b826e001405f80b50182003439986790ce211443a347338db61b6436e8d211a9235bc9ac82fb155e35ac3068d6308b2311a1e6c3fb1a510036006845525e6001405f80bd018200469ad8d24801b001406080b5017e02cc09b87190db61b746908d4918964d6415e82fb00d623441c080b0800b00440068005079a485c11f822925390f36002800d08824a92002c00d08821c6436d80050a86353a002c73319560f340028011026e1c6437686db0dce1b7417d873b22d60df4544835319611cee99683cc8e6732ac1e68005001a112439984271a8d1cce0068449002204dc17d873324864c72399c23b0dda1b6c37486dd1aca10a414e8c4f04c62842392c7550e650016006800500221c6439d823f081a113422587250db61b6466c423fa4ca34aa006c011079a0034558800d05864c9a0a1d29f1a0100360068bb304520f32006c00d0ce219e41da85d7026e31ac0089334801b001400681a3033632b43a5400d8e7632ac008930b079a04dc032804f0db61b74049874510a61d7c3c0822919d60bec46a8145028600340b2823f04be098c1308c3b250632fa39dc3cd19564c1439d4cab879a00146684c65857e4c5252bcce51a561bb436d86790ce21ba436c86dd076a16dc2eb8baf155a0894632823b0c1a08f468e8a5708520a72632cd03057e331a1e6c011000a34846928453266500160028445088e110c1e6925f243530d636d86d924c52ac611492c8800b2ac4002822917674d4c67e4ab18022001468c8ab126663492558c01108ba34923a3c5d718d500160088005186a04dc1da86710cf2175c38c86db0a863494635840d84523402002cc350db24c5c61a87190db62ecc1ee840d000a2ac417d822919d50016032804f00224c2c049874510a61d7c3a188510e5e08ec09b92eb000910360088747081a4b3c1538cea881b1d1c61a8065009e1b64049873b261a0b04988840c8e8f004468a8d03261a0b043a34ab1826e1b6c36e8ab0986b0ed409b86790ce231942eb8c350346354c635c6db0db22ef45da863f176130d60088c6518d6315461a921698d7019499d4c65815e1c6436e846118ca0d3c3a54c65815e1c6436e834f08b602bc008874719d6316e1148d148e8f0044032804f0db24b3c3a380928e4b49f43924c47a606358a1c0c46107012ece2a1874a8f831b6c36c86dd1aba343c6bb91b3188d1d2e0d18d4e8e8f4c8c206c74710821f043a288530ebe4ca4995840d1a8d191e38c82bb0dba0d2c1b0923f1955004600881418e32488a008c1410022352438c86db268a353a008c7190db6004422085430c8d1c9663384271ab1191e36d86d90c8e33ec6bb464788824bca008c01102824ccc09b86db0cf219c4229845d08c24cf49aa8cf70bae1c92008ccfd0282191c9798c55026e1b6c36c86dd0e960ed48d980111766311e17d9307155d2ece02c87190f9b35ac68780d3082500460d18065009e024c3a288530f9a1e043af8137261e004490d474b826e1b6c33c86710bae35746bb87258b6e2ec2323c1410c8e1c946ae84511ad51c9633c8671076a175c67e81370db61b746bb85b7155a0ce45d940118022)))) (q (q (ReplayFast.packedGroup 6 0x45220aec06d02b9056e036815a82c301b40b045118db614421e8c05907a10f4e02c83d29423001491249d5871a465a4e4c0051845259e0028c1e91ab001460b48d1800a301a429c00518051f4e0028bf68f9b00145f947c1800a2fba3c7c00518511e3631b87028f13097c106478180ca036c0b3813e8ebb163401947558f2e063e4198788831b063c380818c8e9718ec14c43d580b20f523a1c1ad0a851cee0d685408e6741dc1758f868e4b02ec927825a8e3f1ec43e946cf90a21d72277c06d0366113a12dc005182102ee05d86468393151c23540bb839202ea11fc20522b50726910823e82c7026404e8542817702ec0028bfa8177191c0028c1b0e6602ec36d81c9002245ac0d681bd259e068c03286cf04b60504225875f02c61cec277871f257633a469b860500a6031c3aa86e50e86215c42888590faa200c8c1846d0a8a152c29f83d908ba34c238fc6dd0c872a4c19c8b0682c7001460381c9000a046c0b1425b8db645ac0d1806506a20504321875f00de001436c86dd180e014c3c7825f04b607c494d44f189e213bc8ae46438282001436c86dd26a23022205c45d0bad0bb60028c1a839307241768cf31aca06dc46a42ed839202ac04f86e70dda02ec1be87330db21b7400881b70c8609643e0828305da32944e48ca885db097c39284ef09e24b3c0d180650d9e1d2c1a980c3257a102c3c0860b0c0a1c7c1768c6c8e3f014c38f478190a634023a5d2fd19c9190e37386ed06fa1d2c3218ca505d631a2321c353257a1e0452b860d05d633820e4c6e70dda02ec1be8733259e068c03286db0f1a33cc68e8d671966014c1a987cd1aca259c68e8cb30186019437686eb0db61b6462481930f8205a405789d913aa14fc321854503911f3668e8cb306a61b9c376837d0dba342c17d8a928f1b1b9c37680bb06fa1ccc36d878d0ebe00443e688d1194a150c03786d90dba02bc12c82831393088c65148d1a59e1b6c1a988d10a86340433c867108ba175c92b48d186a6068c03286db11a2259e2a1805300de1b6436e80af08a6096412f828324ba088c66948d18db6150c03786d90dba02bc12c828310a7088c66f47cd8db64d343e0c06f0dda1ba436c86dd248e09623c6c6e70dda02ec1be87330e96001436c86dd185630245ff860d05f64ce23a5c6d90dba1d2c9758ac906662a42399c6d90e661d6605687588ebf001460647498a860042049c74901251d5622192968e771bb437383790e491cce36d8d41002102ee00280bb18251c6e01e80b724f502ee11f80bb036e004238cc4e50ae9191e0028c128283001461540bb800a2fec0028c130dba050436c806f0572097401192f501764c7c206c0d308a202c205dc6dd02821b6403782b904ba008c97492f504b2097c20680650346319c93780bb0022113e069842588a602c2206c14125ea1bac374873b087d02ee0028c07183e300c5f782b3007a02ec1e6d2f100f50cee19989c8847f0014603816385d62fda0a0c15f0282353400286790ce21b6436e8c071826306c61582fb0c1a309493e85d7157e305a0a0c14125e5057e0028c0882870af416c414188c200466128005800a01c438c86db0db21b740a18163005e1094057823e800b00140af8141002208fc15f82c30e96485c3c6860d252108fe36e8719069e00420a1c71b02830504008413785760d3a008c13719d6004462d813780221b6436d8137236610240a18d051869050e0088137047e1b6436d80710e321b7438d8163005e10940a1844f08b235aa11fc0050e32116c942802f241e191a09bc33b0022001438c86db0e36488409b81a5079a482c63c413780220cec09b9291186904de09b8c5500221c6c03692210db61b7438c8163005a1d7c3aa8733047e112c2064733a56a097c0348719247605943999221009e024c3a188510e721f0411492af00ee30ec14192a68f8331c41758ce48eab1d549998d768f03214c63f474b9a3a340c3068d2a8677004409b8c5506761b6c36e806d0e32058c01692210ebe150c09b8c5500220cec03692210db61b7438c8163005a1d7c3a592988ebf1b6436e80af0f810cee1da86710cf2175c6338005193e326464485b70ebe2b0419d8be48ebf01a40028c8d017e30e464e4137826e1c6436d854319fa1d2e11480111a491cce38c80bd017e499c61f471b800a191e64680050452322209bc01108be34cc00884550e364d3c2208011259e001423083cd08aa1d2c0578136802300140af87190db61b6436e80110e66324c6a9806d02c600bc323860d1a8e109422c8d4e8c8f1ccc32382b91a0d1d56910800502be183450847338e661c6436d85430e66001438c86db0db21d540388425005e483c64e475580221ccc002815f0e321d7c3aa82b92612343a3aac6ed0dd61b6c36e87548e671ccc3c080af014600140af87190db61b6436e8453267a116464d8d6302c61834016825d1a191e0639980af0e321e0498d8d6a8f03004405780a30e321b6c36c86dd0f0248840b1802d0f8309744b34781800a057c64f8c890f824aaa399c0050f9a1ccc1e6801118aa1e02399c0af014600140af87191ac249f422c87330c1a35523c0c0af01461c6436d86d90dba23449108163005a09744b391b30f01259e002815f14222a243068966951331fc52bc2eb1a01284667082eb18dd23460608441015e) (q (ReplayFast.packedGroup 6 0xce492fd143229a479a3cec5330f39495e92b837ea4bb452c382525b89ce1b32699c3291a6547b60f1852923d9495e64e8574a4ab0874839524f8af21662926c48309821282921c4832485491e2a5880710d9490e260870909421f84434523f89ce14b42b7523b8e221c0a919c0e102b5489615f834ca44713648d1521b88c2195a905c711240f0bd436451fb871a0f3a8f6c5750ade0dfc64e837aa3871b1433985a8a36b1e6c17151b18fc6215a8d4c33325960d528d2c5150a95468e291848d0965465e3148d46a32b0cbc180518f8d1e160c20f918f0c39464626786aca31f18f438242f186660bc28c3c83d104a184a8c2c7a9239a0b928c1c24d062d437e26290df094145fe2c1861ca2f7077c1bd51778a4a107c28451518a4e453e0a8850aa293161401950df8fc63e1e42686ac9af71a3c3564d77857e0d2a6b7c8450d59350628e8d409ad7133c24f4d67863a1c0a694c5171a5107760ee81d10161359608184b29ac703dc0b94d618f1609d26aec4c50d593566126861e9aab04940c84d538dca196c3564d5190aa4a4c1814d4f956a1aa26a6c24d062135260f882569a8f01a40338d2a9a8b2ad43564d4180ca018c0e081709a6f2ac469887f89a6706f41bd4d31908e1ab2695c57b0c2534a624284f89a4b0afc18692b69a4301a422587ca9a3b01ac06480b09a3300641064d158a66472419180b100d6064a688c5250a1d343e1c283f5234d20ae2dd881b105531f60e28c7d00ed343602382129a1306840d18f90884b06b406884249a0f1a241094d058b0e1872681c52d032d34062818a568ae7161c32a456d8ae61bcc2b64cfd80ee31f40e34cfb81c2069c0bb815a97f70ab40f68bfa98d718c46354cf782b648e4077850899e7026416a475d8b1e1d72677c4ed0a75172e22985408b9300bc07180e507aa17242e5868487230e441c786848e671ccc86f4ceb85760d846694ce586ee0dbc3814ce188a20f3a66fc35f05ad336624284f299a7034c16c4cd187ee0f3a667c057036a02c2666c5a70c01331e1b58702997f00d40b48078997718cc3114cb5857a0b52659c44723f532c662a805e995b111c3e54cab8a5e1c0a654d24b0ee60712653c361194b0aec16c4ca3868602c264ec2bb0372113a637c1b918dd326e32b86551927161c3114c8d81be044a643c1c718ff01e463ed2870ee531ee1c583b298f311846144c7188ba0f52637c2c3231d31b622e83d298d7160c3114c698ea61cf2633c38518cb11748d34c5b8e7a01e262ac731250e01e2628c52f0965313e0188212989711448d34c4785c6310e8ff87b506a930fe2a381c698770fdc8d34c398b8a0f5214ac29505261c0a61ac3650e0530ce1c291a698570444928874e98530b0c32b4c258aaa11fa611c38507a9307e011820c842b466410a4c1b8e421e4214dc63505310a5e14d86ff052d305e161834a98270e141fb83b2982318cc3814c0d8b4e0eca604c0dd03361ce439f86cf0eee04fc0e282f906a20d12603c3850765300e3c3824097ff18d414e4bfb80ee46fc1204bf78dca1ee41ab438b87160e243424bf3888e11b25f7c2c306992ece17791eb0f210f3603183cc8e5b1b44396400d889200325d7c38d23492c7603392e09583018c9724abf8da2453a559c68723212aa62ec91b090cb1b748da4861819e45da206c0590819217e0ce923290bb1114995485b80c64cba42cc6d72529214636b92ac9093011c10648418da247b241fc3e7235120e602b91a290671b6c8ca48318d0e45fa02fc04f00bd185636986148c271b4c30946118da61842307c6d30c1d13ee36a84fa89ef1b5427b44f38daa13ca09fc065027d01ee031807a80fb018c03e424180ce09020a2c06502890f1602a83c4878701541e1407780c601da208c06908210f0602a83c0878f01541e3411180a20442207c069081d01e603180788487019c12147058da21c1217ec6d705f913e636a84f889eb1b5427a482f8daa4542181c6d706050c0636b830085ff1b5c17f470d8da21c32385c6d10e1520b642488388fd721243f547a190921e82408c8491021202642c883e8ecf21643b3471d90821c723a9c8410ea51f2e4288aa88e2f214438b47bb90a21f2a3dcc7bb0f711ebe3dd87ae8f371eec3cd478b8f761e2a3b7c7bb0edd201e40488068ff720243fd47ed90121fb23f1c8090fc51db6404876c904b20cc412481b9066206a3e4c8330f91204e41988128e432194390481f90ca207a40cc86510311ec63d888308fe71ec43f947db8f621f6a3ffc7ff105d1fc641687f08eef20b43bb46e590c21b9242bc85f0dc920fe42b86e4907b2174372483b90b61b92332c83f0cc920d641e8664905720ec3324721906a1992317c82b0c5d004e39080128e3b1c7400947178e2e004a3c0c19b0f012ac636a92de8e131b443844aaf8d46481a556c06f23851b3634386cc952f1a1c8c24a918d0e461a544c0d122f516a634485a88c3f1b6430f425d80de097212ac06f04a9095e037825684b301bc12c43138dba0c4a362c6870d8912ce34584b28a171b6c28546238db2188a286c6db0a19143e36d850e8a131b6c28443cf80b20f3a089c05702250236035808c8c431b6431046258db2189230ec6d90c391b1e34386c68d971a1c36546c98d0e1b2218cc6dd06310c5636e831486231b741884a5780da) (ReplayFast.packedGroup 6 0x18ac618487f906a15363f1849e84cf3a4c4c44075917a01ac036807504ce21fc191854c90ff22f403a82671dee1b5c445851511061b943cd887f1122247e10382e290ff3bdc44585150dae220c40488450d2a1ab426983a710fd220e038806f0c5618b444a8c6b1121099e80f826684df14cc21f426792ca1a5436b806b00de220c28d84cf0d5a21148ff880905c609bc1338ec68a9b14c40eb819280eb264c28e88bd0dae259477d80750c5a2024422854d2286132448f454d9df6259445e89930a3a1b5c03a862d1012211437287af1dee153417f8139228613244a1454d9dee153409c896e8a9b3bdc4b783391df6259445e89930a3a1b5c03a862d10aa476c558895e866f195c31240758d2a147436b807100d60184037806d1dfa215c4048807108a1ab4264807512a231ac4a540758a3a08f47828fbf1ee23b1c8548337066a01d40b492e90886153277ec07100de18ac4cc8c6b075a24ba4c9c8bd12ca147426789930fc612640b286d700d6009c00b80f70212128432f86ad1d024bd44224993909a450a4b2d32f1df60bd44dc896511c6264c45e4eb1887e11dc1d94ead85ca1e6c42786ac93273ab41b8836106e60c84035806f0d2a264c7588639053e07f41718efd0d121c0c3cd889d0a6214b442789372322262277ec165262232ac98d4eb186c20dc44c9832100d601bc01489991a1a3bf414f499380d601b40c6889d18a63ac417d89929dfb1a543138635135e3b3e102857b0bd2456a756c32100d601bc14e82970c724c82750c5991d37204c3cb496592ca238a749c32300d601b49964db981e606524b2cefb12ca00a412f8017041a36e4037900d1d363a4c80e4e9b80de0d847ab4db98142097c04a806f1b72381411782d520b936e60378225202636e41b082eb1c3d3a4e1148df09b9f0ce455f4cc18bd226624b2c0a104be025416a8964932701ac0368e931d6125964b287010de6028404f8993069e0df24c9c25f00d6005c014836313260bec767820d1981264e12f801700523ab24b2cefb04be25941b889931b9e08f47508efd1d35373e037806d1f663ef41148dcea02708941118e1a9d9f09941308ece9dfb01c400b806f0052084463589ae93270d8c1b8802904be01ac00b820d13260bec1008cc09327097c00b8029041a01bc1008f5692cb0bd44dc901f12ca264c77e889d18a604e498d8faf9dee25ba77ecfaf047a080477e4faf80e201bc05180a10c663c0e64d86209dfb4c7c34a8ef726163ad63568e9da54e21124c9c25f002e00a474e89931d5b3a841068e9a9d3b028412f809500d601bc0368e9f1d3a3ebc13582d51f793a86035806d04ca09847504cc19d6a098c811496592ca3bec12f8017005208341b5835d202530c611e8d5092cb1c4c80f932f1862259444e8c53047a18cc4d74c818af61662629c06f1dfa314c0b4816b1e05314e77e806b00de39f40b38eac986301c400b806f005201b4381866d0cd64c44683850f0c4632046188c5312d5320600b80291a0e01bc44a8c53840208f46604c3180d601b409c8c3118a605b4640532f8142027c038834f0175259698d8ef70052097c424871312c9264e12f930292cb097c05080950c6e18cc16a837d06524cbc448896513261464782532f80de080c74d931f047a40746f8822920194c7e98f8894a65b14b40ef8192a03f028c050809f003e01b40eb8d14a02701bc1008e9b1eae0bec8098df70452408a7abd01f1eae0bac806532b890a128277bc07100da148c77b4fb189423e9e1728f458f361f9274dc06b00de01b474d8faf04c63ec277bc48d0a1d3a7600b802904193a4e74e82eb1dee3d140b68e929df7027c01381128b7f16fc3424e9d80d601b47d38efb02da3a726a8c6d71aa13ea6683829e9dfb01ac037806d1d3e3ea40b68efc92f30ce44bc5327853a4c8e050809505b14c8600b802904254c7e09c896aa6031b5c40452f3935e18ac45e4f058dae4bca77fc9990c5226ba758c06b00da3bfc9808f0502d63ac28eac7a70f3d3eae8ea88689dff3bfc7d5531d8e56213a98dc027002e042298ac47f087d4c4601380170d160422987c03500be4b8c42d530b925e133c4c1530983ae0dea983c1d903254c164168868a607028404a82d4a3df47bc41d51b1a362127a77fceff02da3a92980c16702d23a0a97ec65d0cc612ea97ad1ff101209bc17447078da218ac31f8706a5e718ac11e885525260bf2978c1f703f21a1238bc05303d21c5a668c38519a14bae067837105a14ba606e9252a5cb08d483f52e18172030c6c152df83620c340ad52cf8d2e1c32965c0cf035602c2964c37105a54af606792bb835a02c295bc45f07a54abe15c82d4a55b07c412a52ab86ae1ed4953d1ff05c54a962f38b2ea54718b48cf52a18bc2176c595529fa2b21aaa94ec57b0b394a6e55a9142a5334ae427a47f38fe61cda009c71f00254a5e06880c91d114a5601a8078a37f07b403b91bf25b104fe0d080dd027d31d663a846ca5234b8c03b5283900e215a93ec06f057e02c293dc6330c3d49e6076920ca4a70144929524581b205ac0d0813f248a044293bc5a7042549d60258032a4df027404d8654a4d30b3c190863b01060a720d7c1af01ce044a8fdc45723f5499e0d8830d1aed49961868aac85b71844194823b06210b4e16d809b05a51ede8e687b6a4c7))) (q (ReplayFast.packedGroup 6 0x16484680a70452266e66990ce92ff016402b8e6d1b8e12d472c494d86664212490c5f5042523660df889311b123d610e894c91b3440c02c90ef00ae3e34463c4b512a5224e05480a50a8106fe27481bf014a02a42a086c31f7906fe25f80a7014a016427484e111260bd435d8125024e0d3446381bf0baa236431e895b128a1a6c47a41bfa03e06fa46cc6a100b240742e985d50aee161c31e88d9131a24ec4cd89b10a36120c8d548d991ea236447848f58e0a21b440385490a3623a446cc3332635231e2d5821d037d224e46380a50152150427084e9097e029c8a78893069a439446c88f50d3e0ef484f48f592320ccc47348d991ea0ccc4d348c78152029c02c86a30ae7174c2b985d4912702940548541229e138427484bf0e22230434686a31242439484f88c7077a269c4bf892b0672146c46c85490636200c1bd87df03ae493407b8892918f0294054854121ca1c4427084e9097e246448089090672146c46385490636200c1bd87df03ae493443ec0f710f9427e05280a90a82256c4a2894d1236146c2a4880122961c142db85ad213d248605280a90a82029c194834f265a4cbc1de895b12422512997c9a7124225fa996c919124224228a7c05921dd2486346867523ce21b440385490a26146c28a851d1242453c440531f86661504872531b8d362104433886923fe1e8417182ef044a089c727531186a2458a985c33310824bce1aa92898f7221ba941c2231c611e76192879ca487149c0a88190a35718a4369915ca323377c1158de0a2c7029c04b82d8a2b708b411a8fe49e4b149c3814da39e4a368c1168f1291db23b48ad9017045a37f28adc2271edf08cc70848ed9cd621d684a822520a520166fa82231c450eee7049065045e40420e1c229044a40820dfc1bf12fe24ac8b1894c837f016402b915b1206251443a891b11da179428d869f1fda3dbc8478f1d0a92070c0df80d90776201492987a106620bba8add15b121224048b1c51b215215228adc0590bca0ef484750a98906200c853c7df093d417611382251cd5407e4bf892b11ea146c2a48803100a202c8ff87eb0f720b8c1118355129a120c35082eb0979407602c90138b02174a806c0591c6e3fbe11490b29f7f005401182129f7b43f47d9c0a9012e11fa7d4c6fb1f513ebe39a87c307ba4a227b8c67f0d0607ea7abc31d06253d1e22f83ce9e0b161c3124eff9fea08a47f64efd8c96161c2e647d18a064832322c4110c8a1ffc3e84ec7811a3ac618f91629abb03240bc808c872b0e543424c93812e02541c38049006530c60758112939f05f4919499982fe48ca4c9c3250326340c070920c9313015c3fac1e3025505c63fa817092fb1b7418d870292f31c4c8d5496f8af6165a4b0c65f1f61257e296857092af06ac93e49378d1e1aa2415c51b2485203637986f1083210fa279c51509e50eae192863b01160a721cdc39b075600ca399c33306ad194e038806f192501d639988e300ea259432987110dae0c84038806f1346087434f8961133220342bc863512be188446086c90c7a17ec26e882b12ae120c49b480d9332268c77f896f101a0814927496f934626bc2bf869f043a20642dd863f137d2586035806f0c720a7414f82c503fa273c171465381422594051807100de25842fc8c6b0ca6268c4d7821d12d7417c83b860d2101258639989651346254610e907e8e671ccc2ec89651346178c2f289b9122a13a4548473391c6259477d80a1013e2544351834f0142028c038806f137226fc39985e9067226648538c6b135e195430690e892a3176403a832112ca01ac03788c113721a542f685e9122a266431c829f03fa0b8c1d3879b126e255c4278d5c928f1a8c460c7110d8d22de07982e691471c4444ac4e10d9101d603a88e28a231f9c25e407592ca14443898075112a139c364895f116e180c05180a1013e1a8c45a8659069e230431f833921d122564b287131d26028404f806f128e258444a823d069e228c19c90a6928f2594051809f00da251c27681390a863f1a4a5c6370765251e4b2871312a2251c11e894b12c3250c4afc0a3014201c403786730d460cda4a5c07100da25ac290894a92a31c4c4bc852100e201b44a5c50f0cea250a4a3c0a1013e01bc1a790a69287139c364407580ea26e2493c69f0afe4572288c0750a2226e2441c2030b3d1446288832312ca1c44050809f069e4c22288c9650146028404f806d0a2214ec1a78fc721ca0ce44bc8139114514464b28ef704d2149438886c70d92100c01580170766028c04a807100d618dc98a42698146027c038806d0cea15042884267a506152a03acefb12ca22f403a8267110622747d7806b00de01b428c81390dae3efc7518f4704d21b943d782ff05d63ed2441c8bd00ea2594133889d110624dc11e862b00d601bc28f8d51124e3b1c0b481e31fdd249e315851f0dae202442286951aba251a441c8bd00ea099c44e86d700e201bc44189271306147c635897d122318b4447c6e50f36247a441c883111e222c497488f80ea099c441889d0dae147c447869525e6202442286ad0e2612fc268891103c6224623b8574911f220c445c07100de31ac035802b002e18cc7584883917a01d4133852b0a261bf434a86d700e201bc44789270a4a258424281391106260c635862312fa15dc316915c9107) (q (ReplayFast.packedGroup 6 0xf746d28fbf1e1936961128f188f9b0f5c47a83e107ba1f346d28f191e72136c8f84da580ae36762aa8d9b8aba04aa3e6d1d10f9a015c0268f3f1e763c6c77c85670ac215947838435084e366c78089090a1212a460682251e1d366e0ce80bd084e10dc79b8e8d120311240b48fac91eb36bc02b8d9b1b4a175447a8d9d024e36b41ec84b51b5615744a248f59b4236bc02b8d9b17e236943e683d7037a04ac7a6854f0aaa155c26d8dab1202442438188f505d6369a7a6c8931b5d17561eb80a9012e15144a485d51e9a11fc6d540098f8649c43ad9273001204427a6c545021a3d344a485d507ae02a404b931f08fe38ea98fc1250baa02a404b83d7129211fc73352838b0216a28fcd2831c2d401605380970c0218e416a45d58baa47e40929004a3f34c7c1f091f90baa25241eb80a9012e008c23f909126664cd6112904ea667169c686531f821a3d344a483d70152025c02c9332a3f31754802894907ae02a404b805923f24c7c1f58125266711fc891531f821a3d3402c8125225547e61f083e30baa40144a483d70152025c092847f226917564a483d70152025c8fc85d507c611fc79e5243a3fe0ba22eac94907ae02a404b8059248517462ea86730ba1490e23f8f2ea3f325241eb91f9075a043430051f987ae3ecc78c91f1981a089478651d1804a00543458689076540164a483d70152025c802847f1e514016802812312920f5c054809723a204347a65105a20a0fac1f090f0a20b43b41f19104a00b015c8028130a3a311fc87d500587ae043425884ea981b009400a8c0c8777070c1dd4fcf804200540bf81089293252402c81ff1c6e0fa402c8e3721e241d411290311f7f169c7df494983fe016402b894911263e624a4c1ff23a202a40528059129215047994fad80c600d403c873904361f2a4a4c3d7021a11a40ff8e71129213ac24c8127014a0164010803701b2224c802819d095212bc4028ee91f5a05940b38fcf085e14240ae4fad80b2423401b80a701f61d4c3ba81c5044a08a41a8904922e6433a402c16d10093a9e7538fad02d63aca753c16d02ce3a9a4a4c3e7015202944a451d18152029473883e7024a25262a08948a3771a3c382514f883e1872806c28f05a13d3626984c712b139c60ff8059112639620ffc10d07b20f6c4da86af108a1f7c0ff89330a3646ec4a941ff83fe04341eb83ad0c01363608684ea9b030e0c2074c6983424ba2484c0a500420574758920c865b121424f87dd23b64a4c27a81670f02071419682fc91eb029c052835d069921f643e8d8302d6372a43ec16d02ce3602402c07918d203ea0dfc06300d236342178e38821b06fc47a887d021a1b0c48484e1014e025c02c880520ea0b64806480587ae029c04b8025002a0f7470483b30b4e0b64402490991ea13a4489490180b236c41ed8da890e7146c2a546bb80b2015c6e483db1b7d0efe02c8ded07b63792198c0590bca0ef472d410d837e04340ffc8931ce1043643e80a9014e0294086834d03fe246498f88e683ff13a447a410f837a04a2086c87d11ea06fc35d84e909c2239c48489031202120c350851b10e612fc0268025002a0ecc24f901d0fba1f943ef8f4d23d61f9c3cd8803043a12ec25e82e305ca152c1778445077e043c086803f03fe031419892409f7b0c7c921487d85ea23d4270871111ea06fc43e86c70d46224c7388f4d229e3ef483e4f4d89d2243243ec8f509d2244c7a685ef10fa03cc49988f5097e47427a6c8f509d2009400a83b2910718b4441487d91ea13a443e88f5097e009400a8f4d076617bc49991d1930a267c4a9851b090647e48e8924c9e9b21f447a84bf00ae242448081290a36240c0de91f090fb23d4999887d09d2009400a8f4c90fb015c09481d711ea13a40df805920ea0f7443e8900a66723d42748025002a38247a6cf4d076544b628a872ca213009400a85a507653ef62d891089ce30164738912d07d23962738c3dd07b639c27d7c6390e05252602c8e6d07ba44a247ac89311ea00540118e6d213208941169055226e3d3410948f580b2015c4a4871105ea224c83e86c921de3e3435188f4929306fc232805912923ebc20385f31f7923d625a88f49f5f25240df80a7012e016400a80231f5e084c48983d907ce37e411182d91c4d3ebe02c8f4d107e087448686a320393d362f78fbc929306fc02c8f4d1f5e2524449908c9293119402c909f080e17d400a80230426025c05382d900ae4ccc7b1900f096a2522999c057045e254c7aac4b51ea93ebe4498e149e9b06fc23286a7014e025c02c8057002a008c7a684070bea084c16c932f1f5e231c6db4fafa65e111498d805701824ccc7aa84b509aa1fc47d7533380ae08bc01c8f6300be12d439a87f109a94cbe02c8e0d265b405411790689e9b06fc98d80a9014a016448489010a8e3d3483a908d265a3fa27a6c0a9014a015c48184b51eca3db47a6932d8a7604848d1531b80b20f641f38e0c837f224c0df51ab9c22405c117906aa13f244c2668984929308144a4501f98360b8a7dec21d133d3e8611182251c59269e74d82e291b302a404b85f508fd06fe46c82f5037e269c84c913312a625fc05382291363334c86c49a7837e254c02b89a71f4226c44bf80571eda029c66982291efd26c617a88d8934f236417a805912a612d489281bf12fe) (ReplayFast.packedGroup 6 0x35fe2b38fb299bf38440628dde998f4014391d16306e70dcc663446f8e4611ba4ccc23d227d1ca639486ae91530294010920d063e05723e6c79b05d1175634986ac8ab7029c05287130699154602c88a90aa20f841ee90fa8aa343b41f390ea866301641828aa906620f64735430587c20c12198c059155239ba182c3dd07c644d20dfc0a70f9a36a40df83050ab60cc41ee83e10a5615442ea90fb22e215d22eac3d707c214ac8e8855b000a015c21a8703133204c405385d48aa306fc182833107c20f8c2a889b1a13608a486d45518f9a06fc182833107c2008c2a8906d2666089481445518f9a06fc182833107c2008c2a89333045e40624ccc55d0242440a45cc62d040e0ba438dce9b0b3d1546114830486631f346d481bf060a156c02c83310aa20f9c45c90ea8aa3016445c90ec866306fc18280590662422c2a8822d225515460df805906621f34182908b00464ccc1129046866336a43e681bf060a1c6c2ae805702620c141f58da90f9a06fc38d85510ab6001402c89991abe10d43818059211e0894198904a93330f5c6d487cd037e0c1438d85510ab6008c8e89333086a26644cdc2c504524cba4ccc0050e0601644cd836b1331266e02c9163133341a446fc22520491c6e2ad8059225243bc1f39125086604842b7455b814e0164389871b11be26642ad899a933301648b190cb07ce433246fc713014e0f741f088b30ab6458c86948b3936244ca38dc71b07ba0f8411490990ab6424238dc0590e3643b487783e70ab643aa38dc70f0e260bda182c1bf1b521f3402c8023060a2aa4454871b184a396c9998df911721c4c8b183de8e3722a402c8aa90046237c737852b266637fc4598e130e26458c38d4901869a392a46fc8a900b22aa401183d91c2239ac9998dfd11721c4c8b182231c5522e629588b3824215d2454c0591c6e38f41ec8e3a860b36a40df890100ae1574182813090e3374c424c31d02b51c6e1118e2c8bab0dac66943df8446389a182cda90f9a06fc4808d7f07ae10d48e8916f060a0cc60108015004621246868325075a0422182c5d50f9a36a40df8901084e10dc21a83d723a20c1443880a7012e0cc416c805911bd0cc66d481bf1202109c21b843507ae47441828d7f22de157405480a700b21c6c18e83df0612326c78588a90ba20cc4459471b886e1f3405283d723a210d46d481bf120235fc8b78999060a109c2ae83dfa5c2013445c83df1c2637a47308d951bfe3764153806908921c6a45cc0591c1a088c6fc43df80ae0f7c6e48e171bda39946ed84b5054e0674034844925d121c62ae855b0aa235fc4be88b919be21c26bfc0a9014a49b266fc551004625e442448b980b222e48b7836b11bf38c471383df1c590c161eb91d1086a10dc2138da90f9a06fc480855d0ab615442ea805700464ccc182897d10e222e48b7835d06d6389470382eb1b7522e6793875e90e30d44162887106420a82438c8b925c2029c02c8057009a008c12a887111be337c7148df91b6a37746fd819d1afe112490f4e2980ae00f403d873f0eee088c6ef8db71aff06740e54cdf854e0a9470248df9b0a088c6c348b9814e008c12f82551e0e36141308d88860b008c3e6933307ae474421a8437084e36a40df89010aba029c02c805719a6337c8b788df063a0c1445c89531afe09ac6fc8db5096a37fa6e8d28d05c90c1602c80571c4e381c7168de11b7638a46c5819d096a01a422480b705d6389418383051ba2386c15692e891bf1f341eb91d1086a36a40df8901084e337c46f916e9e17254c7838d7f80b2015c6ca8d8f096a35fa783c26304d637c246fc0a5133202a446f84ad135734442a148df814e0094010801500460ecc084832504aa31ac45c80a7014a0d2c4d588df137623e411e832f1c3d337e05380a50dba0d2c05d490192fe254a0dfcda90f9a24040df855519bd06fe48087cd037e337e0928e3e837f1f346d489011e0e3c5c2ea83d7014e025c2ac854f0aae3c2c09284db04b638246078de312961c0c0df82ad05660a9c70e8e351c4609ec66f41bf87ae06fc7048e41181a37d406280571b7a067422280a7012e01343e5877103960d4411182d91c453cce98c815e9e63029c04b82d49e4f02a401292850e493c2e3e689011e153c5e1ed8f0b824a38ea783c9010f9a01640928e369e03145c99549019b521f341eb80591202155409284db1e0243ac83c83e321fe30346d64f0187ae01641ee83e921e241d460682252061252e012801512953be67fc83dd1fed2406480812502463fea480c05912020494877490187ae0f7477c85610aca136c4804edd8c6e1802480c0bd000a015c0268025002a0ecc3448637084e10dc38181251f9e3f1c83e8f8d21ee3b740d089009df3049487e4dad844a40ca6d4c5d51309369e42291ff05c93676175910c984b0164845931b211125ee4bd83e707d244aa4bdd12307d6449a3e6c5d50f9a01646d48c251e5e0fa479a8f2707ce3cc43618dad13163c5c6d383ad128a36744bd4da780b236a41f48f351e2e0f5c6d34dad8f9a01646d48c251e5e0fa479a83e71e623c5c1eb84db1b4f30341128f0a9b3b1a4c35488451086203c3f392fd044a166a612c0590f9a3ccc02b8d9d11eb0f5c7d947cd87ae02a404b88f507ba0f8c1f087cd1e823cf46128f428f9b23d41eb87cd1f66))))) (q (q (q (ReplayFast.packedGroup 6 0x22040ae83e702da016446a83d7110a3b5c7758c451dce1b0c2928cc719212216052802102ba0c2403e81bf01e6025c02b8015011a18ec44281290a4a016446a83d723a21c8a442c42f113e025c00a808d0c760294010815d0a4a056c17c83e700b223541eb91d10e0622bc44284670886448488f8557130922be03482292191227e02c8021054e0acc15690c125be4292442c097002a023412f819d017a016402692ed24fe08a41f682190e9e4b64852488182ce016446a8c951d4e3edc7e1843b087a1c8c1148fc08613061403e81bf00b2235404b80150dfe1bd437d8701061215c4442816502ce2204753808d05263f0c39183ec910b01f418481850e021bd42ba87ed06460c9405380971199220637f88a9109214148c647ed897e136c2738881110a227c241869309761fb47c34309830a01f40df8037061201cc0b688af1336252402c908919fa08a460f828921950c260c28773061206fc07980591aba06347538ee5111b25244464d5d8e021bec37a86ff00fa016446a8f0707da0fc61b983f099fb01648448879844a4112184c07d00b221241848ebf10f232461148ed09857029c0528307068921e602c8ebf0e021bec37f88d5014e025c1b982d1044a0a2475b4773837e03cc02b8128861306fc0b68849115e1bfc03e8037014a0164010899b129230ac0ad831d061221e43b990ae9857016484480a7012e0c94191822905a2432a4cdc19d017a029c04b8cfd111a097c19188cd85a2307c1f648af837e016402b8f851f2a3a544a488ae9093029404b8021002a0604424808c915f1bfc053805900ae008c0b6888d063e0c9412a88af1ee61dce13182650ee506160c2819d00ae01647cc81bf01e623d4438c555025506161eb80a9012e061423f47c981b2086438e47738e021bec02c88d5183e24fc81243f1814e025c80643ed93360164615418590e210dc0df846501e6015c1f88d03030a04ac25f84e7110a227c34985ed0d52212c3e483ec87e301f40df80bd006e1dcc94383f100f22332615c8df265d307e00a8c1e927f029c04b837305a1233638086fb0dfe016446a80a71dae3afc1148dc91da10fc605380a5012e0164010816502da3a9c75f815b04520c6c18e83f090e3151403e81bf017a029c052809700b200840e381cb02ca05b41a884371d4e056c0c2831d060e3b841a983f185a23b420c2c0a502ca008402c81bf086e3a9c0ae852102da03cc21a805700b2311446a87030aca04aa03ec05911aa06fc053809700ae305471b8dbf01b20fc403e8e57030a37940ce811124b21dd473288cd1caa158443880b70186363c7138e2908720dcc80648718ac2151402c80571b7e067460a88d5038e21c40b68e291b1d23362a2805900ae36fc0ce80d9022249643ba8c1511aa025c00a80c5038e21c40b2816d1b1e0234295863b1e6e1c0a0c3c16d030d1d3e04b8015050602321b6c03b030f02dc03c418580b201f40938e5680fb0f5c0528097030a126426684d10e9e061c03e852b03ca0bd44c5407d9296016460a88d500fa1c0c1ba91810e1e256203ec05900ae36fc706836d1f1a01f46e98f4d1f9d01f602c80571b7e03640888757250e0054706809700ca01f46c7842f086e02347298e55050e0a3c2218e271bb6031c974407d807649140b5807d05f2097c193474f87ae061424c8059099a015c6df80d90a661d3c46680591b1e03cc6f28197016e21c2466c1d9213d1d3e1eb80150a66252c02c8e0d00ae36fc60a88d5085e10dc0458e531caa01a422187231c4e0a9c0639253033a06846f28d5d1ba5061602c8057097e03cc05280211e6a1d3c6c781851ba605740bc812a830b01640798f350e9e363c60a88d50152025c00a8185011a18ec0c38885087624fc09c88cd063a1c0c72c855f2311061e02b8c90830b016402b874f1b1e12fc0798e59025610f402c8c1511aa02a40528187030a1c0c2af853a8e9f016402b8dbf01b21d3c6e981a118563f1a3a7c03b00b2015c6df80d91c1a029c052802102ba48340b280fb0e9e1d4c928873d05d60444722808f033a0c3403b8de51c42097c13192eb1c4d3cd625f91a312350fc60df805900ae36fc7068e3701e60f5c73283f11e6a395c2618e590a563d042ba8f431f5a3f3e1758e449f8f00ec0b580fa9f5b0db402c80a7014a3d346e983450dfe016402b8dbf01b2305446a8097002a0be418e8ec71b1e00ec0b5813f01f61d4c3b04f4d814a00847a64f8d80b2015c6df80a5004206940d08e451ba63d360bd830702b53d0e2958059182a235407980a9014a1c0c4a591a30a853d0602b855f02553cd602c8e651c6e136c0938f410a563cd27a0c0591cca3cde2ab8e589e6b06fc02c8e371cca15146f283f11caa03144388c1511aa0f5c4a5870290e3016402b8dbf033a383405380a510e2071c3b9924b05d639141ae834505f20c1c3c08dd290e301640b68d8f014a025c02c8021002a05940b388710119321e0b68c869e0f0054011829504190fc673281bf01e60fc478384e700b2396c2f689b49e0f3c1c02b812a87e306fc02b8e651e0e03cc1f8812a9e2f00ec785c0b710090fc62ec805908ca38dc25f86c307e21f2442586af13693c1e02c855d1cb139961eb80a9012e11fc02c8e551cc325244c24e298aca10e43814ddb854e0ab470d4dc986e6334a6d4c26b00f5) (ReplayFast.packedGroup 6 0x3efc6ee436d885e0c24213821903fe049c0df80d900fa02940268021033a0db46c98d871b16031444282a706c6071c6cb816510fa1546282815c86db067410c81bf01b201f4026803b02da02dc1b68c87250e22141988e11054e38aa1b7c56106dd14ee37d86f50dfe025c00a831d1d8d0eee0ce80c324a50ee605380a5246202ea1b7c5650e050cc63ab833125d90d8e3ba877124b21f2c198c3b902210b5e05b8c7c851f0f5c09380a9012e11fc79885610aca18ec79380a7014a025c01083730e060b5c192828f063a056c43e889884330cc410c807d07c6001418481ff024e0f5c1b18fed1f7e3f541f6822f1fc90d8e10c81ff06c600141eb91d1086a10cc391436386620c240ff807d024e08a41f18ff5044a3efc7eb4331843206fc18481ff07ae02a404b8331045211fc0ce80bd006e15142aa8437190e0bac7718ceb1da50cc605e8219037e00dc1eb8fb3086e0c242aa8545033a06fc6438ec2843301f41f183dd037e001418481ff024e0f5c8e8833106c608641b790950d86331c7df91aa86df0f5c1ee91d104520eec29d86c3000a08941b7453b87ba23b21ddc22907ae0f748e883e3000a3efc21e90d7051624fa10cc3dd07c60eec10c8fbf1de108661f183dd04323efc84a421982da018c05e8037009a005401182190eae4a1c3c480768433067405e803701b2217c10d8219076e0ee492043bb87c60f7443a86c307ae0f748e880050776331c8d543bb8d860f5c1ee91d1000a0894114836f998e409a1b1c3dd07c63fac8048fbf044a3f72198c07d03fe0c24198830907ae12bc6c643318a56136c1eb83dd07c60cc41b1916306dd0d8e8e8800506c60dbe86b906b181a0894813436392960dca198c4db07c60f741eb82c50452425460691aa861306fc03e80f306120f841ee833106de42444c4916306c50dbe0df80f300ae04ac0df80f3066226242ae830900fa0f741f080a7213208a445943638452434a198c3d70152025c23f807d06120f741f09091066206fc07983d701520294899853b2346303499a43098612231c03e4309837e03cc02b830902550d6605380a506990c260ff83091c26029c05282eb12010c26709836305d6392a0ffc77306b201f41848e3b07b6154471f855903fe04344c580571b7a382417592d31319087e01d806301b206740c380b70e7a1ce438e821f0f950d661ac80bf016a01f41ee836f216e10dc766436f86b202f405a807d07c20f5c054809706de11fc21b8eaf0ace3b6a1b7c05900fa0f741ac80b51db202f477c8d3504b6029c04b82d905aa0ddc1b7829108761c0a1acc07d07c60f741ac907921fe08947df903286b3096c1eb835907da3efc1dd43ed886a474405480a7012e334c23f82d5086625e21acc07d07c60d6421390f886b301f41f181bf20fe015c7c78059220a00dc1eb804d00d211241c18d7f1ffa06743e4821b24e50c263b983d70152025c93081bf01e6061602b812e80fb0fb403e8059061206141eb80a9012e0d6487883e924c243aa1acc30900b206141f683590ab243ba1acc30900b20f5c0c280571f0a0fb46bf90eb0bb212fc83a810d1292262c3a082eb00b242cc0de90dd06ce23c41ac8aa10d5d1d0603e8059061208a483a43ed837e015c18480f3025d0c260c2807d00b20c243a783ed219a0fac868805920d208947df902487db1d3c0c2807d00b20fb43a083eb0ea708a484743ed86123efc1f6474f824e06123a0c0590452422a184c37122c5061603e81bf00b206147fb83091fe61d04798829100b232bc46a843b0e451d0602c80371d6602d43a08c5b0e82016402b8f4f01b23fa401b83d70ea6089407d822d1fb6126460690068e83016475980571e9e3fa40b28ea70e820bac7ff4741804202940ad82f9014e025c02c836125be3fc497f80591fd207b415680b525b21e1c3a0885a861301f40c2805904523fa20c2c07d00b2015c0c283090fda21e40ce874f1ecd21e603e8059110201f40df80bd006e0f5c02c805707d222140e387750ea60fb444f82291ece21e4847489f80b2015c8688f7910f3303406c849901f51fb63b987ed037e03cc053809710f20d843ce82d0910b15144a4487987ae06fc03e830910f20fa40c287ed113e0f9c45780d92622221244fc05911aa0f5c6128ced113e423a457c05911aa015c63b8f971f36227e3618533198d221605e803700b206740e282eb0eea08948898753207a03ec24c8c0c90f3061402c805721d642247ca889f22c51fb6184818500fa06fc079805900ae04a409588790fda42247ca8fcb110a227e1b08d9c910b00dc02b80591f2a422405e80a7014a025c112904505a20a2c12f8ee500ee0bac604910c90f301f40df88790fdb1fb44464879804202940ad82f900b2422443c82b3055a443496f90ae90f3016484480bd006e00540118225208a083412f828b04f23b948df90ae8613061403e81bf00b205940b6830921123b944428d2f10f1221602c8881a11208a48654309837e05b403e805911aa0f5c02b83e707d20c2463b8f851ece3a547cb8f9b08761b0c663874f84523de2184c02102ca02940df807d07d222040ae816d0612061402c88d507ae025c00a8885184a33b483a8ebf211e1b0c292808d198e10f444f874f07d9227e02c88d50a4a33b43618cc7199a0a62442c1bf014a0594010807d07d2)) (q (ReplayFast.packedGroup 6 0x112c32249458a5a264a49fc6dd1d8d249634d9262921318cc8c7453b818214ea480c6f71f5123d68ad8efe91e3178c4a845c988be1722006c0c1001907fe31a81fe91db00f46d448df8c5225ba466c1d9247d176e2ed92a4918f0aec96544fb891213ea27bc51509ed22ce1578b1c915f00d456048758a4e21d21dfc1b3077d22a60d98550830f00ec0c3488b8a56222a451c6292539227e17a88a2911b0ccc420488583722fba440c51b2499216e05a885a9067001441948318e1e20c23f6c0650db21b6c0348c992366325c0338c8b19124c3464f86790ce21fb243ec6db0dba058401786d9247202b490c81b101751d2605286db01521d2243cc63122fd156e0d9855a90ef06cc680487582a21432424c1510a161a0c8d7483f80ca019c181480588c20b0405847ed8b6e175c4d047d388ba343a3e8c2c506f91f2610382748f13077c4af47758c6e265c313806300ce18ec31989ad1176351c1038d6110511dce34c87048e9f177c101862d249d1d06016801904251c8e2c186310b511c5e64681328d77011c08446518a5212ca182c3051551193e1828e6b107e39ba182c30512f5159607b882a8ac32cb49508b288ab703bc3e8453b87ce0722257c1f1042111be246850a887706cc919442d8d0a0e2c215c58b0065103e34792150e090fc61a7834d063646ba142c5c51e8d0a062d3804b0422180414082850d7a10cc38143ed81de141c90643cda65a08a446f43bf88b2141429f436d8c66163420e861c866306d41a6432d8c9e02bc32841ff849a0a620dfc0450119036e03280dd03424902048c091124a132448d4091899e13144a2407d81b6024403e81bf00ae07fc1f08f6b07ae1f4c1ee8f9f07da08a47be41ff80ae37141ec8dc311ea371c02b80f31b35036e02b809103fe01f419680db0662049c6d9433187ae02a404b847f07ba015c0938f5081b70cb402b80910fa607fc03e81bf07ae0cc401b83dd07c647441e680db1f663da47d186c3198e0efa06dc3d723a2015c3e986fd0de6149448484330a5e0f5c02b8f691f463a5c7a4842b181a018c0c380db1f3a0db47af43cd88760f5c054809708fe0f5c8e883dd00ae1f4c7b4843d0e460efe1148f7a876f14cc0cb43318122015c19688f51cc2370a196c09103fe06fc1eb832d076e0cc48e885610aca015c3e983b9886a1c0a198c5550ace029c052805707720efc0cd819f1e960cc47c843bf80ae3d4a198c30706610ee62aa856700ae3d4c2aa83b900ae10dc74c43b9817a00dc2a28c86876f0cb42aa80570122371a196c05701220cb46e181ff0d760f5c29591d100ae1f4c26d894b181a36d41db87231b750ede02b82231b6d0cb61eb807d0122015c1ee83e31f463da426d8c0d044a3d7a184c517090a127a147c845043f145c24290a684331c148a686ac81230c240df81ff00fa0f5c093821923a2087c1dc8091051e01cc19686fd0de614ac29289090a6621f4446436d8e720e0c38b432d837e01f418481ff0432087c048828f00e611941eb832d06c7252c21f432d837e01f40ff83090432087c04884db1ce22612147c07d037e07fc1848219043e02441ed846507720f5c8e88127051e337c7078d871c2e2214034843b0d860cb46638e06865b0f5c21d81271bbe474405480a7014a385419682a91c16150426d855712961c0c29d833186ba0d2a196c19d01b2029c052804d06c6072c1a88353069a382a147c1bf00fa07fc1848219043e02441dc83d723a2049c14784db0a56252c19683bf181a1c8c6ee82231bc10cb61eb8309051e136c0df807d03fe086410f809108ca252c295843f0a8a0ee48e8821b065a01a40328e631baa155c4248702865b03140ce8445009a11ba147c07d037e07fc1848219043e3984048c3b907ae47440938025002a0a3c1d984af09b6024419683b71cbe379c6c9843d0662030c1b6433181b20cc41b6c7231c550cc60ce8383089201a405480a5009a0a9c198841506da39a21dbc3d7024e0a3c01280150766136c048832d01b202a4052804d086e36446c1806908920e0c1db819d1b16030c1538331082a365c1b6ccef081d0cb670884371b0d024600a83d7004a0ecc24c80d9007602447858dde81230f5c0548097009a024423f8de6851f049c026836d051e38440488de6851f0db41eb91d1024e0eb4147803b00c612fc06c804d079a377c7038e0f033a02dc0c384490706321c40287390e7e146c36787bb0f961ddc20782a506590f361eb804d012237ac2aa8d8c812300ec03180d9033a02dc048818686db049c06c80a9014a01341b684371b22360c6c3806908920e0c0ce83b71b16030c1538331082a365c207855519dd0ede1eb91d1051d0db61dc83d7024e379c6c983b71c560ee4734836d0876474426d855712960fc438143b787ae10ec0ce8e5f00d238448e880d9009a030c153836305d639241b6854509b6156c0e381cb1296059c1a887031856375a1b6c10d075a13aa10fc3d7004a02a494291d103fe10ac216872306d9024639e928724b20cc40888091076e087a1b6c42f07ae0c24213821900fa0db40318d931b0e362c1ed88851b3221dc26d8c0d044636121b6c42f08560c24213821903fe049c03e81bf01e60294010836d1bce37846c18445077e031c1e681a11bd6372c28288a9032e05721e6c03b1bbe0a9c02683cd04d6) (q (ReplayFast.packedGroup 6 0xeb418f801f08c60c4418a82dd05be461c0be91a1012e009423f83628b8f075c2e380570261171e0eb85c700da027c05080a31a29171e1d8839f0c6e0c7c23191870b8e46ba585c3ad0746266c275865f0c6e1a242d387150a7214cc36e8b4506e6456200fc06d003e47424cdcb0d13362c2c58a4b278a2e32622e3c1af02610dd631b839f07620c7c299917f06ea118c900865f0b8e0d94188868105ba08342d445c78a660c7c8ee44639b222cf21bac31f0a6645fc900853907620e8c1cf865f0b42169c919837506ca06440cb8149010210bc21b8b270cee1a942e185c70622118c6ae8b3c964f16841d68b270bfd48ce18f8533240247761d683a309d64772593d2332356008424b8b26a46700b424b9148a463461c1884d5d804607ec12780b0964f1a248a490052342016405386550bad2c365868d5d164d487e28a8b4ea3bb075c0c881af02592cf68ee91aa961b2cf45ac84cb161948568d385d0a4031c5432f4b8780da00a47e34b458a72440a593cb2709862e1a58acb45098e2c528fec68f1f8147c622c8540a3bb029c12b51d186260c540379186a37f01b40378314a3570c7c8c38033029a3f1a8cec07d1225463e88b85472001461e16e82df006545fe036806b0329456e0ea812aa2b34154736822f21b1453636a86d3176d354e4278d52a2931a2436e82dd0b0a1a12890c4e105ea45f288fcbe90c562a02884cbb50c56296a882cbe70c5629fa87cc5ef0d9543de0ed837ca1df04d418944a98cea12a436250dfa5e61c32866c62b14cd432e2e985cf2193117c8d34fb7815606e48e7465f8d1218dc75846138a2a1b4c42a91db107a209427b84f3026a198c32f86130e5a08ec7db50af8992103a853c6d10daa2ee26dcc83b107a47340c782e704ea01cc6dc50a581e606f40c8509f89d22a5a845c20105c5403636a8f84a0131ed41ad4b4b8a3614545a550058dba00cc16e842c9fff09ac1744ffb97ae179c5994e658d1e39927facbd70c5a29e27f9c6931a893a7674e92d0811b01040464ff194fa18b45ed4fe986661c227e7c91f14b93f1e8d78313057e095a7e1d079045238ea7e0c6910d262e527dfc1351f6f0ca418a4fb38d020c4254cca990d592046408859c9f5b45643544fa989962e0a7d3d14b1081183e31f860f24524b3a7d1cb631d32290a7cfca370a2a28e2759c5151d651c9e39386aa9f3b0ccc623496f8c524a7c4b74f35858a3cd27cdc4891689205630792291f0d15364b7854d10293e5e2418b7e9f2b46744b74ba397462ee453e86d512212e8e28b851b17453e3e266849e9d631b747584f8d90da3e1e31f86970e093e1624291b09adf20dc6b74e99840e3a62785c51f1e153df6333866b0b993dee0ae834d06293de67d384a69df33be44514d478986120c6a34f738d3e1c82622c57f0c7e31127b5c5a9076245227b3c32923f93d7e6ea8b529ea71b443478d449ea31f8c8dc4f37863e149420b8151072a142c3418313057e10bc12b81931e6e008c4ab4f4f9f4e22027a6c4831f613d2e40988a29e93081c7a3ce9d22853ad61038eb49e871ab44228f41901e228a79bc08103aa064a79ac1bd06b521260f1856e872b149c18f884887270e4c1ca47cd8f9a1b92798c31b18ed3c9e26284cf17053c2e7838bc48c1f15fc31f860e9e0f133c77fc0f71dc13be63e688169de3133c770c9611d593b5e275907a9da70b9490086a89da31a442f18dd09d9b47ac1774ec7892a05642854ebf898a279a75bc7990f361f8c37286610949372e6e58bc29d6712248ae4eaf834e06ac18a4ea785ee04a274cc6d30af618a474bd19d0b313a564a889969acf1b746b34e718d46175a732c69317312dee5d184c916f5398e64b86ac9cc320444514e5f8d321cb272bc0ad0699394e01792189a631a3c6984e29864231da710c07d1231245e03e891691cf01f44734e17857209726f5c02d005e097405792189b1b02ac0568d8c860704d41814de3899e35ac3574da9890620b223cc479016100960128da89bb71a1c38787029bab132459f4d2b8c5234aa6e5c4c1171d3726079879c9b8f1a6c199870c9b8b07340584dbf81e604d40ca4db38292064a6d4c0a9243135ae42287df1ad53406369857f0d2220dc6804da789062df26ced1e305f9366e172920125a1365e22d82c11b1936460fc81f10b51363612e80312431360e2448b429aff133c2688b229ac313142688b189abb13445924d479e8a128269ac0d108fd340642286aa99fb03dc4ff4cef8d86378a66fca0301ee2daa666c79105c5331e31f8b2e995f18fc5e34c9f8c7e2d9a585c4c909a62c2a64bd2431089193e07b8c96860b0c143274c99890a34a48ee849e992f070417287b706b508fe2f4823e965b120c5964c95a39a1fe2648c01d0425322e33387029913069c1be4c878e2e04c263ec2cf054131de343923a98b70c0c8f182e2988b0ef42dc4c2b8afe18fc30a4c25865e2aaa3f5c7eb0975307e2eb85cf0be6469a606c47709c615aa596c0f7165930262f985ce965b1a4c86f4b2981ee2c766d391429637281c07b8b709583069c0584ab58b62103a42cc32f10b12aa615c82d895430384084499b899a133c2608b1a931b26345014993834e07924c6c62913f5262619c885125861c324bdc62916bd254636986290af6461a4a5cab50d5d252617b8d388c8b) (ReplayFast.packedGroup 6 0x8ec189834306523f1c4328b870d0e1c44293897d0c4e47246ae841710ea118422e870b1ce2327a460d23b0d0620bc13b831f02a20c4c19486d10d0e1c44293897d0c4e2024433884084ef20bc01288c104ee2d1e2988fbe84ef0c7c17c8b51214e0d440b28a3710aa476c13b8bb917322dbc1338ab084ef2d4441e818f10aa476c41d871106a205942bd8b8105ea075c1bf82c5168e452409a826714a2081c299827684cf20ec3f088091006130444082670a921e040cd80c519512d1e5a384891b531a844164b518a3614545a84b8197022d443508da8918320bc012923b090219d424681510a4e2fa4460851b16e5230636986870e2225f4313831f10761f8417a81d70d9223040c884bf0bb203cc2508fa2a4531cb47cfc3291f3d457e09a8190a25b0094417869b0e220c7c0a885272476120433a8683091a0c4c19482f503ae1b240c884bf01e6479c43387df09422d7a7fad24723cd3efe44f867516053e7e17a93088e171844914870a89e3145442a91db0d3213c45584aeb95623efc384482f804a20bc51bcff50c5618a4538482f946e04d492090a7004a20bc5758af917562e345588c998ff621b44464aeb97222bac5d6482f946e04d42999241214e32647cf912d0a2a457c28a8ab11a2a20bc5a18481160544b68f28a5a9f3f2ba45758aec993328dc09a9241253e429c42a91db177a2ac45ce4aeb8a2a3e3251bc025146e498c0129241146e2f7c57c869b251a0ccc3964a37804a49349208aeb063e14cc8538a3706520c4c18a868304762c0c1998c989b73081c6dc4c999446081c9008db8946f49045758533225a4794920868719321a0c5818a370a2a1a6c3964a37948a498451b4c99863e0cc40e6819102063264346872d0a363e7a8f2c20715df22348f282e295d70c7c2999241214e2bac1948313062a1a0c11d8aef040e36e428d851516a22c0e08184e109652bbe8538a5114be1224350851522ba15ec53e4aeb863e14cc8538aeb16061ed41ab81bd032203cc57792a4960747fc40482e30a2a081c52f427784ee01cc0c94aef9df2081c9508a5e95d7429c5778aeb16061a8428a84890af64572952d2a1176944b65748aed0d3244b2950c51523354a7e28a8bbc8c2315ec308529da57e307a946c515175549b61028c80a4c73fd43158a70a4c3146c72f52598a362d7a927c683246549363148ff4a4830c7c0a8923b0d06490419852458a3628fa7cac6d31f2909d6103888304ea1e2c40b524182a20c7c91d8683170e149c0e68fb7032610bc286523f8202021c0ca52338a4e054418f8b87066207347db9232a477054418f8d1122a2105c1ba8540a4671434912c4310325480628d9240a3bb146c28a8b48a3831b543698a589903269c6404f8da2be2ac223cc21d0b750e4e22d8393243111ce23984789a6f122499f4c998dba3f1c8d7802d0062125c9784b458096083258ac6931a6d2c2e8ed84f495bf19dc16d4a9189d20bd454842db85ea2302012c02524020b6a449c4cd09822c6240fd08b145d118e5a184c716250d968458a5a85b7009416d836502a2043464c436585b6224c1b282db23820e8c1d690a70762477409a881f00da2b7c1cf814d029218dc58584630d022c542d44463a14e18dc1d88463063e0c441a680a71ed62c560fe916895bf1454404885710ce1fec56f8b73090a4034266892716612b7e28a8d151f0e327c6e38ade96170eb428d8b4c86cb0b6c1b291c091b31284852826691270094351901d0b020c7c31b83b1193216a40a48b4517de173a1b2c3ad0762477409a836516962e9c88f91091a2a4ae491f43659696429c42b87fb16d634545da4359a3e2143a16dc0250bea0c7c31b853306c60b6c0a8836506ea224c1d8839f230e0cc68d7922506250b6e012865f0d7e1af429985f50c6e0d8c91d85ef23820eb418f83b1066204d416d839f021a461a198c3b1004a197c35f86b10d7a14cc2fa863706c60c7c58a839f16160cc4341918711b20d62198c31f235e0afc1a68331035604c216dc2db103f1b8c5d3911f221218ac68a8a770ff63e3216dc6d3248a146c42b87fb05b6146c68a8a5a85b70b4c16d8b0724662ce216dc6d30a36215440f88570ff60b6c68a8bb0a48b490451f8b730da6215440f82db16cd490628a8b4ca47f2234580523ba3820eb4012865f0d7e2dac35e85f505a629e45808b3324670b2426690b89aab049c6aa51c1804a4704900c7110cbd2056368857f102a20b420484810a1d477664c839f014a029c1a68b0aa38347045e84c998a6618dc1d183b106c632628e0caf314ce46de164930aa35702742a051a19012219c3824beb869a473a383c6d10da62faa16dc7070c7e15fc16d5159a3821ab28a4c485105d429e36990a69e6f46d46a94d15890a13d264cc31f162a18dc2d4839f236e46aa5d3cb6b0c5628fa5a2d2ef041a0b741884b3d8d2a0bba58ac6810b0a3f1a586c51b0a2e2e9a585c31f06260c5400f82dd16790d6629986370d121b74342914905be468490c843f00d60d648c345c785920d52012c31f004a05441b283750c6e150405180a9082e11742308d11073e0e8c1d886750cfe1a0c24a8033235e36442eb85fe86eb027c7db43659e6e21d21b1c06b00e202540519314804b0eb41d184eb0cbe2c2c9008375004a0d942e3402587620e8c1cf85330c6e)))) (q (q (ReplayFast.packedGroup 6 0x2e2a2cec02504ce041c13b8bd914de0a3e1008f4684ef09dc0838025051e2c549464277804a0a3c51b8277020e167426484d307422c5a2cec6d325350a3e083802524b200940838277051e1b4c51b929a851f3c9c6ea4277804a32bc083c26704ee1a0c16e82df051e16745e58a65040e0b8c3cd884f11b214c434a898313023d1c35584bf0bce12cc0838b2291b30a3c5e6459d925e236460d857b0c520a3c2ce8a531952291a497c277063e054460d8683134d23661338bcf051f09dc341828f0a62236425f8d6491b30a3c4b98277125e2364527851514a33d2452c4a4f84ee25cc147892f11b2009451b8a459aa61e6c171820723824a6a46cc5310d060c7c0a8850f11b203cc7328eac925f25cc1338a7b1b5224bc8a68bb70a2a223a497c28f0a6209dc3418e62851f25cc13b86831ade0a3c2678a55125e2dbc4968a3d0da2223c2898b4b14530544531428f9ade25cc7328a29149e291452c8a3d051e1ab2522d0a7122128a628d8eb514790e661038ef8820f041c1cc803292e725cc31482770d0648ec5c08a45145215ec31486d316f629442448b64948b291452f84c91681293e79b8276934f149c4d3497384ce15ec31486d304ee25cc52786a11e6e3acc52e497384ce35bc2bd86290da609dc16f82dd040e204441d85151d3225cc4b883af073a00ca74cc2770d0635bc2988e63863e05444d3c50f02062366298842f032909de46c8277179116664d385989cbf19fc24790ca995312243698b6509960e8451542778af61b4c6548b1511b209da215c589085536e67a0886690af122442b8e5f0ff60ca487784f4995323645e6cc1b14ca081c6b78bcd0bd23a7260dcd6f0d2a15ec5d4c629047d2dee347823e95d74b0425e48d997522bac5bd84c911b2145436a891114952ea65758b7b11b214545d48a2989a613245148a34975318a436a888e94530e845144b7b96f6236457580250a2a1b545d48a4b146e3fca5d1c68f24bd2dee46c8aeb0c52145436a929a91b32bac01288d9162a28dc5d1868f16823b3c5bd4b418d1e398c5a04b818af6306a5a0ceb514b1236657588d9168236e43688ca916962e0452c4ca98c52398a5a0caeb11b21a3c368831f02a248ec1898481195213242678a351682081c2bd901e99530ca46548e99149634c63848d3110d13a660128a371cc71a3c7674ca986521a3c654851b16d6009451b8ece9b7313242678b3a946b13242678a349a6f4aac8528e62995318b4347872c8a2314444214c1b8c5a167610382e30f2e204c2ce4ba391b22bac58a8a5b040e2e8c4d388a297471a545bd8eb48f17081c3c54aeb9746099c575813519512bae28a86d509da36a45758d3718352bae6d486630af62bac5cb4c1b8a2a1b5460d4ca984ce2e8c28a86d51ade14c46d4831f235e08ec6dc857b195234de1038d37149d36e66d48db914f532a628a86d504ce306e6d49168974735bc1338bbb162b123491d4a4389922c5246ccd6f11b2429c5a88a43174618a441e8813183632a452f4a4396a2290c5b785e91d3123666b7802516e6146c26788d914fa3fc45d248d99ade2dcc267851b063e05448d7823b0a4e1b4c314883b12a21f84204850f090223626b7c267004a2f741338bcf04ce35bc53f482d8d3620b26b7cd6f04ce36a47a14f4b9e9620f27a1c51b0e0e223a79bc683247536a6316862914f535be1338b709abb00945e04caf84ce2f72654c2071145306e267851b20192ea63168ba5840e3cda5c4c51725512e06316929a96cb1a546b74aeba29a4cfc2bd8f8d176d29ae7a1849d1df1298e305850e94ab18b43148a3c924f3d1425248c196161e4240ad0f7016109de40a8a6684cf099c0128bc104ce09dc5e4482f8d32122494c91e684ef099c13b882f14cd227e5d2851716ad20be2bd86d3102b2e945c287c9840e12243c5c6a1203d1c2e3508c1a8c27021c1db46118d062c0a305c52702a20c7c20d923f230d09de0a8857b0c521b4c133831f04ee48ec240867f0d0647245c38313235e3f1c1948343068208ec01180b1082e21d4230845d1ce213c43858611171236a4411427782a20c7c91d8683170e0c4c8d782bf04ee2faa278ccaf17a109de0a8831f24761a0c8d7823b06260ca45c38527092619fc33a82670c5202b40e68fb7253a064c2868073081234ac414878b0f9229ac3078a6284cf20bc3888687004a0c7c0b282f904ee205413384f117522e2c28a8b8115d513c6012882f04ee205417c816504ce1a6c8538b470d0e1c445c0831f23ba227c18f86131012219c382860b09e22e3244fc71114aa18ac9144267a14e0d445c88bad17b629d424485150c56215449391db17aa2ac43518267113e2d8a40ac277105e009418f81510a4e48ec240867f0d06123451b8b87062621947e391c906520d0c6ae841710ea118422e8e71118244b434d851b23ce2d745ad881510d123065ed8b6317aa1b4c28d892684ef20bc5a3882f04ee23049008b649773247c52d4b658e221a1c5b28b818c4e3ac25b2c6d10e220c7c40488671f3e2102575c6d11012219c420832910aa476c3888ab115d604d403791cf05720bd41bc48c184ee1b44417831f02a248ec240867f0d0612345c3831310ca3f1c19483431182146c5c091c91682357434c8709082e21a441688750af2118422e8e7116c92e060a8831f235e) (q (ReplayFast.packedGroup 6 0x133c5134a318b06188c97785a8899b28c453484cd14812a1e0db813094c72a1c53148d991b2187a571d0c71c9e08a484342198d1e086254ac33915292b4683d9035044a38f2180c32f23ce4b0c1804a87845e088c7044a83829607340c84a7b9c8242f4114907e94df065c0ca81cd241929ae045826e94c741940e18e2294bf0b841c54a5d86722a1a52ccaa5227e2b9252ac5270296143a529c7a110d129462968dda949f038c0728684949707546e2434b83560d2a451c8a320ca08b47114a45843a46f2519c32b1599236631a85830c4623642d4804b04120e1c0388325085e14cc1d582bd05b2025c06780330f3a03840c948d98c6a169c46c4a2d80fe064a4a2c1dd016201fc4a24a29892a142a4c1c6ab25a23f0249fc0fd03212366192829f053201fc0a148cd8656311a451c22b046a38221bac3750b0618d4126862300e2187c192808b0a660ec41d5841d053e0af410482d9012e033c019814d03250dd612685830c6a188c30f845b06ea19dc038832501160ec41d5841d053e461c2b485a72039223e1a08ca28f93052418a46118c6a1b64296897886eb0c94188865f06d20eaa101c32500fe0b3c14e4087840612fc1ba80250a5a1c4c0ef856f0f1615d423a847b063e150c0a888d9032619bc0438439127d0dd610187c906ea0e8444788a30c2228b42658a4a8c231a3c308896e91474824519488f84061f241ba83a117023fec4518b3509962e621bac7c9040628dc447837514f21b4c2bd8a3f119a1a3c5c48a5a919b297c34a8b8886eb12fc01281d906e9223e3e48203146e12fc01281d906ea28a45b590a7146e2ed428b888e86eb0094296831f0dba05440c98375087210a430588750cda45ba42bcad109962b623e4c85714fe2fb48f28b0486eb0094296831f02a20dd419886830c1601c45f580a70f910dd6012831f06ea07442b64857804a1c3c18f852d0dba376c46681d90f16260c92788568e37121428b854c88631c6c1714203804a080c21884db0dba0094296868b063e1c4c38181df086a15d2451c2071d3918462f38a2e8c17054428744318406228c21880250a5a0bdc3058611035e040c0964611863e47a2305c1d9004910c610180250a5a184401282030e1e0c7c29686dd1bb6228c34584310c1605440a48543015e11d4230845d069a15d4188817704ae19440fc83a1095239c42fd492f813602641a64431804a14b418f86dd06620dd40e884308c1714b430548a38406136c012483d8bba2f8a305c4350ad5080e30582031e9229e2305c6dd004a14b43058713063e20f433787030d06077c10188570af61b4c8a188450d2a20dc4518d831699228e2428da6907b182c46c857b0da6080c4518f4914b612145b247d186521f42305c203107a293c51b860b14a2291428b892e949f293c1018a530c521b4c7a48a5b0a2e4a6a529c60b1079293e1018a3f0c5228a610385e91901269e15d834c925f3d2451e483d907a28dc1018695214e228c514892f134e2ed2514ca5b134f145c6a2492fa14e081c5358d4491471a5475a8a3e907b28dc10180250a5a0c7c0a88313065220f44518ba315022fa45ce82070d2629aa451cf53174a2a0241ecae116e628fc103868f1a6d20d636886d316dd1c2e1998354886320d40c94203840610c438548358a5a1c0c21c895e8e1736a43378683004a14b418f86dd0e16077c389870316e21c1c42b883514f62e5c5db82070906145c41e48358e0e00940ef852d063e15ec5f6869b177609dc28b8721106a1f743fd84a3894203cc251819090af0c7c0a892250a1d1f263418a288e1736a438387c90c161c2c2bd8be68e171c2c13b8517107645748e6869b123e2a0a305c683004a14b418f815122a2143c29b807117d6029c30547c994822b8c8f28b748e172dfc241870a886310c4012831f0a5a1b746ed862716d6215c8538bb50a2e3e12218c025063e14b436e8ddb0c4e1f2421888a31702296a451c51720191f2642b8a3f169a15ec36987c91685215e0128431863e14b436e8ddb0d0605442878431260d208e1038a7e894704d427a42038406128a3c5c31f02920dd22a6cb0b10a9128e5f38bed0e0e36a418f8b7109462eec28b88571735128e5b880250a5a0c7c0a88313235e08ec15f88a30a6e07448a888750322120420480f31a56208c3f084a28407009410181df11b224ba101c54d0f16145c5b5851716e62b8451f888d040636e2448c52d03b222423c5c025063e14b436e8ddb246615345da8025063e14b436e8ddb24661b842bd8b4d16fa120c5be878b14b525ce3518972925f24bc0a489838e1e14b446684e70a86260623a8574925f00940ef870f063e14b436e8ddb032610e427385748a9b28dc2a6900d125d25ce38784e30be61b12497c6d5063e2dcc42b8b428b3b1a6424492990e091536012852d146e16740ef88d9125e1a8c4488bb5169a2df45d88b1f09061532448c70f09c62242497c0250e1e139c90348d9863e054418983410686228a2ceca37004a1b7418f852d1bb648cc853859c91470c7c5c3802502a23f1c8e580230162105c29a88748e171c2c7e7454d8bba153241ec83d102646c44518b6c8e3311dc38c459d8dca1e6c5dc4277890a3e6a133c47b08ea02c2083cb830996099a012c107004a3572133c3a1164100960838267004a09dc5ec859d0992) (ReplayFast.packedGroup 6 0x4ac25989c1836e30c24bac52912e925fe0d9815a92eb136c2ba4971806200bc52f403d82d200f403c495b864a18d4528494d8e1e15d249dc0c5187d24e68c79118925b16042f785a89257115c1c683d492530af4992856883930f640e44549888e152225bc631096d0bce028805305e5246620f8d108cbb4a3c32e8598922f110c2364913899234c2487d30523cd243636c863318ed21ae40d886a92171464404490580962dba481c70f09c61b1247fc4c51b4e35ea474c5b70b5e43c2473c69b1f562102128c251048a0092400c1a702b51f9e31d82d28e0b11241c183c08b670fcc63341f984b209540fc861c897b039c45444b78b06187a237cecf0f6908fe291846e843708142cf404d809a086c7318953097e26142ea8843229601f434980a9014a150402c8057097a1b4438482190c7a08fc25b82eb0b6e3e6225bc05900ae42347b685b3096e1c8211fc693097e016475a823f121a175c2c385810aee243c5d4890a847f016426f892b0bae161c2c08577125a24a44bd823e897b086c7318953097e01f448c84df130a24ec28d8da70ba90f1e2c38d58843702a40528541137612f43828d7b1086452c10d8ef90e11086e25e89bb0e0a086c05480a50a8201f402c8057225242647d28f3f04322e8c55a844d078e03640d287c30eb60442382ce99097b261438289530982043425e89388e0b26ec10d80a9014a1504382898500ae043484c8fa5025606f43f38939234625c428a854b1002452c17587088fcf146c854854a843726ec05480a50a82008400a8023043604240b2895312fe04344c5909900fa08a411290d920aa083412f828b115e3bca288c51b1de1086e05480a50a82254c4c2821b021a12f61d0891684371a6402c8057099244a484c8fa5096e1442026c10d04363a64026821b097e015c25e918105ee04c225ec21b0cea256425f8d131315086e086821b009a12f405480a50a821f9c4e080a7014a0d344a647e7815202942a0810d0436270402684bd014e0d34199930b04523932382c10d12b112f608688fe8437086c4c2868d0d5a21344038843229601f4353804d0cea015c44689191d5a1c1407984bd1275088611085ba8e0b015c382421b92a62614026868d0cea015c473821b11d21c1626f8d1323024814756421b8d4e1ab442287df00ae220454c80f3043512f6439821b837a3a9a0f7d0e90b6e437207cc15101b70c7c189404d9aca244c05480a50a82261473186a706a21a34481890509d60f5c3568843229601342018704809b1ab4426880710861f9c42287a50fbe01344ad893b12ea2d44440848315321b5489e8ab10a9203e45b284bd097603140ce8383089204d474e81ef0436036a482ce6d21323be4881911906c22dea481c0a9014a150448183a1015202942a089850d4e1a3402b8e2100fa1ab410c8ba3120a2114421884d056e0ca428a848914861e943f388071a1244f425e84bb0a921a942d582eb001a3852481c95b1ce2137c03e89029ce33be45d14d659d32398a689c5311ac9244e4c28e631ce2398c3468eb31226388426f8d132345244e75980a9014a1504731807d17463be426f89129df3015c84c82eb1f493b3e3d382fe9d672614731893312a61a347594eb58a36369a759c51b1b4e1ab274ece151f76017c0b392e69d332614738c4c900fa240c1d08090956b16dc55a451197460bac28885d4838b02f40e2926b00bd399609a88508e0b1a3402c87050c7a17443524e63821a26d26eac7a705f92a6628d84cf153137166e38a53237936e670485b71c6d36a619582ee9b4f21146cbc7df2371353618e8d4c9b2335641268fb29ab318d46ac498b812224e4260898a981b14ac606460b8a4e182a581c5311605360e38891208f131c4c3c44d7f8c32365a0ffc31d03fd23b605c88ec9453149c51445858c721612564c6d115912d3e36e8b4e850310041404d6f8e2647b2004c05100112db60ce8b6c98d30194634426d9ade1b7c13692f5201135be404883b0f6a47347ff835a9abb0b3c16680b09aa703dc17247698ed20b925aac4db0ca12c4615e92bc9093136c42449379afe2c442698b5490c7218c49b4c7d80fe31f269bc32f2555007e18f809f01420d3400f4d2b835e04a2681c32303be340a68cc48d092248320d5cd77035606c40c94caf8a62040c8bf45858b0a08242d44ca99b220972651c1a724192cd659a8b08983741cc1128e3497d700cc0a691d095a7040c0ec84db0ade06342ad84b290af06ac19847c1847a09ca3a8c857098a134456940fb8ea203ea165c75f05961f02564c6d70da62b225ecc06d00de46ba5e6c6f5032d2f2e906819296df01c45b74bb983720c4a5dbc32f05fd085e3af80bb042e214a514c14f14512ec638192d703252e962a0850c972f0ae415e861e9463160c2d4804b14610b2e91582cb04c6057a5a2c1f316892e260d8920c970f08f462d4b7f805a34625bdc22921b12dd63a48193032e01b45a780e1244e012405d8b6f870e00ca5b6c0d90221085e36c82171e6509063068240969f00c401686db241a48bc0568b4ba50a02ea46cc58311b12d0671e90b9045241ea4d8c9b11cdd0bc634d82f0966b0cac5674b23865e0d5a590c2f7025d2c5613b8f97169d2a561998a9494c700dc02f41c394c637d40e190109617080411b4a4187b60fa471b4a279456))) (q (ReplayFast.packedGroup 6 0xc9403f81968b8f171c3db908a9587151c7f04a8f951e0cac5614b3595f60cac55e4a8d86660ce45464a2586662a3a506cb35141a0ce45124b3586660cac50c4a95952a2cd2545c3391515239618e88e4839311140e44b17830629ea56fcc5d10b92a4605a930e94f7010408449b3809204224a4c687129126a6344868713523e942628205178526a634486870d1613042648fce934b131458b49a38d0e0bdc6a1499d808a3e624c8c3870765240e9298009001e0f0247bc8f7207241fc1128e4091ef23dc11682271be923de80882331c1123d627386c491cb0c5c0d8831091c7074c2b748dd91ba238c6c5822b1b0d238e11682351d75237676a8d651b3123164518a7a89fb06cc27e92388a7f23d48c88dec863314fc13080b084cb368c1328db104523c72132c26504563682118cef904620c644628ef904620c646f948db954a0cac57242319df208c411982271c0d23161158dee8977122425d489d803600c41d9407580ea227466048bd8b2a457244ec3a3122a17b403a4733a286476489f42698e66223203ac07513710986051809f00e201b45d2407580ea028c015826107a9099611682351e250986051802b00ea469c2ec8a9101420994557806b0de21bd404a801700de00a416c829d041a22f4134826084cb236c35188c50146028404f809500e201ac013801700de00a403685d909d21b1436588dd0a821bc437986f504ca143416c829d041a238c4728a6f03ca314c44e48e580d6009c00b806d021204840c948db8bb2236c27488dd8d46028c050807100de1b143788c9a91b701d42ec88db014600ac37a84e91565236e35180a3005601bc03691af0d02307a462c075014600ac4dc91a712e60f5245ac31b17b1196631a86528ae718ec8b243f1a3be13e219bc02b07a90996038806f1e0901d61328075137109a6050809505b20c6203ac09f012a028403a801700520d341348df105a2083418c426980ea08d42ec8337217a09a41f8857313524c2c47b43f18bb2179485e82690146027c2a0890312290cde11680750142027c1a6806f00da418c84288c51f7501d62ec833712ca251c03a4337813e02842ec806f00da386c56f83f0863308b411a8233201d0b6e31b83a306c5099616d85d906320cda130c06b00de36241328d8504c2362a132c26304ca37ca19bc9a301420b6c7fd80a30cb239742d883368633028c0508ffb0caa1742134c07100da19d413485210a1d0b6e87490a90142027c2ec8319066e16c44c889a51352239446e899d11b622d416d834c916b37c470d88b523ca23da46dc0a1013e0d3c46d48dd80e201bc46e48e58142028c32b43378142028c32b8336918b0bec462833311c923763198620866f38642d689a2863319cc33b80a1013e01bc03683f10632236c46e80a3014201c4037833691bb26744d988dd0b620ce470548db9df60284051806f0c0619646e08e0f1c0a16c44d4833911b53816702860d1c31383e70f860d1ca137060388e471b820bac70750f782d2071a877c4b1076543a64dc85d90d4615ce05180a10ae5386e037806d135d37c6037806d063a0c524d7c31b0629238e035806f052e22f44d7823d11c536266c48df104d6386a85ec0a3013e150a85cc2d9052d42a60148e0d002e42a272ece5d0b5e3832854c227042637e27b5c6371ed533868fd8ce1087d4296018802f05c142362c085d6a03f18a4936501d805e124c688897f0a113eb67d688dea0370c7413e82bb235e06c4058465d8dc617a432e4815864a2052806c1d702061e72804c31d201209249185009806605648e84fff882e14d42844ffb80de01c46354ff38a3a20227dfc6891f7d345e344868b1826345a7dbc2c30c3d3e3622d8c2890b74b8c42d4aff9f6e2bfc3438b9a95ff2bfc2678f8c9fe314148c440bf818202fc68f4fcf840a2d827e0c45908c218727c2c695251d313e0258c4f07652bfe25f80f302563e140d78afe94c308141008a609f0b3e147db4fbf8516083a7dbc68b16853eae34486870c013e96344868b040a2d4a40acd5d10291d163a287049f47077c2b74597a45a165a7cfd287030d3e6e1fb8c269f2b18a47ca4f998d121a2c6034f97832e281a7c6cb8503b23e1607b89e89edb17a45c647478df21bec3a3447d8df21bbc23e81e10ae92c2e2c3861e88f31a7c23c47f78fee2c2a40cc69f043a422c2dd88190f213d4e688843b0a113d2612483169e8737f41f090448cbb081432e4f418c7216a2588c461162121d620f88749e6f0ce434a85e323c24c749684f3388c211646824bb983662ee277ccef923f2380a77ccef9045208948154ef9a03608bc83742178dda1ba414c82169de700c4014802300360c7c9184aeb8d322bac8f34ef196960e1c05d4ec586720bf275ac635049a0c54188868101da22a43114eb388c24c5a57fc6fb0df20642547caff06722a3a756c19f018a1d3274ec45107a53a6689f832b23e51cce94487329ce3147c4044e638e1e13643624c2595d230945ce4e219c42178c2f48bd29c432f742ef8be29c2b17ac5ee4d6584523b12698c03900bd342601a807699ef380c1f0904a81bb03740884ccfa332343261fc32303252ea60d8830d19ed07160ce81c482bb13b40ae4b7b826206dc38b4b51999e04c255ac3f3246d2a661c184490785297e01a805e94871c4c29484db0ade) (q (ReplayFast.packedGroup 6 0x3402c8dc10882050c22384431d223a1c15e80710161050e2208e811cfe003402c8dc1028a3a4415e8143016225941b08e1a828b39fc220800d00b203ac6e081451d0e01c46b280b0828b39fc0a282411cfa0ab40548e891c3e35f4027844f00ce4b1c3c3874d0f6207b419b860d0576192412183391d05113e7408e7f194e3be2220ce7f1e0a003219bc067258e1e1c55642419afa08946f740a99cfe3974747800d08a239ec05483fb08fe11043f382d31afa30bc1128e7905123a046ed82f681533974747800d08a20fec19b400d9cba3a3c054800d0482100419bc441086a113a120ce7b001a39447428e5d001a1894748844d015205146be8383066e02f473b856707861efc93f82d905a60ae412f8e7d03da09022b3cd7d07ae0f8423f85671d150cde0348e5d001a189474882b51d0a11346be804f18a60b641698e810572097c77c8e7d258e18340f68c02801b02a474281451b823a244388e87174a39f42098e7b1b0e015c7398d7d066e00341598c2c866f06740d28336974b3a140a28d7d1d1221c47438da31cf60ab465a8ba50019368e4388e871d0a3a2473d81451afa4ca43df927f03da0ab400681431d023a4477c824105764bfa438ce8901d6370473d887105b2359615d8e8305d635926c3cdc122c6104a438c0a91b8201c473d8e8510e23a4415e80b100ae39cc65ace8106c2368a438c4451afa0f7470f8145009e0ad41128e791d020dc41b08e771d06067c6d88e7d1df60abc9388e0481533a1405782d9028a39ec0548e8910e23e92616cd871d0521c66be82b51d020d8477c800d10e1113e6178c2d06e63a02054c0af0152028c6e0844f1d190cde70c8e82828b0cdc0a18e911cf616dc74285ab242639740a243379cf616ac72e8e8f066e32d416a8e91015e16dc6688e84866f16ac6e082cd1c8e3a1402c8e8d08ba0cdc0584e479c8e3a3272ecd7d045a39ea70cc3671ced37be73f8e791b630ae46f74c9b855649ca556c2d504be0902438cdb11d0d1e16222819d07b212d43c2800b12051e161ec819d096a0022312c6250f090a161c282848c4b3a3c22a8c2f185a034c15e840108823a040698cd306e618ec16a44418a5611fa17dc4411b821504085887084af11647f840eb81d639cc73d8e8105d63a0c6be8dc104ae326c73f83610699095e15d82291cfd068e70c8e82828b0fdc74740eb84ae03ac74882bd0f0903ae0d180e71cea019407580e9155a30bc6168f991cfe39ec0a282fb1afa08b474786250b823a12312ce7b00a611349768e1f017a3a2472e8e7685f7051473d805301ce39d40d18065155a18949768e811afa02f476a414581ce39d412b8f991cfe0aec74182b91cfa0bec73d81ed034602bc55680d7005e49fc9258243028a180c30684ed24323a1a7cccc9b1cf5068e12b80af01ce39d401080270336068c73b8e83118e1e166be8e7f045239ea12bc027004237043c280b104ae3a0c73d8c9b1cfe3a046ccc361125d314e6758e808f0b027412b8e831cf6326c73f8d8705b1095e12b8f9904ae39ec07580e9185e30b43c285bf1d1e1ffe1168d7c8a8713b42a147858cae095e01080271b82095c0598e1f01623a242298e8c84af3a4412b8e8d0c4a00bc6388e851d0239ec2db805301ce39d40328aad034649cc91e927118a638146be4625889a112c6cc42579d2239ec02980e7005e00840138dc11f9e19cc12b8fbb0c0616ac7488e7503460ca40328aad005e0064010802d258e024c3ff87630eee1924746878508b23ccc31286ff0c6a474412a47858346035c01080271b8202c42a1854109da15140f081451cee0cbc0e5425781ce39d40d183291cf6014c074802d04ae39f40f682fb0f0a22cc12f8d7d044a2dfc73c4fcf9d22039c73a81a3065239ec029806501d603a455680d7005e00b46178c2d0d0a161c12b8e7d03da0bec3c282430c1a3a1c7e780930ec6051427691931d193f3e0178021004e37047ddc447089a3a24742847318951e160328aad01ae1e1493f876325da0514226844b09da3a148d98e8684af09747ab8256955b0a8c01080271b8239ec15a8e911f7602c49378e7b055a39f41598e83155a0c347dd82b51d22370474689ab092a150a556ce7b054e39fc6e0802705463eec1598e83004202c41568e7d005a2ab416783449f7739ec15a8fa59d223e662308e8c9e0b1174746440d888e11342258e891d0a3a1c038840c9df7014c73e80670e5e1f2c7408ef99d060694739819f1dab046c73b4ebb817a017a72ec3b50c7a35f40698c2f185a39ec2e882251d0239e48b892c9051a0a240578563080211fa728c4271d0d090615882409c8f39ec2d585b71d2211842b4400980120f0261dc3851875387e0608d7c9c0b017c00383c29b8337047028e1985d639ea6e0cdc11d05383e978825c9c0b39cc0db8e8c9bdf09e416a4dc183723a320dac1b5022536c622c8e8c9b470bac7414d999d0e24ac74249ab837218644d54d8b833e0aa43e542af80ce0abc9394c5d888a110c2238e851d0e3a34748807112562c4462e8e7e9b1311542aa854087170e2c93a4d8786c23a026b2c1131ce5031e0638470998339f49338e74993708a46be4c5d8b8a3a3c1158e7a974b39cc5d28e8098a7047c6be83e11d152e9608d8e77033606bc73a45c3a30a0bfa2dfc5c30b7d0a161fb828480ff) (ReplayFast.packedGroup 6 0x44c62f485ed1655385670a8b368897111c225913092070ecc005c63725050026481800b00113aa603180691d5145ee09c882ea2e32a041648b06a2cb0c7418850c3859229fa860d0c3096a4302867c4b5219d458e88884b52231457e24a8493006503c633f80f0a16742cc25a8f74a2bb2be42f48b04a29f13145b550a999a602bc854514d81ca1aea896cf991a9d21c643880baa243189422d8d58a217010c1094acf8da21b5c56750f7a28e2f3c5cd84c116e143be31a858f0496187a5ffc31d049a2ffa4ecc51f01ee1f32278c4f117912016037880493a70264056847e86770cec4ec89d2a03b15e4102901c99571a2c65550e986360c42515c4d1099e28aa474d10b11d241fa85ec067054a49ca854c0d308fd35f66be8bec89fb093425b443b8ab610ec27e84b2a13f06cc22c920f005e4a12842c6770d02173a0dfc1bf087d418e1c885d6a03b177c2cd446f826a11ba807c723074617fa7a2cf451e013ffe0d992389fe30b948f18f329fcb2e5c6694a9d86662a72348c6910bc61aaa7f0c5f1250511be23783569faf15fc23c4fd585ee04b27e7c1bd04d13eee035829686931c0437a845106913ebe017801d02113e960fe92829ea300540108f509f471a546e8416f827203dc0b74f998c9a3412460c13911820b927c7c6a705ed304e02585a718250cee4ec833a9ea3042409749d986560ce44ec40f181e210aa799c32b05fd3c2e28f80f723353c1e80f8b008ed32dcc28d8bd082df1da40b749d1954603dc4e84f05953e354c4e64eff97d218a45ef4efb95f23be63148b0084bb097414b461b8c361a1242cc1fd10b13b560b38b229d6b3d141734e9193f62d7c77f8bdc966b2d8c78589fc951b2a3459a4e8f8cee19bc33e86831c1d3a3607481b49d170ce43844e8986722102743c0ff020a00ca73fc19b1cfd16ee34b85ba9cf3329c73c4e478986391a6c4c1b91b111e160628784839303140e44e198a363e3a6e0c41b20391f0618e8eb4842f18ac3e040b78dba085a01ec0b70079290e0f18a4298fb0c8c63e4b758dba2dd2043c591010d20b6368882c9ac7147c6b14db184524b926c0c4491b0132e62948e1890931c4c4244c0d8e2236c25a5c7131b81178636c85e0859749241654a5f8a423ffa4adc6d912b511f605a8a5e8057139423e401f8056007a463c70f18191d2690780e10dda21f4375874900da00bc5a588c7032e0aec65c428183e20a025f5c31f17d5307e3518c1e9adf136c6b74b758dda2dd2569c52d15a532063148c8084eb18b413a401f802e007a38cc52b0e312a0e2938a829a2b145c68a4e858a3e3c1a741c9d5246e10fa740c04723e939fe05b90f681bb068406e4d0984c634221e7d215079d39f60d8927c86bf0d7c1b487029a9314148c94619858218646a44e7b8a521364387856a9cf3009473bc63b1d6139d634f91e09ce71a8c8094e5d9846101a728c5f3128d391e28d8f509c3f07041344e1989b212ca646cc31191a12ca535c7130a5a0c8c92b8a6a8a9b146409c854c9bdf14b48eb44a3890a128a6f0c0f322bd37062968fa29b631a8c9034da38c76359a6ccc6891f5d212629488489b0f17cc84f416f81ee147c0b74d7d97c618fc5f34d6588aa11fa2ddc57f0c7e16ea431c19f10c52b9657280f713b1353e311861d0582195a660c04921dd2dfe5bf86ba996b094c0fd4ca78c663ac264dc695158d1a7610291688ccb159c33f89188bab13242ea41618af21a74332415b82b605840d9850887230e448d34c7b805a00c47b583b298bb012463d4c538e2625f256bc32b06722b5a61dc1930082064241ec047008606522f3c095013e07922f0c6351c51103e2eb85d30c7a176420742fb85f620f42f385e117a520f641e8bdc987318cc8a74c2f840a2d641744c2d899e353a601c58f0acd2f365e68c031bc208947f24c03845e088c6ef4bcd9fae37741148fd4974b18d4126831d053d2d6674d859a961b011c0974ad98a5215d2556c07108b24aea535c713064645ea4b2c3230636056a438c6d91d66485a3ffc51f01ee3de2138c2710eaa0b8a322c3830c891e563ca908a8e370c7c38d47bf86724b4a3d8c23d1d891e1e07e879c8e9b18cc33a891922ee052c3a6471ba2a21c6c305474d9e66150238dcbb923e119260dc85408c4b18d412686228bb700cc2c782530acf107c65d45618c6618ec0124559961a487c5ac444f8daa1c6a220c63b14d510360618c9a866f1bcc5e642fb8ac2176c59b42ad808a2dba153c32d0cae116c3114257801a032c13e92ae848710640d1c6331a0900360068e7a81d70c3496f9265241a149c03f400d801a3a0206ac2f70d8604aa006c00d01aa0a9c73f82b31b323a0a06ac00d012e068c06a8c5d252d03560d18257001a035407582431ce5095e0d182571d0a003404e809b1b82034c2068e891d22110c7438e7b071a1ffc61c8e8e84af03ac739800d088a3a2494b824385f63a320d1ce7b034603ac739800d016602746be804f04521ffc73f8e8f1d02034c06783611d1239dc0ce82570f9649cc39792710486001c10e885d18763a1212bc06700ca3302121c00d016602746be805f07ce0f747458d0f1d09068e07581a31ce509062ac825683db13242678ad8828b0f5c4ea40eb81d6370408941438aaa45e2006cf99001902a62ae8256801b39ec0548e891cfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29da6b2c5ed0bc62cba61ac7d320250d761ae8c3495cf49bc6b24adb9d0e2d52165c2cb01752a9636b8aa483db07b457384c515b52d163408b449feb01d42ec8edb873e3b6a5a2cb450b512bae04e80ad03c920ae07b91ee821f120c28d8aeb10563fd4079810b021d478e2908702842300c400e821083f307e43104ad989b6078c56c51e182d63f4a7a9c48d0a463d4a8d5c09923550b2e39282ca9b2f365c43351df8a121be434251d1a3a217a47af51d18bd23c9a8e0c52f233a12cc1ce8e86a33b0ebc71445898b1616228c8c5410366143a2c4c67f0b123a1c259510b8532442c14e5187809212ca8c0c68f0a2a4562460c4890a3223028bdc51922f52cb628f8b2ca2ff147c28b89f0a2eb0b8c3db92c497b71b443698bda9d6b120c07b8eb50941458e26482189b230c746c849918882012c4c851619c2a418c42291ff1656457e10282e29d9f223c7b14b0f8672210409c8ecf10cd26964d28b0ea28314ac2ba5107864a42960458533032522f645e9168a0e341c459b509986723e9a838ce1515361efc59c4b4b811614c2535c1df1d2629ac5a550638d2a1aaa56bcda116552a76325864d01612a1654e8ad715093bf63258efd08ae341254ec32b15392f365e68d0482e305c427c501b813645d27bac16b115d29be0a48d5c8a6314c48d184b3092229ba7adcf751eb608bc6de4bfb9dbe00d405a8bfa9e6b0b8c17281fd01e63cd2730ce610f513cd63ce8f35004125661928958a01342941c850058cfe1a0c8314ad38a622b4c26d81d926251a4e3498ac6802b00548e04fb3802a45fa402c01510092b0600a8ac09f2300548af40f1802a03c2740c0151d013a1e00a8e869cfb005473e4a6b802a29aa556c015155931ee00a8c7a8857005421542ad802a0ab21c5c0150715241600a89049f1f005480d4815802a20527b5c01520110c6600a83188e8f00543a34f63802a48c26aec0151ab92c4600a8b1097d700545f54a4b802a292a5b7c01516dd223e00a888e84cf00541334945802a2512239c01508e53d4600a91869e2700548e84f09802a401276dc0151ed510b600a842c873700541cd4957802a255a209c01508253b3600a92bc9c67005493e4d6f802a35ba68ec0151a39077600a81dc884b00542124c6f802a31ba64ec015193913be00a84ee816300540584033802a00ca714c0152281381e3148b329b4318b45174ccd9b46329c0434bcd93aa175a5d4c35504760b141d54b178c7638a2554c2050af23dcc66649bb89ce07644a649b58b0e175a4cfc3230a6624324c5c23b0c3d26162628b1892b318ec045829e92a70c748c84933849a3ecc31249218da22ce248dc91b061a246248dc633083e159c310858718f123768bb88750cfe237247cc4610a812376292841f0ace2ea428648998b0630e22edc015123205642ed48738d0a1d7600a875c9017149460847f18c6a1c0a3f7c6d522c114fe01682491945137e0678aa889af03cc6e844a3a1da41ec2db9106802b00548ce426da0aa39b41129098830b03dc7a7410d84463012026c69b06723fd200ac0150099035628d84a2802b0054053c71303c61c62052c2251ec5024673184d90cea1942047c53f02da237203ed071044a38ca02cc0f7185d005600a919c80af458c7c840238af230ba00ac3a1002a24ca010c325011d0056010801503b2013200ac07d058a024447c8057002a008c02c826d0be617d406a821301e6267c1728bcd0d3e08743c883531d99023e045863b0541016602c808f080e11dc0264097864a18e4528408f812213a417b407d92a60244053809700b2015c16c82f709d204344b9807d133e08747b184b520d101f600a80231c5a41b4112822d2052248486d4021830a1264052809700ae008400a84df136a13a4084812b03ca151403e808f01ee2262047c499002a008408480a7012e0b64011821d04ca36842fa822f04263c2203ec01500420424053809705b201f4047821d1e25023e4058057043a3d8c703906d01b200dc26b87ef0fe2494439a8111011e017a405c05900ae08747b19069096a41b226fc99f1016137c4b989b489bf126402b8021002a460426f480b89d226d226fc109025509b617b8090830b3e3c048c26d11f221cc4058185130a246c2ea884523fe015c0488ccb025102460de89851236175442787b901220d6c16289591e8d06168ce80a5012e015c26f81850262040c0f2480b80ae4674272813103b20e847a845118a2e128a136d19d11f2015c13680f30a2226140978129097e06f44054873937626d2405c8731006202c8ff87b906b60b14171895983fa070a288c0f309ca0612136c499233a26ec8f0826d0a22261402b91de84db23e44dd919d23c212641eb805700422564098812f1ea206f458b816503b226144c5851b1c7a34ec76d826d115d477e8ef8130a3c312fc8f08ee10a3613944c251e192b213947a78984a3bf07647a8503ba07640c24ddc9bb2339475e35186c89377029c8eb85f311f202941a689bb133e0ccc92a51d7a33a20c402651cfa062404481dc5b7207547261178e12945b076c51651c18d06457c8d8c253235d46461269183062a1a040dc8bef1ab1463e34086770ba53a3e15f8e8ea30b408436190289d6f3adc172517f8d16293c2568e80948f28d452384c5147142d630690b4958301b45604e159c2a) (ReplayFast.packedGroup 6 0x12765a991dd0a2e2e821b2cba10a3227d20f6c3650ea21a542ca86ab108a47fc0f683ad074614446a984d113b507b634a81ed0b2a1aac42291ff05ca03cc1b28751109e1ee436986a7075a3cd43048add0a2212742688f91158d18261d6908b148d14465a184cb16250d961b2875112de1a540f685950d5621148ff85110c122ca4393d08b138d18262ca86950d5621148ff91bc8a231a5435588450fbe144459483b1073e0c2434a86ab108a47fc172884323d627cc3938329065637c44e845118d2a1aac42191eb108a47fc3048b7286cb1ccc0ec896f03da16544bd85110a2e1a54355884523fe213c3dc8f3506ca1a54355884523fe0b94079884f0f723cd442191eb1f7a2aac304c3330e4d144634a85950d5621148ff82e501e6213c3dc8f350a561e943ef86d31a8a1824315831f1f7a144452d497b8d4e1ccc34a81ed0b2a1aac42291ff05ca03cc42787b91e6a0764295896f15e225ea4ccce391c86183470e497b8d2a1aac42291ff211625ea399c73312de1d4434a81ed0b2a266459d86d31a8a18ac91489c693331a54355884523fe0b9442191eb0d4e0bdc39383290656274418e83a309d60e7c1d88f13035e3e2c175907a8e6725bc34a81ed0b2a1aac42787b9108a47fc79a80251676182634a85950d5621143d386d31a8a18ac5d38999142e120c399860916c9283e060805e92f7135c507496f875a1d4226bc6950d5621148ff884323d6135a3a8c59514361d4434a86ab108a47fc353896f05ca3c9c07989a515ba25ec6a98ebe92f71a5435588450da625ec78049a5a3f62692578c31f032206bc7534a1b8ea2286c5c683a11641286e2ca896e8ea31d440f686950b2a1aac92088428f27040c57847518b2a3eb226bc32b0e4d07b60f6859523a2135a320c3291be1135e34a86ab108a47fc4eb8d5315c107b62ca81ed1436203c0ec869509ae1d4435488450f4e1e4c57886411ed61a543698fbd158e145c57647938d2a1e4c3544a1b901e135c3a88c2d051e286a407c80f0dea0c7c5694c2d864a203c57044d78d2a1a9c26b8adc9643132c8b04af183b21e7256ec52d03b213947ea81af03221bd438c4a1d8d2a135a407c52d03b2040c26d8191035e04aa0f6d1d103da1a542ca86a70d5221148ff880f09d62b74578908b14392bc629986a7064a022c5788195035e2c82578c0f316392b762ca91d115c22ba42418de2901f0e8c8e88add0b2a1a540f686a9108a203c5784adda3a207b42ca86950da63eb456e8efb18593eb634a8faca3a30eb48e84af191be2bc28e8c59515f225be34a896e942b1654393908b14292cf64c38d4111351c9e34a82e30e4e088c59e51bf859229328ded08b147d41c63ce90058042137c4ac4e17853e385c1504f8f845242c25b7cb6f08813dae3158a2295572b348fc8a808c83288c58387b1152508862bf86410441266652689991555054e01381529ec71a9c8384ccd8a663332405c6db101528b61908a2c89771a6425d4d09816a342263dc02918f537be3898dee95b31c4c56c49bb8a5a26ea499c31d126537062928dc096eb1bac5ba4ea980ca3aa2747c30b1d1d378e28d8de2921f1b444874c2d8a3630b2075c1b101d523d638788f4935711844d54e7380d63e3a6c5c5ef1ce531ee00d8c7a8187030c6c54a318dae45a2513c6311461236631a88d8899b289c2664df19be23daa51cd1bf1ec528561958a1494571a547694a27944e28ac2698a389edb19d48024b3ba44e3db48a38b3a9edb00949134f0196be39c44fd4b3ba37a146c5708b6b147e47e45514a5794ae0cc24eec9dd0a322cea4f8c5150a3a27c25a9d1dd16a535ae2f48aba930b3c048d287811a2916569158595130a48cc91886d3242e1b8c2f483a116be47448a18d6b09063db290bc695074248cc8e892172471457637886f5053116564c283a10b29453e0818a428b2b1a9c915923f0d2a26142728f6d22ba0bdc91c914f098a120c3568f4716ca210c2ca9241a29622345ef523f814e26128a7c6d3229e34ea91dc9ad232e265a2a6c4890a9948e62f48b5e836b04c490f81b4a46717a45e052318bd22f5a917c4e518e71c4c639522da37227a2915c3a3130948a65d38e852199489e91389e10a3a2d5a913c51b0a3e27da912cb5f098a2e3246dcaa311b60cbc52e521f8266037c0984f5f83622fba547c157151e14343418bb8951f055c2874153863a00bc00c8f631e2609140a980b0944b28945474f279e4e3d7a767c31b1d9d26164c28d648937126c58e52178a3635128b0c6a722c148560798b54930b17b44c286a7075a4582904cf532345215642a9207a2962232898c63b195529065208e3b07c643aa6eacdd510cd26162f68b13226226142ec85811e8207f4902cd611e8d26164c285ed1625261690285ed130948162f6828f145d46f60128bc915e6299c8fc8ab69f232ccc3158a2e9057147c4154d118f2247ac8de46618cc2127a0aacf9102aa34428fdc4cb09a22cfa8fcc23d0e65126e24d8b64a3b347643d851f5a3fe422a8f9c42b0b9d47c6091812506f547be1928d98a3db020c21f51e98bc62d9a021c043008e065a809c581202647961c290caa38b14b438991c49d0f18e44bc4c358da21b4c5f44adb9c522b6a37ece8707fe4a0c37e86f10aea30d42b84e87a5061bf4378857507e6404a5f0cbe10c56)) (q (ReplayFast.packedGroup 6 0x2ac60b38ab0a467081c3e65231953a173a914ca9d24f5485e037806b053948061248ef28fe31b643f84fbb80de3eea6f0d1ff0f4e37828fcc24b12b147b6129834ca3c718cc8c6861d197602044024eef9dde1872649c08b064a18cc299900512b200843ce8193048e092c66980e105b2324c13748f9863e182c33f88f8a3bf049c092879ca3bb175c1fe85ce927f053449f51d78a6630fe19183b7187e03f45c44e539ca648321bdd23506f5474621a843716ea4712537ca6f17fd313661088af1899322e3388c8aa3930db493d8253006546f610782308c27040430944198832223a305c41f0c1523e6299841f187221d454788f8a34318cc20f8c3923422a746a751a18a66107c0a5850c869f06e41a782bf058649ea648c0311921080e101888e9bc30b946f082fe9b8337045f5517f883e482275fc66518721ebc31e8ebea2a70e7424683af0bb507fe18e824d03fe2e9420e806b01123d4451c8dff1ce50ece04483b29ec709341a64dc184a628e20aac5870c66149446e83a5083e37047cc81a30ace092c0198155153a11cc8f645e98bd22aaa515c0a71ec5222e36c863b0a56222c4bc866f0cd644221ddc3bb1455237620f8625126619fc46e5109849a35348909269111d43ce12683c70c9a0d32279c40909e53afe4378dc6996b163c65a42218d3e08820aac01902a916363458ebe883b163420e410f8d32043a5a5c325169505c628c817082ab027c0aa4eb58a3e3ad248dc6db23bd237648d88dc9ce7032c739475d8c6a07fc5d28c7d00d60214537888f22421a043ae814d230542e634590b894df093449989af1b22116c53750c38c6a09346ac88e5153a0a9a85cc6d90c6a16c285ac5e917bd3a6e2f48a7091073a6c4414a139e6e284a699cd33234942c61918af4938b0c944e250a7840240825ccc6d10da62e62330c7df0cc11e8e05787a2a1470f341ef8df8826704240995087949e26ca37ec4db10922b6490493448be317c437e4ed3843a2da24b0c0f712c23b4a836c0f7124e354a823ca3f1aa6271a821cc25150a0ef4512502fa05e41cc11190b0835304cc09781a90225406626889209fab100c27546618cc220227dec703032e076438a4ecf849e3b3a6a2c7131a893eb626883089f43176439185949837306c81748738db221ca471c1d311c606dc0954f91845a41b2283ccd30a0e11027c5d24514cd28d666f8ea7146a133c5af4f3380de01ac04a80a121713c9629783a106c638a21efc3cd07be38325e6c58717993c068618b0480270e0c0098d8081e31a040784dcb9b962d824f8c67f0c39023e093808e86cb27c41b24ea79d4e2f026b0cbe70c522f72288cd610a213bbe2308d4e946b3a9c3168a349dab2aec3168a168ccb3ccc332913e9bdb2adc28d8aa2913f480444f4ab9944618b457c4a8b95720ccc5454665847604d433241f9873e00ca0dfc1bf013637b40fc434d86220d3418881b1235d337e66f8a7e9cbf12cc33a8e5e9d7f14bc6084bb5976a3652753c62d14cd395e0d48c8c86930d241e949e58a2e147c4f24e398b0e3e6495686229c3b2bac69a4dff815e395a278cc9f0a3613c264fcb73193e2daa57ac6db1e492ae655c832b15e937b604d809d0cad37a636891a09bc7393488883dd222d29761998a5c84ab18cc65d82550c39304636c8c109a8b1b6c8f14cf3a22a392c1ee910e883b107465d435986b2142a677c6f306ee30fa66fc62d17b9331e14b82a10c6a383a641c601190531ae20e8c6a933326644b54bb5976a3bba641ce150f1d2f2e299843713a62f2a047c08f04c930b601783b2976f410c84382251c9d2ed61f383dd1dcd0b061608e08947b28f4599461f8e22475a2d8c52912f116b62d685af0b6243ca2d6d0750b5a4202160d07507ba41e2153c2a70c3d0956160825497432e847d08dff045240a25d0d06d239240625b2cdff209e0f748234b5380920eca4cccb53045226625a9d0a3216a42fa5a4c1b506f52bc61618c8295bb00dc01a800c839702f40e54a419482390487f83dd21e129962f78946947b331c59c4a2189062e7250ac4830b2d04de1bf837b026e0aec67949df9bda33bc6f449c58db6149c6cc497b83ba30ea4b7d17f169214644ef48ff829e00ca385c021075611040f8806f00960e1c4828beb145237aa26bcbb71daa0b92178c595193507b61788a6515ba07b434a85950d5621148ff83ad12de135c3858b6a89af165426b86951ba203cc1d681d9158a3ef45b5851717690bc656e81ed0d2a16541788af08e17354c50143bb938a03dc51e42f183da25ec5328add0d2a165451086ab108a210c8ff91eb142a1a542ca86ab109e1ee442191eb229621143d28dd101e60eb429681d9063e3ef40c890a7026a326c884911f174e121469483331b8e0bc438588ff22a603d4034835705560eea510ca210d2a16543558b3ba3ea2112532ca6503da25ec34a85950d5621148ff884323d628548458a2094cb07b44bd8add0d2a1654355884523fe00948458a65138a3a141d68a3c964301bc035932692f725ec0f686950b2a2b74578c3ad19be374256ec1ed15ba2f5a555c69515552b7634a859515571aac4228a47a3fe457a50dc663094925ee34a859512de1aac422884f23fe1ee479a496f83da2c023a8c06f00d60a7a399cdcf0c0e3b1223cc57f0c7e11e2304c3b10065) (q (ReplayFast.packedGroup 6 0x2ccc0858b2b16720ccc56a834d145e081c19c8a9b06361a6c48a89db09222c941738b1305ea35ba173c57b124203dc17387910e42120c58c449182162cac1a68a2f040e2b5c490851d22d104b6085834d15ae2ce41998ad506722a6c18d87110d0e248409689db0b1a2434295880b16262c9458f8485112620aa1a6cb3906662b5419c8a9b0dba0c6c388869b02162cac490915f0f220d341268b330af644c463687211626121458f434d825a276c59c833315aa042c595820506722a6c36e831b0e2224841a68e0713b244c4589434d96720ce454d833315aa0ca44d7813521d21a040858b2b22be1e448ed85e10c4a10242808b1f1a5214bc589412d96720ccc56a810b16561c4419c8a9b0d0e3332087c5651625042e58c84911672043c54d833909fa2b54085834d165e17bc29f8aef0de23e92085c10f153613f456a8b39067212447d387910f660b9459180f3037a04b408588e689fb2ce40878a9b06721244388853f16322cbc1c8872b24890d3659c869b097e138458984830e1214c448788690b6a1faa087c49116720d3416284fd15aa0ccc2f386a321f212fc27084e716322c4c0878b248bcf0b1427e8ad5165e123c59c44fd89222ce4388831b06f214fc1948b2f09570874298434d8dba124434384fd0e220c6c58c853f069a07f42558a3d0c6225f4758852f1b6e276c5898b2511263ad21a6c34d145e124427e87110a7e2cbc100821d202112ae58c8b3903fa0b8c3c8914b0ee50d3624884fd0e2214fc59784ab043a0d34832832d0ad2160c890453f8d46493a1a6c491069a14fc84044fd96721a6c56a83331f3a437c1aa81fd0c7a1ed48ff881f0c7213f44968a3c8a7f087459745318d360bbc5298840895718f427e8a3c89230ea45978b3905ea2b54247ca450e5621bc44644758b0217bc35190ca87531a8c2f7858123ca362a1c9c21d21160b243fb4391867239d21a5c2c906950d362c086a30bde173a1a5c201042f085c3aa908a84b324bc65241fb874212340fd8491069a328c27086830cf619d4345825916962bac1c88c810236097c5758d350a72406c1a583931bc63cb47268ee31eea3f221c9ca8506762a2c61284c7231647845da4259891a07ec29c834d195e083c1a3839304b20814542904084b3123465784e103f60d341c9820f0a72123c12c8c4b040a415470083e120910e4e1a382d30a722a3452b90c484b33204657820f09c20b4c24681fb0a720d3412c86ff0e023a0c3a182050a7d096608d8347041e0b4c27081bd0d0619ec33a868b0a622bac80d8391060a176435f84ab1822096423a434d89c2179c24786830cfe0e4c1d4831d183e02bc1a6824923810ea61d4839303f6123c33f802515d6307a1d4c3930bce0ea229fc53f14af493457c453fa1aa38bc1f390d88753124433f83af23910e4e2f38caf03f6138424686830cf619d434583a90a5e47041c98ae7063a32d21d4c48f091a1a0c55786f5075238a4573875917de295c1988a390a7e0092573c64d23d90e4e1c9875915ce49bc21f856103c932d61078cb4990313845b2c49103511d0e5b28f4307ce0f646fc41fb891a179c65781fb0cea19fc205874288eb0a5c51b84751902287c1028e26990332048da88170b3e389e9268a8d1eee2e42640c43115f511d61348e2683f719d427081d31cc6176424786830cfe39ec21391c1086a099c23a8f99183e07ec31e81fd254e396c5ef8c8117d1396e4338dc71c4f3c1c57c4e259be640941f09028995f123c33a867f074e17bc86545e781460284038806f0cfe19ec34585e712e632ec32a8f6c8bcf005c01485e7195e1bfc79244d78f721e6c3d784d69c1b0c741268f7a9c17082c10480328ea7382c3a98e5b045638323a9c2350ea5382e8688e27045a41a2571cae31c1608d411690669c1738941158e0aa2ab0154034844924e5287e1028201143d433e37a86f105a64b6c209829ea18317bc7a05009840228ea547d1830d02189243ac04b0425182e18f85270db618cc20f860b10ea2a3c336867f22de478a3e6c2010f993dfe1a380ba9eb31c4c6db4f55a012469a6dbc68922a9171613c820e87bf171495b43cda1b2433c7bf40a5814a0f347aa822307be12d46db4f559bf212d46da43cd879a08bc1148f549b7728fc1648ae0814b496425a8f59014a36ea7bbd0c11eed49b696e82bb256549ae14682d2a4cf39141ec8e48a37f46fc5745265846a37da0fdc0310b1607ec95f8c1ea4c702bc99246478dba0d1c05d84090c8e410c5085261845638b242bc8571ead30b600c8c2ca4bf17942f58bd2a2ab18dc8aa525987be409292bcc3321d949562938358881711842054d779aee4b7414e524f8bde1b1a926c2c914e1492e14f84df05411e1e1cf8787249101fe079807ea4931614019820b1db531b636d8525162d0e3e636892b07a20e3c2844dd59baa1c327c3c6d90c624712622c583054d21ae34c8f8710d6311244cc409227513c631e889909e12eb636886d517593dae7b58b00976314cc31b8bb08f1b14cc3c6524793fa03dc5b1524590de1c22920cbcf0a362dc2919c62d246548fe579851b15c148e619181d70c25159658c8b390aca276a552c6d1154948d66cb87729b4324845178da1040e3a5a828d1771872159c48c91ab03662012561cac320a13bbe3199177083e3bba919c6d12465) (ReplayFast.packedGroup 6 0x1e321a7c507244e227c28983230db60d3c63b9240869f18cc1308b81029509865b5851b1791052e7c5863b244e158c191851302961c9420f88f90882098424e845509de19b4377866b22ee2954896834f102913be20f8441064623e4130849d08aa1acc36d863b15ea15642b38d4f04961d3427782e1071513be31d841f225a1104045802118fa33bc27791a08ab31a04339858f0c2e0e2c4ac449d81161acc20f86db0c7630e487786210cfe1a043358673048e24643aa838b198d052e2b192271f16052c3a185590bd21272392c7430e4a17a49204425955a109422047258ac6489c7c5814b0e861c942ca87430ac6489c7c5814b0e4a075c50e879c8e873e2c2b18c6d113d0c0e0ca823b06050e560a8824d07291c965b0851b17850cae195846e8ac7158c7c546b3829e125448c46b191f200922b1c89f244e144c130856301ce0c940a890a5200a215c648883d1ea117362e785d308be4afa2c2c1b70b95158e91383250a2648fc6f685630a360bfc5e84563864a0bfc5b9450796be146c5e0438183fa3e8215cc20f05a640aa104c6e10dc628520a0c6a30d89004e02a8069002503be077839f0746050421b89670f1e043c1ed83e511aa27243e9801082831b6c33c86710db21e3c16584092366109c90c8a1112ce116c1ed85cd147a0502077c5a701de1bb431c839f10a6082415088330e490826468827d04461d7a077c6ed0c72169c14f874b085e1c92073c689064a022c073879d214a03840778e770ae627145d88b89015a3bc2077c0e70f3a0c9485280e100da0e04073879d064a4294070806d0412039c3ce8325214a0384036814b004203bc1d8839f0066092435940ef80420ae419280e7214a1e7407085630dce03bc0a5868902a2141c707456381ce1e7419290a501c203bc036814b0cea0ec42b1858500423b6c15c86b1073e00cc12487430eaa352469281ed152a0bdc87247558a66110427785088e87158c19280e7214a01b43ce80e1076216141cf8033049200840a586b3a5b648322c2c0e70f3a0c9485280e100da08222b1c0e70f3a0c9485280e100da0e064ac8209873e382a073c20901ce03f4077c39f07623fec70591f90065039e1cf83250a66082407786891822052c073871481df08247fd85330d120c9460886d90296022c31c856311b2203412381dc81cf0c94299808b032a08247fd86d90d1230442c1875501ce03bc07686850d6a1aca104c14b011614cc1928639039a16141d8826f07020e7c3c38195200a0824705814d029e1d0c6f580af25020eaa3c3c6390b0a0e7c299838101fa1d522c2c14b0f0e0e7c0ec87eb0b0a1ecc92447eb8a660b6a3d9c39f0f6607340a5808b0a660c9431c868901fa0654073814d01de03b470b8d77084e02ec2d1878d0d0a1fac359c6b3025d1ece1cf87b30fd7076429982db0296022c1928639024206548028e0b0b4e05341d18d35215202bc65483aa8f670e7c3d981d90a660b6c045832524920eb407e819501ce04bc1d184ea8f67052c3c3c5a720091d560a58e0b20091d0e729839f11fd052e0a585a70e8507e636e8d8d241d052e3aa81f90a661a2404583250c72256401083ad03ae1e7485280e124720e8c1cf8b750066471458b83730492052c9068bcb1b1a09ba0a5c14b09d6321a3a1c7430eab01c404a80a31d2611041d1847e83f33fec3a183b11ff60c943aa879d214a03842d38959049607e23aac6d90a6618e43448ce50b4e00823a1c1d70f0d0e564a9839488df11bc07982e50f2247fc94987b517520bf2237c53301160c943ce8195037a11ba17fc32f01161d0c3da91ff0f4e0b946df82fe8e872c8c96281bd058a4294010813510b10a9e31a8d4d049a1a04153447388e61102396c7e314351c863448f868e03194c54e46ff99e61bfc93340a5814a2e8237fc3e707c244322f3c4ed0a71076e0ed80b08bb7083c2c68cda8087010c106458d840a16322dad21d191116361008a72837306e471945658e1e250a173c6a321f1043e0858b3705ce043c28842e785ce17640858b3722c21654391853f83fa3d1a173cb390a7e2b5417389db02162cdc968884523fe366c07981d70f3a207a29fc10b166e140696884fd908a213c3dc884323d647fc8d442e7821e0b9c4908f0b1625135e6ce82e485cf043c0858b370dc62c4c07b85111dc1043e08783ad165504b62c183b1063a09346ac862518d628e47a88f8d221243ca087c10b0bd22cda085cb39025a0b9c5928b190e12219c08789db02162cac34384d715aa1c445a3899f199a2c4c7038a9b0a364c0226bcb39025a2c64384886f0f72219c8ff810f13b6042c595891f1e6a28ba087c16505ce2c94096810f05ce2c9428e8b390d36135c70f8ad489af138459c812d02162cac388920b181a360c3388b2f0bb215e43968da10c4e0c8465542e782160b9c56a84e705ea30342fd86cc85cf139c17343998d4617ea173c52b16721a6c17389db0e1e04b40858b2b0d0e245426b8a9b1b4628bc56b872d0a3e14645898b1f091a488c1ce918701e6176c1cc8b3289af0b9c4ed8b39111a124626b886e85cf1c3c096810b16562ce43438ccd15361a6c1738b19069a2b543968ad31626120c28b890f163e15dc2bd8ebf16650d3617a84e714d50b9e703895b15ad04b60858b2b16721a1c199833915aa2a6c3888ccd025a)))) (q (q (ReplayFast.packedGroup 6 0x34bc141896b20ca31bc0b19072833b048c0ce813084c7031401a8cb0833b037c41c907c8247038c09183f520e9048e0918fe702323d940ce8e09009e41e406280e307ae111483e840320fe01d41318fb500ca09ac39e9273055241941398cbf1d790aa6001840d05524204637907284e7382402781231fce04647b2819d20f20314071907d0806098c7da8065088a0f5c135927305460982135d07f076a3824938923d08fa017c75e8007118a23dc42e85ad057a4a2a131d07f1c12038c1eb83bf036641dc131923d08fa3af446288f702fa34ba131c07500061f648aa82a3016211845f9908084c34a2c47b41cb922e41da085cd1105c9038e83e81cb016641ec4cd80e320ea098483c83d90215098622985cb0e762a1a0e5d07d0396000c8bc41cb8166038c160810b09d5031e21b84271d7a031c83b40e3809202cc6738ce9180e072c4d992130b02293c351899b1dad01e607280e3070a339c6748078839702cc0248c070a660b6c07e80b30092301c1c28033089a039c0e581c318f6404483d800305aa02bc66882e7040213320e5c3850006304c46282d5015e0af41e7403d8e7e02f402780650006404463d803d045e0a1475e9065210210dc21782d508960a8c04940eb870a0332059c0b320ea0e141d080cd98ca41f2059c4b120f602cc83c83d90742043a063c3e10e8a11f2059c4b1073a41ec21b83a1084e41dc75e8e09189641d41f0847d0e5e1eec6c084ed0a7241f203dc3e9021d01e62e083d0802b111c8408b1120f9000e83e8e0900f2031c09880791fce031c7b2819d009e000c03d907901661f4c83a844504e6032c0229065002a48f485e905f03ee0334034806520ee3ed407682ac819b000c03c8fe70fa641d413980cb20ca013c0638f65033a01ec83c84450166011400a923d217a417c0fb868301320334839840d21023a3c18589ab01da273c07540158006070c00a81f324ed033603c8fe70fa641d413980cb20ca01ec83c8445018e3d940ce804f06a6030c3b881cb0a8a46aa063c003013203a40894079812a027404d8ecd20ca026468e82631d79005670480cd08fa13ba001c34b20f601e475e80c91fce01ec83c80cb20ca026413590750006420415587850e2e3d92001c07b20f209ac83a844500f23af4022834b20f638240648fe70196419483e80cd19ce33a40638ebb000636c40b1801520e5058e02780c304c1031e03d907904d641d422280791d7a0d2c83d80c91fce151c0659065019a031a00ac09d013202540b1864918523acc29085750b7e1bd43898c170a060052135c0791d7a032c04e8385234e0fdc4624079812a027483e809b00f23f9c766906504c738240668a9104be09ac131901120be012c25785a71b610846221907680f3382401a834b20f641f4066807b20f2151c75d87310e6e4a1c3ed80cd00f641e40598099030e01e42358f15088608421a5c4f11d7a113483a8e0900f641e422280cd016631d423e42739d7a382401a807b20f2111406680b306961cf43e787d908d615148d684ed016602640c380791b0209ca278c0cb118a0334201810e89df3af406588c4889b1f4c83e43df822a3d921a5c0cd054b48f423e428186963af2063c7370fb6031a066c07b20f202741eb80cd20f60f64619907484e73c54108c53b20ed0336066809d1a1d0336160807b8166339c67480d3019a03448328ebd1fce38240318035009e09cc840807b045e017c80883d7089a15446d88b4107be41d41088281250e417c21382a520ee112497643df84e6420406990651c12033475e807b1b6200d4059805f07ae0f7a03dc273210203447f380cd1d7a034c83280b30e624a1c27884ef1e2a41f470480350ab241d41f1804920fe23b403d901104be098c2d384af20bd15662a887d320f515461f583e120fe0a1483a444d889a41f483d83e10b6641d2278c731250e09cc8408e09019a3af406990650a0e13c229dc16502d23ed407085508a0f2a44476825f04c6404430c905e89e3034c83b84f120ea043c1fd88c489e31cbc3de82732102382402780cd1d7a018c0688fe701a641942248a99018616ac8398c7920f913be7cf8730889b067c8398d8920f90d2e23e8e0884e7034c83282ab1c12013c0668ebd006a018c0688fe701662ad483a844d04e641ec1f08ebb0e5e1f2c0ce8f6501a2026438b4273956a41d422680d320ca0aac704804f019a3af403180d11fce02cc1ff834b25da4a1c0e18211806a36c42d3827304220d3e12f807a869703447f3819b033a3ed40d78f6484e733040c38f1484c31f5429d418f888a030423587d924e248f4702414b8296063c130414ba44e052c12f818f004a37b20c7c18f0296097c913889f0d620d3c6f6923f0a0e19943d491cd123d063e2c1834f02961b8c100908b0f2e063c44f8567047609cc164923e84c309841a7814b069648fa1a7c89f09de489c0a5825f0d620d3c35385590de2158c20f86b31c721a5427883a31fea266c354884523fe422c0a54563869e16542f4814b0a0e0e8c2b18937051d158e913889f0296097c358834f1bda1da48ec92d08ab30d3c2f49227113e1b6c19185070a371a243c644ef89de13c61a7865d0a0d13be3b4834f029613bc5e385e316764b42277c89f0ed213c41a7851b23d212768578b42869f0d3c9209227113e1b6c34483230e22) (q (ReplayFast.packedGroup 6 0xbd4131428185ba442a139c13907e24652135c31d1ec5098e388930884c30ce441742419e521b0c79c42119c461b0c71841d197da0cbc58241418bde05020e5c52b1b4505fe0bf8918838f03dc75b41c5809616a20dbc4e516f506b614480ef1b3106867c78e34833b16b4474419b844a40ea0c7c205040229d20bbc7030cde0c420b6c51f12c1058e18e82a122ba02241248032828b161c4c54143953a0f1a09fc6a7201d048e3448e86822b0c6c12283410629044610e800281d73c3c78d82251b5d038e4d280a71e4d037e299832501160c0c4ac40cd8a56376a061ce43045242fa054cdb91c85023609c885080f31654349405187ee484a022c045180d0106020803700a229c402ac2011f0901460208aab006d010601b820f1d360bdc2f482d314ae429a01bc2d31e02083c2c682f7204100566d385d4801f43345e440099c2649847374007857a173a001ce09001e0f5c0038f15006e000c1f990790182017c39b87db0012072a007c0eb000738240018fe720fa003c1eb8a890581003e0038f15006e002483b90750892003c83c80c118ea017a007d07500063f9c004907722d613b421b8d811d7a0a943e74003800606f40074003a0fa1f4c00a82c120fa01040018142802b001c78a8e09006e02f402f8731250e014421b801480a341f483c87d320ea001c78a8e09006e02f402f87370fb6002483b844908d901061eb800920ee1f4c83a83830892015403480071e2a000c1ff840320f2382483f80c5006e017c03a826b0e5e1d843de83c30b5a31bc839819f01860abc82f8805036606dc7da8f6502ce1e0474c81c48077464429c40098012001c78a842f1d7a109c01d816d02d63f9c7da824120f90026004842f1d7900260048fe7000e3c540b680408013001c78a80091f6a05ac020c4270075002683e850522d641f42828e0920f6010483a83e108b202d483c803b02ca12f48c480091ec9010683e8e09000e01047da80a90076059425e812e8083001c78a816b028a0102004c4b5088a000c673907d0a0a2ab42af88a90aa63ffc151802f0012464c0d28c11060e41ca01dc05120f641e40038f15007638241f380c680a3001c78a803b1c12031c22682c08083001c78a803b018d00f65b68f9f0ead00560c38ebc800f0104000800720f241f42ae8b7a800f001c83a804120f60f6401e87d9247a005483b842f050100f60039075008241ec1ec84450002151470480c108d50056020907b07b200f4000854524e248f438284b520fa3d94704811508fa3f9c0b18ebc800f38240038ab520f1001e0038ebd00a2010483d83e708fa1cdc3ed87350eee1cc494380b5007a00042a2846b088e110c83e908120ee22a403885071f6a419473f80151fcd001e020907b007a000c0468437085e41e483b84431c1203041f381110fb21f5c91e84151a62017c80880071a5e0a0c20888c5050a2662028c3850002151406f80e11eca3ed40288065034201e475e843720f2038c0664111886e41e4020907b0002151406083e70245038e217907708860f5c1fb8e0920fe030409187d50f960a8c13088a280f3037c7b280e11f6a06840328051004e0e140018ce719d203341eb83f707e6382483f9079016a11f4071872f02d23f9c83e81ad08ba17240589081054632b2020c001027e010408880490962301c29586371d0501062588177007a010409f838507ea26cc9098079120505de0008003007a02346738ce902ee41f209fc003000200f4704854519d241d4088813f20f20b0422280c1031e11ac2d587d9247a09ac23e8d311d7a4044046843d0a56169c1498ddb0bf905de2a78557052904fe000855520f904462728000807b044475e843702223af40c18fe702fa3ed40cd81650002151483c80c5038e1de43ed803d20ea11141608470807b38240888ebd03063f9c0be8fb5033600042a2816520f203140e387790fb600f4091c42f042211aa01ec38502223af40c18fe702fa3ed40cd80010a8a059483c80c5038e1ddc0c4804100d60f5c09183e907ce41fc83d84b10aae304c03c90a5007a00ca088c0010a5a05940398e0902223f9c09f907904c60f5c09182c10de23a0a09fc13f1f6a05fc0888fe71c1200046738ce902ee41ec21a836e82ef01b405a81650a8a000c55a907507c211f43988735250e1ddc0e3819f20fa41cc2298e7d193a417c6849064827f04447f38e09006a02d400081650a8a31fc73f41238a5a15d44af87d3058104460b2800102ee07440ef8fb507be04442ae907c8223382405a804f00c641e4071907f02460444222844320ea41dc1fb89d48247382405a8739252904460d086cf0f9604fc151833505f20d1483940e3806a0fa4063c47d016a3152059c73b0261000600080e307fe0fcc0598e0920ea41ec7b284b5018d02ce0718001022a0ffc007cb7b20f9000683c80e3033a04547b28001088a110c83a907707ee01c400a88c4800341f40ce812320f6000425a907508ba1cea000c19d009202cc0079075000206847da81771541003e83e81ad009241e40718003070a0fdc22e907f1c1201d406080b1054631a47da80e102ee33ec4c98ecf00650006091907b20f2038c1eb8001001e1cbc5078e08801f1ef492883c1001e04420b1c0c5000601ac046842f20ee01a4221846b0fb21f5c91e84151d7634c400390110822) (ReplayFast.packedGroup 6 0x1dac4a88825132e30ac7058552829314a44ba84db16aa10dc213856f10ee3aa20a3c9b704ae060447d81470292263c8db88b08293051c47d8149035622b40d385c6835726f4199806500d213dc95c8840834f0ccc4bb41498292051c358414d8d4630220a4c06500ce07e20a3c08b028e053403180691dd9051e0a380630116019c0a68eca828f05340a481ab0116018c6bf81470d4626844958348828f05240d58687028e069c93c83ed06021b6430d41a7829a022c03280631d55051e0a68149035635fc045806500c63634755832506da43bc0458061034e051c1db8033008e324a0a6c1ab0a7105260a68149039a441a0a6c08b064a14cc0a69107032a019403181211d4505360a6830d134e0eaa0a6d201029a022c0d583250d0e39e41378b6f0096012419b426f884e1584030806900c6019c1378ec91d5209140a4847322da3bb20d5c08b00c201940318067035605447548e9f048a149c19281510326105c52541ab8a4e022c192806500c6019c47d85511d3e06ac75289bd065e23822a9c30b13411546032806702a207e647d89bd11c2465419789550f5e49120c0c6870e1e06044ad81f90ae50d267618ef50b6e3ba2180cd8d1bd648320fcc06900c6019c36e86db0fda022c61e81f918910606387806900c6019c0c087ed256a30f468592b10852427c4af418184ae224427381810eea294213ac14114ad0606387806300ce0c7c56983010aa2232c46488cf0986060435181410d8a235c2ec82748603019403388a7115622943508301117d060618f88c9119e019403189a106920ef477381811f99154603280670402316a12bc257136e0de6273800083f337ac0fc430390fa1fb2101d1210c6a09341014257930e0c0c4db87750aa20004270892309d2241c4a082f50e221a1c031806712ee14e472387ad10da20fc38488d306520c6c758837923e2222407b82571e41154600084e10eea13a4388868700ca018c2a887fd0ede1ebc41f85530ab224746b18eb1110d156617a8711000213a427085510ffa1ebc41f855306361e94401814b097e01942ac893d1a6620ba2acc001097e01940348b268aa715443fc87e1119623242428e188aa301940348d29227a2472181c9b70aa21dd429283028aa31c44343855111c220fc3d491cd0aa624d429185e10aaf422c45d455380ca018c3ba883f21621eb444d876d1ac515462a8806500ce261c44d88e1135a14746a8862b18da22ea2a8c7110d0e0c8c3ba8af48a9f093431a8933151e3d7c310454d8d4e01022a3c06f00e202840518f028a771b747bf4507a5ee0a82282c0331ea23d220cdc19b0151140e70885471bbd13c6900802489df35840739104899b31846318702897b1a6c3508b9e80030bd400042838506043a258c3f718c912be447831288f708041028a708897220c48f4305840a112a141d213060906d6261810e8003044400040eb86420de413c90e8800300040da871122fa176430f80eb0bea29dc45c8bd281d70a0c30f80eb178d11c61f0903081d71c448be861f0bf6169c0008b9314ee043c26382012069000614187110d9219c4343847b01d611c463685730a7226cc3a0800088e30a0c0da8c6d08e103ae388917d050606d42d384af18da14e407544af98da14e4000447b8e221b243388321226100060009037044a38fa238c5391e5511b65ca8b6914022cc4241851f09863ec2141c1e30a560a0a22bca0101ee2da20dac1b50222187c67e861f02222d9c38886c90cea03cc62841b58646098c0eb81b48773290408741078bba043a03cc10700f207b417884cb07720eb451543b9820e01e40f68ad90d1614a421a8c5285e317a4083807903da165452180f3075a115a157cad9084e0aba0f0c6291719038e0f0847b12e901e607184c516d60bc407184c5106a0ee4314807885e3038c262883508da0ee45ae847100f1038e23680e30bd22e2a071c1ed08da038c5cc83b905e1038e31480e288e318a4912446d87461442083c107228d115e6cd8b90889708045244447821e134c22543b988ae111c40783b888d7132c5c6445788ae14421dcc5e9077211ac2368471075a279a238c46d0a320eb45bc446d93ca2772235c3b9098a11ac28c8b4d0a320eb45d5446b93c20eb44fd43b983da12fc22384570a2212348d1868b0db6144c38980ff18e6212421385370a1e25941dc4457888e113605381ec88973ea408744478296041e22385e9020d111e26984c907422c62083c3ad020d110e051842b081510566d68e3a881b0b2453343ff95de0ccc98582230a610e6692d83990ac90fce1cf8c90804f00b401391c118590fc65d982e482ff136429586870e1e3044911848d02fe45fa1efcab123490f3e19287f087031a548e6884705c60e0435543c38af2457c10285df1d410f0628f83bf81ee0ed610282e9185e1cb43cc438d8a5a47ba19bc6f124960cda1b7cf4505c90d4e2998d2b03210aa633682a8818f00d406341f98db607e21a5c31f127d0d1685c888a86831a2c2d843358a2e3362185c58121810c0e36e8f3085b7182c47c42438c96090a160c38d08ae4a145d741ad90fa1bb437586e7169e010c96681ad04250abe8a786fc811f049404742ad81423b3a155c6d50a990aa633d8f6c854b147c8364285850a354a149c2e5050b481c3c842838e1e139c5bd856e84c7))) (q (ReplayFast.packedGroup 6 0x46ac203814b097e1a542f486ad108a1f7c6ba806100fe2cfc5b191630bc618f47be8b5a80ff1a2400a84a701e603dc3a389e680c31a2c0a5868916ae46e45c140378cd61bdc0638b9700c24b6c93180b1005600dc3458d0f228e252201bc66b0dee031c5cb806125b6498c058802b0d1205240fe87410b8a1a1c3448037019e4b6c33586f7172e0b1437c86fb0cd21bbc3368b05038e2b2c0bb832906aa1ed482891ff1c1a01fc17441c78d0e45d45f64149934605246648233181d052634382f680c3029c03086f7018e1a243338687038e388477e847d02924874107858d0a82335a0a4c6870cd61bdc5cb866f059e430c5678acb0d0e12f43458b71029619ac3369051162a22f42c990f7029111f603086870d122f720e3c0610d121a1c345847d1b96071a23ec061018e19ac37b8b970df21bec343868b173643dc5b882051a8635cc66d8eb506e204949458f9680c3018434483f58bd22f02030c68907ae1a2c03085e91e4e071a030c689216a1a2c34a86890bd23c9c356884d100e052c8ac854b04322e8c06282b7033e265403040c7818e01e42ca81c787ea35ca063c0c70d121a1c1e5872c818f071c06385db08fa0b3433586670caa173a2edc6890d0e1cb223ec6890cd6199c34382d50bb6001c71040c787ae1a243438099013a033c06582cf0e3a16346008ca1186e11f439892870d16031c0c3816502d2315c64280e11365071e1eb92630e6a032c0158d0f0d16052c3438689006e35845b8825f038e43dc6264735a4c64b6c344866b0cce1a1c05880070e5b388438b47258cd61bdc7e0471d8d124c846ae820e8e0b19ac37b87048bb71a2434385da8e2f1a1c1968d7d1af1171634485c48e0b2e5c0f646fd8d12083c66a8cf9044a3082376c32f17ed16ce29686dd0b650e060a5838110750bfe19282fe8d9f3a1407b8ed1177d16b631885830d4e04fc2ff85ac8d633c9c2fe4661829617a479386608d4301bc0388cba8d270b748d846738c26095a2b1c4d10ac5199651f8a4d165a271a330c6a71d21197619a913b1685192e2418b8c8b97169c0e1400f801e133c5d343bb8b9608041dd464982da0c244f9461b947e186c4e3461f8daa242a30dc4d102d904ce90f81328c330e8c6b246178296165451b8c9a8c174c8431d87508bfb27ec0b68b5e8bab052c64d45cb8c56411a2e0c31d20362bac560885688db422c3db92d488af115c23645b3863e376a12bc31f1b81002612b80088b630f8408745ad838a4bba2d4ca170c562b12091c52b01de048a021c1df064647140c88b4f0085163e8b4865b251d15d634490868ac7134c5ab406180c232ca2acc0611d59155e030925281270184049455380c21f2a2a8c0610e3914e6230864889f7169c81944f98f4602ea264c201170d13162fc82710bf511ce3d78ec487db37fc32443d986721c242608d96876f138400043599aa603dc6a3434980061b0c847430d81ee3e8a181c5e917550c0604d809d12890a3e2788bea84e703dc1f8427189d2000212bc257045208d484d42579f22436a101c0ab022507e61ec810e8357497c08741a7857e01bc4ab8b5083033d041cd85fe82ff2f045c68a7109920a3a0b9c69b131105c60458d02828709342c3814304061f220a4c6d710fd037e07980de828f161c2b34065875e3d42031c1fd05c50186030806500c2018c34a91430d5617b408783a7126a13144aa406380c60184032c5e9132d018e42291ff0ece155c032806301ce0eb444d8d63126901a6096832c80cf202480c866080c3095c47d806700c222ea033c06300ce0b24100827080c301840a3806500d2018c0bf897711420524186893c829326dc0fc817f131e1c3c0a388a100c225dc28c806500d2018c4ae848909f205c43fe81bd0ede05cc079814882ff07e44c38181136e069c0d5806500d2018c033817f0a320c0c1a48301232a09cc3d684810eda05cc0798cb912690c064db870f0d0e0c043f8852912390d260bf806500d2018c186cd290ffa1dbc6b1430380ca01a464c84fa86030c7446741a7936e1c3c0d5806100d2019c1808829104e1ebc3fd8303034e0c3428c8e94861b01844db868704ae0194034806711de258c8ca895111a6144c6d141a780c225b431c89b70e1e0c0441387fb10521ebc343825700ca01a469489350a52359c0d3430380ca01a44b484fb129d0c0691d89ad136e01a40338c2b134209be35185ef11e907e60d5806500d206046a0876523b613dc0bfc96d00c326f412b88fb00ca019c0bf81ab1a821d94949919500c2237447041ab828e226a0bfc0610c6a26dc343814704ae019403181ab10f623cc38785211ace230c41f87ad0eda358c0bf88ea8357018446e88e100ca019c8ca87ad0eda26dc0a3806500c6226c4c38d63126a488c0798ff080c301844d641a780ca019c470919511f501860d38061107e23820d3c06100d2019c3d58825232e30ac4d088e1132e26dc03280670c7224b40fe8c5a8303095c47d406184ae23ec4db8525028e0c0c18e863b1bb6060424a849300c106060c081a7136e051c1818525063a18ec6ed82df02b22ee41ac41a7936e14940a38303063a18ec6ed81a702960e7403041a780d2019c4d6806112a20e7c4cb4181936e14940a38303063a18ec6ed8ec70a12106c030c9b7028e018403480671136261c4d68b3d0a3a) (q (ReplayFast.packedGroup 6 0x51496888450f4e14cc0eb83231f0a3e8c80480f309a206440cb813510a2035421e91c481ab402496888450f4a1f7c36885330baa185c5308ed501aa0b6c0354145831e3e12062c5e913ea2ca45ab406f8bd22f7c087816b00de05140a483210c1617a4062806b13f6043c2698d7b1086452c42286d11fe642641ce83af02ee05c45539153171505de0f081719576190438440c589a635ec42688071086452c42287a523fe1a3c368825f0bd246948c091bb23ce031423382b7033e27ec4ca8ff305ca154c1ef81e10c5d05ae03783f4829317a42f686b0828b01bc2f4810f028a2f148a2884523fe075c665879c828b0054087806f02ca097c1a886a70c7614cc04581d7201a158c70a8601190605141b991df136105167208edf1ffa00d443182d680df01bc046c01503be184438983210c7602fc0b885730116441c0248b4f0426385a037c713064217a40a28595011a1a546e880f300de491a046c015028a165438983210bd2052431d80bf22ae351403592d11f4621148ff87a7011a03cc5aa8f04829316542f492d11086452c38980bf1d1227320a2c0150e260c8429587f0821b141c01940c7a1e208b471b406b821a031c035834d028a031c03587110646075c17a826306a6475c09b817d220d051600a806b018e1c4473c410d95da0ffc5de40eb8da22152063cbbb0bd22eac1d18bab018e296c5dd810f040203762f68f84818f039c035407fa5a221143d38dcf00fe3b12060c31f039e36ca035cbbd00d60ffc57640bf802a072a03fc63d028901be8ab8b5480d701ac0378303177501be0358bbb13e601bc7d083ad074607f49028b4c80df0eb41868b4c80d70004273806b00de2df40c289f280df0edc5a6406b876e052c138810f13de2d5c1ac8b7680c301842f48af880c317a45ef833303da17a4353850100c24c2c44682691c3e2e8c4338869037a1e9c3d08e2114ae2f0431a806f161601ac44287c10d2a08ac6d48d6a80df08ec126913f157501ae3538e15097e11dc2b640618bd227ea01bcb5f002f03dc4fd401580d600dc2d58017002a1a2437d86870dee0184107829d018e01fc60e8c05181e0304613860107ae309c7cd8403085e30546108c1907062a64037927117ea1f6408d81c917f901fe37b80150df61a24107910b00360a743a08687017e08d41148cf519fe18041eb8cff0b561a2c609842f19da33c4045932902121f1403f8c58818f01ac37b80150df61a24030820f2216006c14e8741006e16ac00b86870d16347c6058ce3017e0304693860107ae345c2178d1b01164ca408487c518be01fe39b8a6280d701840f8804b1a0d0186030806b01d63002035c22f0219018600a8c0b00d6330a01bc0150d121a1c2fc8e21184e01fc693401780c2005c61080151a4608d401b4017802e1a1c345847721ed005e00b803680c300dc34486871c2a0fe401b85d900c100de0a48037080a0372035c22519c500de0358149006e100400a80c6806f052423b806b180200dc610414980d6005434486870292180406341498d121a1c3008c2681d708a465e40dd80d6005461380c79a4e08bc66d40c1802a08b41158c0a80ff08a467f406f8d121d0410780150df61a2c37b84b515fe0f145f887c31a1a1aec3ad850701ba05f45fc406b8096005434486fb0dee083c683802b886e141a00ac06b0056005434486871c2a309a015c01500561be437b899d1d0500ae00a810f0d121a1c015806f1aae0fa43008d5e80df00ac00a810f0d121a1c1ee83e30c0235b2015c015021e1a1c3458fab0056357c1f08d7309d615546ba406b802a3eaa015c015002f1a243438e14802b005400b806f005201ac4809302802b01fc01580150d12131203fc07f0182031c37d802b0dde00545a486870d163f52060c02b014e00541fb80150292066401583610b5601fc07583d70d0e1a2c7ea8401184232dc6b48cf91a96356c02780c1056611142ac85530f8a1cbc56f4149805600542ec868901d605ac0a486950bd21aa442287df02ee35740bf41778bd21a2c33586670bae1a24337866d08b6118448d840f177a0c245b1414981d605240b5c02b002a0ff41e58d5d0df9052633586670bae03ac31e868b02961a1c5cd8bed246a2dc2075c6870d1643da069cf271b95031e37c86ef09ca06dc2b7402b818e0b6401591ab0d0e0bdc69f40c7857a199c33592db00fe005434486870bf2477417b8c8680ff01fc94082bb0cde1bec34382f71a5a137c94083110e0a2a5203fc371181e075c1b3837107ae1be4344866f0df61bbc34586f700fe33247df820f0e8203ac35d8c4104be200426688af02d6323a03fc1e306e20054343868b006e3f5469c40378d121a1c34589a9040a3c9c5c7401580fe031c00a803701a61c946ba40d39abe19ac33385d30d0e2f8c2b48cff0b6e35e2063c07f002a00dc33586670ba61c5a03fc03700c31a2433586670d0e174c710401580fe00dc33586f7002a029c0f68b9705b1005634586950d1217a479386ad108a1f7c03080c70d161a242f48f270d2a1ab442287df00c21e9c0a5866f0df619b400a8309094e2e445bc80f301ee279c38d8a8324aa399455340c78d161a5434485e91e4e1ab4421914b108a47fc3378b3f16c6458c4898e8b211618f41948a9f14763df46a68c9e80ff1a2434580370136026404e80d30056) (ReplayFast.packedGroup 6 0x3e4194920281f3054407c86830cee1a048a8840b0e76441a10fc5e9178217a4037859506aa4b4442285e9043e0e845af43558bd22f7a1a9c3a100fd0d460078f4685e703cc179430181320c021a6c63b076610fa125c39704961acc019433fa6423cca183c2c50a0d087e267821e85b70c8c29982da858f1424035423f847e01aa151caf7111a2f520ecc3291a9a2a320d6cd5313ed061e0c3832303ae022c37586e90db21b7470b8b4f0325061e375832303ae061c37381d70dd61b6c36e832306fa022c61f4187851606b40c9417b81ce023209bc1d90e2604da06fc6d10fde4d046f440d99b22093431a862124d2106205cc4890ee6167443381350f4a13cc54740a58c7614ac0be404f895a2d4a01ecab5021e00f410280df009e02943618a89206d0296102810f007a2ad406f804f030e0cfc2c88205021e17ac01e8a470f8e037c55a804f030e0004013877b0242046c35f80d919a6043c55a8e250002214c2328433086a109c21b8149214602941f08ae9058e02e206cc03d01be1afc102810f156a013c08d81210b2217ac52387c7030e009c3bd885308ca0a8c2198435084e10dc0a480b907c2428c7ae901519d60bac81e40b984720fbc6cf8db51bf6361425a80d9089202e42ab8c69034a37346fb817b060e20020c3c0d1030e4be40008cd31741061e2ae905481bf0d3401e404f9bba3f647ed86c307c23f7a01ec205021e17ac81c835120ae00f40938fe2807b081408785eb06a2415c701805b009e40e455a904b021e109c21b904d1d720e0c66e8125023e3c447b0818701b200f439e8f170aa212e42be80de86a3043c2f58205156a33da1a6c5910c010cfe2388df4867b168407a432181ee28fa104c70f2281037e2618483041221fa021c2e305ca07f406f4015802a010a160c01505810c4600a83ce861b00547aa4303802a3512179c0151f790bc600a887285b7005460842d7802a471210ac01504290b3e00a8e808567005465342ad802a39e214ac0151b4509c600a8e7684c700541af4255802a314a119c01518b9088600a838a83ef005466741e9802a25c20f0c0150ae5072e00a8a4e8393005478441c7802a3ac20dbc0151acd066600a842c832f00541b9417d802a25e20bbc01525e105c600a829482db00542e4416b802a46620a4c0150e0503d600a8684812714fc033407f875a0352033c0d5075a019c06a807f0a66039c7d0810f0126052c01285630d5e211456481ed0646252c88f85a903ae0ce46f040e3974e2022049c01503da0c8c29986371f42314c8e281df1a8a19c433c806b16ea4744077842f0f1237bc05d88710fa62bc42eb8c9e80cf03d406a8fa1075a043c071806b01de418c42688071086452c42287a500fe019c0a4856316ae0e0449880931f4505261d68721111a2b8207ac0d51f420eb408780e300d62dcc077c4d10e523eb2071c0d50d2a3e8435580d50b060eb42b3807f05b630e431e823b1f4221143d380e301de1c845ab849d16e503be46d8abf14b1038e42287df01aa160c1d687230ace107c03f80e705b609540fb80e30902043c268849f02961c841a3884523fe1a9c16982f72116283481740e3802a30e436c85bf1ddd019e36a86df0cb61b8403586ab05b621140338aa480ff03547d080e3075a1a5435588432296211428887df075a3e8403f89e114122424324407f9f4247fc1d68ffb0c6e05b45b9813f00fe2a8c845812d147d038e06a83ad01c5004e8fe86a91096206c4228821186a05b450189ff1412225c7c28fa30afe088431f85bb1a0200fc07a849b0b72373c0f48487090a15444a580130f0618ac96c861481c7035408780e309a23e8435788450fbe03bc0a591b9021e13440b689e881df3e8426886af108a47fc0f681232116186a071c10f01c6005406a8fa1021e0e7c31b83b102921b4c34a86ab109a201c421914b108a1e943d391ff03da2dcc498908b05ca28fc09180ef16ae0e04049806b0a4a1ccc5518df106be0d740e1414996d63e84268816d14050516292806a81c7132c17840d58bd201be0378af900de1534037806101aa05140718bde828b1e4c22340e389fa450a06ac06f021e01840718ae115f6134406a8a8d174503562689143108a2bec36881ed01aa0b6c035851715722022071c54d03da18d419280e3151a47ec8a188451086213c8ff87a722961ee4171835503fa0b1414c823b05fa223455e40e3a3f6450c4228843229603544468b6281ab07b41ca821f00d5024e4928515108246ec8c091a5067e0cf42a484690ab2024c38f87630f0213dc27a860509161042037c06f0a4a035477b848d028a1c4c0f1897509b6212429a853701c60e748e0918704ce0ab415740d58bd2269434a85e901aa1ab442291ff018b2d7c6a989fa80df043c2f4806f01aa052459a868f0ac6031403591810d5a24945d1846708d22114421884d067a0cfc3ef87a523d6201c17980930ec626145af4149802a14ac06a85e900de25bc5d68695134a2c74923929b0d5a189c422884318a647fc8a58e891e0901be087852f00de1c4c0f1897510924d140b580f3029105ae26d871311c505262f4846b163901be2f480d500de111c2f4869506ca2eb40358b1d25361ab47538845109a1e9440389fb07be2e3206ac0d5229e05162f4806f02fd035603786a7021e385464180150bd2))))) (q (q (q (ReplayFast.packedGroup 6 0x51a027c389009d0aae1c284b0836306c42da42a3863a43ca140ce1b14dd094e45a9108837f3fec0964147814e052c28b8323060601aa053c0a705460e84087828109b60e7419c806b091a297c90491a7084e2b6417940a785020aac31980a70ca60a8c0df8253028e0d02155c2a305560c061d6800e85570a8c077851900d6123415588170f360b94151921505010aae2c882a301c60e8470a88de837f136c8e040a786a2029c15183a1021e0c0410c82810a261b8c06280ef021a0aac1de806b091a0e3c1a2863322fe45dc20f8555037d0d160bf832d06890d461d682a2814f0a8c1d682a30742043c10c800f0bba144c1a880e3014e0e3c0bf832d068a0ef408640a780d61464053886b01350d461a082a31dee454a180c2a307420c04909810f043203bc0868519077a01ac46e817f065a0eb41a2c5f705f644ba180c301068301ac19cc51901dd0c0606280d30602038c15182810c761b6c1a082190dc60ce420481d10c1d0ce61518281091a3d4c5aa430185460a0426d917e85e70d1c0aa86fe8547024c28f80ee850303bc28e80dc84ef446c25a8f9284973fdc3619002848f170c55b4239863a0a020a7c14f00d5003e0078bdc846f003c25e41d1801e074210cc00f17c50836007882283db003c58d41e3801e337a0e2c00f159d06b60078f0082ff003c6be4155801e2a520a1c00f04ed04fe0078706826f003c6b04133801e26e2091c00f09a904360078b9a81f3003c58240ef801e281a071c00f17cd03860078a6881bb003c5e740d5801e2c22069c00f17d903160078aca814f003c505409b801e27aa049c00f16e1021e00781231ac101fe00780870cbe2f72037c00f09dd019e0078a7e80c728a40354061891a01aa02ac2f305d1003e007806300c2015403785e90d4e38845ef83591575018e007806f0bd22f4c0318b3b0d21018e007806100de17a453a8a1314d9003e007806f0c32260c42291ff00c604fa030c061074601bc033807f05a64c0c9ab856900aa0c7c00782b306da0da41bb867280ff01bc35385f9237a019e007824d00aa059403786a71c4217e44c1884b0efa019c3ae83ab03fa093412f8603058a0b34145823704720a9c1b08bfb2159019e353806f1c4217a44c18843229617e417b88f10545018606a8055063e01bc00786a70c62160c1ba839f0b5a17fc62284b7038a0b0c51c405580aa0e8c03786a70bfe003c02a872303fa0374087405580aa018400786d9014a0d4c330405580de17a4353805500fe019c2f182fb13f22d6c03080a70d9d019e049820100fe0154107806f0bd21a9c2fc804113f6019c5af85fd19ba029c51a89d88127199403fc0550742019e107806680ab48ac02a800f00de04fc53b89c7075a07f43488321192d01e653b82c915f901be03c85e9012601e42f4806f00fe1a9c0538040812701fc0bf408f8a56095203fc0790bd201bc00786a70cb201fc18e83c7049a18f41d0808f068a49a4069814304322cd2047c00f0b0e01fc312831d00f207fc879874105ba241203fc07f001e1b6405280790bd201bc1d086a701a6450c421914b17be480c19c8aba80ff023c03c85e9001e01bc36c86a700c2078438a8325011601fc12186590c6a0e940ee839706021e7488382d901c20432047c00f0cb201e42f4806f0b0e159c1d2824b02a901fe2c386a1013602ac123922880f3003c1d1808f021e17b403f85630d5e21148ff863100c601e2047c3a3001e18c403c8587018a169c0f18713001e1c8403f810f0bda18c40e2809301c6048c977820d144e12dc601842f084e18f4035914101de12fc047821913c5038e36c836b1eb1024e03f8133097e024a062c3a3021e17b400786310b0e1a9c17b80c501c623147208fe507ce43fa071c00f0c62169c03c40c58746024a007c353001d004e91689e0801f031400780130c7201e40fe85951f0901e67f080668027031403c83a300ce07f40a5859506a2163a007c079029616540078ac901c6004c5f08c9a802701e406285950025038e0078079018a1654071801381ce004a071c5951306212c421881b23d603e453c80e307222a0207ccac923fa052c2ca80f9158a2b1c79b911e81f3052c3158c9a81c711e450c400f818a003c073859500f2004e4c1884523fe038c2ca8013099e06b2007c0790b2a260c42291ff004a052c2ca80f91012003c1dd835081f347fc368835c81c716544c1884b1036327c5b58fd716cd01e622680c50762038c1af852b018a18dc03c81ed00ce0b5c12a8323041a04dc4e48b4f1aa9038e1a980e306be447c07c8355108a47fc404835d8da6422c53e43558b2a418a07cc59501f2211483140f98dc2447c5048e7116e5038e1af83550b2a4b4442291ff0da2031407c908b075a366c07180f7138d03e61aa835f0b2a4b4442291ff018a0d7403580f90a3e422c1d68a3e86bb1b8c2ca92d1108a145c30f835c86bf031409181ec86bb0eb44f04355818a0e8c06280e70c6e1654968884523fe14b40f68067002a07f445b40f9818a1b6c2ca92d1108a47fc31b81ed05ae1c9a062c35501f217a4037859525a221142f491ff074203121acd2d1108a087e3d391ff008503e60f685e900de03e40ef87130e3103e62f4806f17b603e41d0861681f317a45eb85e90b2a0d5496888432296212c40d821f00d61efc23c8abb17a6) (ReplayFast.packedGroup 6 0x862044c145052a18ec16f8683063a3d440b180891aba0a7c1b4830f06d502c60d680d3036206ec0078639063a1b740a2839f1b3202c413190e91eae09240ac86088163051418e82a102c6020c0ac835101620da41b541bb8042029c36880e30c521a720d8c31d0dba18d41268d4d0536051413141ad835a06c40dcc24d0c6a06e43408623085e0b7443a8ba48373093431a826b1a9a23944d382c317fe10bc31041b1835a04dc01080a701f203ac06941ad875a024c0698499004207b414980f88327054403540df8c56037a0c8c0e3027e3d2a0bfcdab1e7a0e94797415fa04e050e1c18df282330e0c71b41159dce0ecc6ca40cb8196363c1c18ee4819707e42d88d9280c7018c7e583831ba5018e0fc80628183027c318801e814307b426b40638b62375a00fc6dd01960b5c299801f026a028404980630182422c64a8d14819703e406091b701a502861d6809f822a008404f800f0182081c2b080630bce18b4299801f026a113c04983a1041e3854300905880e301c41b5409f80fa027a04ac0950add027e36e82d7022902564c0854280fb1bc4010863300fd018e0a88062803f0084012831f0d26018c03e81d71876090c10c869f012a00840128243003e1a941a5803307120bc204ac24304321b54010801f1ea20e5c1cf839d05f6003c0f185790286165a03ec0630bce0c7c010801f004a076c0e78191187601f418f91c680fb008400f802503b6073c05882f3111e3d440dd8397073a11fc08c839f180e266c8949133076639b200fc6dd003e0b5c2a3802480c71b741a2806300e2025404f80a10146007c0af82d70631018e36e831f068a0524031821500fa1a4c0f980cb0d060d4418991af00660afc4bd40cb863e0d140f9869300d6157c61d834b006501f603182150dba0c7c1a28149004207740af836b0abe1a0c0c98313235e21940dc80cb1d66008436e82d700821b7416b8021036205fc0d6807d2059077603182150dba0c7c1a2814900420774035878b0abe30ec12791af06be3d42127c31f23960d7c7198f1283bb018c10a834500420c7c34191af1f8e093c0ee842f0325085636e82d7063e0d14056835900d61a0c19840638dba0c7c1a28149004200940ed806306ca057c1b5846113e1076e18f8251235e0c543408fb680c70d14010802503e60c7c34981db18762fac7a88033235e018c8d581b883b71c540e7c1cf03b507ce1a9836106d506ce1cf83b117d5045601080408183019c010c0c102f60082060c31f022a054431d808b055a1c546779217018104560d982ad022a1c520d9c0dd055a1c54073800f01a604d40d980e30af6403436880930d3612148e99148822b075c88340c18a66022c0608151220e0454516842501620da40af41b3849a18d436e808b0a660ab41d5871504c60a020d8c31f02a21a0c8d78313057e2f6433a802510ca0d640ee86550be20aa20afc151068a0db2010c02101a5015606281d108de03e2010c0e701160c94299863b0dba0f1c01087b523fe0152010c0e7078e022c31d80f902be06c47ce82c51a1a00820d8c3250492141c7b38ef282bf022c19280e70c7641c43ce81bd06b60c1c43a414fa3b6452c2c3810d07ba102430e863d0ee6034a05dc4830949023e00a8627011e02de07780c511820432040ce610f6100561ed801506f207b200ac0f30e2614b468181df06463a4c0bd8191010215c40d8814f0dd24ad421480bb04ce0aec00a80b6829f03cc040871303be14b4681857108720b5a040c0f31a06020407981df0a5a0c8c0c883db029e06cc09a817b02be0b5c0bd86271d2607cc38982da83e707cc1ac844f012507ce071888f00ce1324062415f8db24ad484f887102be0bb430680e283670f7c2aa89ba829f03cc1ef855513760f6c0ef832301e614b40c883df02f6077c389832306fa0b540d993570e920b5c15e85550a5a48bc1f0855b0a86053c0f986a51dba30cc2e841f382f60b5415e9357061a085407a85d705c217fc0f98c7a842b05ec16a82bd1d260c8c38983af24720b6c7ac82150856180423d817f20b50f860d9854302a10f7e6818def0a5a077c19181910fea10e491082d687b703cc52143af871e38542c0821881db0f2c1b580ed12fd01d61d386a30bb2404a008c3ad07b6004403a8b02831b10dc0c6407583560f6c35185d90cfe2ad42e940118742004422985d907b606ac3518e6313a61502008cab50bb20f6c0d586a31cc6004403a83b71c3901d61d785d907b606ac3518e6300ea1384013918f13a6044c0cc84ad02550f7606e913d02190f6e1d683d7874238521e7c9c102550f2e1a082c6878f081400741ab875a0e840d543c5925e37fc23f43bd80c20d0425943bb876643fa02fc3d700bd048e1eb8122821f0f6c08743b387ba043a02dc05b021d017602e810e874b0f8c087439587ca043a1c7c5e5021d0e2e2f5810e87070f9c087438187d6043a1bbc3bd021d0dd6263810e86e713b424b437189da4832035c50b00d50db6286806a86d7143c0354369882e01aa1b3c41f00d50d96210806a82af055c0354361884601aa1afc41b00d50d7627f806a86b314d403543558a6e01aa0acc15900d505460a8806a86a7124c0354351892a01aa1a2c52700d50d06291806a86731484035431b8db601aa17fc53305fd0c0e0de8ac285e70c6c25741478932)) (q (ReplayFast.packedGroup 6 0x2861d080a10002083c0c7809b011a319c8b882d3011237cc2d890248143026c213809f8002083c0c7917105a6057c044409b89c2003a049c00f00c22c0a047c001041e063c8b882d319890226000820f031e45c4169902880ff2dcc03ec00107fe2b8200acdbb0003003c17a800f00fe01f41bc814b002a000425f8111172602247a68b56811301fc04787990fc62204044408f80fe0b92044c01500fa022203fc07d002a01fc07b808982222d9a03fc111002a01fc4ff4015801e01fc03e8a65128e176400a837902962d5c4fb83bf178100560078015128e1764532808900fa15140a58f4f076a2e32044c00f00fa15140a58015128e176453285ab000212fc5a18b7316be48cc1028f95147e0ba49218b6b0bc21e443f48867028a476c38487730cba12ec15b8644802b003c4a385d914ca394403e8015029601fc04486d1011e2d7c10289111f2a28fc5b585e1028a179c6279036811f003c03e80150296000425f80f713f6004e1028013236a1f92044c07f00fa2dcc07b8a08810f0d140c940818d060daa03fc1d7001e1c44191807f06fe48741bc82ad06f501fe0078711030e078203ec3b7001d01d60a880da80e301d4007406f8752003a036cdbd1c6e02a4033c4b51725019671a90e30b62484c86e40558006031c46290a900d5013689291330b6239a2020c00f0d8a1a8c141402180c2109c1b5401f80da01c2007c07f001d00764ea808c801f003c04f8021003e087c433801d02ca0554043846f0e12035200fc00f013e0312007c021001e0f5c00f400f809a0154020801d035a007c1d080a7001e034c2fb80ef00ca019c7ca80e280cf018429786d90b0e026c1b3868d01da03d2032d17b02190156026801d03a1010600e81ad00820312026c01d00f90106020804d065e034a026c01d035a00741a382f721cd010600e80f88043010400ec01d003e14a40108255086a2b62010c01f004200744248355055d008600e8015004205ec05b801d011200860338021009a023c00e404d814e1b5400e80150f99008600f914f003b0434069801d00ca008402a80dd0a2a0dd4587804d04c206f409a910701dd015600e802100aa01bc0708e8923ea219a037c489046e145403380df01c618cc0a787912115007600e80c480cb0e8400f4021803e00740108055075a003c03280e301a60314033820d01010086010806f014d008602a801f004201fc03281368043007c1808055003e0084032c2430125008600e81c51076038c2bd82051021007602a801f0042029c050852f074218ec1b18065015600740fe83ad014902ae09f80e3003e008405383ad001e04dc2bd883b01a60434244882c814b003c09b819080cb161c1268253083a0192050c021014e007c06980670da21e541d681e2812714bc030836700760d9c046402586820092046c0610795015602a807f875a007a02ac0d300aa029c36882191c4217e40078579003e04341e38f951d2e038c313852f07421b64909837721e2065c3a940558432388402a806fa01a007a02ac00f0af211ec0f18598808702ac8fb401f8126015406e8043003e07b47a7810c80870314049804301de1b5c0378f0a8087031436b8055029601bc372879b0f5e010c02a807f001e03140a5806f041a28c203fc06f018a01540a580e70dae1b943cd80c080ab01fc02a80930c6e051c046407f80aa024c03f80a7011b04342418015124e0b9203fc00f0e260054046832300fe077c16d8067041a0314071823d042e1f4426b407d835a031202ac05503da024c053806f1d6d015602a801f80fa007a02ac15500aa03e42e38066813718cc1b385870346188c31e823b1ba9020e07b80ba80df020c037800f0c52038c36c81e3013602944cd80930dc61ffc0778f7903ae372204dc06f03c606b402a80ef0106024c3ff81b50219021e574832b0135020e037800f0126078c08680d30d32120c099862901c61b6437186df0c4e021c0a28367014205f423b81ad231a03e40628083017234143108219047611cc0b040b98dbe189c31e8dc702e6219c09a883706da15dc1aa88050c4502861b3814501a6043406e83d9018a06b406c8625126619fc29c82c6810f034c36c808701ba0f6406281ad017218f406c408781a614ac0be81ad02aa0154062917b01dd01be0438157021a01bc04980dd03da3d3a043c15701c618ac086806700de021c07781ad018a034c0e8869902b21c3430380a082b3124407c4157812604340ac86e3074606d48dc87dd23b62264371810d02ae024a0acc6e306ce055e1d180d310f206d434c863d237249743ee407f856601fa060d08b00cd00960ad836a80430304010802482a70edc37386a3112a1b742f9812913aa13e461941298d8627242f988d503f2259c213853a821f277c6f381f91bc902c62978b170c761a8c0a480cd16421afc35e80b1238205dc0b5915d12b24b6c4308c86816318ec29781490d7a1afc2f985ef009e2d9204cc861025101ae03583a5021e38ea035c3bb1c8100760d6801d06860c740ab8315049a038c05692bf0476026417982dd0d0219dc34181530042029c0a2836b00d610240588951001d02c61cd818118ce423200ec1ad063a007416682450e95022636e80a4803b02c416f86770d0606b418e86dd0c760514044801d06be0dac163830f0532065c6ae84430222) (q (ReplayFast.packedGroup 6 0x24400741d7a30a003a04bc097001d07460008efa839f000419d41cb9b16003a0e4c001151907160008a248377000450f41b98002236a0d8c001125106b60008c24834b00043f341a3800224ba0cfc00114b9065e4b9800e83272c0c00741918952003a0c7c8c7001d062e00092808313470c00741878002334a0c0caaf001d05fe366800e82fb2a5c007417b800221820b9c001064d05b6274800e82d7139c00741658d8a003a0b1c6bf001d0586387800e82bf1ae4007415d8d6e003a0adc6b5001d0566351800e82af1374007415580022b820a7c00111f9053600089c2828f00044eb413f80020d1a09bc00103c904ce0008af88247000416c411d80022c02086c00115f904262f7800e81f317cc00740ef80020b4a076c5f5001d0396361800e81c71b1c00740e18d96003a06ec6c9001d03660008a2281af000457940bd80022c1a05ac6bd001d01de360800e80d71364007405f80022a4a01ac00f0bea00d40358dfc806b003c00085f5006a0b4c01c4035801e00d42fa80bd007339ac708822b1c5500d6007804b074e17d47d786bb12ce39ac70884e90456101c71585a300be1ad40e540058002003c006804b000a00d401c8077016a0a3405e8289008e0e9c93186bb09d2101c72e85a302da0532023c00f008e34346488741264207d4084852f02921ad47d940bd8096049405240b580d6405c1169052814b012c007800124c63974203838500be1ad402492db26461104000812101fa269c8838033085647cc05280070caa0dc41b3407780020b4c01c405f801e00049318ab280b7000412c4039816a41ac01a822d21ad00d605a800d01b2003c00085f30bea012c35f86b90d86001408b812120d642447b48feb24c60b4c05e803503ee016c80b803900be1cbc3989251250e01dc01780d710be12d41ea908880ef003c05e804b0d7e001403b8a7b0312062c148814880ef097c760807702ca26ca01ac00120d60b4c12f80bd000a039406e926b05160a240a48ec10a5e00d435d805f02ca4a4206ec0010d0641ac169825f017a498c96d8005202e00e402f872f0e621dfc94380e120c203740f5926d1ce60be45d292d925f60ac484b40e184be09f413f827b1d82052403b816502d23ee40ae835c81bb420c341825f20c245940f588b31f72156c84940db80020b4c107902681b3003c00085f301b2087457e40d9801e02d411285f305d21e5c40980d91f3a2f9206cd01d001e17cc2fa821d17a502d611483a10169016e007804b022e137424c83f7202e42448448f69007212d402d40b5816a08bc80b40b5816a0032057c0af001d02d6007804b000a08d484a80af8d721afc2fa81f7015e4532006c00d1e4636ac1148f18801b36ac06e80d90516003406d8add016a017c06e80d90516003412f885a81bb3c346d28daa81b3000400780db01b217d41698f2314ae083c1028f0c81b3003c79e80db01ba138c4b980d90002036c9318e5c81bb3cec0008f3d008646ac16c80d981b23c8a06dc00f01b63cf412080dd1e5e16c46d540df8b4e313a06ec0011b563c64619926304523c8a06dc0db01b23c8c00092631865036e2ec817e81b308d46d540d5801e000413a40d39376003a063c25709e1031600083ec8183000457440bb84ae0a3a057c5a722ce083a035d05d1ede4252029c00f0e1e3f3c8a0404b8182003c0298d870095016e02f87f30245012e02581af001e014c02d90ff0bea000c7c48c9109d243ec87e8c7121d612d402ec21d1725016e007800100a617644188003045642dc96d92630189012e02590ff0006016c11590b680b7003c00080531b0e13a4025805b00061b2c33b90ff05a624a413c92db22020c5c96e85af144a438202dc04b21fe40cc11380028097030400780530bea4c846488741041e012c282803303ce07c4855800104be014c7e28e3b1f8642dc96d828b25ba3b6487080b5006a22cc998805e80a7000400180530182034c057809d1c7601ac87589d508be43d488082b51bfe43840638fc300ba016c85b8d2122e60b4439c834f1db101ae00780c103fa02ec270806b09f6313a069c0c101a601bc1e990eb0b4e01aa069c00f018202ec2708c4e818f02ec0d2819f1f1204747fc40c58a8243f2060c415000502ee00780bb152e43ec71d85b121d60aac87e40bba42643ec87585b11c7502e600786b70b42072a00fc5e7003d024e5e88375173902260448093016f0eb42fd4093875a024a050c38f17c9024e0078001003e024c5e8870f0a5202ac14a9171031e0ae2049c51517be0e2c48880a115010226007801f0d4602247318bd10bce13845ce8375226e01c405540898136000400785ef0126063c107917105a6022404f8df30b6248dc8124093801e17642f7801f0dba0c740498bd10a2a028600081b917be3e545f44093801e1c3c898401f801e0d04030801f01360ef48c380ff01260284351839d039102860508093063a0c6c898800f01420eb41a08093074217ec030809b230e007c38780b72382029601880a4816f00041e2828281270eb41d0809301570e2c5ef40938682018404983ad01360ef41d080ff004a109c1b380b7015627f480f8a04816f003c4a68121073102ae04983ad01360ef4079806101fe00941b38bd10a3a3bfc8cd40a782ee0b3c14b40a59ea209248b240a1875a028200ecc670039) (ReplayFast.packedGroup 6 0x1b410c81b1022600bc1ea80190006306c0cd81c480330134011805500da0864089802f07aa00640168c87031606c4033806304560a24109804301da0192036c06700c6008c02a804d038601d446283d501da01b43a082030cad01b600181a101520712033c063004606bc12d8055063a0c4c341867701d2038408981a901da08640fb81c280c7008c0d781e303463a3409f81a7062d008e02a804d0046078c614805b00062d0403a83d5015201b45c982292165008e026806300460cb40d8863d0006013c097813101e6019c0e181a103fa06b492188670ee5019e1538bff0306076a011c063009a0cb40d8812f01e6058406e86771a9a01540bf80ed0bb2000c02681a103b2008c0e2406380c601340338c2280eb23140e180ed1921019e031805501460274056822708a211741e4806701d604bc07e8101006643bc385406788ba063a031c003009a019c0319103019a01b2031c0b3015a0274026806308b2033c2f380eb00ea05441a2808081d704dc64340b3809a018c05980cf82c202fa059c067009a000c065806d0166033611490ba80cf013402a80630006086411380cd0826459433b80dd02c2032c2a0806d01c2089407690370516019a066c219019e321a033c2270432104c8b2867705ba037411e8b0d0425018e00180631f0607bc86e806721c501960ce81c521c9010e021854302c208dc19c8c8a80c708740e24055809a018c02780550bf605842d380c30432091405f83ad00ca067c0d681b515a1030e02680630113172c2fd406382fe015202ec46500b901360ac817d01f203740b0810f044e081c025806318660132028c0eb0265013e02781050185013e0278d3d1a760444065816102fe03740ac8219044e03bc0d885fb048a0f4c1c690e3094607140448456809f044408a809302c205fc06e8671000601440258187034a03bc2fd82bb019a02fc14483ad1da6013c60d4051812605fc028811582b203740b080928223030c087c15902fa03e406e800f82c2003a061c11117c902a600180c3015216dc7f7410581f205f2007c00f00ab0154025805d80a20a0a02ac0cb1d3a01541d681ab0bf643c42d88e4080ab017402a8b42801f056406e86f502fa085c12d81c3041e003c627406380c6495a065d1032356010c0918b40818f05842b740a58666035a038c043243501460318051023243b2031c1f9076638f2018c52f1cad00a60188029070607e472240319c9244342d891148053392c1d9910e803700c4014801b018d01760da837516ad013e0da81ac809b0e0c0fc8e36808f176408783830766092a020c041022a05a47e683b31bb10106065816900c500e607781c2801b01340068e5903f239b2006c383076644a2002c04b001a04840928209001a012c0928005007201042ec805d008e189c2d282e50f2e204c10d8bc0808f003402e804b000a049401c804102be259c0238109020a013c29780af00e206dc09f81df21063924112903e80e3298406d840d01ad011e002804b001a049401c8041016e011a02ec0a500e20014231805c820b012c0068125008d01c602e80050096003409280390082012c0af800d024200144b384ad015e01c46fe8fdd060616c4633904480e3001408280711c56088c7084105801a00141ba80c10096048408b82c500e2370c28182e505d6310a038c5b1044a4224155909280bb012c002800d024a00e4020815f12ce399c03884ad00ba02be2d381f6814b0014025800d024a00e402084991126399c038c0df00bb413c1129090808f012c002800d007201040af8967008e2d4c44e8c2d04660b840e38fae808f00e40a0800d000a012c4b3804102be16842ba92130a360c7c03f8047036a01564498b84808f04fc891826f222900e6002800d009601dc0b1815b00720154141804703950156002800d009601dc0b1815b007201541c580ab17822d7c099810b112608b473340559cd644d42d89127008f0e145a9822f050500e64b3810501fe0a0c01c8e6b226a16c489383851866432425680a3210a066201cc38b00e202ac01ac3ff02650016002800d00aa00e401a8dc28073045c025403582ae384402e80351846117473440359c22259c0ab8035009603e40c0803920ba1bc437a8dfd008e0294077405d9cce395420384b501f2017202ac279001a001402a8e110dba012c01c8e2b044602bc6fe4055800a0864708800d0096045c12280551b8509e600680050096384408b8dc3027e01561758e488003000402a40b180020f12007c0b1001d092e125800e821f043c0074099800202620a9c153001d04a60008129001d0826104800e84eb000419f4079800201e20ecc00103b109be000904284d716cc007426780021702131c26f001d0986000864284b30d2400741418282003a12bc0010a9d0956000853a84a7000419b425180023872127c00122e1092647a800e8423084400742458002269a066c0cd001d0906185800e847b000486741fb801e00040fd42378aca003a11ac00114ad08be23a800e8457000493542278002498a10fc001237d086600092da842f0b9c0074215800241c2106c0010c8d081e00090a883ff00047b541f5800207fa0f9c001054507c60008ef883db000464941eb80022b920f3c001164107960008ab883c700046ff41df80022a2a0eec00115d5076e000901a8123)))) (q (q (ReplayFast.packedGroup 6 0x4840004007800e03e40848019001e19ec33e802f05820114165400f8002001c0848019007a008c01c807f01ca14ac00b81630ad603e42ec8159037a04fc007801308b200b401481cf07820722007c001021201fc07c816301ca176404f800f0086035401b404385c61e5c3cc88130fc6166c2cf86630dc6129415289d1028e34dc5044039807a008c00c8017000e06f40bd81db008601fc00080f9021203940ac80391126313c5d0403982962adc4fb8d5301ee05bc3cc81450eda004c0ba836700e6313c44e825c8047000400c800701f204240b185d90046052c0bd81dd03b6010c14a831d0072051403f86d5009627ec4c6869c809703dc1da8bc111260dba021c007029604242ec804300fe271c19083b514e1010e00080070212005c07c80e5013e00040a5810901f2058c07285d90da211ec01b92a301a9008e000800701f2006400b810902c603942ec81bd017e027c0078023008500de10780ef006e036a011c0230c5a10c2021c00101ca1764021807f0a3e0c841da80228087014c0a6403d8002001c0b1801903c2005c06981cd03aa052c00080f9021203942ec809f0da211ec01e919f00a100f607c810902b2189c51b8701179900de0a181d680330004003815301ca14bc08481630242000c259913104ea07ec8ce8171050e3dc200bc001000e03e40b1801702a6000c00c81e104a100660008017024210dc00c402d827e3bc41864017956a000400380f9151204240b180e5037a046c06f8017259200b41e6803d01a900b601e8b8c802f0004219800702c603e401784350292042444e80e5004e109c08d802d151217640ac81bd064a0a540f4880105c20db409f837301ea15dc01b805700fe030456480170a2e26344f686ed139500de0e781b900b20722017c129000100b6068800701f2090c69a81d30b0e1a840ac8a9d1369001e0008127000d00261a28310800f05640b286f502c20024003817b03ba076c01780390caa00b401b403997fe09347578d1c806f05640b28161001200bc00381db03ba05ec37a86f103ce1b9c32a90850b9e099c2c580c905421d04110402d82b200b2017c02f000e04fc0ac816502c205ec571402f800205640b28161000e05ec09086f3039e099407b807f0742397a016c5810b9d001e000800902b2059437a86f103ce048408d86f3005a062c003858b0b0200bc0bc887504a500be0ca808501e100b6004808b000207340ac81650236048437a915b00121bc40f3829d005a17342c0815902ca1bd437880090542141c43a402d82b2161c918400980060022006c30d0019002600483a3041e006e0778230801305640b28161001234d422a84510ba100260ac816502c206f4077801b002a00b444980ef001100b6533846d01ad006e00d802d21ae0e04715402d87060e54718401b9c5a434c03d90da803307ec5aa4017890a0a92007c2690375000e04d80031a26018436a880f001e036406b851500321e52007c003101e003c00b8a6704023e745e84017801e005c9858a80802f000c007809b1a26018428a85450daa08044668f9d188e24441948acd137e2f7c00d81b28007000c00b802d059208042368f9d03822822016c147017a422c28e86d1239a20ec00cc3ad03c9005e001801701ae422c0b08797102600640c083a7021a1d3c0994019802e00641c583ad026500660018017017a0eb42258022802f000c16482011f3a2f441d08017075a02aa00bd08b0f2e1df416482011f3a44e45f2826308962f7a001c00301b1003e164800387fe2a02000c00302da00b400085fb002e172a000c00f000605b4016801902d60002016c003013605b4007815900de00b401785d10ba6161c3ac8c2d022500be007800302da01bc04d8c2d022602b4687402d800605b4007802d0226086404d80df038500b6001809b02da01bc616401987a20f4c01780ad0225005e001820d02d6003c10c8227040e044c61883d301d20ee40ae833c802707a41a6400f802e0064009800f00de00b4001809b006e00e410a8441070e2d4a01bc991041d00b6001820704b6070c10788c5016a078200cc00302da004c007853304b6000c00c81e10116039c31d80b511ee00046488ce0803303bc04488c48027000c04d8013002e01bc0078013002e083400c80990b96231200cc0031f5e0f4400080b91365004e00b80130bf6313c47b401782da000a009c00302da000c0078013016a005c1c58205189e40e200bc14b000612fc03f8017005a00dc5ef8e1f0265004e0ac800f0296000c25f80e30bb2004c00c807f006e3d3c5c640379e9a2e0a016c9e71e9e27d200cc14b076a01fa009c0370006003c0a584bf00fe03dc009400f82d6000e0018043001e05fc076820f0032070a007c0430032003c00180cb009603b41fd820f005a11ec81884b51eb6161481b404b80322312021c0c30033000c077400f800600640ac817d01f20374077800e8033012c02e8003009e03bc00c817f01da083c0118205204201e41e1805303c900b6001820f01de0c1410f902080330e8c00c8003041e03bc0278023040a40dc8108071239e01e2011c235261604ca00cc00301de00641ea92110385006622e81e3000603bc00c80ed11890066001804f041e40dc0dd833321c9000e02a8023000602b411381130386231407687408007018c011804d00ce) (q (ReplayFast.packedGroup 6 0x65c01080c502da0814012815501ae03042609054805b177c000802987fe0432010c00b003600840168205005100b6005801b0716065c11382190a82002c0108205208100a69329022801700a4005802b806a0002014c021000200a42558bd28053000c01080010da21c8c0128155021a047434d8e750afe012c3cf402180360084014800300021b4409987230056043413182410296009a015c3a3071d00a60018021003600043688591003a457c1c585df239a04340cb814b107607440fa81e480430ccc000401b805200740108161017e006a014cbb700b608c2010c029004a000c010814b00021b44099869d03e207b40f240298006052c00086d10e4600940138241021a0cb410e80432141009e0ff879501b100961ff80008043000c000801716ae035c14289f6802f00041ff80108003000436a86d7002e30d456681bf0019005e01080170179008600086df049205645ef83c317c9005e0018001011e1b5c36f86d516e62f445ef8c35159a457c1e18635049a013c3cc91ff17ca1db43da81f30c9a009c3418239024628248d580868003000c5b98003002e052c00080bd17a22f7c4df915f040a24443cc91ff22d22a043b687b51dfe00940138a09064a022c1958acd04ae013c0108bff08b60af452540278006052c0e0864f01ee0d5c0ba82c5003a01cc5ff4025817a07d40f6801d141207049554021992218ec3ce808b0c26343405d805b0a0d005e0018b73049205640008b9d17ca2f7c2418aa88003000c00080170c7200840b08249031219c40fe809700fe0b8c3cc87e3173a282428f808280432f44010801f173a0614504402181ce005e00180010042009c0a5802502b216040a086f10dce2d1494180f503fa120417187990fc62dcc00b849e804f098c010802587460282010c02104c6008e05e8be507262a02010c0ef049e000486d80178746024a000c16d002e05ac5e8839f00de0f44050800101de093c7c0821121a20ecc86b80b1218e0bac8374001800605b41cf806f07a200e4011800108ae087412c8f1d1fda0ddc0f581c113d9007e0018b72803b09841998a3280270e2c1da4011800601fc0608185028d003e4f489ff06ee1d4a006c367144d001603f80038a5e00140098295000500160068005000e007c2a2813f0136003c1de83a124260142006c01f0a8a00140d68007074209bc1ba809b001e484c1de85e7225100161d0809b002600140b281590506004c002816502b2484c2978675003e151409f803b002244740d6826f06ea44aa002c52f003e151409f8005001a179c49c801d0256274c646401d803e1514002813f001a179c49c8435002614bc2138255029200bc0f484ad075a064c0b98027086e012401780af040e0a5c7dd817700650036297801f0a8a04fc030801d005200ec213808c800b00bc297801f0a8a06b41ba800d063601841de801d01e602bc08180ff004a073c217826d007610ec0028041008d003600f81ad06ea15142f3900b00423cfc6b8802f0a5e04ac0d78c8d1fa602b40b3800d031a073a010c01f035a0dd46b8802f095a02bc136401f803e077c015802d007a008400f81df005600b41d0806b0a52031c55a801302ca05641378011200e203c21b81cf08763bac0b48fd080570e8400f81df0056003c048402b800e02da00fc13f074200c400f800700d6484c01f800700d600aa01fca89007d00c61d0813f0062007c035803d156a00440108e4f223616c4889403d80d614a402280c6806300b400fcb850742007c09f8031013600f201dc453084e00ea01ec0130a5e059433a81590966484c008803c806300c455a8019027e014403083bd032603fc213802480a3179c01fce4d223216c48884031827e14a40358031018e2ad4008803f004201161e78650804301ac09f80130a522604778802f095a01240f480c7101e10ec294843701fe01ac0098003075a008413a809515b60864053403f80d6024401ed113007a09da018c06b000e1574018853d00ad007e00f813f0136001c1d0802ba42600a200fc02d156e04fc24c801f013601140158fc9027204ec09e8bd10e124464800911710ce47fc17182e5007e03ec49d402b8a5e00b40098135035e00ac02b80f3070a12cc0c88d1907ee02b48d34045805a08fc1de813501e600aa016c01312e9007e2f38ab7003e1a648f3886723fe0b940798044803f1b5c00f402b9272091a009c3a10dea1bcc01b802d0de2004c00181e7005616248f28050805700ac01b80130505014637886f50006079c3798037005a004c2c485d280571bc437a800303ce0584103802b00a1013e8778635063a09340278d9080a3026c8e0404f80b6442a026cb5905c5012e0288836808b026c1de4043843a010c022804f020e012c2bc863f0d2e18f406083770b7a2074395804d05dd013e02285790d2e1b4402782ef0f3e20dc1d0815500a3120c060404f809618fc31e804d8652047406c8d9104c1012e022891f0f2e204c3a74045809604cc025804504be18fc31e811d10f21024845879123b6000c0aa833506cd012e19985c7008b18fc31e83ff0266047406c84b7037e08ec130805f05fa475473a4043866614c2000d1df000100f608b80008073049c000403782c60002017c15f000100b60ad800080470494000401981ca000200bc11f0001004e03b8000801f) (ReplayFast.packedGroup 4 0x354c08583f10f2226fc00e812d17d230d42bf8a211ee5006e247801117bd005e00b801b0042051a00dc003004a01fc00d80010bb2010c40c86630549009601080d8804706d40604021800217642d5848f0045005e00b801b800217642d58022802f010c008821d1b8a04cc00a8017008608746e280010bb2006c40c857f003a047431881c68037010c10e8dc501b1005e021821d1b8a39d43cf91ff2116036200ac037000100462bc85df040a0132007c5fb0001003607c8000801703b4000c003000201f4006800b0036000436883ff01ae0924060815909062aa4086400d8002002c00d86d107fe03040088483155204340038dc91e9d002e005820f01de18dc007800d04d604fc00e8ae2801b000c00581fd000200340aa80151f390036001800b03fa083c01082e30f321f8c3c8914b0296000436880170182009c26083090019005e00581fd00023e747f4821e801f003c00b8021801607f400080a501ae1034623400f8006002c5bf807f041e03bc13183a32426003c07b82648037000c00d802b00fe002c1f981fd004a051c17180f70a3e1e448a591eb0042098c1d180d711263de2010c003029e002c1058001021a010c10e8391259e017c194831d1e2601a45508f1e8037002c0fe800101ce2bbc099400b8006002c00d838b005a))) (q (ReplayFast.packedGroup 3 0x4423d8f9c800f00042ec8205002e00440018015001e001c009891101e60ffc3ce8a80802f1b8c2184015803e0ffc0084009802a0022002c01504e1000e001800500fe005c0da8b8c802f000c4fd807f1aa61e643f180f70a3e192c250400580021764008800507820ffc5044011826600040018015040a05542ec83c1028e14cc80f8431023a0c440f2400b8022006c099801701ce007400b801b0042000c02180010032002c10e81550b5600940df832d00464272012c003043a1a7c0aa814704c209ca010c01b0179007600881330037006c00e848f1411006e00b80e70035007600b801b000601fc07b869f043a) (q (ReplayFast.packedGroup 1 0x260058028800f000c0008109000b002c5f240038006001436886d5011e002461a4005800e000c0088bdf000a49340074005800a0bfc55d400f97be) (ReplayFast.packedGroup 0 0x2003400480048003001c00180010212)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36652 : (runProg 6 (evenMask 217) (s36652,get4 s36652 0) p36652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h26 h27 h28 h30 h47 h56 h64 h68 h76 h83 h84 h90 h91 h98 h102 h107 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u34 := (R u98 Z1712 98)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s36652 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R Z7458 u47 47),(R u1 Z3 1)⟩,⟨(R u26 (R u20 Z875 20) 26),(R Z5050 u127 127),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u98 Z1856 98),(R Z5974 u68 68),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6803 u47 47) u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u102 Z288 102),Z4082,(R (R Z7596 u28 28) u83 83),(R u102 Z288 102)⟩,⟨Z1107,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1107,Z1107⟩,⟨Z2083,Z6234,Z2083,Z2083⟩,⟨(R u121 Z2962 121),(R Z6891 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z477 76),Z4474,(R Z7762 u28 28),(R u76 Z477 76)⟩,⟨(R Z1471 u30 30),(R (R Z5647 u56 56) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2330,(R Z6448 u83 83),Z2330,Z2330⟩,⟨(R u126 Z3209 126),(R Z7065 u47 47),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z686,Z4658,Z686,Z686⟩,⟨Z1659,(R (R Z5795 u107 107) u127 127),Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R Z6715 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3519,Z7246,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3803,(R Z7512 u28 28),(R u65 Z25 65)⟩,⟨(R u27 Z935 27),Z5243,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1911,(R Z6014 u68 68),Z1911,Z1911⟩,⟨Z2769,(R Z6822 u68 68),Z2769,Z2769⟩⟩,⟨⟨(R u71 Z325 71),(R Z4119 u127 127),(R Z7632 u83 83),(R u71 Z325 71)⟩,⟨Z1128,Z5547,Z1128,Z1128⟩,⟨(R Z2159 u58 58),Z6294,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 (R u27 Z3034 27) 57),Z6921,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u76 Z584 76),Z4558,(R Z7820 u47 47),(R u76 Z584 76)⟩,⟨(R u126 Z1541 126),Z5687,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2377 126),Z6516,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3327,(R Z7115 u47 47),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4699 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 (R u98 Z1749 98) 102),Z5817,(R u102 (R u98 Z1749 98) 102),(R u102 (R u98 Z1749 98) 102)⟩,⟨(R u98 Z2589 98),(R (R Z6735 u68 68) u83 83),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3575,(R Z7284 u47 47),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R Z7536 u47 47),(R u65 Z66 65)⟩,⟨Z1046,Z5275,Z1046,Z1046⟩,⟨Z1977,(R Z6062 u28 28),Z1977,Z1977⟩,⟨Z2838,(R (R Z6846 u28 28) u68 68),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z341 7),(R Z4252 u127 127),Z7698,(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),(R (R Z5578 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2243,Z6354,Z2243,Z2243⟩,⟨Z3116,(R Z6966 u83 83),Z3116,Z3116⟩⟩,⟨⟨Z621,(R Z4591 u107 107),Z621,Z621⟩,⟨Z1581,(R Z5757 u107 107),Z1581,Z1581⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z6560 u28 28) u47 47),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3378,Z7168,Z3378,Z3378⟩⟩,⟨⟨Z774,(R Z4730 u127 127),Z774,Z774⟩,⟨Z1787,(R (R Z5840 u56 56) u120 120),Z1787,Z1787⟩,⟨Z2642,(R Z6758 u68 68),Z2642,Z2642⟩,⟨Z3645,Z7346,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z194,Z3879,(R Z7573 u83 83),Z194⟩,⟨Z1077,Z5292,Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z6130 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2943 57),(R Z6870 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4411 u56 56) u120 120),(R Z7736 u28 28),(R u65 Z418 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5614 u56 56) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u76 Z2284 76),(R Z6404 u83 83),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u62 Z3182 62),Z7002,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z650,Z4624,Z650,Z650⟩,⟨Z1637,Z5777,Z1637,Z1637⟩,⟨Z2491,Z6652,Z2491,Z2491⟩,⟨Z3445,Z7213,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z802 76),(R (R Z5018 u56 56) u120 120),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1827,(R (R Z5863 u56 56) u120 120),Z1827,Z1827⟩,⟨Z2674,(R Z6782 u68 68),Z2674,Z2674⟩,⟨Z3710,(R Z7408 u47 47),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,Z7481,(R u1 Z12 1)⟩,⟨Z897,(R (R (R Z5055 u56 56) u120 120) u127 127),Z897,Z897⟩,⟨Z1871,(R Z5984 u68 68),Z1871,Z1871⟩,⟨Z2726,(R (R (R Z6808 u28 28) u68 68) u83 83),Z2726,Z2726⟩⟩,⟨⟨(R u102 Z292 102),Z4091,(R Z7613 u83 83),(R u102 Z292 102)⟩,⟨Z1113,Z5513,Z1113,Z1113⟩,⟨(R u57 Z2095 57),(R Z6244 u83 83),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6896,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z491 u90 90),Z4486,(R (R Z7766 u28 28) u47 47),(R Z491 u90 90)⟩,⟨Z1481,(R Z5652 u127 127),Z1481,Z1481⟩,⟨Z2342,Z6468,Z2342,Z2342⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7082 u83 83),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z695,(R (R Z4664 u56 56) u120 120),Z695,Z695⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5801 u107 107) u127 127),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u121 Z2547 121),(R Z6719 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3531,(R Z7252 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3809,Z7518,(R u65 Z29 65)⟩,⟨(R u20 Z976 20),(R Z5249 u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u102 Z1954 102),(R Z6024 u68 68),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u62 Z2777 62),(R Z6833 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4218 u107 107),(R Z7646 u28 28),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R Z5555 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u98 Z2164 98),Z6308,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6926,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4566,(R Z7827 u47 47),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1553,Z5693,Z1553,Z1553⟩,⟨(R u126 Z2386 126),Z6528,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3337,(R Z7132 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z736 71),(R Z4708 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1753 98),Z5824,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2608,(R Z6741 u68 68),Z2608,Z2608⟩,⟨Z3593,Z7295,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3861,(R Z7549 u47 47),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1054,(R Z5279 u107 107),Z1054,Z1054⟩,⟨(R u7 Z1990 7),Z6080,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2851,(R Z6851 u68 68),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z362 71),Z4375,Z7712,(R u71 Z362 71)⟩,⟨(R u20 Z1193 20),(R Z5583 u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2248,(R Z6362 u28 28),Z2248,Z2248⟩,⟨Z3120,Z6976,Z3120,Z3120⟩⟩,⟨⟨Z628,(R Z4598 u107 107),Z628,Z628⟩,⟨(R (R Z1602 u91 91) u127 127),Z5762,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6584,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3386,Z7183,Z3386,Z3386⟩⟩,⟨⟨Z782,Z4966,Z782,Z782⟩,⟨Z1792,(R (R Z5847 u56 56) u120 120),Z1792,Z1792⟩,⟨Z2651,(R Z6762 u68 68),Z2651,Z2651⟩,⟨Z3656,(R Z7367 u47 47),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3883,(R Z7581 u83 83),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1086,Z5296,Z1086,Z1086⟩,⟨Z2048,Z6176,Z2048,Z2048⟩,⟨(R u121 Z2950 121),(R (R Z6875 u47 47) u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4430,(R Z7740 u28 28),(R u65 Z427 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R Z5622 u56 56) u107 107) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2288 76),(R (R Z6412 u28 28) u83 83),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3197 126),(R Z7019 u47 47),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z654,Z4635,Z654,Z654⟩,⟨Z1641,(R Z5782 u127 127),Z1641,Z1641⟩,⟨Z2500,Z6674,Z2500,Z2500⟩,⟨Z3454,(R Z7222 u83 83),Z3454,Z3454⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1837,(R (R (R Z5870 u56 56) u120 120) u127 127),Z1837,Z1837⟩,⟨(R u20 Z2681 20),(R Z6789 u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3718,(R Z7416 u83 83),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3778,(R (R Z7491 u28 28) u83 83),(R u1 Z17 1)⟩,⟨(R Z913 u84 84),Z5227,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1894 u38 38),(R (R Z5992 u28 28) u68 68),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2741,(R (R Z6813 u68 68) u83 83),Z2741,Z2741⟩⟩,⟨⟨(R u7 Z316 7),Z4100,(R Z7623 u83 83),(R u7 Z316 7)⟩,⟨Z1118,Z5517,Z1118,Z1118⟩,⟨(R u121 Z2119 121),(R Z6256 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6900,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4500,(R Z7779 u47 47),(R Z515 u12 12)⟩,⟨Z1495,Z5668,Z1495,Z1495⟩,⟨Z2347,Z6492,Z2347,Z2347⟩,⟨(R u126 Z3303 126),Z7093,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z701,Z4676,Z701,Z701⟩,⟨(R u65 Z1701 65),(R (R Z5806 u107 107) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,(R Z6725 u68 68),Z2560,Z2560⟩,⟨Z3563,(R Z7262 u47 47),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3825,(R Z7524 u28 28),(R u65 Z33 65)⟩,⟨(R u20 Z983 20),Z5256,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u102 Z1960 102),Z6038,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 Z2803 126),(R Z6837 u68 68),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4227,(R Z7688 u28 28),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),(R (R Z5563 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u98 Z2177 98),Z6324,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3102,Z6937,Z3102,Z3102⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R Z4577 u56 56) u120 120),(R Z7834 u47 47),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u27 Z1558 27),(R Z5701 u127 127),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u126 Z2393 126),(R Z6544 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3352,Z7154,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z745 71),(R Z4718 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 (R u98 Z1757 98) 102),(R (R Z5829 u56 56) u120 120),(R u102 (R u98 Z1757 98) 102),(R u102 (R u98 Z1757 98) 102)⟩,⟨Z2623,(R Z6746 u68 68),Z2623,Z2623⟩,⟨Z3613,Z7309,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R Z7558 u47 47),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1064,(R (R Z5284 u107 107) u127 127),Z1064,Z1064⟩,⟨(R u71 Z2010 71),Z6100,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z6855 u68 68),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4390,Z7716,(R u71 Z369 71)⟩,⟨(R Z1229 u84 84),Z5588,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2256,Z6380,Z2256,Z2256⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6985,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z635,(R Z4608 u107 107),Z635,Z635⟩,⟨Z1606,(R Z5767 u127 127),Z1606,Z1606⟩,⟨Z2482,Z6596,Z2482,Z2482⟩,⟨Z3413,Z7197,Z3413,Z3413⟩⟩,⟨⟨Z788,(R (R Z4976 u56 56) u120 120),Z788,Z788⟩,⟨(R Z1815 u107 107),(R (R (R Z5851 u56 56) u120 120) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2662 u83 83),(R Z6768 u68 68),(R Z2662 u83 83),(R Z2662 u83 83)⟩,⟨Z3668,Z7381,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3907,(R Z7587 u83 83),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z5300 u56 56) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2055 u56 56),Z6192,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2954 121),(R (R Z6881 u47 47) u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z436,Z4442,(R Z7752 u28 28),Z436⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),Z5632,(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,⟨Z2313,(R Z6426 u83 83),Z2313,Z2313⟩,⟨(R u126 Z3201 126),Z7029,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z676 u30 30),Z4642,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1649,(R (R Z5786 u56 56) u120 120),Z1649,Z1649⟩,⟨Z2504,(R Z6692 u47 47),Z2504,Z2504⟩,⟨Z3469,(R Z7228 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z843 65),Z5030,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1843,(R Z5958 u68 68),Z1843,Z1843⟩,⟨Z2695,(R Z6794 u68 68),Z2695,Z2695⟩,⟨Z3729,Z7427,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3784,(R Z7497 u83 83),(R u65 Z21 65)⟩,⟨(R u27 (R u20 Z919 20) 27),(R Z5234 u127 127),(R u27 (R u20 Z919 20) 27),(R u27 (R u20 Z919 20) 27)⟩,⟨(R u102 Z1900 102),(R Z6006 u68 68),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2761,(R (R Z6817 u68 68) u83 83),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4110 u56 56) u120 120),(R (R Z7627 u47 47) u83 83),(R u71 Z320 71)⟩,⟨Z1124,Z5528,Z1124,Z1124⟩,⟨Z2136,Z6272,Z2136,Z2136⟩,⟨(R u57 Z3030 57),(R Z6914 u47 47),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4510 u127 127),(R Z7791 u47 47),(R u76 Z576 76)⟩,⟨Z1499,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1499,Z1499⟩,⟨(R u62 Z2358 62),Z6508,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3318,(R Z7102 u83 83),Z3318,Z3318⟩⟩,⟨⟨Z705,(R (R Z4684 u56 56) u120 120),Z705,Z705⟩,⟨(R u98 Z1740 98),(R (R Z5813 u107 107) u127 127),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R Z2582 u58 58),(R Z6729 u68 68),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3569,(R Z7275 u47 47),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3837,(R Z7529 u28 28),(R u1 Z38 1)⟩,⟨(R (R u20 Z996 20) u28 28),Z5270,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u102 Z1966 102),Z6048,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u126 Z2816 126),(R (R Z6842 u28 28) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4242 u56 56) u120 120),(R Z7693 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R Z5571 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2209,(R Z6340 u47 47),Z2209,Z2209⟩,⟨Z3106,Z6957,Z3106,Z3106⟩⟩,⟨⟨Z609,Z4582,Z609,Z609⟩,⟨(R u27 Z1566 27),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6554 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3372,Z7163,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4724 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1770,(R Z5834 u127 127),Z1770,Z1770⟩,⟨Z2634,(R Z6752 u68 68),Z2634,Z2634⟩,⟨Z3619,(R Z7327 u83 83),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,(R Z7564 u47 47),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1073,Z5288,Z1073,Z1073⟩,⟨(R u71 Z2018 71),(R Z6118 u83 83),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2877 u127 127),(R (R Z6866 u47 47) u68 68),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4402,(R Z7727 u47 47),(R u1 Z389 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5608 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2280,(R Z6392 u47 47),Z2280,Z2280⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6996 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z644,(R Z4614 u107 107),Z644,Z644⟩,⟨(R (R Z1631 u28 28) u64 64),Z5772,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2487,Z6636,Z2487,Z2487⟩,⟨Z3425,Z7204,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z797 76),(R Z4990 u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1823,Z5858,Z1823,Z1823⟩,⟨Z2666,(R Z6775 u68 68),Z2666,Z2666⟩,⟨Z3691,(R Z7401 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4054,(R (R Z7592 u28 28) u83 83),(R Z269 u38 38)⟩,⟨Z1103,(R (R Z5307 u56 56) u120 120),Z1103,Z1103⟩,⟨(R u102 Z2069 102),Z6208,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u121 Z2958 121),Z6887,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z4458 u56 56) u120 120),(R Z7757 u28 28),(R u26 Z460 26)⟩,⟨Z1447,(R (R Z5640 u56 56) u120 120),Z1447,Z1447⟩,⟨Z2320,(R Z6434 u83 83),Z2320,Z2320⟩,⟨(R u126 Z3205 126),(R Z7050 u47 47),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z680,(R Z4648 u127 127),Z680,Z680⟩,⟨Z1654,(R Z5790 u107 107),Z1654,Z1654⟩,⟨(R u57 Z2509 57),Z6710,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3475,Z7241,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z856 65),Z5042,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1849,(R Z5966 u68 68),Z1849,Z1849⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6799 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3737,(R Z7448 u28 28),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,Z7470,(R u1 Z4 1)⟩,⟨(R u20 Z877 20),(R (R Z5051 u56 56) u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u98 Z1858 98),(R Z5976 u68 68),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2719,(R Z6804 u68 68),Z2719,Z2719⟩⟩,⟨⟨(R u102 Z289 102),Z4084,(R Z7600 u83 83),(R u102 Z289 102)⟩,⟨Z1108,(R Z5312 u127 127),Z1108,Z1108⟩,⟨(R u57 Z2086 57),Z6236,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2963 121),Z6892,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4478 u107 107),(R (R Z7763 u28 28) u47 47),(R u76 Z479 76)⟩,⟨(R (R Z1472 u25 25) u30 30),(R Z5649 u127 127),(R (R Z1472 u25 25) u30 30),(R (R Z1472 u25 25) u30 30)⟩,⟨Z2334,Z6452,Z2334,Z2334⟩,⟨(R u126 Z3210 126),Z7070,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z689,Z4660,Z689,Z689⟩,⟨(R u1 Z1672 1),(R Z5796 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2538 121),(R Z6716 u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3521,(R Z7248 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3805,Z7513,(R u65 Z26 65)⟩,⟨(R u20 Z971 20),(R (R Z5244 u56 56) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1914,(R Z6016 u68 68),Z1914,Z1914⟩,⟨Z2770,(R (R Z6829 u28 28) u68 68),Z2770,Z2770⟩⟩,⟨⟨(R u71 Z326 71),(R Z4120 u127 127),(R Z7633 u28 28),(R u71 Z326 71)⟩,⟨Z1129,(R (R Z5548 u56 56) u120 120),Z1129,Z1129⟩,⟨(R (R Z2160 u34 34) u58 58),Z6296,(R (R Z2160 u34 34) u58 58),(R (R Z2160 u34 34) u58 58)⟩,⟨(R u121 Z3046 121),(R Z6922 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z585 76),Z4559,Z7823,(R u76 Z585 76)⟩,⟨(R u126 Z1542 126),Z5689,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2380 126),Z6518,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3328,Z7123,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4700 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u102 (R u98 Z1750 98) 102),Z5819,(R u102 (R u98 Z1750 98) 102),(R u102 (R u98 Z1750 98) 102)⟩,⟨(R u98 Z2596 98),(R Z6737 u68 68),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3579,Z7285,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,Z7537,(R u65 Z67 65)⟩,⟨Z1049,(R Z5276 u127 127),Z1049,Z1049⟩,⟨(R u7 Z1981 7),Z6068,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2839,(R (R Z6847 u28 28) u68 68),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z342 7),Z4371,Z7701,(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R Z5580 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2244,Z6358,Z2244,Z2244⟩,⟨Z3117,(R (R Z6968 u47 47) u83 83),Z3117,Z3117⟩⟩,⟨⟨Z623,(R Z4592 u107 107),Z623,Z623⟩,⟨Z1582,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1582,Z1582⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6562 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3382,(R Z7170 u47 47),Z3382,Z3382⟩⟩,⟨⟨Z778,Z4924,Z778,Z778⟩,⟨Z1788,Z5841,Z1788,Z1788⟩,⟨Z2644,(R Z6759 u68 68),Z2644,Z2644⟩,⟨Z3647,(R Z7355 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3880,(R (R Z7575 u47 47) u83 83),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,Z5293,Z1079,Z1079⟩,⟨Z2024,(R Z6132 u28 28),Z2024,Z2024⟩,⟨(R u57 Z2945 57),(R (R Z6871 u47 47) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4412 u56 56) u120 120),(R Z7737 u28 28),(R u65 Z421 65)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5615,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2285,(R Z6406 u83 83),Z2285,Z2285⟩,⟨(R u62 Z3191 62),(R Z7006 u47 47),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z651,Z4627,Z651,Z651⟩,⟨Z1638,(R Z5778 u127 127),Z1638,Z1638⟩,⟨Z2495,Z6656,Z2495,Z2495⟩,⟨Z3446,(R Z7216 u83 83),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z803 76),(R Z5020 u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1828,(R (R Z5866 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u20 Z2675 20),(R (R Z6783 u28 28) u68 68),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3713,Z7409,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3764,(R Z7483 u47 47),(R u1 Z14 1)⟩,⟨Z909,(R Z5056 u127 127),Z909,Z909⟩,⟨Z1885,(R Z5986 u68 68),Z1885,Z1885⟩,⟨Z2731,(R (R Z6809 u68 68) u83 83),Z2731,Z2731⟩⟩,⟨⟨(R u102 Z293 102),Z4092,(R Z7614 u83 83),(R u102 Z293 102)⟩,⟨Z1114,Z5514,Z1114,Z1114⟩,⟨(R u57 Z2100 57),Z6248,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6897,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z493,Z4490,(R Z7768 u28 28),Z493⟩,⟨Z1484,(R Z5663 u107 107),Z1484,Z1484⟩,⟨Z2344,Z6472,Z2344,Z2344⟩,⟨(R (R Z3235 u47 47) u64 64),Z7088,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z696,Z4666,Z696,Z696⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5803 u107 107),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u121 Z2548 121),(R Z6720 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3534,(R Z7253 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3810,Z7520,(R u65 Z30 65)⟩,⟨(R u20 Z977 20),Z5251,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u102 (R u98 Z1955 98) 102),(R Z6028 u68 68),(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,⟨(R u62 Z2781 62),(R Z6834 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4219 u107 107),(R Z7647 u28 28),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u98 Z2167 98),(R Z6312 u28 28),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6929 u47 47),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4570,Z7828,(R u76 (R Z594 u68 68) 76)⟩,⟨(R u27 Z1554 27),(R (R Z5695 u56 56) u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6532,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3339,(R (R Z7134 u28 28) u47 47),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4710 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1754 98),(R (R Z5825 u56 56) u120 120),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2613,(R Z6743 u68 68),Z2613,Z2613⟩,⟨Z3594,Z7298,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3862,Z7550,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1056,(R Z5281 u107 107),Z1056,Z1056⟩,⟨(R u7 Z1993 7),Z6084,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2863,(R Z6852 u68 68),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z363 71),Z4383,Z7713,(R u71 Z363 71)⟩,⟨(R Z1206 u56 56),(R (R Z5584 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2250,(R Z6364 u28 28),Z2250,Z2250⟩,⟨Z3121,(R Z6979 u47 47),Z3121,Z3121⟩⟩,⟨⟨Z629,(R Z4600 u107 107),Z629,Z629⟩,⟨(R Z1603 u127 127),Z5764,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6586,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3388,(R Z7185 u47 47),Z3388,Z3388⟩⟩,⟨⟨(R Z783 u12 12),(R Z4970 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1797,Z5848,Z1797,Z1797⟩,⟨Z2656,(R Z6764 u68 68),Z2656,Z2656⟩,⟨Z3661,Z7378,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3884,(R Z7583 u83 83),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R Z5297 u127 127),Z1088,Z1088⟩,⟨(R Z2052 u38 38),Z6180,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2951 121),(R Z6876 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4431,(R Z7749 u28 28),(R u65 Z428 65)⟩,⟨(R u27 Z1358 27),(R (R Z5624 u107 107) u127 127),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2289 u107 107),(R Z6416 u83 83),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u126 Z3198 126),Z7020,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z657,Z4636,Z657,Z657⟩,⟨Z1643,(R (R Z5783 u56 56) u120 120),Z1643,Z1643⟩,⟨Z2501,(R Z6680 u47 47),Z2501,Z2501⟩,⟨Z3455,(R Z7223 u83 83),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z817 1),(R Z5027 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1838,(R Z5871 u127 127),Z1838,Z1838⟩,⟨(R u20 Z2682 20),(R (R Z6790 u47 47) u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3719,(R Z7418 u83 83),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,(R Z7492 u83 83),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5229,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1895 u38 38),(R Z5996 u68 68),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2744,(R (R Z6814 u68 68) u83 83),Z2744,Z2744⟩⟩,⟨⟨(R u7 Z317 7),Z4102,(R (R Z7624 u47 47) u83 83),(R u7 Z317 7)⟩,⟨Z1119,(R (R Z5518 u56 56) u120 120),Z1119,Z1119⟩,⟨(R u121 Z2126 121),Z6260,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),Z6901,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4502 u56 56) u120 120),Z7780,(R (R Z545 u91 91) u107 107)⟩,⟨Z1496,(R (R Z5669 u56 56) u120 120),Z1496,Z1496⟩,⟨Z2348,(R Z6496 u28 28),Z2348,Z2348⟩,⟨(R u126 Z3306 126),(R Z7096 u83 83),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z702,Z4680,Z702,Z702⟩,⟨(R u65 Z1703 65),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2561,(R Z6726 u68 68),Z2561,Z2561⟩,⟨Z3564,Z7263,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R Z7526 u28 28),(R u65 Z34 65)⟩,⟨(R u20 Z986 20),(R Z5257 u127 127),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u102 (R u98 Z1961 98) 102),Z6040,(R u102 (R u98 Z1961 98) 102),(R u102 (R u98 Z1961 98) 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6838 u68 68),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨Z334,Z4234,(R Z7690 u28 28),Z334⟩,⟨(R u7 Z1146 7),(R Z5565 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2185,Z6328,Z2185,Z2185⟩,⟨Z3103,Z6939,Z3103,Z3103⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z4578 u56 56) u120 120),(R Z7843 u47 47),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u27 Z1560 27),(R (R Z5702 u56 56) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z6548 u28 28),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3353,(R Z7155 u47 47),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z746 71),(R Z4720 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1762 98),(R Z5831 u127 127),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2625,(R Z6749 u68 68),Z2625,Z2625⟩,⟨Z3614,(R Z7320 u83 83),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,Z7559,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1067,Z5285,Z1067,Z1067⟩,⟨(R u71 Z2012 71),Z6106,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2874 u120 120),(R Z6863 u68 68),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z370 71),Z4391,Z7723,(R u71 Z370 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5589 u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2259,Z6384,Z2259,Z2259⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6989 u47 47),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z637,(R (R (R Z4610 u56 56) u107 107) u120 120),Z637,Z637⟩,⟨Z1614,Z5768,Z1614,Z1614⟩,⟨Z2484,Z6600,Z2484,Z2484⟩,⟨Z3415,(R Z7199 u47 47),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z791 76),(R Z4978 u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1816 u107 107),(R (R Z5854 u56 56) u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2663 u83 83),(R Z6772 u68 68),(R Z2663 u83 83),(R Z2663 u83 83)⟩,⟨Z3670,(R Z7392 u47 47),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z247,Z3927,(R (R Z7588 u28 28) u83 83),Z247⟩,⟨(R Z1098 u30 30),Z5301,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u102 Z2057 102),(R Z6196 u28 28),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u121 Z2955 121),Z6884,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z440,Z4443,(R Z7753 u28 28),Z440⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R Z5635 u56 56) u120 120),(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,⟨(R Z2316 u47 47),(R Z6428 u83 83),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u126 Z3202 126),(R Z7031 u47 47),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z677 u30 30),Z4644,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1650,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1650,Z1650⟩,⟨Z2505,Z6694,Z2505,Z2505⟩,⟨Z3470,Z7231,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5033 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1845 98),(R Z5960 u68 68),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2700,(R Z6795 u68 68),Z2700,Z2700⟩,⟨Z3732,Z7437,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R Z7499 u83 83),(R u65 Z22 65)⟩,⟨(R u27 (R u20 Z922 20) 27),Z5237,(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨(R u102 Z1902 102),(R Z6008 u68 68),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2764,(R Z6818 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4111 u56 56) u120 120),(R Z7628 u83 83),(R u71 Z321 71)⟩,⟨Z1125,(R (R Z5529 u56 56) u120 120),Z1125,Z1125⟩,⟨Z2143,Z6276,Z2143,Z2143⟩,⟨(R u57 (R u27 Z3031 27) 57),Z6918,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4554 u107 107),Z7792,(R u76 Z578 76)⟩,⟨(R u126 Z1530 126),(R Z5678 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2360 62),Z6510,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3319,(R (R Z7104 u47 47) u83 83),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z707 7),(R Z4690 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1741 98),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R (R Z2584 u34 34) u58 58),(R Z6731 u68 68),(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,⟨Z3570,Z7276,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3839,(R Z7530 u28 28),(R u1 Z40 1)⟩,⟨Z1023,Z5271,Z1023,Z1023⟩,⟨(R u102 (R u98 Z1968 98) 102),(R Z6052 u83 83),(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z6843 u28 28) u68 68),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4243 u56 56) u120 120),(R (R Z7694 u28 28) u47 47),(R u7 Z338 7)⟩,⟨(R u71 Z1163 71),(R (R Z5574 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2210 u47 47),Z6348,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3107,(R Z6960 u83 83),Z3107,Z3107⟩⟩,⟨⟨Z615,(R Z4586 u127 127),Z615,Z615⟩,⟨Z1569,(R Z5753 u107 107),Z1569,Z1569⟩,⟨(R Z2449 u107 107),(R Z6555 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3373,(R Z7164 u47 47),Z3373,Z3373⟩⟩,⟨⟨Z754,(R (R (R Z4726 u56 56) u120 120) u127 127),Z754,Z754⟩,⟨Z1771,(R (R Z5835 u56 56) u120 120),Z1771,Z1771⟩,⟨Z2635,(R Z6753 u68 68),Z2635,Z2635⟩,⟨Z3620,(R (R Z7329 u47 47) u83 83),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3876,Z7566,(R u20 Z157 20)⟩,⟨Z1074,(R (R Z5289 u56 56) u120 120),Z1074,Z1074⟩,⟨(R u71 Z2019 71),(R Z6120 u83 83),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2938 57),(R Z6867 u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4404,Z7728,(R u1 Z392 1)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5610,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u76 Z2281 76),Z6394,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6997 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z646,(R (R Z4618 u107 107) u127 127),Z646,Z646⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5774,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2488,Z6638,Z2488,Z2488⟩,⟨Z3427,(R Z7205 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z798,(R (R Z4999 u56 56) u120 120),Z798,Z798⟩,⟨Z1824,(R Z5859 u127 127),Z1824,Z1824⟩,⟨Z2668,(R Z6777 u68 68),Z2668,Z2668⟩,⟨Z3696,Z7404,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4071,(R (R Z7593 u28 28) u83 83),(R Z270 u38 38)⟩,⟨Z1104,Z5308,Z1104,Z1104⟩,⟨(R u102 Z2071 102),Z6212,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z2959 121),(R Z6888 u83 83),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4459 u56 56) u120 120),(R Z7759 u28 28),(R Z462 u12 12)⟩,⟨Z1461,(R Z5642 u127 127),Z1461,Z1461⟩,⟨(R Z2321 u47 47),(R Z6436 u83 83),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u126 Z3206 126),(R Z7055 u83 83),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z681,Z4650,Z681,Z681⟩,⟨Z1655,(R Z5792 u107 107),Z1655,Z1655⟩,⟨(R u57 Z2512 57),Z6712,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3509,Z7243,Z3509,Z3509⟩⟩,⟨⟨(R Z859 u83 83),(R (R Z5044 u56 56) u120 120),(R Z859 u83 83),(R Z859 u83 83)⟩,⟨Z1850,(R Z5968 u68 68),Z1850,Z1850⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6800 u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3739,(R (R Z7450 u28 28) u47 47),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R Z7471 u47 47),(R u1 Z5 1)⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z5053 u127 127),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1861,(R (R Z5978 u68 68) u83 83),Z1861,Z1861⟩,⟨Z2722,(R (R Z6806 u68 68) u83 83),Z2722,Z2722⟩⟩,⟨⟨Z290,(R Z4086 u107 107),(R (R Z7602 u47 47) u83 83),Z290⟩,⟨Z1109,Z5509,Z1109,Z1109⟩,⟨(R u57 Z2089 57),Z6238,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2964 121),Z6894,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4482,(R Z7764 u28 28),(R u76 Z481 76)⟩,⟨Z1475,(R (R Z5650 u56 56) u120 120),Z1475,Z1475⟩,⟨Z2336,(R Z6456 u28 28),Z2336,Z2336⟩,⟨(R (R Z3232 u47 47) u64 64),Z7073,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z692,(R (R Z4662 u56 56) u120 120),Z692,Z692⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u121 Z2542 121),(R Z6717 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3522,(R Z7250 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3806,Z7515,(R u65 Z27 65)⟩,⟨(R u20 Z973 20),(R Z5246 u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1923,(R (R Z6020 u47 47) u68 68),Z1923,Z1923⟩,⟨Z2771,(R Z6830 u68 68),Z2771,Z2771⟩⟩,⟨⟨(R u71 Z327 71),Z4199,Z7636,(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R Z5550 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2161 u34 34) u58 58),(R Z6300 u83 83),(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6923,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u76 Z588 76),Z4562,(R Z7824 u47 47),(R u76 Z588 76)⟩,⟨(R u126 Z1546 126),(R (R Z5690 u56 56) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6524 u47 47),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3331,Z7126,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z722 7),Z4704,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 (R u98 Z1751 98) 102),(R (R Z5820 u56 56) u120 120),(R u102 (R u98 Z1751 98) 102),(R u102 (R u98 Z1751 98) 102)⟩,⟨(R u98 Z2598 98),(R (R Z6738 u28 28) u68 68),(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3589,(R Z7287 u47 47),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3859,Z7547,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1051,(R Z5277 u107 107),Z1051,Z1051⟩,⟨(R u7 Z1984 7),Z6074,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2848 u56 56),(R Z6849 u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z343 7),Z4372,(R Z7702 u47 47),(R u7 Z343 7)⟩,⟨Z1182,(R (R Z5581 u56 56) u120 120),Z1182,Z1182⟩,⟨Z2245,Z6359,Z2245,Z2245⟩,⟨Z3118,(R Z6969 u83 83),Z3118,Z3118⟩⟩,⟨⟨Z625,(R Z4594 u107 107),Z625,Z625⟩,⟨(R Z1600 u91 91),(R Z5759 u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2454,Z6576,Z2454,Z2454⟩,⟨Z3384,Z7173,Z3384,Z3384⟩⟩,⟨⟨(R Z779 u12 12),Z4933,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1789,(R Z5842 u127 127),Z1789,Z1789⟩,⟨Z2645,(R Z6760 u68 68),Z2645,Z2645⟩,⟨Z3651,(R Z7357 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3881,(R (R Z7578 u28 28) u83 83),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,Z5294,Z1082,Z1082⟩,⟨Z2030,Z6168,Z2030,Z2030⟩,⟨(R (R u57 (R Z2948 u25 25) 57) u58 58),(R Z6872 u68 68),(R (R u57 (R Z2948 u25 25) 57) u58 58),(R (R u57 (R Z2948 u25 25) 57) u58 58)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4420 u127 127),(R (R Z7738 u28 28) u47 47),(R u65 Z422 65)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z5616 u127 127),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R u76 Z2286 76),(R Z6408 u83 83),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7017,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z652,Z4628,Z652,Z652⟩,⟨Z1639,Z5779,Z1639,Z1639⟩,⟨Z2497,(R Z6664 u47 47),Z2497,Z2497⟩,⟨Z3451,(R (R Z7217 u28 28) u83 83),Z3451,Z3451⟩⟩,⟨⟨Z808,(R Z5021 u107 107),Z808,Z808⟩,⟨Z1835,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1835,Z1835⟩,⟨(R u20 Z2676 20),(R Z6786 u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3715,(R Z7412 u83 83),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3775,(R Z7489 u83 83),(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5222,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1888,(R Z5988 u68 68),Z1888,Z1888⟩,⟨Z2735,(R (R Z6811 u68 68) u83 83),Z2735,Z2735⟩⟩,⟨⟨Z294,Z4094,(R (R Z7615 u47 47) u83 83),Z294⟩,⟨Z1115,Z5515,Z1115,Z1115⟩,⟨(R u121 Z2115 121),Z6252,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,(R Z6898 u47 47),Z3018,Z3018⟩⟩,⟨⟨(R u27 Z509 27),Z4494,Z7777,(R u27 Z509 27)⟩,⟨Z1487,Z5665,Z1487,Z1487⟩,⟨Z2345,Z6476,Z2345,Z2345⟩,⟨(R Z3237 u47 47),Z7090,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z699,(R Z4670 u127 127),Z699,Z699⟩,⟨(R u65 Z1698 65),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2550 121),(R (R Z6721 u28 28) u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3545,(R (R Z7254 u28 28) u47 47),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,Z7521,(R u65 Z31 65)⟩,⟨(R u20 Z980 20),Z5254,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u102 (R u98 Z1956 98) 102),Z6030,(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,⟨(R u62 Z2790 62),(R Z6835 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4223,(R Z7650 u28 28),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z5561,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u98 Z2171 98),Z6316,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6934,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),Z4574,(R Z7830 u47 47),(R u76 Z595 76)⟩,⟨Z1555,Z5696,Z1555,Z1555⟩,⟨(R u126 Z2390 126),(R Z6534 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3341,(R Z7142 u47 47),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4711 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 (R u98 Z1755 98) 102),(R Z5827 u127 127),(R u102 (R u98 Z1755 98) 102),(R u102 (R u98 Z1755 98) 102)⟩,⟨Z2619,(R Z6744 u68 68),Z2619,Z2619⟩,⟨Z3595,Z7300,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3863,Z7555,Z88⟩,⟨Z1058,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1058,Z1058⟩,⟨(R u7 Z1996 7),Z6086,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2864,(R (R Z6853 u47 47) u68 68),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z364 71),(R Z4386 u107 107),Z7714,(R u71 Z364 71)⟩,⟨Z1210,(R (R (R Z5585 u56 56) u120 120) u127 127),Z1210,Z1210⟩,⟨Z2253,Z6368,Z2253,Z2253⟩,⟨Z3123,(R Z6982 u28 28),Z3123,Z3123⟩⟩,⟨⟨Z631,(R Z4602 u107 107),Z631,Z631⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5765 u56 56) u120 120),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6588,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3390,(R Z7189 u83 83),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z785 76),Z4973,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1813 u107 107),(R Z5849 u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2660,(R Z6765 u68 68),Z2660,Z2660⟩,⟨Z3663,Z7379,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3885,(R Z7584 u83 83),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1092,Z5298,Z1092,Z1092⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6184 u83 83),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2952 121),(R (R Z6878 u47 47) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4434 u107 107),(R Z7750 u28 28),(R u65 Z430 65)⟩,⟨(R u27 Z1360 27),(R (R Z5629 u56 56) u120 120),(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨Z2295,(R Z6422 u83 83),Z2295,Z2295⟩,⟨(R u126 Z3199 126),(R Z7024 u47 47),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z663,(R (R Z4639 u56 56) u120 120),Z663,Z663⟩,⟨Z1644,Z5784,Z1644,Z1644⟩,⟨Z2502,Z6682,Z2502,Z2502⟩,⟨Z3456,(R (R Z7224 u47 47) u83 83),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5028 u107 107) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1839 u34 34),(R (R (R Z5872 u56 56) u120 120) u127 127),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u20 Z2686 20),(R Z6791 u68 68),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3722,(R Z7421 u83 83),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3782,(R Z7494 u83 83),(R u65 Z19 65)⟩,⟨(R Z915 u90 90),Z5231,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1897,(R Z6002 u68 68),Z1897,Z1897⟩,⟨Z2745,(R (R (R Z6815 u47 47) u68 68) u83 83),Z2745,Z2745⟩⟩,⟨⟨(R u71 Z318 71),Z4108,(R Z7625 u83 83),(R u71 Z318 71)⟩,⟨Z1121,Z5519,Z1121,Z1121⟩,⟨(R u121 Z2128 121),Z6266,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z6910,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4504 u56 56) u120 120),Z7787,(R u76 Z573 76)⟩,⟨Z1497,Z5670,Z1497,Z1497⟩,⟨(R u62 Z2351 62),Z6500,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7097 u28 28) u83 83),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z703,(R (R Z4681 u56 56) u120 120),Z703,Z703⟩,⟨(R u65 Z1704 65),(R (R Z5810 u107 107) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2564,(R Z6727 u68 68),Z2564,Z2564⟩,⟨Z3566,Z7273,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,(R Z7527 u28 28),(R u1 Z36 1)⟩,⟨(R u20 Z989 20),(R Z5268 u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u102 (R u98 Z1962 98) 102),Z6044,(R u102 (R u98 Z1962 98) 102),(R u102 (R u98 Z1962 98) 102)⟩,⟨(R u126 Z2807 126),(R (R Z6839 u28 28) u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4236,(R Z7691 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z5568,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,Z6332,Z2198,Z2198⟩,⟨Z3104,Z6950,Z3104,Z3104⟩⟩,⟨⟨Z599,(R (R Z4579 u56 56) u120 120),Z7844,Z599⟩,⟨(R u27 Z1564 27),(R Z5704 u127 127),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2429,(R Z6550 u28 28),Z2429,Z2429⟩,⟨Z3355,Z7156,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4722 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R (R Z5832 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2629,(R Z6750 u68 68),Z2629,Z2629⟩,⟨Z3615,(R (R Z7322 u28 28) u83 83),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3873,(R Z7561 u47 47),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,Z5286,Z1070,Z1070⟩,⟨(R u71 Z2013 71),Z6108,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z6864 u68 68),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R Z386 u68 68),Z4392,(R Z7724 u47 47),(R Z386 u68 68)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5595 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2266 u12 12),Z6386,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6990,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z638,(R (R (R Z4611 u56 56) u107 107) u120 120),Z638,Z638⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5770,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2485,Z6632,Z2485,Z2485⟩,⟨Z3422,(R Z7202 u83 83),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z795 76),Z4987,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1817 u107 107),(R Z5856 u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2664 u83 83),(R Z6773 u68 68),(R Z2664 u83 83),(R Z2664 u83 83)⟩,⟨Z3689,(R Z7398 u83 83),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z261,(R Z3939 u107 107),(R (R Z7590 u28 28) u83 83),Z261⟩,⟨(R Z1101 u30 30),(R Z5302 u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u102 Z2058 102),Z6200,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z2956 121),Z6885,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u26 Z450 26),Z4450,(R Z7754 u28 28),(R u26 Z450 26)⟩,⟨(R u76 Z1439 76),(R Z5637 u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2318 u47 47),(R Z6430 u83 83),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u126 Z3203 126),(R Z7035 u47 47),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4646 u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1651,(R Z5788 u127 127),Z1651,Z1651⟩,⟨Z2506,(R Z6702 u47 47),Z2506,Z2506⟩,⟨Z3471,(R Z7238 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z847 65),Z5036,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1846 98),(R Z5962 u68 68),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2706,(R (R Z6796 u28 28) u68 68),Z2706,Z2706⟩,⟨Z3733,Z7442,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3792,Z7501,(R u65 Z23 65)⟩,⟨(R u27 (R u20 Z926 20) 27),Z5240,(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨(R u102 Z1903 102),(R Z6010 u68 68),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2766,(R (R Z6819 u28 28) u68 68),Z2766,Z2766⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4112 u56 56) u120 120),(R Z7629 u83 83),(R u71 Z322 71)⟩,⟨Z1126,(R Z5531 u127 127),Z1126,Z1126⟩,⟨Z2149,(R Z6284 u47 47),Z2149,Z2149⟩,⟨(R u57 Z3032 57),(R Z6919 u83 83),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4555 u107 107),(R Z7794 u47 47),(R u76 Z579 76)⟩,⟨(R u126 Z1535 126),Z5683,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2364 62),Z6512,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3321,(R Z7105 u83 83),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z710 7),Z4696,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u102 (R u98 Z1743 98) 102),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R u102 (R u98 Z1743 98) 102),(R u102 (R u98 Z1743 98) 102)⟩,⟨(R (R Z2585 u34 34) u58 58),(R Z6733 u68 68),(R (R Z2585 u34 34) u58 58),(R (R Z2585 u34 34) u58 58)⟩,⟨Z3572,Z7278,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3840,Z7532,(R u1 Z41 1)⟩,⟨Z1032,Z5273,Z1032,Z1032⟩,⟨(R u102 (R u98 Z1969 98) 102),Z6056,(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,⟨Z2825,(R (R Z6844 u28 28) u68 68),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4244 u56 56) u120 120),(R Z7695 u28 28),(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),(R Z5576 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2212 u47 47),(R Z6350 u83 83),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3114,(R (R Z6961 u28 28) u83 83),Z3114,Z3114⟩⟩,⟨⟨Z618,(R Z4587 u127 127),Z618,Z618⟩,⟨(R u27 Z1571 27),(R Z5754 u107 107),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6556 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3375,Z7165,Z3375,Z3375⟩⟩,⟨⟨Z758,(R (R (R Z4727 u56 56) u120 120) u127 127),Z758,Z758⟩,⟨Z1773,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1773,Z1773⟩,⟨Z2637,(R (R Z6754 u28 28) u68 68),Z2637,Z2637⟩,⟨Z3642,Z7332,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3877,(R Z7567 u83 83),(R u20 Z160 20)⟩,⟨Z1075,Z5290,Z1075,Z1075⟩,⟨(R u71 Z2021 71),Z6124,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2939 57),(R Z6868 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4408,(R Z7734 u28 28),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z5611,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2282,Z6395,Z2282,Z2282⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6998 u28 28) u47 47),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z647,(R (R Z4619 u107 107) u127 127),Z647,Z647⟩,⟨Z1633,Z5775,Z1633,Z1633⟩,⟨Z2489,(R Z6644 u47 47),Z2489,Z2489⟩,⟨Z3441,Z7208,Z3441,Z3441⟩⟩,⟨⟨Z799,(R Z5012 u107 107),Z799,Z799⟩,⟨Z1825,(R (R Z5860 u56 56) u120 120),Z1825,Z1825⟩,⟨Z2669,(R Z6779 u68 68),Z2669,Z2669⟩,⟨Z3707,Z7406,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4074,(R (R (R Z7594 u28 28) u47 47) u83 83),(R Z272 u38 38)⟩,⟨Z1105,(R Z5309 u127 127),Z1105,Z1105⟩,⟨Z2074,(R Z6224 u47 47),Z2074,Z2074⟩,⟨(R u121 Z2960 121),Z6889,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4460 u56 56) u120 120),(R (R Z7760 u28 28) u47 47),(R u76 Z467 76)⟩,⟨(R (R Z1469 u25 25) u30 30),(R (R Z5644 u56 56) u120 120),(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨Z2325,(R (R Z6440 u47 47) u83 83),Z2325,Z2325⟩,⟨(R u126 Z3207 126),Z7056,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z683,Z4652,Z683,Z683⟩,⟨Z1656,(R (R (R Z5793 u56 56) u107 107) u120 120),Z1656,Z1656⟩,⟨(R u57 Z2516 57),(R Z6713 u68 68),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3512,Z7244,Z3512,Z3512⟩⟩,⟨⟨Z864,(R Z5046 u127 127),Z864,Z864⟩,⟨Z1852,(R Z5970 u68 68),Z1852,Z1852⟩,⟨(R Z2716 u84 84),(R Z6801 u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3741,(R Z7451 u28 28),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,Z7472,(R u1 Z7 1)⟩,⟨(R u26 Z882 26),(R (R Z5054 u56 56) u120 120),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1869 u68 68),(R (R Z5980 u68 68) u83 83),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2723,(R (R Z6807 u68 68) u83 83),Z2723,Z2723⟩⟩,⟨⟨(R u102 Z291 102),(R Z4087 u107 107),(R Z7603 u83 83),(R u102 Z291 102)⟩,⟨Z1110,Z5511,Z1110,Z1110⟩,⟨(R u57 Z2091 57),Z6240,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6895,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z484,Z4483,(R Z7765 u28 28),Z484⟩,⟨Z1476,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1476,Z1476⟩,⟨Z2339,Z6460,Z2339,Z2339⟩,⟨(R Z3233 u64 64),(R Z7079 u47 47),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z693,(R (R Z4663 u56 56) u120 120),Z693,Z693⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5800 u107 107),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u121 Z2544 121),(R (R Z6718 u68 68) u83 83),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3524,(R Z7251 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3808,Z7517,(R u65 Z28 65)⟩,⟨(R u20 Z974 20),Z5248,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u102 (R u98 Z1951 98) 102),(R Z6022 u68 68),(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,⟨Z2772,(R Z6832 u68 68),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z328 71),Z4203,(R Z7643 u28 28),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R Z5553 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2162 u34 34) u58 58),Z6304,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨Z3071,Z6925,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z591 76),Z4564,Z7825,(R u76 Z591 76)⟩,⟨(R Z1547 u90 90),Z5691,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u126 Z2384 126),Z6526,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3333,(R Z7130 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z733 71),(R Z4706 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1752 98),Z5821,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u98 Z2602 98),(R Z6739 u68 68),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3591,(R Z7294 u83 83),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,Z7548,(R u65 Z69 65)⟩,⟨Z1053,(R Z5278 u107 107),Z1053,Z1053⟩,⟨(R u7 Z1987 7),Z6076,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2850 u56 56),(R Z6850 u68 68),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z344 7),Z4374,Z7703,(R u7 Z344 7)⟩,⟨(R u20 Z1187 20),Z5582,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2247,Z6360,Z2247,Z2247⟩,⟨Z3119,(R Z6972 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z626,(R Z4596 u107 107),Z626,Z626⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5760 u107 107) u127 127),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2472,Z6580,Z2472,Z2472⟩,⟨Z3385,(R Z7178 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4934 u56 56) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1790,(R (R Z5844 u56 56) u120 120),Z1790,Z1790⟩,⟨Z2647,(R (R Z6761 u47 47) u68 68),Z2647,Z2647⟩,⟨Z3653,(R (R Z7359 u28 28) u47 47),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3882,(R Z7579 u83 83),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1083,(R (R Z5295 u56 56) u120 120),Z1083,Z1083⟩,⟨Z2035,Z6172,Z2035,Z2035⟩,⟨(R u121 Z2949 121),(R Z6874 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4422,(R Z7739 u28 28),(R u65 Z424 65)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z5618 u107 107),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u76 Z2287 76),(R (R Z6410 u28 28) u83 83),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3195 126),Z7018,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z653,Z4630,Z653,Z653⟩,⟨Z1640,(R (R Z5780 u56 56) u120 120),Z1640,Z1640⟩,⟨Z2498,Z6672,Z2498,Z2498⟩,⟨Z3452,(R Z7220 u83 83),Z3452,Z3452⟩⟩,⟨⟨Z811,(R Z5023 u107 107),Z811,Z811⟩,⟨Z1836,(R (R Z5869 u56 56) u120 120),Z1836,Z1836⟩,⟨Z2680,(R Z6788 u68 68),Z2680,Z2680⟩,⟨Z3716,(R (R Z7413 u28 28) u83 83),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3776,(R Z7490 u83 83),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5225,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1893 u38 38),(R (R Z5990 u28 28) u68 68),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2740,(R (R Z6812 u68 68) u83 83),Z2740,Z2740⟩⟩,⟨⟨(R u7 Z304 7),Z4096,(R Z7616 u83 83),(R u7 Z304 7)⟩,⟨Z1116,Z5516,Z1116,Z1116⟩,⟨(R u121 Z2117 121),(R Z6254 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),Z6899,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u27 Z512 27),Z4498,Z7778,(R u27 Z512 27)⟩,⟨Z1490,Z5666,Z1490,Z1490⟩,⟨Z2346,(R Z6484 u47 47),Z2346,Z2346⟩,⟨(R u126 Z3302 126),(R Z7092 u47 47),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z700,(R Z4671 u127 127),Z700,Z700⟩,⟨(R u65 Z1700 65),(R Z5805 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2551 121),(R Z6724 u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3550,(R Z7255 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,(R Z7522 u28 28),(R u65 Z32 65)⟩,⟨(R u20 Z982 20),(R (R Z5255 u56 56) u120 120),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u102 (R u98 Z1957 98) 102),Z6032,(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨(R (R Z2795 u38 38) u56 56),(R (R Z6836 u47 47) u68 68),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨(R u71 Z332 71),Z4226,Z7668,(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z5562,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u98 Z2173 98),Z6322,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6936 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4576,Z7832,(R u76 (R Z596 u68 68) 76)⟩,⟨Z1557,(R (R Z5699 u56 56) u120 120),Z1557,Z1557⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6536 u28 28),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3351,Z7153,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4712 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 (R u98 Z1756 98) 102),Z5828,(R u102 (R u98 Z1756 98) 102),(R u102 (R u98 Z1756 98) 102)⟩,⟨Z2620,(R (R Z6745 u47 47) u68 68),Z2620,Z2620⟩,⟨Z3596,Z7308,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3864,Z7557,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1060,(R Z5283 u107 107),Z1060,Z1060⟩,⟨(R u71 Z2007 71),(R Z6092 u47 47),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z6854 u68 68),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4387 u107 107),(R Z7715 u47 47),(R u71 Z368 71)⟩,⟨Z1222,(R Z5586 u127 127),Z1222,Z1222⟩,⟨Z2254,Z6376,Z2254,Z2254⟩,⟨Z3124,Z6983,Z3124,Z3124⟩⟩,⟨⟨Z632,(R Z4607 u107 107),Z632,Z632⟩,⟨(R (R Z1605 u91 91) u127 127),Z5766,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2481,(R Z6592 u47 47),Z2481,Z2481⟩,⟨Z3412,Z7195,Z3412,Z3412⟩⟩,⟨⟨Z787,Z4975,Z787,Z787⟩,⟨Z1814,(R (R Z5850 u56 56) u120 120),Z1814,Z1814⟩,⟨(R Z2661 u83 83),(R Z6767 u68 68),(R Z2661 u83 83),(R Z2661 u83 83)⟩,⟨Z3665,(R Z7380 u47 47),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3886,(R Z7586 u83 83),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1095,Z5299,Z1095,Z1095⟩,⟨(R (R Z2054 u38 38) u56 56),Z6188,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u121 Z2953 121),(R Z6879 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4439,(R (R Z7751 u28 28) u47 47),(R u65 Z431 65)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),(R Z5631 u127 127),(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,⟨Z2304,(R Z6424 u83 83),Z2304,Z2304⟩,⟨(R u126 Z3200 126),Z7027,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4640 u56 56) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1646,(R Z5785 u127 127),Z1646,Z1646⟩,⟨Z2503,Z6688,Z2503,Z2503⟩,⟨Z3458,(R Z7225 u83 83),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z827 1),Z5029,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1841 u34 34),(R Z5956 u68 68),(R Z1841 u34 34),(R Z1841 u34 34)⟩,⟨Z2694,(R (R Z6793 u68 68) u83 83),Z2694,Z2694⟩,⟨Z3725,(R Z7424 u28 28),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3783,(R Z7496 u83 83),(R u65 Z20 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5232 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1899 102),(R Z6004 u68 68),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2758,(R (R Z6816 u68 68) u83 83),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4109 u56 56) u120 120),(R Z7626 u83 83),(R u71 Z319 71)⟩,⟨Z1123,Z5524,Z1123,Z1123⟩,⟨(R Z2131 u107 107),Z6268,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3029 57),Z6912,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u76 Z575 76),Z4506,(R Z7788 u47 47),(R u76 Z575 76)⟩,⟨Z1498,(R Z5674 u107 107),Z1498,Z1498⟩,⟨(R u62 Z2354 62),Z6506,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3317,(R Z7100 u83 83),Z3317,Z3317⟩⟩,⟨⟨Z704,(R (R Z4683 u56 56) u120 120),Z704,Z704⟩,⟨(R u102 (R u98 Z1739 98) 102),(R Z5812 u107 107),(R u102 (R u98 Z1739 98) 102),(R u102 (R u98 Z1739 98) 102)⟩,⟨(R (R Z2581 u34 34) u58 58),(R (R Z6728 u47 47) u68 68),(R (R Z2581 u34 34) u58 58),(R (R Z2581 u34 34) u58 58)⟩,⟨Z3568,Z7274,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3835,(R (R Z7528 u28 28) u47 47),(R u1 Z37 1)⟩,⟨(R (R u20 Z992 20) u28 28),Z5269,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u102 (R u98 Z1963 98) 102),Z6046,(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z6841 u28 28) u68 68),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4240,(R Z7692 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R (R Z5569 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2204,Z6334,Z2204,Z2204⟩,⟨Z3105,Z6952,Z3105,Z3105⟩⟩,⟨⟨Z606,(R (R Z4580 u56 56) u120 120),(R Z7849 u47 47),Z606⟩,⟨(R u27 Z1565 27),(R (R Z5705 u56 56) u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2431,(R Z6552 u28 28),Z2431,Z2431⟩,⟨Z3359,(R Z7160 u47 47),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4723 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1767,Z5833,Z1767,Z1767⟩,⟨Z2632,(R (R Z6751 u68 68) u83 83),Z2632,Z2632⟩,⟨Z3616,(R Z7325 u83 83),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3874,Z7562,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,Z5287,Z1072,Z1072⟩,⟨(R u71 Z2016 71),Z6114,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6865 u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z387,Z4399,Z7725,Z387⟩,⟨(R Z1232 u120 120),(R Z5597 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2267 u12 12),(R Z6390 u47 47),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6994 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z641,(R (R (R Z4612 u56 56) u107 107) u120 120),Z641,Z641⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5771 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2486,Z6634,Z2486,Z2486⟩,⟨Z3424,Z7203,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z4988 u56 56) u120 120),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1818,(R (R Z5857 u56 56) u120 120),Z1818,Z1818⟩,⟨(R Z2665 u83 83),(R Z6774 u68 68),(R Z2665 u83 83),(R Z2665 u83 83)⟩,⟨Z3690,Z7400,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z268,Z3947,(R (R Z7591 u28 28) u83 83),Z268⟩,⟨(R Z1102 u30 30),(R (R Z5304 u56 56) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u102 Z2067 102),Z6206,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z2957 121),Z6886,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u26 Z459 26),Z4452,(R (R Z7756 u28 28) u47 47),(R u26 Z459 26)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5638,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2319 u47 47),(R Z6432 u83 83),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u126 Z3204 126),Z7037,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z679,(R Z4647 u127 127),Z679,Z679⟩,⟨Z1652,(R Z5789 u107 107),Z1652,Z1652⟩,⟨Z2507,(R Z6708 u47 47),Z2507,Z2507⟩,⟨Z3472,Z7239,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5039 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1847 98),(R Z5964 u68 68),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2713 u120 120),(R Z6797 u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3735,(R Z7446 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3801,Z7503,(R u65 Z24 65)⟩,⟨(R u27 Z928 27),Z5241,(R u27 Z928 27),(R u27 Z928 27)⟩,⟨(R u102 Z1905 102),(R Z6012 u68 68),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2767,(R Z6820 u68 68),Z2767,Z2767⟩⟩,⟨⟨(R u71 Z324 71),Z4114,(R (R Z7630 u47 47) u83 83),(R u71 Z324 71)⟩,⟨Z1127,Z5545,Z1127,Z1127⟩,⟨(R (R Z2157 u34 34) u58 58),Z6292,(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z6920,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u76 Z582 76),(R Z4556 u107 107),Z7819,(R u76 Z582 76)⟩,⟨(R u126 Z1536 126),(R (R Z5684 u56 56) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2367 62),Z6514,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3326,(R Z7106 u83 83),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4698 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u102 (R u98 Z1744 98) 102),(R (R Z5816 u107 107) u127 127),(R u102 (R u98 Z1744 98) 102),(R u102 (R u98 Z1744 98) 102)⟩,⟨(R (R Z2586 u34 34) u58 58),(R Z6734 u68 68),(R (R Z2586 u34 34) u58 58),(R (R Z2586 u34 34) u58 58)⟩,⟨Z3574,Z7283,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3841,Z7534,(R u1 Z43 1)⟩,⟨Z1044,(R (R Z5274 u56 56) u120 120),Z1044,Z1044⟩,⟨(R u102 Z1974 102),Z6060,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2836,(R (R (R Z6845 u28 28) u47 47) u68 68),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z340 7),(R Z4251 u127 127),(R Z7696 u28 28),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),Z5577,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2242,(R Z6352 u83 83),Z2242,Z2242⟩,⟨Z3115,(R Z6964 u83 83),Z3115,Z3115⟩⟩,⟨⟨Z620,(R Z4590 u107 107),Z620,Z620⟩,⟨(R u27 Z1572 27),(R Z5755 u107 107),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2451 u127 127),(R (R Z6558 u28 28) u47 47),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3376,(R Z7167 u47 47),Z3376,Z3376⟩⟩,⟨⟨Z768,(R (R (R Z4728 u56 56) u120 120) u127 127),Z768,Z768⟩,⟨Z1779,Z5838,Z1779,Z1779⟩,⟨Z2640,(R Z6757 u68 68),Z2640,Z2640⟩,⟨Z3644,(R Z7333 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3878,(R (R Z7568 u28 28) u83 83),(R Z163 u12 12)⟩,⟨Z1076,(R Z5291 u127 127),Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z6126,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2940 57),(R Z6869 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4410 u56 56) u120 120),(R Z7735 u28 28),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z5612,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2283 76),Z6400,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u62 Z3181 62),(R Z6999 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z649,(R (R Z4620 u107 107) u127 127),Z649,Z649⟩,⟨Z1634,(R (R Z5776 u56 56) u120 120),Z1634,Z1634⟩,⟨Z2490,Z6646,Z2490,Z2490⟩,⟨Z3443,Z7210,Z3443,Z3443⟩⟩,⟨⟨Z800,Z5015,Z800,Z800⟩,⟨Z1826,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1826,Z1826⟩,⟨(R u20 Z2670 20),(R (R Z6780 u68 68) u83 83),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3708,Z7407,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z287,Z4076,(R (R Z7595 u28 28) u83 83),Z287⟩,⟨Z1106,(R (R Z5310 u56 56) u120 120),Z1106,Z1106⟩,⟨(R Z2081 u120 120),Z6232,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2961 121),Z6890,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4462,(R Z7761 u28 28),(R u76 Z470 76)⟩,⟨(R (R Z1470 u25 25) u30 30),(R Z5646 u127 127),(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨Z2328,(R Z6442 u83 83),Z2328,Z2328⟩,⟨(R u126 Z3208 126),Z7059,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z684,Z4654,Z684,Z684⟩,⟨Z1658,(R Z5794 u107 107),Z1658,Z1658⟩,⟨(R u57 Z2518 57),(R Z6714 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,(R Z7245 u47 47),Z3517,Z3517⟩⟩,⟨⟨(R u26 (R u20 Z866 20) 26),(R (R Z5048 u56 56) u120 120),(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R u98 Z1855 98),(R Z5972 u68 68),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6802 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3756,Z7454,Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36652 ok36652)
