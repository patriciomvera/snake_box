import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s34453 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85769020735495) (lf 104463000387596) (lf 57349)) (node (lf 2885984291) (lf 900819985864507432) (lf 2885984291) (lf 2885984291)) (node (lf 125908377215173) (lf 9150593972437638709312) (lf 125908377215173) (lf 125908377215173)) (node (lf 1007667) (lf 1103473179177041956) (lf 1007667) (lf 1007667))) (node (node (lf 900799099506311300) (lf 1008906378532012039) (lf 96767089967126) (lf 900799099506311300)) (node (lf 26941055131685) (lf 7379517379178834346028) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 15435874390) (lf 7449731147) (lf 7449731147)) (node (lf 1941693) (lf 134703329247300) (lf 1941693) (lf 1941693))) (node (node (lf 10134659219) (lf 1106010) (lf 7305658340891777351716) (lf 10134659219)) (node (lf 3959857203) (lf 12482723892) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 16442785800) (lf 66526963769429) (lf 66526963769429)) (node (lf 3408169) (lf 5903624711100845686792) (lf 3408169) (lf 3408169))) (node (node (lf 85232590957989897410068490) (lf 837755298638151708) (lf 12752191550) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 1116992771199778870) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 1130493676490096662) (lf 15504007363) (lf 15504007363)) (node (lf 3440987) (lf 104462731952136) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335431) (lf 9060401192) (lf 891794094777647124) (lf 1335431)) (node (lf 125905692565667) (lf 954873077803057192) (lf 125905692565667) (lf 125905692565667)) (node (lf 98530627489893313900199942) (lf 13422477384) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056371) (lf 1103500666968145956) (lf 2056371) (lf 2056371))) (node (node (lf 6346382602072256233604) (lf 12482723851) (lf 738678302235164698) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 864785693569187884) (lf 97318390243469) (lf 97318390243469)) (node (lf 1843407) (lf 1035951066711900256) (lf 1843407) (lf 1843407)) (node (lf 3514795) (lf 1130514569895690302) (lf 3514795) (lf 3514795))) (node (node (lf 14295474325) (lf 15301640203) (lf 882806693040783396) (lf 14295474325)) (node (lf 65425170161703) (lf 1117009263874179124) (lf 65425170161703) (lf 65425170161703)) (node (lf 1117015867454554312) (lf 1130500272888872972) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3375413) (lf 765686706262458376) (lf 3375413) (lf 3375413))) (node (node (lf 990895282853224596) (lf 8486457122796149047324) (lf 108864402407486) (lf 990895282853224596)) (node (lf 105015911309471) (lf 136351656640566) (lf 105015911309471) (lf 105015911309471)) (node (lf 61029808136231) (lf 1103503964563554326) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457381) (lf 6051198665889813790732) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483200005) (lf 1035922481355735084) (lf 7305703368091958116372) (lf 2483200005)) (node (lf 88859811120685952419553286) (lf 123151745466408) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13490512069) (lf 116555346788436) (lf 13490512069) (lf 13490512069)) (node (lf 8121147447) (lf 1103500667102363686) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302667) (lf 13422878792) (lf 855777391849848858) (lf 1302667)) (node (lf 4228243499) (lf 1116987273641639980) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486623812) (lf 138000118751274) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3293455) (lf 1130525565549002822) (lf 3293455) (lf 3293455))) (node (node (lf 12416376981) (lf 85767678656540) (lf 7453277330577507614758) (lf 12416376981)) (node (lf 105015642742935) (lf 1117018059967332404) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913148743045081579550) (lf 134700106727444) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3350935) (lf 828752500516749320) (lf 3350935) (lf 3350935))) (node (node (lf 12819112095) (lf 1008892085552283676) (lf 8191264204709729747014) (lf 12819112095)) (node (lf 106115691389089) (lf 102261695627322) (lf 106115691389089) (lf 106115691389089)) (node (lf 61030076604459) (lf 138001460477978) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506547) (lf 101164465209356) (lf 3506547) (lf 3506547)))) (node (node (node (lf 188423) (lf 6040223755) (lf 891795194289274902) (lf 188423)) (node (lf 1333091880732491784) (lf 1117019159478976552) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 58829979607107) (lf 1117009263874359380) (lf 58829979607107) (lf 58829979607107)) (node (lf 1121531563521802424) (lf 1130522265135022122) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3288604689) (lf 123154362794070) (lf 6272631663363885400096) (lf 3288604689)) (node (lf 1450033) (lf 1035922479409578028) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 1103475376321282056) (lf 48934106488855) (lf 48934106488855)) (node (lf 3375389) (lf 1103512765085892696) (lf 3375389) (lf 3375389))) (node (node (lf 14564139169) (lf 819740897712701468) (lf 96768432144426) (lf 14564139169)) (node (lf 11585104751532957909034) (lf 900819986804178998) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305049) (lf 1103489670777962516) (lf 15101305049) (lf 15101305049)) (node (lf 3457357) (lf 7010528434717234380808) (lf 3457357) (lf 3457357))) (node (node (lf 106113677910173) (lf 94564040146984) (lf 106113677910173) (lf 106113677910173)) (node (lf 14161584323) (lf 136351925076026) (lf 14161584323) (lf 14161584323)) (node (lf 1957999) (lf 1130500274231050272) (lf 1957999) (lf 1957999)) (node (lf 3506557) (lf 6272631652368769122316) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548869) (lf 1116978478823964700) (lf 118756651761676) (lf 548869)) (node (lf 12013838499) (lf 1035927976698888232) (lf 12013838499) (lf 12013838499)) (node (lf 1026937276696404162) (lf 12885770304) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 111830139851395718072385586) (lf 1130500274499485732) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 352267) (lf 100064887128118) (lf 12349259798) (lf 352267)) (node (lf 59926672416805) (lf 8412535047308448284716) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695947) (lf 123152416637018) (lf 1695947) (lf 1695947)) (node (lf 3187075) (lf 134703731900490) (lf 3187075) (lf 3187075))) (node (node (lf 14161207443) (lf 1026943867054456843) (lf 6494019616045590200356) (lf 14161207443)) (node (lf 12282388627) (lf 954873077803057204) (lf 12282388627) (lf 12282388627)) (node (lf 12691792317210438565960) (lf 1103463281961631756) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3195179) (lf 7969660047360073564168) (lf 3195179) (lf 3195179))) (node (node (lf 15944730714125) (lf 864776896133988380) (lf 909835988728627270) (lf 15944730714125)) (node (lf 35738356211759) (lf 12214550582) (lf 35738356211759) (lf 35738356211759)) (node (lf 13134604257418382426180) (lf 1130496975025029142) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3277151) (lf 107761266884616) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597579) (lf 125351036780555) (lf 6125039689778361270292) (lf 1597579)) (node (lf 1026915284114751620) (lf 1026930672914726952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127007083520195) (lf 1008916274808094792) (lf 127007083520195) (lf 127007083520195)) (node (lf 9224480056518695862450) (lf 11006861348) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 774704907278172292) (lf 12886007872) (lf 855771894291628058) (lf 774704907278172292)) (node (lf 6936768500368374268044) (lf 8265042159511796252716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123159128375440) (lf 15033253984) (lf 123159128375440) (lf 123159128375440)) (node (lf 3260681) (lf 16443228222) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 136348770959466) (lf 8191246171619522560036) (lf 1237015)) (node (lf 11437512780695877238806) (lf 125351037157428) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765696389844703002698) (lf 1103489670241091596) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3506485) (lf 891787497707880456) (lf 3506485) (lf 3506485))) (node (node (lf 1302559) (lf 1008892084881113116) (lf 122058542137406) (lf 1302559)) (node (lf 864796144299262110) (lf 864793390150582330) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131407143297191) (lf 1130534358420930582) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539303) (lf 7010429357724455305228) (lf 3539303) (lf 3539303)))) (node (node (node (lf 10000343173) (lf 1116987274916986924) (lf 12349243412) (lf 10000343173)) (node (lf 127005875364007) (lf 704552) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512009) (lf 1117009263874228308) (lf 13490512009) (lf 13490512009)) (node (lf 16712130791) (lf 11141079078) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433735) (lf 116554004594699) (lf 11811553306) (lf 1433735)) (node (lf 7449600047) (lf 94565114265644) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530437) (lf 1103458883646619656) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227925) (lf 1103500669518282826) (lf 3227925) (lf 3227925))) (node (node (lf 14563942551) (lf 85769020833820) (lf 972878685722574886) (lf 14563942551)) (node (lf 9076653869361651925142) (lf 868404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269275294) (lf 1103472078591655956) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522881) (lf 7969732104954111623176) (lf 3522881) (lf 3522881))) (node (node (lf 14966841503) (lf 125354795368476) (lf 118760544075846) (lf 14966841503)) (node (lf 106115288670369) (lf 102261695660090) (lf 106115288670369) (lf 106115288670369)) (node (lf 109412288176133265261412394) (lf 134704670638106) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3424633) (lf 909804095509053452) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1237127) (lf 125351036878859) (lf 7305631311597431685142) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 16643981352) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13624688778) (lf 7114276950) (lf 13624688778) (lf 13624688778)) (node (lf 1007707) (lf 1130534359763107882) (lf 1007707) (lf 1007707))) (node (node (lf 1187981) (lf 9329000534) (lf 91270202834976) (lf 1187981)) (node (lf 11215908654132681342992) (lf 900819985864507444) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641372183) (lf 138001058430984) (lf 52232641372183) (lf 52232641372183)) (node (lf 3490077) (lf 16443621486) (lf 3490077) (lf 3490077))) (node (node (lf 972878685320429716) (lf 85769020932124) (lf 108863060230186) (lf 972878685320429716)) (node (lf 9224227824150620029098) (lf 109963377180726) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859683) (lf 1103500665894404116) (lf 1859683) (lf 1859683)) (node (lf 3424597) (lf 7010555456314998652936) (lf 3424597) (lf 3424597))) (node (node (lf 123708011454623) (lf 1116987273641295912) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235342531) (lf 109964048269376) (lf 15235342531) (lf 15235342531)) (node (lf 16040911023) (lf 1130507970812559392) (lf 16040911023) (lf 16040911023)) (node (lf 116557292929035) (lf 90169349013516) (lf 116557292929035) (lf 116557292929035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94560953106443) (lf 7969669061156398088212) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 102260353220648) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276495052932) (lf 8486457146985404858440) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007251) (lf 1103486373316771876) (lf 2007251) (lf 2007251))) (node (node (lf 1663115) (lf 954865381221548043) (lf 104463671476246) (lf 1663115)) (node (lf 11068532859376786292772) (lf 100067101294636) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13893198023) (lf 126450951569498) (lf 13893198023) (lf 13893198023)) (node (lf 3252619) (lf 134705074077790) (lf 3252619) (lf 3252619))) (node (node (lf 46732801122323) (lf 15033491552) (lf 7969759141945038684196) (lf 46732801122323)) (node (lf 1387172460461703188) (lf 1026930672914726964) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101272277) (lf 137998104739852) (lf 15101272277) (lf 15101272277)) (node (lf 3375405) (lf 6051207670890045292552) (lf 3375405) (lf 3375405))) (node (node (lf 1279038238836817932) (lf 7822320292945868685340) (lf 13557497930) (lf 1279038238836817932)) (node (lf 11732417495893667069982) (lf 9150593966940080570422) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 13134604257418382180388) (lf 1103486372377247766) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3440993) (lf 108860778528776) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7158066364012550996100) (lf 136347495235595) (lf 7231844334202947633172) (lf 7158066364012550996100)) (node (lf 30239321546787) (lf 116554004594728) (lf 30239321546787) (lf 30239321546787)) (node (lf 1035941177416278150) (lf 9150611991234194735176) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 958549) (lf 1130496976098770982) (lf 958549) (lf 958549))) (node (node (lf 385055) (lf 109960223178824) (lf 972865486348091418) (lf 385055)) (node (lf 8707709974640019669132) (lf 8412670155297269645356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107619411) (lf 1117018059967381604) (lf 6107619411) (lf 6107619411)) (node (lf 3195149) (lf 1103500669115629636) (lf 3195149) (lf 3195149))) (node (node (lf 10256777044239291965446) (lf 16644104312) (lf 8191327236412815376420) (lf 10256777044239291965446)) (node (lf 105015777091751) (lf 704564) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305045) (lf 1103503963892465676) (lf 15101305045) (lf 15101305045)) (node (lf 3424567) (lf 6272613635771236352008) (lf 3424567) (lf 3424567))) (node (node (lf 6375612447) (lf 1116978477548617756) (lf 8191246189211708604484) (lf 6375612447)) (node (lf 35738356162593) (lf 900822186095870010) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108012517094375590) (lf 137999715434522) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506539) (lf 81373255860236) (lf 3506539) (lf 3506539)))) (node (node (node (lf 11074117765) (lf 102263909990452) (lf 107762072190996) (lf 11074117765)) (node (lf 1035927981531652230) (lf 1026943867054456872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 972888033719779464) (lf 9150593983432754987092) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2039929) (lf 134702523826218) (lf 2039929) (lf 2039929))) (node (node (lf 1695919) (lf 1026937272333533268) (lf 122058139484186) (lf 1695919)) (node (lf 16040468655) (lf 8486511174787770613804) (lf 16040468655) (lf 16040468655)) (node (lf 121510330671253) (lf 1130485978969063432) (lf 121510330671253) (lf 121510330671253)) (node (lf 3277079) (lf 16443326538) (lf 3277079) (lf 3277079))) (node (node (lf 10805747849) (lf 7379472334386467536924) (lf 108862791794726) (lf 10805747849)) (node (lf 12953526455) (lf 837769592289312822) (lf 12953526455) (lf 12953526455)) (node (lf 53332690018337) (lf 1103475377126588436) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227975) (lf 6494001586253917896712) (lf 3227975) (lf 3227975))) (node (node (lf 53330676293661) (lf 1116978477548781596) (lf 8191327257303536304202) (lf 53330676293661)) (node (lf 869299194036617376) (lf 9150593969139103825978) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 893035) (lf 2056218) (lf 893035) (lf 893035)) (node (lf 3539321) (lf 6272613637970259607564) (lf 3539321) (lf 3539321)))) (node (node (node (lf 40134926016521) (lf 9329000500) (lf 6493992586751244533782) (lf 40134926016521)) (node (lf 102815948431523) (lf 954857684640104492) (lf 102815948431523) (lf 102815948431523)) (node (lf 7315480589) (lf 123152416637014) (lf 7315480589) (lf 7315480589)) (node (lf 208915397509228) (lf 1130514568956166192) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 11879587985) (lf 1106006) (lf 107762877497376) (lf 11879587985)) (node (lf 12953460911) (lf 1008906378532012084) (lf 12953460911) (lf 12953460911)) (node (lf 1777753) (lf 1103490769484300296) (lf 1777753) (lf 1777753)) (node (lf 3244321) (lf 5903588682303826657288) (lf 3244321) (lf 3244321))) (node (node (lf 32437539397651) (lf 7379517370382741323804) (lf 891813893100847152) (lf 32437539397651)) (node (lf 1126004372998078634) (lf 8486457137089800208438) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6913024067) (lf 16845537300) (lf 6913024067) (lf 6913024067)) (node (lf 3359063) (lf 7969786148149640167432) (lf 3359063) (lf 3359063))) (node (node (lf 106113677893777) (lf 5771788328) (lf 106113677893777) (lf 106113677893777)) (node (lf 6778560579) (lf 116561118134336) (lf 6778560579) (lf 6778560579)) (node (lf 1941681) (lf 1103492970118201376) (lf 1941681) (lf 1941681)) (node (lf 85771235524636) (lf 7453250294686092181516) (lf 85771235524636) (lf 85771235524636))))) (node (node (node (node (lf 1335429) (lf 9328558120) (lf 765693303332225044) (lf 1335429)) (node (lf 55528357437477) (lf 12482723880) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630151028807) (lf 1008916274136924232) (lf 56630151028807) (lf 56630151028807)) (node (lf 2023635) (lf 1103490771363348516) (lf 2023635) (lf 2023635))) (node (node (lf 3020136461) (lf 102261695397895) (lf 108861718052886) (lf 3020136461)) (node (lf 97318390292621) (lf 8412553061706957799468) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 16643981402) (lf 16040714439) (lf 16040714439)) (node (lf 3318163) (lf 134706147819630) (lf 3318163) (lf 3318163))) (node (node (lf 10537312403) (lf 125353654567012) (lf 7305703376888051138596) (lf 10537312403)) (node (lf 34638307680295) (lf 116554004594740) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930377) (lf 1130493675819008012) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178801) (lf 7969669054559328321544) (lf 3178801) (lf 3178801))) (node (node (lf 121506840682637) (lf 9150485866255372320796) (lf 15973417070) (lf 121506840682637)) (node (lf 106115691405471) (lf 1035927976967716918) (lf 106115691405471) (lf 106115691405471)) (node (lf 1099004218327990436) (lf 1103490770423824406) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162467) (lf 118756383326216) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2483101701) (lf 819749699241558060) (lf 90169885884436) (lf 2483101701)) (node (lf 56628540153895) (lf 1035944469373550632) (lf 56628540153895) (lf 56628540153895)) (node (lf 40136939708425) (lf 13422641224) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007253) (lf 1130507971215212582) (lf 2007253) (lf 2007253))) (node (node (lf 1187975) (lf 1035937874518523976) (lf 891802890870751258) (lf 1187975)) (node (lf 3288719399) (lf 94564040491052) (lf 3288719399) (lf 3288719399)) (node (lf 116562394103954) (lf 136354877866086) (lf 116562394103954) (lf 116562394103954)) (node (lf 3162383) (lf 1130534361507938372) (lf 3162383) (lf 3162383))) (node (node (lf 12282224791) (lf 85765396955164) (lf 7453250308979743342630) (lf 12282224791)) (node (lf 135802102669479) (lf 1026943867054456884) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 1103512759985618956) (lf 1826911) (lf 1826911)) (node (lf 3440955) (lf 87970057289736) (lf 3440955) (lf 3440955))) (node (node (lf 4228112407) (lf 85769021243420) (lf 118760409858116) (lf 4228112407)) (node (lf 106115691421881) (lf 954865382698156090) (lf 106115691421881) (lf 106115691421881)) (node (lf 61030211084331) (lf 138000118136858) (lf 61030211084331) (lf 61030211084331)) (node (lf 3482023) (lf 738667307118837772) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221798021) (lf 116553870114827) (lf 122055723565076) (lf 13221798021)) (node (lf 26940786663433) (lf 125351439925288) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107521091) (lf 125358553464916) (lf 6107521091) (lf 6107521091)) (node (lf 206716307144792) (lf 1130511270018580522) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 2214731789) (lf 1117009265149542484) (lf 12751192090) (lf 2214731789)) (node (lf 12819226791) (lf 8486529189186280128556) (lf 12819226791) (lf 12819226791)) (node (lf 9003002017000365523092) (lf 1103472077786349576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195163) (lf 1130525566756962392) (lf 3195163) (lf 3195163))) (node (node (lf 14563844233) (lf 8412490002516081475612) (lf 122056931524646) (lf 14563844233)) (node (lf 136352328261814) (lf 9150422830154240180278) (lf 136352328261814) (lf 136352328261814)) (node (lf 193520556769312) (lf 134702523645972) (lf 193520556769312) (lf 193520556769312)) (node (lf 3408201) (lf 7453232278088559411208) (lf 3408201) (lf 3408201))) (node (node (lf 87046201075363972919820304) (lf 819749693805658152) (lf 122060286967896) (lf 87046201075363972919820304)) (node (lf 5033730115) (lf 1035930175990972474) (lf 5033730115) (lf 5033730115)) (node (lf 892973) (lf 1103473178908606496) (lf 892973) (lf 892973)) (node (lf 3391869) (lf 7305631306099873546252) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9740205152082650513412) (lf 900819990092513334) (lf 7453250300183650320406) (lf 9740205152082650513412)) (node (lf 837765199746654346) (lf 1035922479140732972) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 182526178525196) (lf 125351439925334) (lf 182526178525196) (lf 182526178525196)) (node (lf 2007277) (lf 16845766704) (lf 2007277) (lf 2007277))) (node (node (lf 1543675923) (lf 126453166162010) (lf 6272640672762163413028) (lf 1543675923)) (node (lf 12953460881) (lf 900822184887795764) (lf 12953460881) (lf 12953460881)) (node (lf 53332287348809) (lf 1103500665089097736) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211559) (lf 7969624018563054534664) (lf 3211559) (lf 3211559))) (node (node (lf 50031738707987) (lf 819740901202378780) (lf 108863462883376) (lf 50031738707987)) (node (lf 12953559213) (lf 100061598629942) (lf 12953559213) (lf 12953559213)) (node (lf 106993846205060452603936802) (lf 137998775828502) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3227993) (lf 909828288926007304) (lf 3227993) (lf 3227993))) (node (node (lf 15101075617) (lf 126450682724392) (lf 15101075617) (lf 15101075617)) (node (lf 6778691653) (lf 105560230543424) (lf 6778691653) (lf 6778691653)) (node (lf 974931) (lf 1130525562998865952) (lf 974931) (lf 974931)) (node (lf 900805696709787676) (lf 7969786150348663422988) (lf 900805696709787676) (lf 900805696709787676)))))) (node (node (node (node (node (lf 90117) (lf 85771235967004) (lf 107761535320076) (lf 90117)) (node (lf 2886000675) (lf 954863182198259752) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853765) (lf 123158187999296) (lf 117111478853765) (lf 117111478853765)) (node (lf 811091) (lf 1130494776941264932) (lf 811091) (lf 811091))) (node (node (lf 1138699) (lf 1008906381149601846) (lf 891813891356016662) (lf 1138699)) (node (lf 26941055131661) (lf 7822239236948668891180) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 868438) (lf 6375989319) (lf 6375989319)) (node (lf 1810621) (lf 107764488560708) (lf 1810621) (lf 1810621))) (node (node (lf 12013707411) (lf 737291) (lf 7453232293481722200100) (lf 12013707411)) (node (lf 3959873587) (lf 1026926274868150324) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 16845438984) (lf 66526426865737) (lf 66526426865737)) (node (lf 3457321) (lf 828743704423596040) (lf 3457321) (lf 3457321))) (node (node (lf 1286173) (lf 837755299711893532) (lf 909834889216999492) (lf 1286173)) (node (lf 35738356244535) (lf 12214517814) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 1103473178237517846) (lf 15504007331) (lf 15504007331)) (node (lf 3473755) (lf 7305793433487435923464) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597575) (lf 9328869416) (lf 909808493555564564) (lf 1597575)) (node (lf 125905692565637) (lf 109956934729768) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217785703672605851654) (lf 1117002666804461640) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859795) (lf 1103503965503078436) (lf 1859795) (lf 1859795))) (node (node (lf 702640716170477700) (lf 12483387450) (lf 747685501624123418) (lf 702640716170477700)) (node (lf 103915728511117) (lf 105564659515436) (lf 103915728511117) (lf 103915728511117)) (node (lf 1843401) (lf 9150621011627589025888) (lf 1843401) (lf 1843401)) (node (lf 3547567) (lf 1103500668712976446) (lf 3547567) (lf 3547567))) (node (node (lf 14295408773) (lf 15436144742) (lf 12349374500) (lf 14295408773)) (node (lf 65425170161687) (lf 14227767348) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232909905947) (lf 134702523580428) (lf 52232909905947) (lf 52232909905947)) (node (lf 3391797) (lf 792708304429334536) (lf 3391797) (lf 3391797))) (node (node (lf 990895282853224588) (lf 954848890023739420) (lf 111063425695806) (lf 990895282853224588)) (node (lf 7084410014100092207262) (lf 7379562422871689527354) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 13208400242012121219142) (lf 1130525562327777302) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3506533) (lf 6124985642184786214924) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630683653) (lf 94565113888779) (lf 7969786154746709934100) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 125351037157416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502125765) (lf 1117009263874195540) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798679) (lf 1130522264866586662) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433739) (lf 13422362635) (lf 11408850970) (lf 1433739)) (node (lf 7449468971) (lf 11543429164) (lf 7449468971) (lf 7449468971)) (node (lf 12544308436063486623764) (lf 138000521404464) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3326223) (lf 16443293766) (lf 3326223) (lf 3326223))) (node (node (lf 14563860629) (lf 85767947091996) (lf 7969786164642314584102) (lf 14563860629)) (node (lf 135802505322647) (lf 15301640244) (lf 135802505322647) (lf 135802505322647)) (node (lf 15034212558) (lf 137998641610772) (lf 15034212558) (lf 15034212558)) (node (lf 3408193) (lf 7010501413119470108680) (lf 3408193) (lf 3408193))) (node (node (lf 14966595743) (lf 123155772080156) (lf 111063962566726) (lf 14966595743)) (node (lf 106115691323553) (lf 1116994970223034426) (lf 106115691323553) (lf 106115691323553)) (node (lf 58830516477995) (lf 138001863180314) (lf 58830516477995) (lf 58830516477995)) (node (lf 3252619) (lf 855760899175301132) (lf 3252619) (lf 3252619)))) (node (node (node (lf 319495) (lf 9328869428) (lf 972859988789903382) (lf 319495)) (node (lf 1400875) (lf 15435874344) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 14227947604) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905573990584) (lf 1130525563669954602) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 9731940489) (lf 123154631229526) (lf 7453223284083444187168) (lf 9731940489)) (node (lf 35737416605737) (lf 1116987273641803820) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641470535) (lf 1130496974085505032) (lf 52232641470535) (lf 52232641470535)) (node (lf 3391773) (lf 16443490398) (lf 3391773) (lf 3391773))) (node (node (lf 14564139145) (lf 85767678754844) (lf 12349423658) (lf 14564139145)) (node (lf 11585104751532957909018) (lf 8265042165009354391606) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101304993) (lf 1103490770289606676) (lf 15101304993) (lf 15101304993)) (node (lf 3490125) (lf 7453250292487068925960) (lf 3490125) (lf 3490125))) (node (node (lf 123705863954589) (lf 1008900880973791272) (lf 123705863954589) (lf 123705863954589)) (node (lf 15235326147) (lf 7822320312737077985344) (lf 15235326147) (lf 15235326147)) (node (lf 61030076833871) (lf 134702523744288) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539325) (lf 7010501415318493364236) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 286739) (lf 10470088732) (lf 130851279847436) (lf 286739)) (node (lf 11476983971) (lf 100062672109608) (lf 11476983971) (lf 11476983971)) (node (lf 954873085387358340) (lf 136352327729216) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2023669) (lf 134702523777060) (lf 2023669) (lf 2023669))) (node (node (lf 614411) (lf 12214919222) (lf 7305766419586253045782) (lf 614411)) (node (lf 59926672416781) (lf 8486322023603420708908) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695943) (lf 15033172058) (lf 1695943) (lf 1695943)) (node (lf 3195139) (lf 138002266783818) (lf 3195139) (lf 3195139))) (node (node (lf 945853788350218387) (lf 1035951068658057312) (lf 7010528450110397169700) (lf 945853788350218387)) (node (lf 12550824099) (lf 109956934729780) (lf 12550824099) (lf 12550824099)) (node (lf 12691900403601495457864) (lf 1130484879725854732) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3244331) (lf 8191020976244990836744) (lf 3244331) (lf 3244331))) (node (node (lf 18143888187405) (lf 864776896402423836) (lf 972886383511928902) (lf 18143888187405)) (node (lf 34638576148527) (lf 8412724203990356328502) (lf 34638576148527) (lf 34638576148527)) (node (lf 13134604257418382426148) (lf 1130500273559961622) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3318163) (lf 7453376393276635529224) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 125353654517800) (lf 6272613642368306118676) (lf 1335443)) (node (lf 125355399856260) (lf 109958276907048) (lf 125355399856260) (lf 125355399856260)) (node (lf 927851487757353094) (lf 9150593976835685220424) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2007157) (lf 16845668388) (lf 2007157) (lf 2007157))) (node (node (lf 139271) (lf 12885426187) (lf 882793492458504218) (lf 139271)) (node (lf 8707709976289488486564) (lf 900814490588217388) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1728595) (lf 136354475212896) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 16845881406) (lf 3293449) (lf 3293449))) (node (node (lf 10256632915856606773254) (lf 1106026) (lf 108862657576996) (lf 10256632915856606773254)) (node (lf 105015777091763) (lf 126450683002932) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765696389844703002650) (lf 1130512367516958732) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3522869) (lf 909801896485797896) (lf 3522869) (lf 3522869))) (node (node (lf 2214846491) (lf 1026906483659030556) (lf 130854635290686) (lf 2214846491)) (node (lf 864796144030826654) (lf 105565599039546) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1108016365720846534) (lf 134700912082970) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359083) (lf 7305577262904345001996) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11074084997) (lf 11543085067) (lf 104463537258516) (lf 11074084997)) (node (lf 819750800901554310) (lf 7114276904) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564270277) (lf 14227816532) (lf 14564270277) (lf 14564270277)) (node (lf 16712130743) (lf 16845684774) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695879) (lf 116557561380948) (lf 107764488110106) (lf 1695879)) (node (lf 11879702699) (lf 1116987273641672748) (lf 11879702699) (lf 11879702699)) (node (lf 117112149942421) (lf 1130480481410842632) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162391) (lf 1130522267282505802) (lf 3162391) (lf 3162391))) (node (node (lf 12416376969) (lf 1116978477548240924) (lf 12349390886) (lf 12416376969)) (node (lf 9076626847213796245654) (lf 16643981364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160269275294) (lf 1130493676355878932) (lf 123160269275294) (lf 123160269275294)) (node (lf 3547567) (lf 8191093033839028895752) (lf 3547567) (lf 3547567))) (node (node (lf 999903581619609750) (lf 1035913683316555804) (lf 122059079008326) (lf 999903581619609750)) (node (lf 869299194305118384) (lf 1116994970223067194) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 109412288167125515646877738) (lf 138003205521434) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3449251) (lf 972854491231764492) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1368199) (lf 125353654517812) (lf 87970996813846) (lf 1368199)) (node (lf 90068884532267570048622602) (lf 819749693805723692) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 113263322349706) (lf 136347495645270) (lf 113263322349706) (lf 113263322349706)) (node (lf 1007675) (lf 138001058758704) (lf 1007675) (lf 1007675))) (node (node (lf 10805715081) (lf 136348502523990) (lf 96767761055776) (lf 10805715081)) (node (lf 11215908654132681310224) (lf 954863182198259764) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 65427317907479) (lf 1130507969201946632) (lf 65427317907479) (lf 65427317907479)) (node (lf 3522845) (lf 16846274670) (lf 3522845) (lf 3522845))) (node (node (lf 972878684649324680) (lf 1116978477548339228) (lf 118758665027626) (lf 972878684649324680)) (node (lf 1126004373065261234) (lf 954863182332723254) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6913040483) (lf 1103503964429336596) (lf 6913040483) (lf 6913040483)) (node (lf 3473749) (lf 7231916385199915925512) (lf 3473749) (lf 3473749))) (node (node (lf 10805813393) (lf 11543085096) (lf 10805813393) (lf 10805813393)) (node (lf 15235375299) (lf 954868679890862144) (lf 15235375299) (lf 15235375299)) (node (lf 131407076245678) (lf 1103489671583268896) (lf 131407076245678) (lf 131407076245678)) (node (lf 9060401163) (lf 6272640659568023879692) (lf 9060401163) (lf 9060401163))))) (node (node (node (node (lf 1106053) (lf 94567328481320) (lf 82473304375316) (lf 1106053)) (node (lf 8338730055520019054755) (lf 102260621656104) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276696404100) (lf 954873079279550536) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2007219) (lf 1130507971080994852) (lf 2007219) (lf 2007219))) (node (node (lf 1155085) (lf 954865384912748602) (lf 107762206408726) (lf 1155085)) (node (lf 11068532857727317475340) (lf 7084387488397454164012) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966972619) (lf 15435874394) (lf 14966972619) (lf 14966972619)) (node (lf 3260675) (lf 138003608961118) (lf 3260675) (lf 3260675))) (node (node (lf 46732801187861) (lf 15033171979) (lf 93469494558756) (lf 46732801187861)) (node (lf 11363716796102272647188) (lf 1035937872303685684) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136903762026697) (lf 1103469879031496716) (lf 136903762026697) (lf 136903762026697)) (node (lf 3457325) (lf 6272568599774962565128) (lf 3457325) (lf 3457325))) (node (node (lf 1279039888305586188) (lf 900805693153017884) (lf 999917876880851032) (lf 1279039888305586188)) (node (lf 11732412989545260630046) (lf 123157516910646) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 125909316706469) (lf 1130507970141470742) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490145) (lf 7969903241739952013320) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1089541) (lf 1105960) (lf 7305631310497920057364) (lf 1089541)) (node (lf 56627600613411) (lf 116554273030184) (lf 56627600613411) (lf 56627600613411)) (node (lf 1035941177349128326) (lf 125357748158536) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 958517) (lf 1130500274633703462) (lf 958517) (lf 958517))) (node (node (lf 647215) (lf 109960491647048) (lf 747687700647411738) (lf 647215)) (node (lf 8707709976289488437388) (lf 954857686116761644) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107586579) (lf 15301689444) (lf 6107586579) (lf 6107586579)) (node (lf 3244301) (lf 1130525565414785092) (lf 3244301) (lf 3244301))) (node (node (lf 84023517546408279781031942) (lf 16643981323) (lf 118758262374436) (lf 84023517546408279781031942)) (node (lf 105015777091735) (lf 123151745499188) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101304989) (lf 1130525561656688652) (lf 15101304989) (lf 15101304989)) (node (lf 3522871) (lf 7231844327605877866504) (lf 3522871) (lf 3522871))) (node (node (lf 2080595991) (lf 10469687324) (lf 108864805060676) (lf 2080595991)) (node (lf 175926223028272) (lf 900822187169611834) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108016365720617126) (lf 134701314785306) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539307) (lf 675616911664529420) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13221601413) (lf 105557411659787) (lf 7969885233938512265236) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 123152416636968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 123159530176596) (lf 1663051) (lf 1663051)) (node (lf 1693419988264583256) (lf 138001058709546) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7600842271574581133446) (lf 1035944471588290644) (lf 1507354) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 1008900881645305900) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406084) (lf 137997836304392) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293463) (lf 16845979722) (lf 3293463) (lf 3293463))) (node (node (lf 12416458901) (lf 7822194192156302082076) (lf 7969903258232626429990) (lf 12416458901)) (node (lf 136902151184567) (lf 8264979114614571089974) (lf 136902151184567) (lf 136902151184567)) (node (lf 193520556818520) (lf 1130496974890811412) (lf 193520556818520) (lf 193520556818520)) (node (lf 3260743) (lf 828753600028393480) (lf 3260743) (lf 3260743))) (node (node (lf 53330676293649) (lf 10469851164) (lf 118760812511306) (lf 53330676293649)) (node (lf 869298094524989600) (lf 123157785346106) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7315742765) (lf 138004682096666) (lf 7315742765) (lf 7315742765)) (node (lf 3187075) (lf 828750301761896460) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740061023700435124228) (lf 136347495333899) (lf 7305658333195195957270) (lf 9740061023700435124228)) (node (lf 102816082649251) (lf 94563771777068) (lf 102816082649251) (lf 102816082649251)) (node (lf 182526178574404) (lf 1117015860944044118) (lf 182526178574404) (lf 182526178574404)) (node (lf 2056429) (lf 1130522265537675312) (lf 2056429) (lf 2056429))) (node (node (lf 1319057) (lf 704523) (lf 108862389141536) (lf 1319057)) (node (lf 106114751766673) (lf 1026920777309929524) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348821) (lf 1130512367248523272) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277089) (lf 6272523563778688778248) (lf 3277089) (lf 3277089))) (node (node (lf 50029725442067) (lf 819740899860201500) (lf 972878686393663536) (lf 50029725442067)) (node (lf 12953559227) (lf 954863183674900534) (lf 12953559227) (lf 12953559227)) (node (lf 6913024035) (lf 1103512760522489876) (lf 6913024035) (lf 6913024035)) (node (lf 3424599) (lf 96766150443016) (lf 3424599) (lf 3424599))) (node (node (lf 123705863938193) (lf 6040223784) (lf 123705863938193) (lf 123705863938193)) (node (lf 5704851525) (lf 105560230510656) (lf 5704851525) (lf 5704851525)) (node (lf 15973843120) (lf 1130514567882424352) (lf 15973843120) (lf 15973843120)) (node (lf 819740903148535836) (lf 7969759128750899150860) (lf 819740903148535836) (lf 819740903148535836))))) (node (node (node (node (lf 1597573) (lf 100064886702120) (lf 101165002080276) (lf 1597573)) (node (lf 55528894308389) (lf 105558888153128) (lf 55528894308389) (lf 55528894308389)) (node (lf 56630687899719) (lf 1026930672914841672) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023603) (lf 1130512369127571492) (lf 2023603) (lf 2023603))) (node (node (lf 80999653353768227677749252) (lf 102263910383674) (lf 118757322850326) (lf 80999653353768227677749252)) (node (lf 103915460059301) (lf 837764095804915756) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040845519) (lf 1026943867457142880) (lf 16040845519) (lf 16040845519)) (node (lf 3350935) (lf 138004682702958) (lf 3350935) (lf 3350935))) (node (node (lf 14295408787) (lf 1117018059967332363) (lf 7453277329477995986980) (lf 14295408787)) (node (lf 34638307680279) (lf 1008922871206674484) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101272265) (lf 1103473177566429196) (lf 15101272265) (lf 15101272265)) (node (lf 3244337) (lf 82472499068936) (lf 3244337) (lf 3244337))) (node (node (lf 121506572181645) (lf 109961632350236) (lf 107764890763326) (lf 121506572181645)) (node (lf 106115691372719) (lf 9150620988537844842550) (lf 106115691372719) (lf 106115691372719)) (node (lf 9003074083391570215076) (lf 1130512368188047382) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375461) (lf 8781623031379431981064) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630585349) (lf 837764092583575559) (lf 7305658332095684329492) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 116555346772008) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964745) (lf 136352864600136) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023543) (lf 1103490771497566246) (lf 2023543) (lf 2023543))) (node (node (lf 1302673) (lf 109960491778120) (lf 765703198936973338) (lf 1302673)) (node (lf 4228259887) (lf 1008900880974135340) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 16643981418) (lf 1744981) (lf 1744981)) (node (lf 3211535) (lf 1130514570432561222) (lf 3211535) (lf 3211535))) (node (node (lf 819742003734659206) (lf 819740897712603164) (lf 93469628776486) (lf 819742003734659206)) (node (lf 135802102669463) (lf 1035951066443415604) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332690034775) (lf 1130534357749841932) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522875) (lf 6125057697579801018376) (lf 3522875) (lf 3522875))) (node (node (lf 6375596055) (lf 1116978477548650524) (lf 122058944790596) (lf 6375596055)) (node (lf 106115691421873) (lf 9150539925943575281722) (lf 106115691421873) (lf 106115691421873)) (node (lf 59930564976683) (lf 138000520839194) (lf 59930564976683) (lf 59930564976683)) (node (lf 3359091) (lf 747674506507796492) (lf 3359091) (lf 3359091)))) (node (node (node (lf 7231862348606289805445) (lf 116557561364532) (lf 720658405899059222) (lf 7231862348606289805445)) (node (lf 26940786647049) (lf 1117018059967332392) (lf 26940786647049) (lf 26940786647049)) (node (lf 7181262915) (lf 1035944469642133588) (lf 7181262915) (lf 7181262915)) (node (lf 136905775325369) (lf 1130512369530224682) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288473613) (lf 14228185172) (lf 972886377069330458) (lf 3288473613)) (node (lf 16040452263) (lf 1026915280154820652) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834291348) (lf 1130493675550572552) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244315) (lf 16443441240) (lf 3244315) (lf 3244315))) (node (node (lf 14564139157) (lf 774704904928591900) (lf 130853024677926) (lf 14564139157)) (node (lf 1531963) (lf 102266795671606) (lf 1531963) (lf 1531963)) (node (lf 15101321437) (lf 138001058529300) (lf 15101321437) (lf 15101321437)) (node (lf 3457353) (lf 7969741112153366380552) (lf 3457353) (lf 3457353))) (node (node (lf 10625756967207516225552) (lf 837764092583575592) (lf 130856380121176) (lf 10625756967207516225552)) (node (lf 5033746499) (lf 126456320278586) (lf 5033746499) (lf 5033746499)) (node (lf 1941733) (lf 1130494776672829472) (lf 1941733) (lf 1941733)) (node (lf 3416479) (lf 7453205258689818394636) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740205152083120300038) (lf 954863185621057590) (lf 7231916392896497319958) (lf 9740205152083120300038)) (node (lf 837764100167843978) (lf 94565113954348) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1695823) (lf 1117018059967332438) (lf 1695823) (lf 1695823)) (node (lf 2007261) (lf 1130534360165761072) (lf 2007261) (lf 2007261))) (node (node (lf 1812111379) (lf 7114276871) (lf 6494001601647080685604) (lf 1812111379)) (node (lf 864788446912544912) (lf 102260353220660) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769431) (lf 1130522262853320712) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227943) (lf 76974940848136) (lf 3227943) (lf 3227943))) (node (node (lf 85231410240267290920763402) (lf 9150404801462079504412) (lf 7969903263730184568880) (lf 85231410240267290920763402)) (node (lf 12953559197) (lf 1008906378532274230) (lf 12953559197) (lf 12953559197)) (node (lf 15504023779) (lf 1103469879702585366) (lf 15504023779) (lf 15504023779)) (node (lf 3342681) (lf 972878683709308936) (lf 3342681) (lf 3342681))) (node (node (lf 8265006124671624773776) (lf 136347495333928) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 117111478853827) (lf 12885639232) (lf 117111478853827) (lf 117111478853827)) (node (lf 974899) (lf 16442982432) (lf 974899) (lf 974899)) (node (lf 954848891969896476) (lf 96766418878476) (lf 954848891969896476) (lf 954848891969896476)))))) (node (node (node (node (node (lf 155653) (lf 1116978478555529244) (lf 108861046964236) (lf 155653)) (node (lf 11208532131) (lf 1008906378532012072) (lf 11208532131) (lf 11208532131)) (node (lf 125907571875973) (lf 125357211287616) (lf 125907571875973) (lf 125907571875973)) (node (lf 811059) (lf 1103475378200330276) (lf 811059) (lf 811059))) (node (node (lf 106507) (lf 1008906378532012043) (lf 972878684648833046) (lf 106507)) (node (lf 24741897609229) (lf 819749695953223724) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 16643981398) (lf 7449731143) (lf 7449731143)) (node (lf 1126034063100707004) (lf 134703463465030) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 14161191059) (lf 1138778) (lf 7969741127546529169444) (lf 14161191059)) (node (lf 12550856883) (lf 1116998268757737524) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769417) (lf 1103512759717183496) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522857) (lf 7231790284410349322248) (lf 3522857) (lf 3522857))) (node (node (lf 18143888236565) (lf 9150422815860589019164) (lf 999906881764573252) (lf 18143888236565)) (node (lf 35738356244527) (lf 1035927976699183158) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876069) (lf 1130494776001740822) (lf 1876069) (lf 1876069)) (node (lf 3490139) (lf 7453367386077380771848) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1204363) (lf 123154362794024) (lf 972858889278275604) (lf 1204363)) (node (lf 94569074278532) (lf 109957203165224) (lf 94569074278532) (lf 94569074278532)) (node (lf 98531217821735768226848774) (lf 13422510152) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859763) (lf 1130525563267301412) (lf 1859763) (lf 1859763))) (node (node (lf 774698310208405636) (lf 105562176667712) (lf 765699900402040858) (lf 774698310208405636)) (node (lf 103915460010125) (lf 7822320301741961707564) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646737) (lf 126458870415456) (lf 1646737) (lf 1646737)) (node (lf 3178761) (lf 1130522266477199422) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670533) (lf 15435874315) (lf 104464611000356) (lf 117108525670533)) (node (lf 11437512784544503578662) (lf 6040502324) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 138001058463756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424565) (lf 101164196773896) (lf 3424565) (lf 3424565))) (node (node (lf 990895282651824268) (lf 9150539909450900865052) (lf 8191327250706466537534) (lf 990895282651824268)) (node (lf 864796144299327662) (lf 864793388808405050) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 13208400242012121219110) (lf 16442900502) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539301) (lf 6272559594774731063308) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630814725) (lf 94567328989228) (lf 96766955749396) (lf 4630814725)) (node (lf 100617059360931) (lf 7114244136) (lf 100617059360931) (lf 100617059360931)) (node (lf 110514274869385) (lf 14227783764) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798647) (lf 1130525563401519142) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695883) (lf 13422911560) (lf 891809487940616218) (lf 1695883)) (node (lf 4228243495) (lf 1008900880974168108) (lf 4228243495) (lf 4228243495)) (node (lf 12544308434414017740820) (lf 138002266234954) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178773) (lf 16845946950) (lf 3178773) (lf 3178773))) (node (node (lf 10805764233) (lf 1008892084880736284) (lf 96768163708966) (lf 10805764233)) (node (lf 7010591510958326464662) (lf 15435874356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123160269275294) (lf 1103469879568367636) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440961) (lf 7305649318299359805448) (lf 3440961) (lf 3440961))) (node (node (lf 12819095703) (lf 1026906484061798428) (lf 8781560015069509140550) (lf 12819095703)) (node (lf 106115557171377) (lf 12482953274) (lf 106115557171377) (lf 106115557171377)) (node (lf 109412288176133265261609034) (lf 138001997414426) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375481) (lf 882782497342177292) (lf 3375481) (lf 3375481)))) (node (node (node (lf 581639) (lf 123151745187851) (lf 10066542614) (lf 581639)) (node (lf 58827831877675) (lf 136347495776296) (lf 58827831877675) (lf 58827831877675)) (node (lf 113263322349706) (lf 136353669906516) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056315) (lf 16443064362) (lf 2056315) (lf 2056315))) (node (node (lf 10805715085) (lf 126452897726550) (lf 8191093047033168429088) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 11543593004) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641470487) (lf 1130500272620437512) (lf 52232641470487) (lf 52232641470487)) (node (lf 3440925) (lf 16846143582) (lf 3440925) (lf 3440925))) (node (node (lf 828750302433935496) (lf 1008892084880834588) (lf 7453340383171314171946) (lf 828750302433935496)) (node (lf 11585104749883086422042) (lf 8486403093894271664182) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101272225) (lf 1130512368053829652) (lf 15101272225) (lf 15101272225)) (node (lf 3375445) (lf 93467615510536) (lf 3375445) (lf 3375445))) (node (node (lf 12953329823) (lf 1026915279751708712) (lf 12953329823) (lf 12953329823)) (node (lf 13624729795) (lf 8265042170506912530496) (lf 13624729795) (lf 13624729795)) (node (lf 1648378493627121710) (lf 138001058627616) (lf 1648378493627121710) (lf 1648378493627121710)) (node (lf 3383707) (lf 7453223273088327909388) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548883) (lf 10469212171) (lf 675621309711040532) (lf 548883)) (node (lf 12013854883) (lf 12214255656) (lf 12013854883) (lf 12013854883)) (node (lf 1026930679425286276) (lf 954873077937373256) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056437) (lf 101166076616740) (lf 2056437) (lf 2056437))) (node (node (lf 1155211) (lf 900822184887795723) (lf 7969849206241004863510) (lf 1155211)) (node (lf 59926403915789) (lf 819749697295401004) (lf 59926403915789) (lf 59926403915789)) (node (lf 1827023) (lf 125351439925338) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 134704671424600) (lf 3219847) (lf 3219847))) (node (node (lf 1220629) (lf 123154631311456) (lf 7305676355290286866468) (lf 1220629)) (node (lf 12550824083) (lf 109957203165236) (lf 12550824083) (lf 12550824083)) (node (lf 123709622493385) (lf 1130485979237498892) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260715) (lf 81372987424776) (lf 3260715) (lf 3260715))) (node (node (lf 1279039888305635348) (lf 864776897476165660) (lf 999907981276201030) (lf 1279039888305635348)) (node (lf 96111964126363120197550110) (lf 8486511180285328752694) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13134604253569890156580) (lf 134702523662358) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342687) (lf 7969885227341442498568) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597587) (lf 126452897726504) (lf 828750302298767380) (lf 1597587)) (node (lf 1026915284114751620) (lf 1117002666804314152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486430125394151096454) (lf 123158724870216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 991349) (lf 1103512761596231716) (lf 991349) (lf 991349))) (node (node (lf 253969) (lf 12886040640) (lf 891800691847462938) (lf 253969)) (node (lf 8707655931444491223180) (lf 954857684774584364) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839167571) (lf 1035953265735155812) (lf 5839167571) (lf 5839167571)) (node (lf 3326217) (lf 1130534361105285182) (lf 3326217) (lf 3326217))) (node (node (lf 10256777031044682629126) (lf 868363) (lf 8191264186018032074788) (lf 10256777031044682629126)) (node (lf 101717107957927) (lf 7114244148) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696389844702937114) (lf 1130514566540247052) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3359031) (lf 972852292208508936) (lf 3359031) (lf 3359031))) (node (node (lf 2214846487) (lf 1035913683047989276) (lf 7453376426261984362564) (lf 2214846487)) (node (lf 860289795624386718) (lf 7822320309438543102010) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1108016365720846502) (lf 137999446966298) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3441003) (lf 7453151215494289850380) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221568645) (lf 11543863340) (lf 7305793440084505690132) (lf 13221568645)) (node (lf 1035923583015338118) (lf 136347495645224) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490495625) (lf 8412724220483030745172) (lf 13490495625) (lf 13490495625)) (node (lf 16577781943) (lf 1130534359494672422) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433759) (lf 1008922873824018516) (lf 108863999754266) (lf 1433759)) (node (lf 11879702695) (lf 11543461932) (lf 11879702695) (lf 11879702695)) (node (lf 121510599237829) (lf 1103463281693196296) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211543) (lf 1103503968053215306) (lf 3211543) (lf 3211543))) (node (node (lf 14563860617) (lf 10469310492) (lf 104464745218086) (lf 14563860617)) (node (lf 9076653869361651826838) (lf 7084387493895012302902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14966964382) (lf 1103473178103300116) (lf 14966964382) (lf 14966964382)) (node (lf 3162439) (lf 90169080578056) (lf 3162439) (lf 3162439))) (node (node (lf 1318945) (lf 9150620974244193681436) (lf 8781650087062056714310) (lf 1318945)) (node (lf 869299194305118368) (lf 12482986042) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1941613) (lf 138003608223770) (lf 1941613) (lf 1941613)) (node (lf 3473785) (lf 6051252709085342334988) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1630343) (lf 126452897726516) (lf 6125057705276382412822) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 837764092583641132) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7315480645) (lf 737366) (lf 7315480645) (lf 7315480645)) (node (lf 2056379) (lf 1130507971886301232) (lf 2056379) (lf 2056379))) (node (node (lf 11879456905) (lf 136348770959446) (lf 12349341728) (lf 11879456905)) (node (lf 106114751783085) (lf 100061329932340) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151174) (lf 1103489669972656136) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178785) (lf 5460866824533992112136) (lf 3178785) (lf 3178785))) (node (node (lf 972878685320429704) (lf 10469408796) (lf 122057199960106) (lf 972878685320429704)) (node (lf 1126004373065261226) (lf 8265096208204882935862) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 7181475939) (lf 1130525562193559572) (lf 7181475939) (lf 7181475939)) (node (lf 3490133) (lf 7305703361494888349704) (lf 3490133) (lf 3490133))) (node (node (lf 12953329821) (lf 100059182432296) (lf 12953329821) (lf 12953329821)) (node (lf 8338874188302428700867) (lf 8265096213702441074752) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958125) (lf 1103490771094913056) (lf 1958125) (lf 1958125)) (node (lf 85770966990876) (lf 91268860657676) (lf 85770966990876) (lf 85770966990876))))) (node (node (node (node (lf 1138821) (lf 9060122664) (lf 738671705165348884) (lf 1138821)) (node (lf 1351717) (lf 102261695397928) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 9150539933640156676168) (lf 1630279) (lf 1630279)) (node (lf 2056439) (lf 1103489671851704356) (lf 2056439) (lf 2056439))) (node (node (lf 3020038157) (lf 102260353220619) (lf 7453376400973216923670) (lf 3020038157)) (node (lf 11068532859376786243596) (lf 837764094462738476) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040714443) (lf 136347495776346) (lf 16040714443) (lf 16040714443)) (node (lf 3285391) (lf 2007224) (lf 3285391) (lf 3285391))) (node (node (lf 46732801122309) (lf 15033524320) (lf 828759099465662500) (lf 46732801122309)) (node (lf 1387172460461588500) (lf 1117002666804314164) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14564368585) (lf 1130491476795719692) (lf 14564368585) (lf 14564368585)) (node (lf 3506477) (lf 6493929528659879837704) (lf 3506477) (lf 3506477))) (node (node (lf 88521223348365) (lf 8486403079600620503068) (lf 14497022040) (lf 88521223348365)) (node (lf 106115691405495) (lf 1026920777712959542) (lf 106115691405495) (lf 106115691405495)) (node (lf 1099008066820260036) (lf 1103489670912180246) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3514795) (lf 111059801817096) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 327691) (lf 7453205263087864905748) (lf 872488965)) (node (lf 30239724216359) (lf 1008922871206674472) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 126457259802696) (lf 1646665) (lf 1646665)) (node (lf 2040053) (lf 134702523793446) (lf 2040053) (lf 2040053))) (node (node (lf 81605370723245044590002182) (lf 1008916276754251848) (lf 765702099425329178) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 9150539918246993887276) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 136354743648356) (lf 14295916739) (lf 14295916739)) (node (lf 3260685) (lf 16443277380) (lf 3260685) (lf 3260685))) (node (node (lf 10671546515) (lf 16644137080) (lf 122056797306916) (lf 10671546515)) (node (lf 135802505339063) (lf 136347495645236) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832803997) (lf 16442818572) (lf 14832803997) (lf 14832803997)) (node (lf 3359035) (lf 7305631303900850290696) (lf 3359035) (lf 3359035))) (node (node (lf 4228112411) (lf 1008892084881145884) (lf 111063828348996) (lf 4228112411)) (node (lf 175926223028256) (lf 109963645616186) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076870067985174806694) (lf 137999849668634) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162479) (lf 6272568601973985820684) (lf 3162479) (lf 3162479)))) (node (node (node (lf 11074183301) (lf 109960223064116) (lf 108861583835156) (lf 11074183301)) (node (lf 26940786663461) (lf 1117015860944044072) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107553867) (lf 1026937270387376212) (lf 6107553867) (lf 6107553867)) (node (lf 206716307161204) (lf 1130507971483648042) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1187857) (lf 116557561544788) (lf 891817184522125338) (lf 1187857)) (node (lf 12819226795) (lf 9150593961442522431532) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834406036) (lf 1103469878763061256) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326231) (lf 1103512764146368586) (lf 3326231) (lf 3326231))) (node (node (lf 14563942549) (lf 774704903586414620) (lf 111061815083046) (lf 14563942549)) (node (lf 16711622839) (lf 8486340043499488362550) (lf 16711622839) (lf 16711622839)) (node (lf 1585320401457315872) (lf 1103478675661520916) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293511) (lf 7231871349203642138632) (lf 3293511) (lf 3293511))) (node (node (lf 10625612834976808796176) (lf 136349911810076) (lf 122059347443786) (lf 10625612834976808796176)) (node (lf 1597507) (lf 1026922976736215098) (lf 1597507) (lf 1597507)) (node (lf 893029) (lf 1103472079396962336) (lf 893029) (lf 893029)) (node (lf 3219847) (lf 7010483400919983849484) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205138888510980100) (lf 1105972) (lf 7969741119849947774998) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 94564040212524) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 182526178574348) (lf 15033172054) (lf 182526178574348) (lf 182526178574348)) (node (lf 2056413) (lf 1130525564072607792) (lf 2056413) (lf 2056413))) (node (node (lf 1450129) (lf 1138774) (lf 118757993938976) (lf 1450129)) (node (lf 12953460909) (lf 1116992771199516724) (lf 12953460909) (lf 12953460909)) (node (lf 48934106603593) (lf 1103492968507588616) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293473) (lf 7305541231908302716936) (lf 3293473) (lf 3293473))) (node (node (lf 50031738724379) (lf 819740900128636956) (lf 12349472816) (lf 50031738724379)) (node (lf 12685107373) (lf 9150539923744552026166) (lf 12685107373) (lf 12685107373)) (node (lf 7181459523) (lf 1130534358286712852) (lf 7181459523) (lf 7181459523)) (node (lf 3490135) (lf 882806691161735176) (lf 3490135) (lf 3490135))) (node (node (lf 123708011454621) (lf 123151745187880) (lf 123708011454621) (lf 123708011454621)) (node (lf 6778593349) (lf 1116998268757917760) (lf 6778593349) (lf 6778593349)) (node (lf 1007735) (lf 1103500666699710496) (lf 1007735) (lf 1007735)) (node (lf 819740903416971292) (lf 93467883945996) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 1138823) (lf 109960223064104) (lf 855765297221812244) (lf 1138823)) (node (lf 55528894341157) (lf 105560230330408) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687883331) (lf 109958277021768) (lf 56630687883331) (lf 56630687883331)) (node (lf 2056419) (lf 1103492970386636836) (lf 2056419) (lf 2056419))) (node (node (lf 95118293082253) (lf 1116994970222805003) (lf 8781623039076013375510) (lf 95118293082253)) (node (lf 95119232770189) (lf 9150422824656682041388) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101190345) (lf 9150612004428334268512) (lf 15101190345) (lf 15101190345)) (node (lf 3416479) (lf 1130511271360757822) (lf 3416479) (lf 3416479))) (node (node (lf 117108525670547) (lf 15301640199) (lf 7969786163542802956324) (lf 117108525670547)) (node (lf 30239992635415) (lf 1026937269984591924) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711950553) (lf 1130494775330652172) (lf 16711950553) (lf 16711950553)) (node (lf 3260721) (lf 720650709317664776) (lf 3260721) (lf 3260721))) (node (node (lf 846764701413179532) (lf 954848888681562140) (lf 7969885257028256448574) (lf 846764701413179532)) (node (lf 106115691372703) (lf 126456051843126) (lf 106115691372703) (lf 106115691372703)) (node (lf 1099008066820014244) (lf 1130514567211335702) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3391845) (lf 122054918258696) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409392645) (lf 900814492534374444) (lf 7969741118750436147220) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 1117009263874179112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 1008922871206690900) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147495) (lf 1130512369261789222) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433745) (lf 1117002667811340360) (lf 891803990382395418) (lf 1433745)) (node (lf 7449485359) (lf 1026915279752052780) (lf 7449485359) (lf 7449485359)) (node (lf 46734814781461) (lf 137998776573974) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244303) (lf 1103500669249847366) (lf 3244303) (lf 3244303))) (node (node (lf 10805764245) (lf 837755296490520604) (lf 828759099599880230) (lf 10805764245)) (node (lf 105015642841239) (lf 1117015860944044084) (lf 105015642841239) (lf 105015642841239)) (node (lf 12913153249393756454942) (lf 1103464382010146836) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244351) (lf 6272631650169745866760) (lf 3244351) (lf 3244351))) (node (node (lf 6375858207) (lf 10469720092) (lf 130855037943876) (lf 6375858207)) (node (lf 106115691421857) (lf 116560715481146) (lf 106115691421857) (lf 106115691421857)) (node (lf 61030076801099) (lf 16443179034) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391859) (lf 765688905285713932) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1105927) (lf 9060401204) (lf 765694402843852822) (lf 1105927)) (node (lf 1333091880732508196) (lf 15301640232) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7181393995) (lf 9150621005030519259220) (lf 7181393995) (lf 7181393995)) (node (lf 136905708437720) (lf 1130514568553513002) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2214731785) (lf 14227767307) (lf 13288128538) (lf 2214731785)) (node (lf 16040583343) (lf 9150611975841031946284) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 1103473177297993736) (lf 52232775721031) (lf 52232775721031)) (node (lf 3277083) (lf 14496522328) (lf 3277083) (lf 3277083))) (node (node (lf 12416458889) (lf 9150359765465805717532) (lf 7305703380186586021930) (lf 12416458889)) (node (lf 34638576115739) (lf 7379562420672666271798) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101321433) (lf 1103486372243030036) (lf 15101321433) (lf 15101321433)) (node (lf 3490121) (lf 91268592222216) (lf 3490121) (lf 3490121))) (node (node (lf 10625756967207516209168) (lf 954857684640038952) (lf 130856782774366) (lf 10625756967207516209168)) (node (lf 13356277955) (lf 1116994970223198266) (lf 13356277955) (lf 13356277955)) (node (lf 1941677) (lf 1103475377931894816) (lf 1941677) (lf 1941677)) (node (lf 3441021) (lf 7969714092754625363980) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13490004101) (lf 100064618528822) (lf 7305703369191469744150) (lf 13490004101)) (node (lf 837765199679471754) (lf 1116987273641361452) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5302214727) (lf 15301640278) (lf 5302214727) (lf 5302214727)) (node (lf 2007229) (lf 134702926594110) (lf 2007229) (lf 2007229))) (node (node (lf 1812127763) (lf 9329000538) (lf 828753601907441700) (lf 1812127763)) (node (lf 1466419) (lf 102261695397940) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 1103503963624030216) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260711) (lf 5534689829625983565832) (lf 3260711) (lf 3260711))) (node (node (lf 85232590831888008332066826) (lf 100066027552796) (lf 118759067680816) (lf 85232590831888008332066826)) (node (lf 12684992669) (lf 1026920777310191670) (lf 12684992669) (lf 12684992669)) (node (lf 15369789635) (lf 1130491477466808342) (lf 15369789635) (lf 15369789635)) (node (lf 3359067) (lf 999900281473581064) (lf 3359067) (lf 3359067))) (node (node (lf 1335331) (lf 426024) (lf 1335331) (lf 1335331)) (node (lf 125907571876035) (lf 8412724209487914467392) (lf 125907571876035) (lf 125907571876035)) (node (lf 1007715) (lf 16845635616) (lf 1007715) (lf 1007715)) (node (lf 85770967367708) (lf 972878683977744396) (lf 85770967367708) (lf 85770967367708)))))) (node (node (node (node (node (lf 286725) (lf 1116978477548142603) (lf 111060070252556) (lf 286725)) (node (lf 11476967587) (lf 1026920777309929512) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 126456722931776) (lf 125908377182341) (lf 125908377182341)) (node (lf 679987) (lf 1130496975964553252) (lf 679987) (lf 679987))) (node (node (lf 221195) (lf 1035927978913873974) (lf 999900282413105174) (lf 221195)) (node (lf 26941055082509) (lf 8264961094718503436332) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 1026943867054456922) (lf 7449862223) (lf 7449862223)) (node (lf 3162371) (lf 138001998348358) (lf 3162371) (lf 3162371))) (node (node (lf 12013723795) (lf 1026943867054456839) (lf 91270471270436) (lf 12013723795)) (node (lf 12282388643) (lf 12885426228) (lf 12282388643) (lf 12282388643)) (node (lf 103972048137830297584173128) (lf 1130534357481406472) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3162411) (lf 7305577260705321746440) (lf 3162411) (lf 3162411))) (node (node (lf 18143888236557) (lf 102265050841116) (lf 13154844740) (lf 18143888236557)) (node (lf 35738356244511) (lf 100062672404534) (lf 35738356244511) (lf 35738356244511)) (node (lf 59930162520101) (lf 1103475377260806166) (lf 59930162520101) (lf 59930162520101)) (node (lf 3539291) (lf 8191237149027105013768) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1335435) (lf 125353386082344) (lf 6051252713483388846100) (lf 1335435)) (node (lf 125355869642914) (lf 1008916274136809512) (lf 125355869642914) (lf 125355869642914)) (node (lf 98531217821735768159698950) (lf 8486511190180933402696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1728691) (lf 16443015204) (lf 1728691) (lf 1728691))) (node (node (lf 774704907479523466) (lf 1035933476472012864) (lf 101165807435802) (lf 774704907479523466)) (node (lf 130303739076749) (lf 900814489246040108) (lf 130303739076749) (lf 130303739076749)) (node (lf 1843345) (lf 1117015860944126048) (lf 1843345) (lf 1843345)) (node (lf 3227913) (lf 1130525565012131902) (lf 3227913) (lf 3227913))) (node (node (lf 954848892909928580) (lf 136347495776267) (lf 107763145932836) (lf 954848892909928580)) (node (lf 11437512784544503578646) (lf 123151745466420) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 50033349713947) (lf 1130507969470382092) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473717) (lf 855758700152045576) (lf 3473717) (lf 3473717))) (node (node (lf 8117414157133615890572) (lf 116558702215196) (lf 118760007204926) (lf 8117414157133615890572)) (node (lf 864796144299327646) (lf 864793389076840506) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 13208400238163494748198) (lf 16845553686) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408231) (lf 828743704692031500) (lf 3408231) (lf 3408231)))) (node (node (node (lf 9463472261) (lf 1116987273641295883) (lf 882806691967041556) (lf 9463472261)) (node (lf 127005875298467) (lf 136347495612456) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270279) (lf 116555346821204) (lf 14564270279) (lf 14564270279)) (node (lf 7986667575) (lf 16443031590) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302663) (lf 116557292945492) (lf 972874282441244698) (lf 1302663)) (node (lf 7449468967) (lf 1035922479141044268) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486509076) (lf 138004682154094) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3195157) (lf 1130534361642156102) (lf 3195157) (lf 3195157))) (node (node (lf 12416458903) (lf 1026906483658653724) (lf 891813892429758502) (lf 12416458903)) (node (lf 9076653869361651925158) (lf 136347495776308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15034212510) (lf 1130491477332590612) (lf 15034212510) (lf 15034212510)) (node (lf 3506497) (lf 7453223270889304653832) (lf 3506497) (lf 3506497))) (node (node (lf 14966579351) (lf 9150611967044938924060) (lf 8191327255104513048646) (lf 14966579351)) (node (lf 106115557171361) (lf 1035930175722438714) (lf 106115557171361) (lf 106115557171361)) (node (lf 109412288176133265261609002) (lf 138002265882650) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3408249) (lf 891789696731136012) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1122439) (lf 123154631229492) (lf 7010483406417541988374) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 868392) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13826089098) (lf 125351037190230) (lf 13826089098) (lf 13826089098)) (node (lf 1007723) (lf 16845717546) (lf 1007723) (lf 1007723))) (node (node (lf 11879456909) (lf 126453166162006) (lf 90170691190816) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 136350985551916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 65427317907527) (lf 134702523547656) (lf 65427317907527) (lf 65427317907527)) (node (lf 3473693) (lf 1130534363252768862) (lf 3473693) (lf 3473693))) (node (node (lf 972865490509791368) (lf 1026906483658752028) (lf 107763548586026) (lf 972865490509791368)) (node (lf 105015911276715) (lf 9150485880549023481910) (lf 105015911276715) (lf 105015911276715)) (node (lf 1013431976714764448) (lf 1130514567077117972) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391829) (lf 828759097586614280) (lf 3391829) (lf 3391829))) (node (node (lf 15100813471) (lf 94565113888808) (lf 15100813471) (lf 15100813471)) (node (lf 14161600707) (lf 9150485886046581620800) (lf 14161600707) (lf 14161600707)) (node (lf 16040911055) (lf 1103486373048336416) (lf 16040911055) (lf 16040911055)) (node (lf 85771235328007) (lf 7969732107153134878732) (lf 85771235328007) (lf 85771235328007))))) (node (node (node (node (lf 548899) (lf 10470121500) (lf 7305586274501646270484) (lf 548899)) (node (lf 15235080355) (lf 900822184887795752) (lf 15235080355) (lf 15235080355)) (node (lf 8412670170696942895236) (lf 8265096218100487585864) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2007267) (lf 138001058660388) (lf 2007267) (lf 2007267))) (node (node (lf 1400971) (lf 900822189384204346) (lf 8191210135125922136086) (lf 1400971)) (node (lf 11068262641749675245580) (lf 9150404810258172526636) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1958095) (lf 15301640282) (lf 1958095) (lf 1958095)) (node (lf 3227907) (lf 138003206307928) (lf 3227907) (lf 3227907))) (node (node (lf 29139004465171) (lf 1117015862219309152) (lf 7453250307880231714852) (lf 29139004465171)) (node (lf 1387172460461703204) (lf 1008916274136809524) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 136904298930389) (lf 134699569856524) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309867) (lf 675614712641273864) (lf 3309867) (lf 3309867))) (node (node (lf 1279039888305635340) (lf 105563585773596) (lf 13289062470) (lf 1279039888305635340)) (node (lf 11732417495893935505438) (lf 1008906379203444790) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 107598678076771388835266596) (lf 138001058545686) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408225) (lf 8191246156226359771144) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597603) (lf 9329000488) (lf 7010483405318030360596) (lf 1597603)) (node (lf 125355869642884) (lf 13422362664) (lf 125355869642884) (lf 125355869642884)) (node (lf 1035937878814244998) (lf 1026930673317609544) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 958565) (lf 1130534359360454692) (lf 958565) (lf 958565))) (node (node (lf 385041) (lf 954873081225707592) (lf 909815090625380378) (lf 385041)) (node (lf 8707709976289488486540) (lf 8265096202707324796972) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107603027) (lf 126459138850916) (lf 6107603027) (lf 6107603027)) (node (lf 3178765) (lf 1103490773510832196) (lf 3178765) (lf 3178765))) (node (node (lf 10256777044238822162438) (lf 16643981319) (lf 111061680865316) (lf 10256777044238822162438)) (node (lf 101717107957911) (lf 136347495612468) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765696388194831515674) (lf 1103500665357533196) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3408183) (lf 9127018504) (lf 3408183) (lf 3408183))) (node (node (lf 4228128799) (lf 85769021210652) (lf 7969885260326791331908) (lf 4228128799)) (node (lf 1581121) (lf 900822185827434554) (lf 1581121) (lf 1581121)) (node (lf 1071983720075411622) (lf 134701180551194) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457387) (lf 7969660049559096819724) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10000375941) (lf 100064886702132) (lf 7969876226739257507860) (lf 10000375941)) (node (lf 1035927981061849222) (lf 737320) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564270217) (lf 1008922871877861460) (lf 14564270217) (lf 14564270217)) (node (lf 136356019617974) (lf 1130500274902138922) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1695903) (lf 1008922874092453972) (lf 118759604551706) (lf 1695903)) (node (lf 12819243183) (lf 8412724198492798189612) (lf 12819243183) (lf 12819243183)) (node (lf 119311307415701) (lf 1103464381204840456) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227927) (lf 1130525565817438282) (lf 3227927) (lf 3227927))) (node (node (lf 14564139159) (lf 774704901304713244) (lf 7969885243834116915238) (lf 14564139159)) (node (lf 9076653868811560468630) (lf 837769592020877366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 1130494775867523092) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 6272640657369000624136) (lf 3211591) (lf 3211591))) (node (node (lf 53330676293663) (lf 126454307012636) (lf 130855172161606) (lf 53330676293663)) (node (lf 869299194305052832) (lf 1008908578226700346) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7315742821) (lf 2007066) (lf 7315742821) (lf 7315742821)) (node (lf 3506553) (lf 6125039685380314759180) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1122313) (lf 7113965579) (lf 6272631657866327261206) (lf 1122313)) (node (lf 102816082665643) (lf 900814488306352172) (lf 102816082665643) (lf 102816082665643)) (node (lf 5033730061) (lf 1026943867054456918) (lf 5033730061) (lf 5033730061)) (node (lf 1007725) (lf 1130512369932877872) (lf 1007725) (lf 1007725))) (node (node (lf 1187977) (lf 704519) (lf 104464342564896) (lf 1187977)) (node (lf 11879702701) (lf 100061598367796) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151126) (lf 1130511267736879112) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211553) (lf 630578716367486984) (lf 3211553) (lf 3211553))) (node (node (lf 972878685320413320) (lf 6863008536317934354460) (lf 882806693846089776) (lf 972878685320413320)) (node (lf 1126003273486450858) (lf 8412670160794827784246) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 7181492323) (lf 16442884116) (lf 7181492323) (lf 7181492323)) (node (lf 3539285) (lf 7453277314084833198088) (lf 3539285) (lf 3539285))) (node (node (lf 15100813469) (lf 116553870114856) (lf 15100813469) (lf 15100813469)) (node (lf 1613893) (lf 9150539929242110165056) (lf 1613893) (lf 1613893)) (node (lf 1958065) (lf 1130512368859136032) (lf 1958065) (lf 1958065)) (node (lf 85771235426332) (lf 7010528436916257636364) (lf 85771235426332) (lf 85771235426332))))) (node (node (node (node (lf 1204357) (lf 3489988619) (lf 747678904554307604) (lf 1204357)) (node (lf 29140078370853) (lf 1116994970222805032) (lf 29140078370853) (lf 29140078370853)) (node (lf 47834058006599) (lf 116561655005256) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023651) (lf 1130511269615927332) (lf 2023651) (lf 2023651))) (node (node (lf 3020005381) (lf 102263910252602) (lf 8191246163922941165590) (lf 3020005381)) (node (lf 97318390292645) (lf 837764094731173932) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 868442) (lf 14966972615) (lf 14966972615)) (node (lf 3293443) (lf 2056376) (lf 3293443) (lf 3293443))) (node (node (lf 10182981046450943836164) (lf 125351439925259) (lf 7010555471708161441828) (lf 10182981046450943836164)) (node (lf 1499191) (lf 13422362676) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 1103472078054785036) (lf 16711885013) (lf 16711885013)) (node (lf 3522861) (lf 7305586267904576503816) (lf 3522861) (lf 3522861))) (node (node (lf 103914654638221) (lf 900805694495195164) (lf 14899675230) (lf 103914654638221)) (node (lf 106115691405487) (lf 125356540198966) (lf 106115691405487) (lf 106115691405487)) (node (lf 1099008066820260004) (lf 1130511268676403222) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3539297) (lf 8191327221019652587528) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1409359877) (lf 94561490010123) (lf 7969714097152671875092) (lf 1409359877)) (node (lf 56628003282983) (lf 1026937269984591912) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166964805) (lf 1117002666804592712) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007269) (lf 138001058676774) (lf 2007269) (lf 2007269))) (node (node (lf 1187979) (lf 1026930675263766600) (lf 792723697592205338) (lf 1187979)) (node (lf 3288719403) (lf 116559775957036) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 15435907174) (lf 14295916691) (lf 14295916691)) (node (lf 3293453) (lf 1103512763743715396) (lf 3293453) (lf 3293453))) (node (node (lf 12282159251) (lf 774704900767809564) (lf 130852890460196) (lf 12282159251)) (node (lf 101717107859607) (lf 737332) (lf 101717107859607) (lf 101717107859607)) (node (lf 123160135106716) (lf 16845471756) (lf 123160135106716) (lf 123160135106716)) (node (lf 3391803) (lf 7453205256490795139080) (lf 3391803) (lf 3391803))) (node (node (lf 6375596059) (lf 1035913683048022044) (lf 8191327254005001420868) (lf 6375596059)) (node (lf 175926222913568) (lf 954865381355978810) (lf 175926222913568) (lf 175926222913568)) (node (lf 61030211084363) (lf 134701583253530) (lf 61030211084363) (lf 61030211084363)) (node (lf 3285391) (lf 7231799293808627335180) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 109955995041803) (lf 118757188632596) (lf 13221666949)) (node (lf 22542605918217) (lf 15033172008) (lf 22542605918217) (lf 22542605918217)) (node (lf 7181295691) (lf 9150611997831264501844) (lf 7181295691) (lf 7181295691)) (node (lf 1693419988264583256) (lf 1103489672254357546) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1140957193) (lf 1117009263874179083) (lf 972881979022753818) (lf 1140957193)) (node (lf 16040452267) (lf 123156845821996) (lf 16040452267) (lf 16040452267)) (node (lf 9002984002601856041108) (lf 1130491476527284232) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162395) (lf 1130534361910591562) (lf 3162395) (lf 3162395))) (node (node (lf 12416360585) (lf 774704903854850076) (lf 118758396592166) (lf 12416360585)) (node (lf 16711688377) (lf 837769593363054646) (lf 16711688377) (lf 16711688377)) (node (lf 193520556818464) (lf 1130500273425743892) (lf 193520556818464) (lf 193520556818464)) (node (lf 3342663) (lf 7305658325498614562824) (lf 3342663) (lf 3342663))) (node (node (lf 10625756950164884652048) (lf 94561490010152) (lf 130855440597066) (lf 10625756950164884652048)) (node (lf 4765294659) (lf 125356808634426) (lf 4765294659) (lf 4765294659)) (node (lf 7315693613) (lf 1130493677161185312) (lf 7315693613) (lf 7315693613)) (node (lf 3375485) (lf 7231844329804901122060) (lf 3375485) (lf 3375485)))) (node (node (node (lf 79791760605864921497911300) (lf 425995) (lf 91269531746326) (lf 79791760605864921497911300)) (node (lf 783720904639398026) (lf 1008900880973856812) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1495254454881517580) (lf 1035953265466703958) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 2056381) (lf 16443113520) (lf 2056381) (lf 2056381))) (node (node (lf 1204243) (lf 126452897726554) (lf 130852622024736) (lf 1204243)) (node (lf 11879686289) (lf 12214255668) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882133) (lf 1130514566271811592) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162407) (lf 7453115184498247565320) (lf 3162407) (lf 3162407))) (node (node (lf 50031738740763) (lf 8486322014807327686684) (lf 104465416306736) (lf 50031738740763)) (node (lf 12685107357) (lf 116560447045686) (lf 12685107357) (lf 12685107357)) (node (lf 7181459491) (lf 134700240945174) (lf 7181459491) (lf 7181459491)) (node (lf 3178841) (lf 891813890416492552) (lf 3178841) (lf 3178841))) (node (node (lf 12953329809) (lf 125351036878888) (lf 12953329809) (lf 12953329809)) (node (lf 55531042054213) (lf 12885606464) (lf 55531042054213) (lf 55531042054213)) (node (lf 974947) (lf 1103503965234642976) (lf 974947) (lf 974947)) (node (lf 837755301926486044) (lf 7010555458514021908492) (lf 837755301926486044) (lf 837755301926486044))))) (node (node (node (node (lf 1204359) (lf 116557292929064) (lf 882786895388688404) (lf 1204359)) (node (lf 55528894275589) (lf 12885426216) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630687948871) (lf 1117002666804428872) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056403) (lf 1130514568150859812) (lf 2056403) (lf 2056403))) (node (node (lf 95118293049477) (lf 1116994971498381370) (lf 122055857782806) (lf 95118293049477)) (node (lf 103915728511141) (lf 102266124582956) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695945) (lf 125359358771296) (lf 1695945) (lf 1695945)) (node (lf 3449251) (lf 1130512370872401982) (lf 3449251) (lf 3449251))) (node (node (lf 10537312389) (lf 15301927012) (lf 96768029491236) (lf 10537312389)) (node (lf 34638307581975) (lf 116555346772020) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885001) (lf 1130496974353940492) (lf 16711885001) (lf 16711885001)) (node (lf 3309873) (lf 738665108095582216) (lf 3309873) (lf 3309873))) (node (node (lf 990879889489035404) (lf 8412670146501176623132) (lf 8191246185913173721150) (lf 990879889489035404)) (node (lf 105015911309487) (lf 12214681654) (lf 105015911309487) (lf 105015911309487)) (node (lf 1892455) (lf 1103500666028621846) (lf 1892455) (lf 1892455)) (node (lf 3424613) (lf 130851011411976) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483134469) (lf 900814492802809900) (lf 91269397528596) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 14227767336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1477229061188665412) (lf 1026937269984608340) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 8121147479) (lf 1130514568285077542) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695889) (lf 1117002668079775816) (lf 792726996127137818) (lf 1695889)) (node (lf 3154468903) (lf 94565114232876) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 137999850315814) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260687) (lf 1103503967784779846) (lf 3260687) (lf 3260687))) (node (node (lf 10134659209) (lf 900805692213231644) (lf 7305703377987562766374) (lf 10134659209)) (node (lf 100617327796375) (lf 15033172020) (lf 100617327796375) (lf 100617327796375)) (node (lf 12913153249393488019486) (lf 1130485979774369812) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3277119) (lf 6493992579054663139336) (lf 3277119) (lf 3277119))) (node (node (lf 10805829783) (lf 8412724189696705167388) (lf 7969903275824812474438) (lf 10805829783)) (node (lf 106115691389105) (lf 102260621885498) (lf 106115691389105) (lf 106115691389105)) (node (lf 61030076801067) (lf 16845832218) (lf 61030076801067) (lf 61030076801067)) (node (lf 3424627) (lf 792710503452590092) (lf 3424627) (lf 3424627)))) (node (node (node (lf 73735) (lf 5771788299) (lf 855766396733440022) (lf 73735)) (node (lf 1333088032240467976) (lf 126450951569448) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 58829979639883) (lf 126458065109076) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905708437688) (lf 1103500667370799146) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3288473609) (lf 9060434006) (lf 14496235546) (lf 3288473609)) (node (lf 8781505959783715651750) (lf 125355869110316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775720983) (lf 1130494775062216712) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293467) (lf 16846094424) (lf 3293467) (lf 3293467))) (node (node (lf 14563942537) (lf 94568469331996) (lf 7969786166841337839658) (lf 14563942537)) (node (lf 34638576050203) (lf 105565330604086) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321377) (lf 1130507970007253012) (lf 15101321377) (lf 15101321377)) (node (lf 3195211) (lf 6494019600652427411464) (lf 3195211) (lf 3195211))) (node (node (lf 10805829789) (lf 94563771711528) (lf 10805829789) (lf 10805829789)) (node (lf 13624713411) (lf 12483117114) (lf 13624713411) (lf 13624713411)) (node (lf 15906676909) (lf 1130496975696117792) (lf 15906676909) (lf 15906676909)) (node (lf 3473789) (lf 6125057699778824273932) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13490069641) (lf 100064886997046) (lf 7969786155846221561878) (lf 13490069641)) (node (lf 1417261) (lf 11543150636) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 1117019159478976598) (lf 6375989323) (lf 6375989323)) (node (lf 1941725) (lf 138001461477438) (lf 1941725) (lf 1941725))) (node (node (lf 5570256915) (lf 136348770959450) (lf 7010510435711887654948) (lf 5570256915)) (node (lf 3691421747) (lf 1116994970222805044) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332425) (lf 1130525561388253192) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309863) (lf 666607513386516488) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897477251082) (lf 837755298369716252) (lf 130853695766576) (lf 85232590957989897477251082)) (node (lf 864795044787617948) (lf 100062672371766) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15369789603) (lf 1103472078725873686) (lf 15369789603) (lf 15369789603)) (node (lf 3391835) (lf 12349145096) (lf 3391835) (lf 3391835))) (node (node (lf 2617548835) (lf 837769590141796392) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 8486511185782886891584) (lf 125908377182403) (lf 125908377182403)) (node (lf 1007699) (lf 1130534359092019232) (lf 1007699) (lf 1007699)) (node (lf 85771235835932) (lf 12349177868) (lf 85771235835932) (lf 85771235835932)))))))
set_option maxRecDepth 524288 in
private def p34453 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10a616c806b0852081497982d91dd619dc3369283035207240e281c107a60e9418b92e28d2b1a5405a52fd8f861b3a971c08d25c64bac73592f9857a363c6f28dbf00c203f4070812b25f24bee36792f78f861af234ac6950d7d4a0e16c928308520814046806b01a60934978c61d0c2a122c2d5471f816a1b0417486998d321c7a977d2ef1b9a06ec6bc52ef836606dc6d152ed8b823672975c087011236e2973c2050d130144112442985b20234971806b1dd619dc339866d055610a41d483ad075e0cc41a0928301a61a249738e531b1e39ac6df82c30366021c23d808d00c24a7406f92fb19d14b9e7358e0f0502394a6a5c7d30d951a2616c866d075a0cc4977804725d910a697386770ce60b6404692e3055601ac77586750c3a185405d81a9039207140e092f101120b0c6a586890496093419892eb008e020405081a1023200c421485aa9a9738246c08db11bae38940708487257602340c181850142013c6a546899dd60b6404692e325ce4bc41618089038207140e481a9017619dc33982ab0d1237846c58e75090e4bdc67292fb808e029295dc06125754bde030803901ba4a6603980b525321a92344ceeb05b2023497192e725e208040e081c5039206a406786770ce60aac035828125e61a2404680ab01c21a342338df28d130b0c04492f70e321a2435c92f99b1e3a4c030848701694bde16182e6a5eb0b6403592f38662092a978c2d900d6092c1988e528dbb1edc36e468d8586022424085c1159209a4384868d0d7602d40708dad0a4a37e2977c6770ce60b6404692e3055619b41d483ad06624a0c1e981ed01414bb670792eb9cd6096c67452e9805e033c0e481c508d6362c6c08d791b3a368c14085c10a4a2b22973c6770ce60b6404692e305564b9a941c6770cda02ec0729282a5cf0064972c08d01d2029270bce1719b610e470d52e38cda082c13e52e18b3e109a96fc21b18dd4b7633683bf25b70cc41d246958d2a1b4409546918572018c33680b5253a1af41d78691074a1bec18b823aa5b30ebc18b83a4a5af023405152afa55e1bda117d29d252a08ba96ac1b302554b4e3e986f6a5a31f5436c52cf8cee19cc33682af0566023c16a92caa59b0acc965c20704f91d363e9874ca5931f5435d52c7838219b416792c587860ea2961c6ed03ad4ae607e806125714b0694c86ec9aeb35d40c3808d1a754a46310861500d201ac1a59290a57f02ec17d52bd8cda07041e083a8a57703f405a92b98d721aec35e86890d1a1a4437686d90d9e075c0be853b02594ade0ab81a0a56b1b443db86fca56704ac03992b18d964abe3e986a48d8f1f5436352ad8fca1eea955c66d2543023c95052a98d321bfa952c52525494a9e0ae8d06a54b119c76b52a38dfe02d434c86c0a5430b5413c422fa4163b9a113c227003208ba94fc20304754a76172929b816a1c6494cc7d30d7135d60c18185030e35d469d9297809e028294ac48308fe4a4e76384911dad4a4633680c701920eb2947d2871c5d4a36336928b817602f41d6528980d60b64943c20504954a1603582d9040a0932941c3d307514a0603683dd085d49fe00d927d805e089293dc04d24191f5e3eb8670874f125c2a643a5874e03341d252798cda0b742f58733819e0ea2351c6a30e6548969128734a4ef08341078628a0eb08e483a52758a2e18d41ab8660a4e718d4289865ca4e318f4329526f8f8e1c8e3ed87228d3f1f2434f8745076549b607981faa4d7192c934c63506aa197a933c643083613b292fc64b0c6a0d5433045578ce2155c92f87d8a4cb192c31a83530cc11a863c986a10e8e0ed2396c7e50e59498e28f924ea4c3154c3b3925f8fb61e3a92ec1d10769496e0f59254a4b3155492bc1cd24ab04840d052258fca1c823dfc3110e4b19c491287248efb1efc30447698f961da2370c77d0fca1b82929c76524a31f943be524f8c6a19723b8c4ed0eca1f943b8524d8dca492e3e58724a4930be417880d2a48f0b4c13b52458ca6154c921c7c90f961e42920c6370b2a19fc269523f8c6213d425684c0a47b005c016840aa47708241039232a4730dac919808f040e0b5413b4491812212441f2846aa46f0b9c91ac6f70fa61c621b7c66d06ea0dba919c66d06dd48c61bc8684a45f01b4215522d8ea648ae3db86d0a45303140658030a44f19c43cf92258f961f72911c06d092210aa910c06d0cba1924219521f8936034a90ec1050971486e05c80c703f5198e31a8662a43319b45ef521780ce03b404052158ac61a12909c55b0d09484667b852519fd483e3368bc088cb02441ef84648a8f122c036844107ba10b22a1c547019e150a906c06701de1134040520b8386157c904c48d0a91481e033848b089210b2232c48908c948162458449085547be33883b30fb21f6c3a1469d8fba1a7c39287d90d3a1f1c8f752038cd211742e892018a5219c43be91ff8fca1f5a8fec20b04e9172633485d108ba17228fdc62d0caa162c3e3879d8fb61e728fcc6710e261ee43ef51f78cd2117429751f58c4618642d885ab05b6092a8f9c62d0a0a196232bc62d0c82195a8f8c4b5096e00c28f7c6570bf60c3a8f6c66b06060e0c1b051eb84160b4c12951e98cd214ec2588528a3cf13e48ef51e5a3c62d842828b7aa3c713ec27e8b62a3c308e412e46538c5a194a8efc41b087d) (ReplayFast.packedGroup 6 0xafc6dd93a51b7136c6066825904ae36c46dd53e1819e030423353dfa5fe39729eec2c1056e39b29edc0cf019a11f42408ec11dce4f662d485eaa7af17bc71953d588fe121c24192950bd616a49e9c4671d754f461648e68a79f0ec41754e17819e030402f806f1c3e12442358e1b07aa0f7c2748e1708414f369cd92871c0d4b8606780cd018e0304750849108d63a7c01783d509d24b841295287819a031c943528f862e0334063928ea797096c71553c9819e033406380c100be12442358d9b005e0f541ef82531b2e167c981c43908454b8e2cf824ca5670334060866d253e08ec9818dde8d57017c355878b0dfe08ec005800725651aae02f86ab0da64b8a9e3c48725294bde97b8240a78b119c76753c39be612446f753c19c564e5c73353bf816a0e4435f87b70e7d4ef66ef93971bad4b0605a92c103b54eee05a86b90fa61c6417553b99cda0c7c6c553b7857e080c04486bf0dfa02d4121859f0bc617ac94a8ee6a76b03f40d9808906be0c7c0bd938f27674bf436d53b1a6522ea2964c011016a4b2434552cb8d82099c387c78b0e1d38263368e091c9e023c96553af86664d5a9d6d3ad1ba54e5e1039396a75b0d7c73453ab88d639c29d4c207055d4e9e1658e308eaf1d043ab53a5811a19b414c8278a747014414e93a1840e08929cfc6bb01694e76727835f1cd94b6e33692daa737023c9b653998306061c9b88d24a72f19b4047829704f54e5616d85f2a5eb081497a4d4780aa351a9c9c35f02f54e4602f80d7013601d499a86b2a71f03f4095538d86be099a9c5c4b10a7614aa9c4c53b193d4e1e0359358a70b0b3c1d453838112099a9afd35f01694bc62f392f0a7030b2c13e536d8cda4db29bfc61d0c1a19cc2cb47378fb61cda9bec05f01ba06b40ea812b26f74bf4378449d8a8612742a6537980da122c9bbc3dd08551ade387878b0d6d36c66d8937581ce0a8417d5371811a4dc29b9c6770cea068449489d113ba4dc607382a126254dbe3e48744a6db082c169827ca6d710e46e153698a9e150a34bc70f00221e2c34b5367854202929b2c2cd04954d8e32a93618ce21f1c3ed87d88e071c9c3dc8702a6bf1edc35f535d8cee05440ab83cca6b719dc0a0813d07994d661669286a6af19b41df83a48eff1f6c3bf47c98f961f229aac48d0a991d9e3ed8766a6a718cc1808310a6a311ac750534f84fa3952994c3af265248629a2c66d26522ea2997c0630cda4a7c11d93031b714ca65cf838318114c3e180830ea52f3a842408eac8d3b1a7433846918d223a5a908d21119a548de24780d2953b120c23f932e8d230b84348933305ba4af433b867510222a740d089eb02ae0b84999923704b6340a91bce4b05ba20440638331049608147154d47840a089254ec95f0176030454e8d0b1a6e37440c38dfc9a1702ec0609296953b029c4eec9dd153a342c0c28d10953b062c0c38d4293bb351c6d681891a291a4633b86750c1a187c9a282dd257a4d4491b816302ae13549a6881101760684987895f0d22036c4ebc0e11a292046336934e8d230e04332866d0d2209549a98acb153a29f40ba863326511a46955881113ba1a444eb81131aa54d4e31686650cda095454f8acd14fe05d4994534d8cda0d5c1aa83a4a46f4d344f5469185ba0ae403182030d2211ec2f5859f246e4c029a8d34505ba19b40d4934f875a0d441d4532986024ca29a6c2591a054c6e98d8d79035635f29a5c12b01fa03e46a1534984d24d1e05a92c90e111c1e3e98706a68b0b8498c5343839215329a0ce5d0922396a99fc2030b42090a99ec7c30df54cee06f80db19954ce612a825919b54cde37893358f861a9a98ac06304b24c52999c4291c954cc62408485265f38fc2488e3ca65b018405a92fb02654cae0ae8cdea6530c3c91283628e6b1f9439a53278b423b12992c0cf07594c8e0488466a643038406f8cd6a63f18cc187926f0ca94c7604680a4a63706b40d98daca63319cc2f9531789be31a298ac03700e54ab633686210c2a070495e834b07594a6e71f85a11d751ac63ea86b085cf4a6c17351ff8c1219c48ff87ba8f37162c30492ad0f354c4e02880a08df31be4988c7d50e114bde97b86faa61f023402380a0a61b19dc33a8145261704fc0d053098cee19d4023804903494bfe24492fe8d8712042428eba8d371d5c05a869b0d854c1e3e187508eab1bfc3c58754a60b018c0328e3ca60707f413e5301840608f297fc08d08cd4be61ed84e9084d4bce24084851ce212447374e6b8b820f6c29284628d1b1244760442988524b3c9558eeb0d1a39ac7295283890e482c7314e6b9dd610a434682d90cee19b40448e6b25060f4c1d283a9062e0d040d481c925f14ba66e284911b8d4a0e7358eeb08521a3496782d90cda07041d483ad06824a0c69252e380e6001409552839b1e01ac6df81b300c2036c14183af0586022494180f301a611ec38f5283812221142e08e8a9cd73bac2148e6b0d1b4b3c95582d900d619dc33a866d06624af41d6824b0182033c0d481c9005e07f410281a308d64a0c3468de11b7634847048e4f1cea39c40c38525050a255a346c06125d64b8c974868d05020a0c68c52e9857a37cc6968dc71d9e03840c3848725754b8e33b86750346347c7038db91bbe39747318287030e14944ab5283838a030495592e91b11)) (q (ReplayFast.packedGroup 6 0x2e241c18bcc8067000c6ed81c31c8a2a740668129255a38e46da80870352033c060805f0cda00cc718827d04f200bc13f846b1c7e14945fd82f51c66037c15d871e8067000c6ed80cd02524ab471c8db50cda0d7c5d580cd0252000c6ed92ad1c720b040e18e45153a07840198e33079238da019cdb5010e06a405d80c100be037c38f827f05060a0468e93131c05000e1c593c11c96072406e81a9019e030402f823f1a4a1c6c01986f10de61f0c3db868f0d4e1b3c37d86bf0e3a000c0398259046a08c46dd8e75010e03f405a801108fe0f549d5400381ba06a4067805f00060014096807b04b208d473a80b508fe4c8c738407b81ba033c06680c700be01ec21a86cb1c1239d415f930109d2167c2188e6e8d97037473940339a4a03740d4805f03aa060c6a186cb0fa61a9438c8d5700e600cc01a8dcb1ce70ae41754dcb817603040518d209aaf096473c4d43835203740ea81db0cda08fc18b83a50cee073469283d30392350c12c8dbb1cea06142a88d5702b639ca6a1c1a901ba07540c181db0e3619b411f8317074a19dc0e68d2507a6072405d80c100be350c07e8187025a3a3c6998e2500a2028a6a1cdcd0aa23a3c6e5812d01f2056c6a1471b8cda349406e81a9019a030402f82571a9e1a9435387d30f861b2c378871b03b6075495c8dbb05720b9413f828104f236e295cc183039206a407e8185030e04b47478e751a6635b415c82e504fe342a747c53b149d349611f8317039203740d480cf018e017c9ab8dbf1d26021c07e8d251c1e00e40ff8d4f0d4a1f4c34386cb002204b41ea84e909be3a1c7478447085534966df808701ba06a406780c100be4e5c9cc8e5325720afc05a847f08ce3a2a11fc1a91c5634946dd8dbf077e08fa692c1a91c56037402f808701fa4e3c9be86cb0da2060c0c387d30f6e08fc35286bf0dfa353c9f283bf1a49353e02f8257007201ca692cd2526e2383a1c5d3c101ba06a402f838b1a9e38ac9f38dc11cda03f49c7937d0d96060c0c387d326ee349c352807526e200e470953e783520e2c6a793c101ba073406680c100be19dc33682c50d56095c9f382791ba203f49c7937d0d9e060c0c387c3047e1cf41e7838d06be347c9b88e06a7cf353c1c581cd0cee08fc9b3c2f5079d353e1c581cd0252072c9e080dd0352033402f8db51c7203f49c793e726fa1b3c68e8183030a1f0c6a7873d1a164fcc71882c11c870d7c1c6438b839a04a40e593c101ba06a4066805f26ce36d471c808701fa38dc9f38d1d0716060c0c28d4f1a1609fc9f98e3105820d7c9fb93711c06056c01c82011c86099c38587090f861f5435386cf0dde01d409684f903b54fde6da8e391c620d7c33b83cf27eb19b45d553f384fe017c9d2829d1c66380c15d825b00720b9403993efa66a1c6a1c5d3e71a3a36d49e080dd03520334060866d03aa4ed4379838b06be1edc718871d04fa09e49d2820704fe38cc701825b05c94f9e6da8087278203740d480cd018219b40c381d5276a1bcc1af87b71c621ad413c827f006a026a9dac0fd010e4fac0bd5367839a03740d480cf019a031c02f86770cea0c7c6e0934f010e03f49f381830342068c9da81d5009e0f3c37886f3274a1f0c3db8e550d1e1a9c36786bf057e04b405a936700ea004421a841707aa10ac74f53678176030401c93671c254f9e18f93eea78319b41d793c1062e0e949f3831f276a4fbe9bb81cd0252072c9f985430a9e4fba9f9c0bb018200cc01a80a31a4d4fbe6e080dd0352017c03a86a70f861bc49f781d6a69f0334060866d03fa080c9a75377839a04a40e5843526ee3a7421e8ea527e315742a153779b8203f40e68129039603740d480cf0176017c9bb812d0d961f4c37693ef03ae153c25453ef817603049f6c185030e357c9f18d26a6ef033c06385430aba3a9427093771d3d4ed63368317074a0c7c6e080fd039a04a40e580dd0352033c063805f03064fb40eb86f10f861a9c36793b5025a10d42a1855d1d4a138421e8e9f26ee3a729f6c1cd0cda0c5c1d2812926d2072a9dac6770cea07340d181830cda0c5c1d2831f1b8204a40e5853901ba017c03a807b007209649da93b8a7d71b643ea86ef27d34da40eb53e7875e19b49e08317074a03740e681a900be19dc33a8db51c72021c07e83831c6e4f9c0c181a102f604840ad86db0db22ef472187c30faa1b3c377812d09e6075a9f3cdb5017603043368987030a061c6a78d1d27c7013c05153c1875e08fc7254db1806a4f8a11fcdd1035238ac6d880dd00be021c9c786cb0da21f4c3db86a50d7e1bf411f8d2127ca00d412b80729c57037412c82b90d5508fe02f81a9271e1b443db86fd0d961f4c35280dd019e033471593c10d5601cc163800700724edc11f859f0bd54f0612b93c0a7c7061c04d53b79cd24e5c7174e2b80be06a49c786d10f6e1c3437e86bf010e037406780bb019a080c15f80b50486167c17d85eb04fe09a413393b70bc60d7c0e48eac9b6303740d480cd00be36c4043938f0d961b443e987b70d4a1afc37e93e304b2095c9f293751c554f960d480cf019a382410182bf016a090c979859f0bd639ea9dac0cd274a4dd47128e0703924ed470953e381ba06a406780cd00be1aac03982b9057e0b1c00380391c1208fc9d2859f0bd639a26d8c0dd035203346d886ab0572) (q (ReplayFast.packedGroup 6 0x9f473146f793fe033c06680770bd6167c00181bf0352030402f866d1b621bdc6d680dd1aae39b413e802f03fa11ac386808b1b8d39b69758db904061c326abc47f09064ba237bcdb113fe033c06680770bd6167c00181bf0352017c04386f71aae3824386847f09064f0a704c0df0bde37826abc0cd018219b40fe82031aad1bde0438db11b1627fc06780cd00ee17ac2cf81a90182017c30e86150cda03742d8841509221bdc0fe8007040609f49a0847f25311bde386823d08fe1bdc3e985ef0e324f3c7384db180ee09642f78e789b17000c0e28eaa9a3311fc2418ea109223a7a4ffc077000607144ff82c5057217bc73649ff80ee000c0e28e3905764f5a03bc003038a01dc190c321058e0b2471c43219c9a0b14756407793fe000c0df81c5006606a406680c100be19b403b8e4d1ba637fc7568ee7252a021c05a86b90fa61a941908e6904fa081c6a78e2e8643374c04381a900be4a5405a86bb0faa1c2436c80cf017603041af820304ce09fc6ba92a502fd01de4ff8003038a00cc1908e451d4e373403b8e6306be346424084850d1b1a347674d1980ee398c1018dcd010e06a406780c100be02d435d86bd0faa1f0c384875104da1704767849108d63b041ea83df0b424c0c75940779b9a021c0d480cf019a031c060805f0cda09f401781fd040e11ac7128ecf04ae00e4240870d016a167c2d086b91d821f4c03b432193fe000c0df81c50352017c33b84871a320f3c1908db1010e02d435e87c30ea2362c7048ddb1c7238fc9568e329c130334980923504b2095c70453018cee07140df83cf019a030433681fd03fe4d3c13e8e091bbe3974956c3b1254714945fd5235890e06a402f8087016a1af43e186fb0cee07140df83cf0e1a08ec2d08317255a4a8c91a8df30a4a01ea956c59f019e033406380c10cda3a7c72a827d005e10ca951d235076236ec03d5235810e121c5fd92351b7714947384db18cee000c0e281bf079e121c0d48db51b8236b46dd8259076222ac91a4321800607140df8d19090e06a404483211b6a37046d68dbb04b20ec491a4d199a32374203bc6a500ed346624389ff000606fc0d4805f010e02d435c87d30d4a0c8468c8ddb1a9e4ef268cc48713fe06a402f8087016a1af43e187510642362c35f87b70f121ae43e986a50d5e000c0df80cd018219b495192ad1a32149472e8279274a09fc6d88d2c9a3327fc00181bf0352033c063861d0c2a14f42a88d191cb6398422392b38b5a10c268cc0cd0cee19d49d29397034626f40c38d4f1a314ab633b86751c7e38c429293a5034634740c389bca547121c4ff81a900be021c05a86bd0f861d441908d8b0d7e1edc3c486bb0faa1d7c00181c50c3a1854332866d082a16d49518cbf1c7238fc29283db08c62f342a08c930ade16dc1ae84e709c647fa951c4870352017c04380b50d7a1f0c37d86b90fa61abc06680c10cda1684703827d04f24e949cb81fd04fe08f412b8db11a31381e72e85251925362e06780cd0182017c336845308d600bc1ea83df04fa39647188d8b26810c8624389ff0352017c04380b50d7e1edc39f8003038a033c06084670641362e2d09302864306a419082351d410c86332866d06be2f341c98bdf0a4a148c2df85b91c7e331418cc321063247fa39ec66d0e7a37a2692c5c1179127fe00181bf038a00cc066866d01ba037c06b8dad1bd237e46ff8de11a2a4e9497f8ddf0e7b37cc1af85c10a4a2f22386d2a30479000e0018da6847f037c2f78d8a846b1494117c5c1192d00ce00181c71b4d000e0d480cd00be188430a8129000600cc11f8d2507020b1418f834f255a4c0411789ff01ae08d40e1870d2566345437d93a50f86377c39e8e42846b0e0409481cb063e0b1406680c100be19b411a835f257208ec0fe81ff04fa38247038d1f26e207845af52b983524ae24ffc1a9063e0b1495686aa8e3b120424293c2845f000c019823f1a4a0c7c09486210c2a0e041a792ad26020b1402f82e101be4c4c117870d0e3a3b9a386c31f255a4c041c0867703860f3c386471d810e0b14336871d1cc60d7c4ff471d8352033c06680c10cda09f413c802f04fe11ac94e84811d9d08be02f82c5063e4ab406f93132602021c0d480cd01821c7411a822f090e4efa117c66d045e4eb413f8278a627033c06685eb0b3e39cc1205301858a06a406680c1265e4ae637d87c30e7a0e42956cdd104ae096418f866d255a37849de835f16b54ab612b8259063e033411a835f1c124ab41e48b5ea55b394c9cb8e0ea46b0b1c02f80df27753a3e15c80cf019a17ac2cf823d1ce748d41754dcb85ea4aaa6abc27d1bbd350e0e181c91bd108fe11f8d25800604a40668eab255a37f203bc42d086a01da3dec7db0f7a182238ec05f03524acc37f878b0da64e3a11fc3af0066000c09486210c2a0e041a7823f07163b94386c087063e0b140d480bb019a017c0e1938f0da21edc37e870d2566096412b8de1277a0bec101835f0e3709fc13346cb8f861b3c9c7438b9b9a070c6d6423fa6520c7c5c4823f170613a46e2849108ba371a11fc381025214e40e58b89046a05d44be81e3172614ec5c142358cda2d6a019c0030252033c06680c10c4218543368db51bb64ab40e1834f1c723914019807b0a4a38fc248846b1c7a00bc274827d1c620d7c5e2407b8cda) (ReplayFast.packedGroup 6 0x1f543af8e6d1cd63a82736c00327364bac6fe81a900be03fc6d68ead1caa0b0c05a80cf019a031c060846b1d660f7c74e417181fe36b4001939b25d6017c0ba817125c207340df81c10e3a364c72a8ead09d20b0c63485c11cd94b866af81c91b5a357c77581c500064e6c6c592db85864a3e6c48e631b1f13a46364d8b9abe0714019800325ba37f49cd92eb0352017c05a86bd0f861b3c6c7846309d23a4a6afc18301fe37f46d6803300064e6c97581a900be39547568de9058606140c380b51abe349c35d93711a161f54709827f0d161c246c54e1780064e6c975826704d608047178e250b82385a6a9cddf030a354a91ac5b90b7e0c6a6c0cd891a1a3604685871b84021c6a231c05f02590e3606780bb0182119c0518d2d0a4a34ca07fc00327364bac6fe81a900be36b475c80b50d7e1edc3c486bd0f861b3c35d87d50ebe1b6435c87d30dda199433693e11ba20e347348cc11cba0f6c91a8ddf251e4b6c9438e630a4a118c5e6817d0a8216f42db835d01fe139c8ff52db80064e6c05d80c1030606149f18d52871b36b46e8800327364bac6fe81a900be3ae405a86bb0faa1c241af92db04ce09fc1c652db9b5a000c20a80cd018e07f430e86150b5609321c6cdad1ba20d7c001939b25d637f40d4805f1d7202d435f87b70e7e105401980bb019a031c30e86150b56094417d8317075e0e32952c3af05f54a663368bcd178a14942748d9ca52b1704231528780064e6c6dc81a900be4a1a947c0032736377c6dc81a900be19dc33a8d1f0346061c9418e63250f071c6c4938f276a0e0c0ea52838a4a26f291ac1a9037e070c6c48e6309d214942a04eb985824f42759c6bd0f861d441ea802f00be10e497184229bfb36b42428eea9b5b17bc019471d9a863a9c0e08df889d74b747494461a5ba363a172c5c117bd003e160835f001a003c0c0846104d900ce0198e78846b00bc125413389d22f12019c00327364bac0d480cf019a030402f81330bd6167c2d48235057600cc0df81c305ca02d435e87c30ea213ac7728da725f213a4769842707aa11aa275c00327364bac15d81a900be02d435d87d50db2033c6e28ec11cb6366c1af80fd03021494191d3231d750b9606780c105ca3b0423f93d285cb033c060848308fa4f12019c0331bf908d60198dfd03823aaa099c03300064e6c975805f085236c411a813300064e6c2148db100660b94191838b890213aa191c00327364bac2148db10352017c05a86bf0f6e1cfc0998391062e0e3c35c87d30d4a0c8c9e6803904b601ca191c35f1ba10b96001939b25d606a402f8dff1cd24eb40e18ee7252a02d435c86bf0fa61edc38c873f071a4a3c12d828105c904ce001939b085236c401992eb0352033c060805f1d6604cc6e98dff275a06fc0e18da91dce03f494a80b50d761af43ea87c30db21d440c085251dae12442358ec707aa0f7c274842108723ae2099c05f000600cc214939b1b623acc97581a9019e030494c81330b7217042df84eb016a1af43e18751064636b41c58dc7037e12442358d791b8a0f541ef84e926d61082275c71d090e48d2191c35f0cda2f34019800327364bac0d4805f0cca02d435e86bf0f861edc3a8873f07260c5c2759283037e0c8c18d84b117894a0e9cd86770ce619b49438dd705560a0454f432380064f246ce431b86460c6c8ff44eb819e03042338cc482674bac0d486650cda377c6dc8cc1250606fc0e180b51b12398c35d86bd0d7e03f43ea87c30f6e1b64367878909ca4d04274813307062f12272c0fd0a4a16f42db81810a820d7427584e523fd4a6697581a91ba24ca418b92991bbe4a0c0df81c31b12398c07e932d09d2325c2929340a5330d7c90c5235890a070c3464ec589223b3a759d39b25d608d66a18de91b823ab472a8ea7037e364c07e82351cdb06a468c80b50d7a1f0c3a88ea125c2124418b8e9f09d24cb26c5c0032736395497580cf0182017c01c8201002209a41ea85c126a100ce33980330be51b0e3618ec708fa3b5a37bcea7038e364a03bc6b9016900ce0198d57050609fc001807727964b9c69b40778066355c1418003019e03342f585a927364bac0d4805f1d8a01dc69b847d25fe3b4a173d2ff1d4100ce001939b1cce19cc00186772736362c15792ff019e03342f585a90dee073497581a900be0adc01981c91d5639b41d88dc51b8e11f438f40338006033c06685eb0b524e6c97581a900be00cc7608ecf08fa0b9a736c2b70ce6000c33b939b1b160abc97f81cd25d606a402f866d079e3aac1d8835f0e3e2e9c5d4845f1da5362e00181cd273619dc3368691079e3aac6e88e6715270ec41af8a928def000c06780cd01824f5429c81cd00064e6c97581a900be00cc37b81cb1b6202d46c586b90fa61c649e78e7f066e4a1a6d8d3dd057639526c5c0b505ce1ae43e98719279e39541408e128def073429c800300664e6c97581a900be1bdc96d83af1aae0adc9dd4d57800627fe9cd8e668def000c0e281cd273619dc33683d3074a0c5c37b82b71ca51bde001939b25d606a402f80b50d7a1f0c3678da7271e36fa03bd39b1cce0adc05a86b90fa61c649e782eb1d560ebc96d8e968067000c9e58e97250e0cdc19881ca8007392c0668077000606fc01980c100be19b46c586f71bf203746d885ef1cea0ec474781fd0406)))) (q (q (ReplayFast.packedGroup 6 0x5fc07e835f1b250e3e06680cf000603fc0e48cc727364bac0d4805f0b861a9c05a40099b5a00340e48173019e19b46ab8009046a1244191cd2b252d08d699186c28013060c6ab8dad019a033c00180ff001a072466381c702e600cc9cd92eb035202ec02f80b50d721aec3e987d50d4a1b64384875f064608d4248800f01fa06041af8de91d424ddc94a800900e9003e6c98d9d001e4a5211ace9f06be0e3a006c003273600346d680cd019e03fc6638eeb058600cc96e8e52801b36b4001803301fe35b40b9939b25d606a402f80b5001a4b747758d5f046a1244001939b25d606a402f80b50d761f543af86b90fa61a940b9842b252a3a2a215c0cf018e017c1ea8009085610d403a4d5f81fe3a1a11ac0032736394a006c6bf0f6e1e2435d87d50ebe1b6497581a9019e02ec0e5823502fe05f40068d5b06be3a7c7568491252a3a826adc6bf0f6e1e2472d8ddf1cc614f42a785511cc2111c2544235835202ec0608183046a34fc9f68de89a7f19b4695c35f17990c8e6ff8ead1aea0d7c13f81810016099a11acddf1aa6398c29e81d126b62fea0b9c0ff0066000c9cd92eb0352033c06680c70182017c0b981bf0382070c3688cc708c235b405a86bf0f6e1cfc191823509220e2c3a8835f0cca342c7678cc50a46486491a83929a170d7c33682e48ea3368c2928d9c87173b9c2929292846b4e6c230835f1d82149475d839308d60c5c11a43238006033406780ff02e6070c06093d91d8214949e9417381fe000c0d480cf019a0c8c0e481c702e6331c3a88d0b08c612449ec929706be34ac9da838a9a5736a42408d9c88c7071c0e480ff00064e6c97581a91bde4fac2314d0ba736396c9ec85c2998f331c16082c31d3e4f647564cc7a736395472d93d91d711d460b98323038e072407f800327364bac0d480cf019a017c05a86bb0faa1b64384846309224f64353875102f6002c07e826d25da36a23a8c32302e61a9c35c87d30dda07240d4835f27d237a2353c6bd0f861b3c35c87d30dda0724001939b1caa4a1c6ef44639b36396c74f80fd272505ce2318dad02e60e2e1c58dfe82e7000c9cd80ff0b8602cc0b98175030600cc97580cf018e017c0c281870ea212049918d671a5a3aec9b88d0b1c3e09fc01c820104ce1c2c3e1868f0d4e004403a83d5086a10aa3a8c45525251c6e3e1868e8b874d042408e6888c70c8c0e48003273636b423185bb9d723962231c3231b5a05d40c180ff0066000c9cd92eb035202ec060805f016a1ae435d86bd0fa61f543e186a50dda1c243678d57071e12442318dff1be61704135809904fe029c68a446382e605d40c181c7039203fc019800327364bac0d4805f0cca06140c3871b08c64e3c25883170a86153c0ed85bb0b8616e42df85c11d42331418d45c380064e6c975805f04da4ca4003937700e916ee18b8665198e3ab494993290b8616ec18d471b9a7e34349b88d80871f060c6f78185030e359469593711a161c6c70d432381fe00cc001939b25d606a402f866d08c235b41c781cb1ab63bac16180b50d721af43e987c30dda1b3c19187511b463a746fc47518646000c9cd80ff08c20e3c6ad8eeb058600cc6b692eb035214943a884911be64aec6ce475181fe000c9cd92eb035237bc95d8d9a8647000c9cd92eb006603fc6b681a900be11841c78d5b1dd60b0c05a86bb0faa1c240c181750646357c760432382ea060c001939b25d600cc07f8d6d0352017c230838f1ab63bac16180b50d7a1f0c3a886bb0faa1c242928323092237cc6ce8185030e359c69693711a1609fc70b43238a4a033c1914d5b8066000c0e592dd01fe033c06693d91d0d0e3e001803301fe35b49cd846125d606a402f81c50da20d7c16080b51ab61aec3ea86d90e1205ec005826704fe000c9cd92eb0352017c05a86bf0f6e1cfc01980bb019a4a941c74d6d8bde4f1c76093db1d89356e0c18003273603fc23081c50da20b041af92eb0352017c05a86bb0d7e1f543db87090e7e36b46ad8ec11dce357e6fc8491030a061c7678d6d1a661704685827f04d5356e36882c106be1494949838f1ab637bc248873c9ab719d4336818503a22f4c2b3814f0286356a368ce9f1d4e12442928ea088c34d042928e6281ff03fc6e841718b823a8207fc46102e219b45e6846102e239ac07f81a91abe1b440e48d43276a364a368ce6b1bfa36b4001939b25d606a402f8eeb1b1602d416186d101fa36226c5cd5f08c2365a6afc4611cd637f46d681731abe07243688d8a88c339ac07f8dad00064e6c0e681c10e3a39547568e6d1b2613a475085c10a4a31a20b8c1711cd603fc6fe8dad00064e6c97581a900be3acc23080b525b24b6c77544619cd603fc019800327364bac0d486bb0faa1b640be80fd08c2364a759c1711cd603fc6fe8dad00064e6c97581a900be05e475980b50da24b660e48e599caa0b0c75646d180064e6c0d480cf0182017c77582c31b12398c274852508c63974368846b0f6e0f541ef8753084210e472c4eb381fe06a435c87d30dda365c9f48d429b2f1af43e186cf0d721f4c3768e6b0066000c0d4805f0cda072c96e8de51b2e3a760ea92d9271d365e7358dfd0006033c06680c70182368c2928d9d08d63acc1ef8d969cd703fc6fe8dad00064e6c97581a900be04a40e286f71caa3ab416180b50d76) (ReplayFast.packedGroup 6 0xe3c166939b0b7e000c332866d198a33042a08523179a325c27384e31cba0d742de85b723fd3a1e35d87d50ebe0e3c9cd80030a9a39ce2df80871dce398c2dc8de51d9d38de48280d29c1f4e3c6cd4de587b64a52215c42b1cc52f1e3368bcc958f06d40db8ea68a7b16fc69f438f800614f41c785ef059e3bac9e384810a461b0c1d38ece871f2b1c29e866d059e000c1d485bf120a0e3a563c53d258e2f1c2468ac6978f14f433682cf00060ea41df8bc709163a1a663c003059e19b41d483bf258e37925e3c48f0a7a3bac33682cf00060ea41df8e37000614f4167866d075a0c5c1d483bf075e4b1c043805f058e168405a8bc70d72095c3e98de51c1e1bb49cc81d4978f4bdc05a4ac7836e06ac6fc48f9857e4a7a47bceeb1c72187430a866d082a16842da88f711f232445e380d3059639541778265158d14f675585bf000614f423d854d198d08d623d8234998f11ec2f793c71dce12142408ec51cd514f666385bf000619b474e853d01ea2f34480890501a60d7c9d3453d836a021c02f8e9d0bde0c8405a86bf0f6e1e242df866d1ce634ac03680030a7a398c07a8e6c8a7b01b40da85ef0b7e000c30e86150a82241429e80f501a60b2c759843525653ace2df8615184a111c730924f09f63262756c187250539ce2df80030c3a18542da8e6b1c2e39ca74ec48f06423a742458e1a9d3b187430a84150b6a392c2df8e17036a021c02f80b51ce716fc3368d2b198939be3ea875e9cdb023c16580d29cd719b45e6890106be396c165866d011e09e472cc2f701a5386e2df866d1c7a2f341af8e5b272e386c12b8a4e9c4b38c43448d1c9c3f16d470bc5a11925382669386891ca937f677582dd000619b41d48677241620441e94d8b816a4bec09645bf8b7e000c6c5854c9bdf482c6f44dbb8cda06ac98d8de91b5b0d041d6446b812211aa6cbd29101a5362e24685be857b0af41638e329b030e9c6f74d75863e35b62e08b569acf01ac16680d29acb482c6ef86891a29357e73486891a75002630e86150011355e16d93d89a4b11f4769449389261532275c1b5010e13aa249c49709363b1a004c2d10011119e048849308cd331e24680030a99331635c87d30d4a39a4047936d1c9a353c9db46ab863e1aaa006c41508fa003472e4bcf85760b147194a9385ae05c239ec0030e1b126c2a644eb81fa0c7c996442b9dce13ac1618485010e017c101842b0b421c3412c8e748b7f16fc77246a79c8a3b9c30e86150cda3b042da86978b422f62344c2cb274913ae72284eb085110ae001866d059e10ac1d445238122148a2dfc6890b7312249914523891203d4173c2e708d50e4e1a78147068d0c662928e3f0cda0d7c5ef85bf0b72331429181b70cca1afc3db873f06320e4a344c5251da5170e76b861d0c2a19b42da929b17b5139624a932288c70964739929e88570efc749438fa4920efc94841718cda023c13e802102e10c8e1418a9282e319dc339866d011e09e413e80d3040e05c2173c02301a508fe140869082ff4c8c750417181d20aca007c66d011e0b5c13e802f092a11aa006c48f0c3a1854047936d05ae00262d885ea8007374400480df0006033c066866d001a07040e1800f264605fc1178d5702e23a9c7678ee706be34920b8c17f0cda2f346ab80cd019e000c00480df001e08bc0bf9323001a07040df835f1b263ab475085c102e24c5c7524171801a0704067800f1aae0d7c0b88e9e845f4f642f78e6e82ff002406b80cf001e4c8c00681c3038206fc001939b0cda1b44230817f06be08bc767823f1d96137c5e2423f801e00340679323045e05c475d422f801e00340e180030012037c06b803307164e6c23081c10da20d7c0df86210c2a19b429285c11d8208bc76c920f03ca079c5d48bcf265213ec1a4835517b908be06781718176111c07fc5650951003e00681c3038206fc00480d700064e6c33680ff001e4a3c69580ae82673b9c2748da8815f3a9c6c98ead1a4e13a497f817118d1003e00681c3037e070400480d701be000c9cd817302fe08bc1af8133015e14940078e74826704cc97f8d32826719b409940afa5323b3a007c0032736002406b800d038605cc0e0822f06be06fc0bf80fd01fe02bc97580cd07b614947738d330b82003c712937103c24dd2117cea71a4e1494173417f8ea24bfc68641739cc6347c29293de81ff00340e181bf0382002406f8003273619b411f80ff0bde4e7473a84e9177d03fe00480df001a070c06b80338bde348473a92ff1b75003600480df01ba000c6f0800d25ba3792006c00901ba035c68a92ff1be6000c9cd8ddf001a37fc2e0866d1bd200cc1af8459179100ce00480dd01ae345497f8df300064e6c6ef800d1bfe170406f8de1015e4bac6f4873d06be37e40e38d7d01fa003c6eb820505421a22007c05f0072080434b826c801b002406e8e088013374407f803300064e6c97581a9019e033402f8173001206fc0e081c3198e35b405a86bb0d7e1f543db86d90e121d7c3c4817f27b205fc2488323001a003c07e818106be08bc750400d9b52003475643238cca330472a93411b12398c73484e5192d05fe6cd8e5b1d3e003607e835f030100260b980ff00064e6c97581a9019e033402f866d001a07240e38cc71b5a00242318491071e05fc36c87d50d760c8c05a417f82fa)) (q (ReplayFast.packedGroup 6 0x2a7624b88f79a7e12762928751063e3912249c35f0cda2d445ab85250b82124c77342e58d1a17bc6e886150006187433685b505ca33ac7508e391d3e3bac03380ed0b42170406a8bd90a4a05d475389cb2612127404042e58c2a17bc30e85b50d1a3744310822f069e19b41af82e51c7e367476b929b063e2d52172c68d0bde37449aa82e48d2f19b418f8d9b1b5214f434b46bd800619b466f8cd11aea341a346c5ef1ba2188430a822f069e39547188d89063e0e4c20a83a708c11396023808088c311845c443938c3a185472d85b509ca2e7218cc6210c2a0d3c001866d19be334467592110d7908be11785ef1ba234640a2822f0bde374469288f7074e105468c839306323a846f486d11dd61704224930d153a26e40c38d2686330e9c20a8dd125d633146858e3f1be61a3403193c71a7e0c6422480b5153a03646964cc5874e10541c58d3e91ef34640a286150c3a16d468c80ed0cee19d43368cc51d4238e474f8eeb11ee16842e08bd902ea4c2c4e54cc586be170c2a682e586be19b41728cc51dcd34962f7822f091a1a9e24586a71d420d7c2e146a79a4a3a9c773835f0b821a9a692c5251a7e03542e08eea9a33000c30e86150cda337c6758cf71a0e0d7c2e08bc924220e9c2da869719e5331e0a58e92998b0d7c2928bc6845f000c6718145045d138e30e86151cb616d42728e06845f39742f78e69090238c4031800319c603b46dc839325d619dc33a8ddf09c608bc05a80d91a3e02340238c91a616028a54ec04701da01a4040422f8a9a39a4240800319c603b47188e630a4a08bc6ad44e38c3a1854271848d0916139473185b51c0d0e4e1c982c1057e38e21c9c3931ca92a4e74589ff8a4a3a4a3ffc49b00111e260f683d28e7b37bc753453d8a7a36a238cce711c9e170473d45bfa7ba36c4727454189163712001c0031ba114f62e08d8889cf118c6ce44e59cd216847184463863e2e721c9c2c51c6105fe3a686a4801b06f46e64003801a037c0018e7882e30b7424792bd1b2d000e001800d01ba331a001c0031d55035671c8eeb0c3a18542da8e9f0b423242001c53d000502ce0a3834e800702cc00185bf001a035c06e8d651c120354035939b059a377c3c48541251e398c0a48c6d09ba398206ac00d01ae38940b88d5f000616fc06a817f045e39ac036890501a60b2c733422f8c3a185420a8e1e82ff16fc0b8861d0c2a122c2da8e171c3505c62f780b3801a037c73c400d8b7e08bc0b8800d01663bac21484e72662096452740b3801a05c411780030cda178416e83a9075a0ebc18b817f09ca118c0598dfd0e320e4c54e8e448e3339c423f8e7482ff1784001818109ca397423f8dfd1cc500362df866d001a34ac0bf423587622e9a0bfc17102fe4a5c248823482ff00340b8847b02fe355c27287191d3e11f4750471989ca16fc336835f1da6115c5e4417f82e211ec001817f1a321534753417f82fe1ffc006822f0b7e000c33b866d06be1c6490583cf174e0ec46c047198e3219b42df800d06be1ffc722825914251c660b887ff153a0964006835f0cda16fc509417f8ffe00340b8847b08fa05fc0b8848308fa08bc2df835f0e32119c692471984c619dc339866d1d9e4bfc1578d330db30a0c54b442b80f62fea006c171000600349e38eeb090a1204215868c8a470ec45fd44e7a5e639ea006c171045e000c0c0800d268211fc39e8e62801b120c00684671cc5060623d8a9282e308bc2df87ff030205c42918a4e82e30604001866d05ba0eb40b8846386623a5a0b8ce4b0ffe05c415b8003030219b416e83ad062e0ea41d7839380be118a0b8c003030208bc24781711ccd06062738cc5010e017c3ff822f07264e6c6d880b50d761f5438486d913fe3aac16d806b0b7e021c001866d06be225c0c0800b04ce0a0c24780d301d234da1c9c39309cf08bc98c4393872614f47554393891e08bc0018393152639521c9ccc5091e1ffc11785bf010e017c3108615057602d435c87d30e32139c718825905d64f3c03d83931bbd33160da81ab1bde2b1a0b8c2d502e11ffe1178e788d7b0d7c18f8b508a47096499944e780062a4a1c7c18301450af615e8eea845f16fc001838f00d60b34117847b0f1110ae1d38234845f0e3c1668003045e06d46dd92c724162b1a117c38f059a4e6c03582e10b7e000c33b86750cda10ac66292c707520eb41d783170682139c1178eeb0d7a03d429180d3011a23f40d185c10ffe37cc0c38d2c8d7b000c6ef8d8901ea03f4069937d011a061c68f44e7810e017c27184e7058602d435e87c30d9e122c7074cc588560e3c166939b00d616fc0018cc18a821e2607a8e368a83138c69f848b1d3d139e247848b1d8d138e2458e5a88570e3c9cd85bf0006138c2a085ef1dd6139c6c7854d08551506271838f273616fc2478eeb09ce363c246842a89cf138c1c78003059a19b41d68341273616fc043805f1b12148c1618d9d016a379473786ba89c70e3c166939b0b7e021c001805f09ce17bc2dd80b50d761f543af85411d0e021c02f838f273617bc2dd84e289cf0e3c9cd808700be139c24785bb016a1aec3ea875f091e0e3c9cd848d1ce5139e1c782cd273616fc043800300be123c2dd80b50d761f543af84e70a83395477585231bca3a82273c08700be138e05a85bf0cda34ac35f87b70f12) (q (ReplayFast.packedGroup 6 0xc18c9211028e0c821c9c35f00122f3c0da80870cee19cc33682af0db20e4c14180db152e20ec54d852508be391405a820325951b66001866d24221b64665438ba416000c672838b1ce91ffe905874f9cc61494190800302ba338a38ec0090cee19b41e7871d1c6238cc6ed873d86be0ec45d4845d174d1c76247854d0d2d029615580a48e3706d40438e4f1a3e377c0c380db076207644c6898b0de6117c9af47098d7e02d234bc0630cee00241e78bcf036a021c336823508c21a5c1af86f70d7a14946fc83b101c22ea422f80b50d7e1edc39f8e43198e127235ec677079e188430a86bc8def188430a8e750d87149435ec32109c610aa34bc0930cee0f3c7278ddf02e6148a271c14b069d118633b86750ce619b415781a308c20d7c27186970a4a37e41918d328d2f19b45d38a9707620a0c68a44e38cda37846908e75030e14944c044619c9e347c6ef8e63030e0ec4292898a846b000c3368ce319ca335c908835f04690e4e699838b8a4a0d760ae83218cee188430a8347079610aa004c0091ba100360018cd308de48346e14009801a033406080030c3a1854336800906ba33ac2f783211caa09f4017846086430d742f792971dd60c840068e39269e3a840018ceb001206a405d80c70b820e4c1c58d4308921394031800319d6021c69380d9016a1aec3ea8709010209a402582851c250e4e05d81bf038e1b421c5c1cb000633ac0ae8e7e86bb3b4c2f78009001a033406086770cea188430e86150cda0e2c1a7839303860d74344827d034600bc230800319be334466b8ccb063e061c4bc845d12e90d7600683930386188430a838b069e17bc00480bb018e0d7422484e509c5170e2e093b089c7188430a834f06ba19dc33a866d0346138c1af85c30b824ca44c18ba926ba27722e1c66d1c9a37fc69d8da9063e139e0c3896e89c738c468f8d891bbe0c7c0c3897c8727188430a838b069e17bc0048415001a0334060861d0cda0e4c13e802f074e11862d69206874f000c66f8cd124220c7c5c44393874e0d7c47b8392874f38c46c4831f08c10e2e2f78009082a003406680c10cda06fc0e3813308924c341c58019008e09f4172438b8176031c04042e585ca0d7c69f866d0a4a0e2c6fc8d330b82061c4c143938cda2d5c5a885c107150b9668f8ddf1d5a398a099c0030cee19d49088cff19ae34fc6718689034603567568cca8013021c00681a9019e4c1400486c3064204cc7508e391dd63a7c9a783db0b420b946c980fd01aa170472a8e09272e384c01f80110d161f5435d874f016a4be406c871c81ab185471c80cf00123bac74f85a1000633ac30e85b50cee19d433680d517b214940ba8ea7139639fc0e192b685cb38e406780091dd63a7c2d086150c3a16d433b8675025206fc37b8de90a4a03542e08e551c121a240c381a3136d04ce30a800d019e002430e85b50c4204cc71f8ed72536139c06780091dae4a6c30a861d0b6a19dc33a81bf0b86324c1af81751cba273c34481a28267003406780090c2a18742da9305010e033406086770cea188433683a7069e04cc0e18eeb0726098c9cb868904f209f40d1827f03fa138c2a08e3d1b0a376c7128e0307b603f40c3803f01b20044172809a8a830c7c6d344e39c964c9c3368b55170a05d44bb43938c2a18742da839309c6392a099c6210c2a0e9c1a7800d019e00240e58133093a079421543a78c2a003406780090cee18840df81c7074e052c1a383cd13fe10aa273c34f09cd138e18f869706be36221c9c66d0726118e1af8d6c86bb000c671835f0d7908be2718e62801b000c336800d011e0b2c13e8021045e334c07680d306ba10542a0435d845e17bc6e98db51b8e3704310861d0c2a16d46e285a106ba0d3c6bc831f08c50d76117800319a6052c6df422f8cda003404782cb04fa008432e800d04c60d7470493971c2600fc71c80630bde4a5c7758ea1010e0c84336808f059609f40fe8e9f07b616841178d9301fa06cc008868b0faa1aec3a780b525f2036439e422f800608bc675435d8cda003404782cb04fa00841ae865d81ea122c069422f801a023c33682cb045e09f21aec66d001a023c165827d00421a9c1ae44938962480a231cb8508ba2e621aec6210c2a124c1a785ef0c3a16d41ae8e3f1b3a3b5c94d846286bb19b4006808f059609f401085ef0e3603b430a861d0b6a187c2498621069e006433a860d0cca04cc24e8081241a113c2698bc70cba0d7464b8c9318da3264625863d0ade174431684ad23fd04ce30a861d0b6a392c3ff8b8516f24c9c0998ec68fff1494773932717391c6e35383a6892719b4006808f059609f401084930d4f03d4346c48d01a5124e2f7866d001a023c165827d045e0e9e30a861d0b6a000c66f8d0719e6484470b42e58e361aca117c02b0042188430a814b068e04ea006c61d0c2a19b4117800d1ba206d45638ea11c72395477583a70b8216d474f80d50b4205dc5ec400d89263704172800c89272b1c172c3a70ffd08be001822f0bde374434682e5092633ac7508eeb01da170473f815d0d4e1534368c00319d6105403686d1089202040248047261227744dc46a7892e1a9a249c6210c2a0d3c336835f092638fc6ce831f16b5124e1af84150c4218541a7866d09262a746628bc90a7a170418f8e4c998b1054249854d0939) (ReplayFast.packedGroup 6 0x42a099d39b08c201ac09940b581de19dc1e7939b0b7e01ac7278e691bbe0ec405a844909ca377c33b8675034608d468f40b5a736393c6ef83b12546398c0708481036a4bac72d8065016a1ae43e986ed04da0234133854284db393c6ef806507624a8c73186770cea068c9b4871a84d702ec05f854c806700240558677079e02bc9cd806b0066399c1af813302e719b40248047261227744c0845d130504ce077826a80670b6c24780ef0cee0f3c9cd806b0cda1184049808d01a6072c09c842b0a4a05cc0198df906be0ec447b40afa736000c3368ce319ca1cf466b40ab9d563b4c2f780ab00120b34035861d0c2a02bc07681330b56093400c826b81aa0202099c0ed0892020400d9204815f4e6c0018d071a16338a055c00927364bac0018ac7015633ac7508e551bd23a9c076847f0a4a17bc77585bb0b8223ec3688e9f1bca1d7c3ea86bb016a0364057814d1d4a137463640ab9da62b1c00482cd27364bac2f78eb9026603b413682fb04fe0c6c19082e501560b7c7738e630b820d7c03d826b062e0cdc38586cb1b450b7e9cd82df06433a4c2928d3f1ca50c6e23f84811dcd0b969cd8eb9158e4bac33682df1dce398c2e0835f11324d1c13542df8a4a10ac19b81cb1a7e0b349cd806b251e3302136c2cd273601ac33b86750c3a18541e6826d03460b9420a85ab06a20942136c0ed059a01ac30e8615008e02041a884490b560942004c0091ba1090e001815d19d500260048eaa83030b5c2f540b380ce02ca06ac4a30a8502ce025808080130354905800880f719b41af85c28013035400480030301002603d80d50012000c059897519fd02ce31086150a4a0c84059842a845f000c67192111a7d01ee06a8009000619dc1e5807b02ba33da03dc0090cee0f2c06a807b000608bc995826d04860ebc03182df02ba000c9088a4f27464ce216fc48104862f3c0da808702ba4cec05a86bf0f6e1cfc1c88317028e0e9a121c00302ba3392117c0090cee0f2c11780090cee0f2c06a86210c2a06fc121422f80f6035413686210c2a08bc121c34f02ba0e9a117c0d504860394046807b00120b7c336806901a608bc68c835f0b8225dc5e4422f891608ba121c24301a909b600192a681ab01ec0048bcf0cee188430a83cf04da035471f8e711be6018c1d880e106ba3b3c0e3834f0726367206ac26d019a030433b8009079e01ec31086150cda035429c81c7069e0e2c13c8319053a0c6c6ed8de11afa375c18f825514190c6e13f86210c2a0d3c2158527179e06d40438665071e0ec4070934508be118c2de85b7093a32fc6c2831b16bd1276031871e88c73934717806304aa4a721c7c6210c2a0d3c21585271c66330c9dc8b5f24064ca21c5c6210c2a0d3c33b83cf179e19b41c5838f1bb6377c6ff8d7d063e118a1c7c42b036a021c1d880e1268a117c29e8061016a1afc3db873f071e17047188393863e2d7a1c7c1b51c9a39a418f8e42871719b438c939d2761035633b8009079e000c06a86f719c909b633b8009079e01ec5e7826d1c7e39c46f98063076203841ae93551d9d0d766f981b5010e19b49e380b517f62eac35c81750fa61bb40ea432386be4fd2136c00906464d5406a42678a9e038c023838f03b1035633b8009079e01ec06a835d071609b41338e44871719dc1e786210c2a1b0c6fc426d81c6011c33b83cf071619dc1e782670762019c136861d0c2a16d476085a1180d0e2e9568ee686bb000c66b92110a45035633b83cf0cea068c06a835d0cee19d40d180d51bf21494941832102ae27721aec3b104ce08d469940d58006335c06a8cfe864719dc1e7800319ca099c9aa8e748633023c33b86730cda4b3413c42678c4218543614235830e263a03dc07b0645060638e8cf680f7002411a808f05ae19b413e8207030207f40178021179e188430e8615019e06fc2f5834f0b3e0c6413381c3037e000c66f921126723344031807b047a0c7c95c43238ce619dc0048235011e0b5c336827904fa081c159818101ca008491b4181801208d404782d70cda09f410381fd0042006430e8615030202ec06785eb06320c8c0018cdf19ae4c8499c806307623a3a18cc02f0042000c30e861519ca099e90285b0830319cc33b808f05ae19b413c827d040e0acc010827f03022f3c0da80870632099c0018cdf19ae4c8499c806307624a7218cc00319ca099e0719236846b3b4c1ae80cf019a17ac310861d0c2a19b411a81bf03860d3c733835f063216c40af8449249e07940f3842b0a4a127476c8b5923c62d3a121c0090e9e0e4c1c5423586ba033c06685eb0176031c00486770c42187430a83cf046a071c1a782431cce0d7c1338047064716c4136c4490101099e001866d19be339466b8cd107620c7c5a642438cee00241e786210c2a0d7406780cd0bd608d40e3834f0856167c5e781b5010e19d4339866d055e068c733835f09ce090c6ed83231a39090e031820304ce150412142678406018c37f86fb0f161f0c360870b04da099c22f828313ae02d2273c6210c2a0d3c3368e331bc24ee42738d20846b19dc00483cf046a1a5c72285250d790d76004800306ba33dc36c871d82ba3a2a36cce5d06be39c433b83cf1be60ec49fa435d80121c743ff86d906ba25de905852512eb057474948f788ba2ea241dc67702ba0f2a36cd20b0012))))) (q (q (q (ReplayFast.packedGroup 6 0x13aa3afc065267d1d7604293908eb718d491047518cda48e2117c1ad045d1976036865c8e9f06b4715474b800648423a4c055044901ce02f807280f3017c03c407580be01d22e5c6670b95171e33385c68b8b199c2e2452d8cd214b2294c6690a511636317858c8b1f18bc2c7417b810e05ea11dc063047509a6044826882fb021c0be442380ca108a04dc085013510860328420884f0194213442580ca109211ec063047909060318240825b0184096412f80c204ba098c061026104ae030812a862718cc18943118c660c4218ac6330629131e31884c6898b18c426244c38c62130a187c633061d1956316865486c319ac1b0452f8cd214ba295c6690a550d96335836486c719ac1b146598c5a1962260c6310981164631785908b1318bc2c4458b8c5e162a3a0c7cb0ef91cfe3e587728e631f2c398473d8f961e7a35cc7db0d711b8e3ed86e28d171f0c345473b8f861de2364c7c30d9115e63e9857880ef1f4c03b46878fa61a1a395c7d30f691c763a587488e371d2c39d47198e961caa38bc74b0e2d1c163a587048dd71d2c37547138f2a1e4a37fc7950f091bee3ca87748def1e543b646f38f2a1d8a374c7950eb91b663ca86e88daf1ee43d746d18f721d82367c7b90eb51b2e3dc87a08d1f1f9434746c38fca1eaa360c7410f191afe3a0877a8d7b1edc37946898faa1a22338c7e30ce11aee3f086708d731f6433846978fbe19c2349c7dd0ce118263e086088d1f1eec30445798f3215e2008c69300211a2e34780108d131a2c00846878d0e0042332c06311f1198607e806125a9197e29a925a86bb06ac1ae460d80d64d922e1c633261d16fe334938a8b7b192493945bb811e491a2dbc06d240902a604680a88b2f18dc2cb424b80d6092a234c09108d1094e0358252849f01ac127424d80d60932128c06b04a109f6047827c84eb023c13a4277811e09da13cc08f04f1167604791fc84f7023c13d436b8cda0daa26ac63909a910b6036842c827701a409d40a1811a0282053c08d014d165631b85948b3718dc2ce45998c6e16622a0c6370b35136e31c84da89af18e426b44d38c72134a26cc63909b1020603380808a7b18d432f44538c6a19821b8c66d06e10db6336836c86d319b41b4442f80da10ba218c06d08610036229800c8157023c05545278c92493a1f2c3e52445148e025921689cf01ac8f544e58006341a24ec00319fd11c60018cfa88c7000c67b4461800633ca219c00319dd10ae0018ce4882b000c67143b18006337a1d3c00319b50e4e0018cd68723000c668438f8006332a1c6c00319a50e2e16e923686bb021c07d818502f50c8e39387b90e250c8606f9314833f0de4155419d833e1a0c0ce431b8636061c0c28fac86373f6c0c4903485cb06d4136937b03a909b60da8063063e4e3a051c08d01ca028a133c2bb05d106fe0368432801b0024336800d074a372c0df8dd100120b3c0069357192e002433683ad039227fa0dfc009001a4d5c6df800d001206fc9ab866d074a394c17a8bc704ca2b320dfc009059e19b41d681c926ae27fa006c009059e188430a866d001a0d2c0e283a91b9606fc00486150c4200341a592c705ca099c33b8675034604fc13642e58c2a18841a5800901da023402392c70cee19d46484267801a0b9472941bf814a003618b8009258e0b3c04586770cea19b41df93af07524c6c0e48267001a06fc9cb86892556068c13f831b02ae09b64ee89d2837f0c5c006866d00120b3c1df83a90176030496386770cea00cc0df804702ae068405141bf8cda002416783bf075202ec17d8dd103924b1c17083810cee19d4332867303460ac4025934d02ae4dcc4ee862d131a26e4136838c8067000c681400d84ce002433682cf077e0ea40e480c1258e4ebc98d8033011606fc9cb8689255602ac13f80190636055c9a589dd0d9e1f0c36d8321001a3442190c08b01fa11740be431b8006334c66b921119b6332c07e803f030e036404d817d0d5e0b7e3e986d6837f19b400482cf077e0ea496381bf03920b7c172c5c10bde3baa16fc6770cea36e46ef8e630a4a058c0ab85671cc206846a98551136906fe00181be84cf002433682cf077e0ea40e493af1af21d4416f8267192d0b7e00493af0cda0b3c1df83a9039235e43a88cbd258e35f417083810cee19d43328689034634340c3898b04db11c48f742678bde14f2121c08501b60a1c01f809a845f03e409541bf99c617bc2e08d0682e700b42084133805a005c226840e815719b49c040a5800633a203dc00308ba33da019c06100c63612004cdd1001239fc004824300650026019800900f605740a286210c2a0d24215920b152501ee019800900f620ea004c03302e6002203dc0330012188430a85ef014a05cc0a2815d06923a6c055807b1d1502ae0048033273605cc33b80ab0ce604cc158804701e202340f680a2826703c4166813305f505ce9cd920b045d02ae0ae80aa82670f2407882cd00d6188430a8145069207949b28251004e4bc46b340b5837e034a057c02f082102ae03586210c2a4d640a28348814b002401980032736338c0ae8e5280673aac33b80ab079e00249cd80331ce237cc72e83b1064500ce00480ab0cee0f3c0578033016a0d7c0b98133011a02bc1af817301de4e6c33b860d0c3a19cc9068595014a08141154235826e) (ReplayFast.packedGroup 6 0x380e1328de89b6f1f1c39185c2905f20ac6db8265105d246672782251c6120be13f808d002a009c48685db100620bc1148e03123136de415827f011a023c6db8fbd1c5642d41438975217d20ae046808f078a39544158e331c9f023414282811f7d20ae1dc83c510fe05d44158e4f1c1d39561dc83c510fe09fc00a8027044a38c40ba8d0f1056393e1af8dde90ff09fc00a8027044a030c125808d011e1fd43f787f1042e38c4726835f10d73f8c1419116905709fc00a8027044a0f141dc80c30496055c43f88231c9e218a40cc819042e08744154819903208644354e538ada162a707c08f1c1e394c0c381892055394e707808d011e3e940c28fd09a1f02340478fe1030e4382486c015011e009c342890d169a3954687886311fa394c4114e55802a009c5a6808f0fe21fbc4018e53842e09947024d0f811a05d46878d41031636aa725c0c3018202441d680089c07026410c8fb89bd3380c40148678a6607d40d1485b86f602340f68df3033a0434090885b26a61c64335862d1c95216e335862d10ce216c43185d91bd1393e04782171c6239341af90ff1e86096488b4e4da21641bc18f90f89c9717643384e4588ba14a2721c4af098538fe132845d22ca41e418f91389c7b130c71cc3111c6f1c643b74e339f7a0a1c85f4e31811a023c7dc90b5050642da717c1ed034538ae00a80270449387e70f831f201a416c0c58fb29c4b0304012813a9c3f0234851901703163eea70dcb4d0561385e2ee82ae9c271a5c36585889c1f02340478fbd214a062c80c4e098562381e00a80270455380e0ba88fc9bbf02346edcddf1bb640bc0c48fd49bbf377c8544de18e3237826ffc5d3111137f618087be921b009400a8639024d235646a8501121937e60f683cc9be702342998def83de068a428c11310a137a628084af19c7338c3494de59a0613026f0c7d10ca9377e80e818b1f85376e0c281871f51375e0c48fdc9b9b0b4c105824c9b870b346e14dcb946e0fd4510428d8c661c8c35c828d0629370e102824c9b834b941be92d69b7f018c0ff86869b7703c41e482fa884b16842124db1811611fc03b4da981e2369e0e080d29b470b2c13b4d9d85960a5c10382749b3715b42c74d979afa48ca6c9c3f907e622da6c7d3610cad1afe35f86ac8d6f0a0c04d86b72705362e0d980fd02f5362616782fa9b0b1c4c35d4d818abe12a22f2c5c10bc935f604782d501a535e616c824a9aeb01846c54d6d836605ec9d9812c8b0316046b2c64d0c511b9e04c84790dce06426afc395060a0da26adc7e107a5355e28e86629aa715ac2c54d43895a13cc261479b8ad61e6a69fc51d0a66159a69dc5310d0934de29884d29a67192c29e4d2d85aa0eaa695c6eb03211eb639e87ac9a4f176c3424d258c6a34861be84138bba1a12204c4090036104a68fc0590825347630e86849a33014c68ac3df0815344692786170b2d34363b78d0b85fe341e38c830e9a071bdc35d4cff8b9e32fa67dc7670f3a162430184c099ef100426d45cb8d2e1b5c2e54cf38c46165c2ca805907c2102a388c6c30e2133be0fa83cc99d71e3c2a94ce988024902672c6f70f9e194a671c7690985337e16a83a899b71f1c3294cd78afe15f40184cd385de39620f9c3750d09078e0f981e301a533462788ccb82421352663c113032133160ad81a08e6b19c42fa865286cb1f5c180873506c9330e368878299830c041b24cbf811602245e44cbda6c2194a648c1d1031d2f662df87810f92194a5e7c48d094e034a5e4c56d0b952f1e257852e8dcf1b443734ba98116120403b4ba7811a03940694b99802e08925c2c3dd088648ba5afc05325ad2d5e02a822a913303cc44c4b55838603cc3464b51807a018406c8b4f045e352c3574b4f8316026a5a6c63704552b1e29981a68fb7026c3ed81d68f0b0afc1018784953b06b407c84e1025a142c35f86d49527014c98e49ff84ae19921f4c5350d0909b61f483e70c5108ee18f826d256a08ea4eec19925ad275e1f1840a87870b3c07883c305f526de0ff8d4f255e08ea4dac3230521263603481c501a5262e1e2868492ef013c98e47ff87520eac1bb87fe85a30b4417d40b580d202d24bac5f10d0923ee17d88f981a212a247bc0f1095217c490a48998abe07ea41dc01325ad1f7e07380510fbd1ffe18292328fcb0df42ee82b08fc70e6406947e1859e072435347df85424c723e9c1c90fa51f761eb842087170714034838a8fb71ac437747d98da211ca3eac343067a18a23e9c2dd243d1b2636486b28f970f743e1c497245d1df699a86c925fa1df403a47c184b200d4039436186020d823ddc48b245d0a9e9158010854b0a9c15286848f730f7491747b7805e10323dac6350d091b160968d4b0d891ebe03b92c28f5748ec11247a1804208923cfc05125ad1e663478720855b122c0df42a9808e4b5a0cbc2ad0d020aa2050c05101ca0a940cb80a08f2b0b741d546fb8df618223c9c0510f1b03a496b478b81361acc99a80728f0b026c35b82688efb045c27a812c8ef719c438e83b48ef3065c0cc868487c70f8c1f086288eeb4ac4330477380a20a9c98e476d83064b5a3aac6bb0e26154a1a6c0f30951065625783f30981028e027819501450d161a2861b0699090612084238eaa108a3b1c1b725751d86044938c82e307040b844eb858a)) (q (ReplayFast.packedGroup 6 0x3a7e1428f5e881f008c00986390c6e103a74ec43500da019c7cb8f7d1f1e10dc7c38e9b9d263a5e011801309a2102a749c1530acd3a3e48f8e7500ce3a3c2ae815b1ef908fe11f84149b27032c0358067004611ac006c00d08c523466c983f511a13a3e48f8e751d1e10e4036855d1d253a3e48f8e750aba3a3a749c15b23193a3e21a85111d1e056c8c24e8f8046004c2054e8b8bf60c4273ace751d0f01b482a4e75886a032c05c8e750876415c82c855d095139fe01180130a22102a73ac0671e1601a477e8f031cea39fc78081611e1213842af88e09cff019c7858069039a39ee0b3855d123d39d62a7891e9ce715b42e7858a975315ec2cb4827904e3d722d9cba90d4916be2d986170b5d39c68ca8d278876463a495d1870872463a48fc4351cd1242e036918e907702e441d48d391a642b40c48fd891a7062c0c28fc6917318dc69348b78046004c2ed840c916b032c011846a9163032406383b9075522be3e388a78e460c3a452c21b0b85221e4418f011dda061c77f488391063bc40c48f1c9107062c0c28eee8d931b2408b487d8bb6165243dc37905ea0f4a43cc64b06a614f2436c5df0d09215625684c0905b01b403580671eae2096880825b227d196e3cc830e839f196c0e7481d84aa095c7b847eb90560c3a370c06d00ce3e6c2d08f8c839f073c8ec86e100d2427a370c8f109c201b48e5465b8196031c2a544efa2b2472c2d091dc839f13c428f8517105a0d5c32d835502b6058440e86e11116073c3f588f0839f13bc0e747eb8c8e01b403588250b6215a446d8875123e24ac31884ad05fe1faa370c59f039e08e4441887b0dc221f2416c0c70196152c416853d0c9223c442a841b1245215628f88c0905b01b48c6482784aa3dca3f5c5cf0cce47fa3c8c6850a6a102a398c373079d13b671b93528713096412b9114839f01ac03381cf1172242c46988e5110e12b432385530f1e1e443b3873f098213b421c8f5c839f01b40358069104e22c447087eb10fa229442e864505fe43a483b9151207e154c0e981cf01f210643c88d750e620e241924827904e22d445786e18dc2154a413c06d00d6106c8a846e1895a1e3c3c887230ece1cfc260926707de21e442a82ff061e085410d8217116e1b843cbc5df0b3513be48588d3110e229c43682ff0aa61e3c3c887970e461cfc38e830f04aa0ecc47284ad0c8e0c7c277482580da01ac737481d80da01ac4128821103a207c25685530f1e1e443b3873f247e499c1fb882d104e39be2bd85b09cd701b40338f7704b245c237dc6430df6499a734c0cb017212a270dc67d1c35398e3118627042539861828e5d86ea0daa72dc3d7086e108272cc1ff1cab0b1c11e4e4f8a6a134a725c01b004600a401791f109ad36b6875825921d1357e16c8dac8e1f02fc05e85ea8dbf0f7c23546b7a4ee092a35ac35f05061ad40bd800500161ada35ac6df0dba1c3c35a8761000e026a35bc2b70d6d0426084813a9083038c04047838dae1e0a41ec3731abd1b8642092671079063e370818e9c7b19b41b98684855b0ab42284e338ada1622718c5f90bf638f2717c5fb0ca938960e08d7c9c3f180c25e858e92ef25dc0d04e178af61652707c6f30f4534562cb859500b23452701c3fd080a00c20b9c01702e508c631982309bff08e48a54d0f821a0c4a482c69324960c3a426c51708a515164518545109a1fd440780831a1e24126f4c6450ade47fa2a2c8f50a8a0dec04180c301820eb46fc49158c9214f22a2c083018a03042a2891521a224140ba880e922b241429d89149bbf0f6c9644dbb9b0a1552695c51d08a5343e0ba808d01323f0248cc1f907a51826304890d8dee130243fc37b10fd222622e91e890ff14d4717486ba05a406c0c38fa68107020c411884c90b70c44427c7190fa2194a422c5d1108920be046808f055e065c2ef8e0690571b2c393482386f2023404782f51c2d206e17f83108107020c4514819811a14d4401c12103491fd61bd808d10cd1fbe333889a8453026422e8fe4812b409c0c38fa081070d5c49a8e25011a023c42d8083012a1fbc411817501323ef204ac02704fe00541128095011e444a04ac0c3004e092c13f808f042e0254114913b01860234047825710563c4c77983bf1b763d84798831f030e1fd2114c15d02ae383c3f84095811e430a041ce2506ae24d442d80c3004e092c13f826501060efc6dd866b0c5a22244018de9012a04342ec80991a5619c204ac08d1c3e377a041c0830d06030c0608095075a0f3a04ac27f011a005401383c1012a0d7c40c822510d5025613f8015004e2462041ce2506ae24d413f8e4b002a009c04183c90782057404a881b1c9e38c45a682289037030c013824b011e417485d90bf21823c8418f881a812b216c04a482b84ae09547af481b84b2206a40cc28505023fda114c3c70d0a005401385db045102561e083c90186009c125887f1032380c04a48198cd618b440d8dff109e1f9e10b82318e4a170a04ac08d011e02647f58fb5063e3fba041ce2506ae24d442d827f1c96005401382251c6620ac4178e030186009c1258091011a020c047890d0bb637a440c91091a1e443c7f090f921c241bc15c87f50fce1fbc22b845b012a025c0d680fd04624b22719c82b105e380c06180270496023c1df890d0bb620647268d0f0fe9) (q (ReplayFast.packedGroup 6 0x43403480670a7e059a360c18b030a3f2a29fc6ab123e157c2a78321121603e429f83210876476229fc1bb090613a436286d50d8214fa485c90b064213844784d818c32493a485c6ab021a01a4033816706421aac21a80cb017212a405c80670026157c7cb84e903de1ff4796818925ae3be241dc6190c4e0d3a410c4710d09201605286848ee722dc06580b9002612a46e08eaf0d0903fe4028435019602e407f80670d560434034816a8d8b06ec274812c86430c843b9843510410c8635580690642019c086816a86431dcc36286ab00da20ec8bc890b0ee61aac3628e7b01be10d406580b900da01ac02e846522a2470c15c83210d4a36048e581bb1b6139ee036806921312b1e143809a92171dcc362806d086a208445848f787ee13d48d7483b921620ec47b490b886a208421a806d116e22c247bc06d00ce11840868435019602e4011801302c222c425488f7081610342b184d50c46165c14f87a0907701b476147738ee601b487948058d560434034806702c91dce3b981ad00d201b40d890970d56019c0868e7a8ee710d406580b90ee612a23bec25722311dce36286ab10761bc44028773266a037401b806d00ce11840358069121641cc71d80f90efa104c8a7490b81ba01b40338461021a01a46a7882d02ce104e2b08412905b01b40098021169a3862402c6ab021a01a4033882d158e3a740b384f10a2214743fd87fd100a18fc32987cd0d9e0fcc21f482d8d8a1aac06e80370de24cd403986ef0d6201b403384610d0219f43418eb9169e09fc4858ebb0f423a9c4168d4f22311e8600987a09d77032405c898b05f53ae603690049077153c36286ab01ba01b441d81d69d3b01b4355883b91a61dce0c1883a8d8b01b403384610d5601a46788f771e2e03e474e86c51f1a1dcc79a81ad025a4bf4378891f0ac23aec06c8eb89d7715842a7806700da01a478b81ad19e211840eb818b1d73104c77a4eb38112080c344477380da019c36281611f191b16033806d086a008c00986c5097612fc2058f828d8b019c0368f2900ce01b43628ef50172004c96b806700da01a478b80f9036604b436686c70d8a3bd4278810d0306045c0208f4502ce02e43b9806700da33c423087788d8b019c03680691e2e03e479481b30d8a00f40c481169d5f008c009853108153a7648f806700da33c423086ab021a10d4065802300263a742b085110816104c7c18ef508d611bc7c54e9d9d3a019c03481669d3b019c03680691e2e157c2b28f8f09be3e3274dc62309b124ae2f785ae8d5724ac03386ab1efd3a1e15c8e869ce3176c468c43511a11aae4958e710d55237e29c80cb00d2019c011839108d613a43a588de9d0f0afc7af4e7580d2019c78d4e7180ce056c7864e6b863e1d3a495ce75125639c4743492b9cd601b44954e978bb6385a749c7cd0cb139d621c8e6b0d5601b4495815b20a139c60ad86aa9cd71aac734c4351cfe247a472c719062920862b28e688d571aac21a8023003e004c48f85330a62102c47281271041396631f865291cb007c009812700da019c4728f07087a4132472c43b086e3c12410c06d00ce3c248298439209d1b860e885588d571aac29c806911ca39ac48f8e7108761b8474990108dc31aac73884e90dc22394735891f087639d472c8821208539d629c806b1d2640f2738c6ab1cd6247c29c806d00d639c4749903a9ce31aac735891f0a7201b40348e711d26403a738c6ab0dc239ac48f853900da39c474990409ce3239412c86ab1cd6247c29c8e711ce93a3e32a926f062139d60368e9320a539ae472806d0dc21aac03580691cd6462c842914922e613a4410c259104139ae03686ab00d601a421d9083228e39ac738c4df104123960338f7f123e1aac4728e598a723a4a472c0671e191d2634283c70acd1b8603386e11e1a1b84743843b20ad1b86355806d0dc21d2473846e18a7201b403480671cb2054c2b385ef0dc23e3478b8f3509be154447046e180d601b42d7806900ce39d478c8f5b0dc213a44724e7580ce137447085511e7139660338f7e916346cc21e91c890731fcc75e843d1d5d1fce21c843b23711d2629c843502a6159c73446ab886a39d448f8e8f1d3a1fcc21c843b10721aac21a8439087620e474d8003237222dc3428eb300d600843a4913321ea455c01c825701ba01cc35292d30bde476c2d08e5890733a5c2ad91b68d5739d448f8e8f1d3a1fcc21d88391d6601b403580691ce243d48ab909b22fa03740d6874f04b20ae435583171162469a759c55f02a6464a756c82b0b2120e621a8439087620e474dc40f1d6120e621d8439000610d434288b723711fce747806d0fe647223a4c29f0e911fce48f8e751d1e3a7474d855f00d2019c0b68e9d087a247c73a8e8f1d36157c2ad8003086a02e40368023002643cc8d98ec31d5a22dc342840b1b82048480287f3116246823f9c06900da42640d680dd00d64544162831f0d561d3c3f9825722f20264895829f10713ab6034806d213203740359151062e1d3c8bc831700da3b0c03591510006032405c835105f617bc4ba829f239e44ac16389b784ae26da753c2e104b220b274dc43500da471c8c6843d1d3646c274ec91f1cea3a3c7538e9c9d573e4421b8f88882702e40098dc108264b92753c0cb018e1532752cde110353a8614182871e79) (ReplayFast.packedGroup 6 0x44c6e24f8b83a21dea718c5011b8b38c46e24f8989ee2c9a7c3c2ab0f260aba7c2c3951f070d441e54f77891206027b9c7290e321bdc33885ff09893dc63198cbc9a07340c2634f039e0632727b5c3f910a9160633683050b013d8e3338f618ba21ae27afc2ff096247fa7abc63703e53d561ac81649e7b199c2b685cf1e6f489c2c548af85fe22ba79acc891e6713ec63441f38cda07ca798c0cf07553cae3d688989e3b18b43178b409e33141427e8c709e27017446048bd80ba22f2785c63f169d33ae3bf8cea9e1303bc0404f07895a1d02782c4fb187d2f262e78bc89e0713cc63d4f0183be034a77ec66b1bfb18cc6fe4ef98dee1e8a77bc7830a5d3bd62358ef387d60f7c2ca42118422081c2cb4ef189ee140c60e4eef8a02140c6144eed85fe1e6440d4eeb87de16526e2c6530f8e1c8c3b38dc49dcf38dc2614ed98702497276bc7c70cb13a2e35c86930f8e492c74586549d9f15ec7624ecb83a2064a70dce1b09853b1e68184c49d8b19242d54ec18e420c3a606c4fb0a0a303275dc4af178e494c2604eb980b208aa759c3b726de1952757c01b04553a9e30586849983330491285c29d3b18fc5984e7f8226350a73dc3f7247d032606480309ceb1dbc38c881a9ce3088c2a04e698c5a18c45904e558226131c70dce370629375e31785ca9ba70b5c2f94dc784160b4c13e4c1f89fe14042798c1e8b97199c2e785ca9b8b130c6e0c60706210d9633583648b9715b42e54db9a6c219626dac64115ed2bf6335866715f936a628084f3165d366e32b8af69adb0d647464d5f89fe140458a4d3f8cce2d225a7c4fb1979104e0e884128d6b0aec35a469b89061a6a207c0e1081d256633c8e1a83af03740eb46e78bb21b9a11dc2c50475233607889589163173c46647f38fe622c2563c1ef1a7d1096242842493bb0b3c6d4491781fa35b246fc03d169d1d86160876082e303cc0b8475f85861d7a3aec0350eb908361068ac69133173c6cd485f838a357a3cac1c90f29215e0748dc0908b070c44c45b581ca2772117c061045d003e043808b1b8e12446e280891b724e6c6da800f1ba6187430a85b49087031c033806d08c2032c46f854d093921062ec88448fdf19ac3f74715808e21022cec2d30b3911d642b84750b9a199c319808b010a217a23ac5cd0116021404488430bb6245c10e82930e2a1bcc23a4db1810e022466045b58b4216d44924d9582421362421c5dd108532fe334890290df087414948658f921952430c2050495217e34b86d108e92166182834690af19fc2e6808b010a176c4378869197e1ec437986ff08ee0fd442b885910ca21848f4885e90b3021c04583ef07f2216428684d3095614bc4304d938432175c6a94d8b859a09426c2c79d0e013486015801704552b1e196824e92b30f240fd491fa56201d2470c0e9014d15260e4854891a3015409348cd87f2366a360c6c11bae42c245bc53109a922d6321863f1971220e326857b0b55209691982970ea11e2e01a878a8553038c15448158c520f8c2c180308ff70eb41d58373246516ee10585ba8f17035c3c5477d904a09643be47e98fd21fec4a7821b12b11fee10b821912cd1fa649b8947043a24e23edc5331a41094e10282528f430b34126469b810e019426e81b70d36396a3b9c5d50b111aae35588cd09f6231a355c50109ee2382190c2ff23fd03fe2d08e5480bb03fc02e832100d239d421d909a81ff03fc48f440f83162b1a07fc05d01fe0c8435584350ee610e420786810f41103e207856100d2019c1c88685116e424a207c069081e36523d0c55d0aca01a43d087db0362427a3edc06920d51e862b2806920d610e421a87a1017201a40098dc11cfe3eda3d0c0dd0cfa00dc2b0854f00d2019c1c8806b0316075c3ed86f104fe4cd40398ebb0f421fa412c825b20d91fa621c843500d239fc83d477380d2019c02e8f1a8edb12bc26045f18f8e14fe257881480bb14fc734805c882736142ac405d916a017213ac5610d090176190853f0eda104c2f880ff02c21aac07c80c900d6019c02e80210fd23cdc7ac8f851ede06b41eb804301c20ae43b992d10d621a2475981ff1ec63d1c3fd82751e560d6c0c28d8a8ff709fc14e8b4f1ded1fa607f83210a7e1db42f886ab0172004c23e87e91b82104c0b080f9086a032c05c806b00ce12a42ae85110ff63d547b58f87057213a479981ad01c235d240fc2250a811fee0868067110606741f987fa8fd303fc29f876d086a032c05c84a90fd21584288881f0d0a019c7388f88903f019c31b88d119d9204631c86350a411fa606480c710220022209c0cb00ce008c045841308d6118a209c81f086a032c05c80670952144420987e907e633b240fc08500ce3bea3b9c6cd273e105c09645f18eda14fc07f86ab086a032c05c877300ce10d468085f102c2207c6c980cb017225d46d8851d095136c66c980671a02262c75d806704fe0a8c1ac831716a23bea40fc0671e711db629f8e690eda0c8421c853f01fe058487847738ac212a23b6c32108721aac29f8435019602e425480dd01f2008c009854f0aba14443b6840b035a03e440f92fd0de2075c0c590028edb153c0d680dd000602e400987730eda207e36291ba8ee7103c3b9476da5fa1bc43b681d6902b1d9c26047ed903e1fb40898814921712e4314453f8d56)))) (q (q (ReplayFast.packedGroup 6 0x18cc17f8de9195e1924966927518b11d0696588890f561d0429a92c28e8338bc3178fe325624b5431786930fae49442b68f070e82490425792030a7614947ed8ac2a5ab325c6418c630a764b3635c878f09e6154a3a0cc4516ee12c417f86470e813c1e6368b8918960bfc3238f06a59718bc5988b49166e488424946e98dd21e8a961d2750c324ae27f0cfe114fd4af62798f6a9bf30d5c6fc48898f5622246478cb318fa2d0c258853b0c66480a444c7ab25864ac41bb92bd0c5e38bc3eb925125962b944448ac2a59718bc71786970d961f5c92886710e321c5c9658b49043a3ed45cf83052466299c13182e305214b2e22e8fdb23d23114598821d1f6a22645c183f50c9649cc61052698c9249a295ec62f25794b0e3d592b10c5e38bc64b8acd166e087433886970e321b2c7da88b111322e2462583f50c9649cc6124fad88ba3eb295ecbf717f6483460452bb87de163a95cc1210a2e1352729c21b1ca54136333904ca56f1c5c3d24e539f6a20ac72952b58cd2199c5644d859b0a0982959c6690cce32322d2c2390b493fbe3c185c4920b131477c8e328ed7087448246d788ba0fe43b6876b0dae3fbc919520d89624832958c5d11f1d4abe13681be9e7b18bc79e52ad8cce18c491388b0a54f0b6c35b52a58b2a0164112503d8cce40f25ecc63f17b14a8e06784a8a53f106c8e4529da4a214aa3d5c3770f5549861f984ff24c21db294dc51f21854a667018594a48316fc9208c44a4fb165c2ca8fcb80b249f42054d2da46634b41b54cc5842a0fbc2cd4bed82c233123d5cbed0bb63f2c2cb80590f552d3e10285b095d72c7c5758b190cce2d3a94bc3f3247d4a561f7887ca5270b6c125529185fe1efa947c2010d161c2c9c15287840e368a2bbd139172515d62ed8ba882f718cc334869324963ed402082ff0d761bfc19085770cd2480c3a091f7036e15d407d817aa507363c577526f895e117427f83f3098211cc368876a8dbb190436e525d87de496e2ed859aa4af11742394ce58bb2174454646dd99ca1db20bdc17b0dba00427d4c5db1f51494e2ec85d11565491e2e885d914f5490625791f6a4730064017840aa36319a43338c888a7f14fc6af51478bf237926b2c6370af63592717c667228d32f639a8719061e18042fd8cbc9abf17448d84c518ba217645694c2b9c5e0c3a60fc6690cce311a60cc6410c7a2dc2607c2ff0c820c925f6c6250afe09da5f1cbe317d930366068b15167a13fc5904c0d981a357c2828b08981b2c3c2818b1a97c714145f1401d803a487a139cc0f183e303491c4213a42e0da2010c021042609cc0694c0f981e30646154c0f987a314427e8c0ea47748bc2d74c2b985613d46395239988613e460a52358c8218f45ce465f8a6a048432f8a930349489627d8b0aa4472cd427d8b24a1c314d427890e0a4432cdc29d8b309b7318b46dc521f86d60db40479216a433023c1b6521786160c340185211811a0692907c2c5136d1efe31987be992b19a43338c94a41b14ec901520588ba33aa8fec6690cce2e1a39ac7d10e6947ae3eb925123ed478e2e885d915c9477633485350a76495c6dd51c789f614146104ceb8a7633ac8f451b98ba2176457151b78a6a048428a84daa363176456451af85fa0c3a8b8c6190992493a8b2c217061d3f2e2ca8fcb0b3512662d885ad093248ba85dc38121752d3e3208b4ea177192c18283772175451e3348c96a27f085c7da51398c823dc281ac669206944563a183b68327074485f8192a21715ec2cc50bb86d216ec85d5109850e0c5287fc641173d43e631f8f70a1d747ec3e38605114d1fae2fd87eaa1c3048426d50d18a2e430e1ab8662a18317740f950bf8c661b94375924b0ce218041884c1d89f6141460e5077843a41da85dc35510b142c616685f2a15b087468545838c9a160c31450a5843a086c4f44277a4660dac16a8276a12f18f431f8c80a12718b465e4eb383a23aca83bc69324961cf418990770b1d2aa655484fd1575420e27e8c6ea0f7085c5284fd19fa2226283cc21d15ad41de1f7810d09b141b628a84d4902b193440a481f8bb6207a685c6331a151a7e34f8654a0bb0c141b850538962310a827c5d70d71243648687a298d712b4635504da44e38ca821c56d0cce18c41908a868d3b18c464b8b4915ca32ec65486690bae0874280869ca0371c6480d50418baa0fe46f2503d8ba61aea81dc263246540d62578de4a05f0bfc3de8cdaa05b1f1c815c3f919f5407610c91faa03717ec187501989ee31d2808c53b18f9403e04c8192a01b087479e50038c16183c2d54ff78c66241251bc217146d3fbe1318bc89fd7147c3314e399c72131a7f1c305107a0e5432583530b760d1a7f0c21b13d53f7600c860c9fb7199c7d64fd585fe19143474f059e0a31327e8c82b06293f2e31287509ceb39d46a14fc7895a3b9e773881a983313dc2818c189bcb18c46f24fc386ee1ed2457c8af0cad3efe23b8e0f0b1d146628c924e815301440544fb7843a3ed617f830e9f6712fc44c4fad87f2174431886bb0d26172c379873d08ee0a1445848e591ca19c27d4c21517513e9e27b850118dd3e9610e8314903f00bc00d881e9f4303d417d4d0b9a1619c27cdc373060a0e541b54f8f8baa176456d4dd383f2159a165c2770596374a40fc3eb07be207a7c6c5011b8b) (ReplayFast.packedGroup 6 0x1e447fec05325c93f8e0e3816c9fc304dc0b34f0195ae2b3429d8ac29b1f3c046c7479188ca1e427edc30900613e3e24684a88f231e44150809d06fa176c31b8f8f1ebd3ece8bb8f8104b245327d6cf1b09d23e427d2c2db04993e3e56585f31ecf49e40044f5f8952123c2f94f53a2d6469c1af90de9e6b17e42604f0b881615f42cb4bdf8ba22f7a3c8c0530f213c1e2e8926e9e03096c12a8f529de3077c0d0479186fa176c31b85970c3a15f43c849019222240429d88f09d27236c27988f09bd33dfc8ba82592295366e08c81df0339365e29a91f10062047426a4d958272059a5f7cbe907e62fc25f3c1df03952f961f98b1697c72ef42e18b228f173dec3c58ffc86cb18cc1b244ff97c62f9c5f784ff18012f8e5f185030a022f922f8cc0b180e2fc45fd85f124e12ebe2818bae9b1f44f41c48f669abf14cc3da41eb83d63c02683c1c1075133460d181550349328e6518b3699873e643ae900896a70c0417f8b5299472cfc58b8b2324424982643ca550472328a5bcc09d03452c7e31f8a4895d7425c32a4ae58c7a3202571c10d03392b2e29986849577071455cc52102cd1f8e1cb87e2955f30e427e8c82955b3bc460984fd18812a3e250854c950b02f405d83aa94f7186466549078942129c6cb44958ada1712173c49505cd22c616783aa9133341c3b747838a3a149a39ad29d0fad1b5e95b82948a33192428c469d8dee21522bbc4af20a505ee2bb87ab02f6327a32bc78323ed05ee3d58577196615dc3d5865702f6199c2bb87ab0cbf172c63e46578ba62b7a2e5c62d1e1505ee3d5857702f632d22bbc6571952172c31385770a6a334434e86d70aee14d42b686670cae172c18282fd0c4e18bc32f8a87158a24242588aba8d3b1a7436bc17b0cae2cf456a88990aef1b5c2bb8de90cae172c18285cf0e6a2abc5438ac50c8212bc82147358b9e199c45890ad16d91b5e6f486570b960c1453b8af10c822ae22bbcde90cae172c18286d70b9e199c2bb46d79bd21a762e786670cae172c18289068caf172c313869d0a6a33442e5865725961b5c18282fd0f563e3c31787350e320c3c10e92b51fc51b5e965869d0a6a195c2e5862702f63e945718c951f651a7632b8de90d3a1404631469d8b960c1432b869d15ca38bc2eb90ad173d1a762e58657163e37a41828a7b0bae40b46cd465f8ada173c3338aac8caf2a3c29a869d0ada173c33385cb060a0bf431386570dae2ab454284fb0a0a197a556c62f20ed195e547869d0b960c141bb8aad14ea29cc27d8656955b2a3c34e85cb060a05ec7f08f35190d2a3e547869d0b9e172c18282fd0dae2b2c5568a849597173c333876b8c5e1daa547c69d0b9e199c2e583050c5e05ec5bc8fad15d514b62e287830a5922662e5862711311a760bd869d0ada173c33385cb060a18bc6618a8f1582191c7af8aca99871a742e586271bd2226617e821d0a6a0c3c39386cb11320fbc6ca469d82f63c1c59a45cb8d3a172c6544b2d8cce47aa3f5c7eb0b15172e34e83770b9522c62e786670c5e0874349924b0e7a22c255ccd5f13e91a7634e8e93198613ec641469d9d26330c28284fb165a2ae4334869d0a6a363c32fc377154e197c8db4d8f8b9e13c4317821d0d26492c39e8315113204347ed4cc39b1e2cb455c8e930f56330a7f1d1391519330e3348cc3157e3e3c87c4cc38c5e175c6614d8f965a2ae474985cf0cd23f8c2e78d8e9fc743e45614a858cd243e489c8a849b1f18bc6614d5f8ada173c80e4b2d9d26357c27d8a73165a357c55c8d8f1e6b173c31790e107de40f437992569b1f3a4c6af817b16f1357e5a48ab90d3a0ddc2e7862f23ba2cc232bc53514e629ac29d86570f9e1c4c92c4c878c5e321c9068aec990f173c334862f1b1d2ff65fe858a96f313ec6d48b18955b13ec2808aac9573357c59b8e931c5e31b427d90f88daf1b5c5bc92b5157213ec7b84b79990e13ec79a8b790cce42b27f0d223190d3ece317821d0d261cf49258315061e043430292bb09b13a4e0bd8e93169619a46f48fa51f653f6e1f784da9f6714d4317837724662b9c13186710e2e21bc04988029e0f05ec3178b47241a2cba749c17b19312f6627d8bd88daf18fc3208b788d3b37a4316817b06ee38bc78385010d3a173c33886970e321b2c36b8acd1d262cda7d6c62d0b9e1a5c36586710e321ae43e38d9b22723a4c5484f07956e318c591862d201937a60bd87ab196a05ec573817b197605ec7838de919313e962eb85cf15c53c1e0bd8c649d2718bc2eb821d1f4a3ecc65e4c878bae18bc6438cc3843a32f2643cd3f25052ff63658e929213190481749078c5e363c57848b1913212fc18a47999c6e13123a0cef9116111ce661847282f71eac3a0879919362b3c33385d302f63f8c5c58b390c660bfc349924b22ca29420bdc7410f561e6464d8acf0ba6199c5fe817b167218cc52882e3217647ba0bdc7990e821eac5678c9b0ba62424483818306b62e2c6438b3918de199c17f87bf0962191c0bd47998e821e646544de98cce3eb232dc2ff0cb51e663a083770f320c142e5c62f191611742e547998e82322c3cc8ad68b9740ec2e547998ada199c3178b9318ea2cfc10e82ff0962191c3cc8fb485cf02441734889843a3f823a0c8891fc61eac3a08e2f18fa323c6598adf16862e5c258853b0ba6)) (q (ReplayFast.packedGroup 6 0x148c45e8221247a088c783800d159610a2572c5f106fa05c42ed86371eae07cc57244e589ca302a7abc533076610a2410c6370a4209cc410478b830606940d190bb02a23dec3c543b38be20df40b883b31bde3d5a7fed32300113d5e0b885f106fa0ecc7ab8ae50442176c31b852104e636741578523104136766ce8ff29eaf0ecc2f88aeb8bb63d5a572c5db05620acc575859688c315fc7fc43b3876614cc290827323290ece29985f106fa05c41d98ae517ca085413984609fe70abc76bc27d11f302f447c4be58bb60ac4159854115d70bbc2bf827c95cb17c405c8359076614cc1be85db0b363ff4182882489ff046411a43b38a6617c41be81710bb60ecc1398aeb005e2ae410a846197ca3b5a1d9c46101720d6429985f106fa05c42ed8637060a13fc205822304e60acc1708ae50766194a572c8b515c90ece3e8871d07660e041b54fcba2663e6412b915689ff0d64182867506fa0f8c19a836a88c302e429984ff08c12bae1be85db081600641118ab985620acc177827c94f704840f7819c8fcf070469645f18be23a5c57583ff0bb62ea402c857b0fce2ae4112820509e229ec24c4aeb9f9617c657586370bb63fcc88880b915ce17642f84aeb8c5a18dc2ed8ff32222478c870936115d50a461328290a23702040b349b58a22159a3f3c0b90c6e176c3f3911123c643846dc85f198162b9c5348b4b17c217c41718217136a40b21c7c42b07220e3a888c66d06ee2b2a887c41b190943f614083b28fcf05ec87091e321fa1f9c57350fda3c605ec87cd0e11b711f9e5348b4b17c218cc3f350e18cd219ac5e65053811e48ca7f2cfe522360a0c8874ff98bb6165a783c0911e0d33460e4836a88e319dc66884709fe7414c2ed8ffc9fcf3f9c8af8ff9050a44727f3cfe705020a1c7f94fe79fce0a0c888423f8856002411f83a6a177068c0a981a4a15b02dc06182faa0ef0e0c57b481f903e11aa433c0d110cd3f2e2ed8fca957314d42998ab90bb63ff47e5ce971f962ea2829c0b911f540f605d92a29ffb3d7c7c9c70f0be5328e3878f5e973301642ca4abb819a4afa55cc0b90a6623ee07a88fa85a31c3c1684867817e0bea05cc17106f6219c0b8887f01710e4695586910506105205cc171017207b4104c37b0345047e3128209254902e60f68abb02e202e408f837b0bb60bd415782210721047e55d85db1572047c112802f0afe102c2ca4ab982e206721b3c02b173102e61bd817102f60bd41e7819d021a0464139817106f6176c17a82af06ce0e5455d82210446208c33a82150c6e10a47af85f301721c3c0188e9707de0f8c31d865319461f1c391876706260bfc55c4f41a2a63e4c12c917a9e0f0f7c0184abb83da2aea68cc4690afa0f7c2a0442998ca10a46554abb82e2176c2cb859b0afa102c02b819c83c703e4096419b85ea0aca0b8c1e30bb618dc0b88e3d0332066c43d87aa95732e243b68b76885332ec61d8f071931066e0f1837b02e218dc2ed8e3d0332066c55c83bf0cda2b2c214817a9573176c1b583cf0c4a0bd40738a930a81066e0b881e30bb618dc71e8f9b0332066c29a837b0cda2b2c38a93a324660db41cc8ab9061a04ea0ecc1f50a6a0dec92a417183c618dc2ed837b02e214d43428715014a07641e09254885302747af41d98c6e176c1bd85350d0a16e4004417183c60dec2ed817103b2066492d8053081600bc7fe82f505560e461e782bd85aa09f20ecc5db17520dec1d78715011a060c31b86850c3a210c05283a70a82346400483bf078210ac1c9932103420e340a081ab072203f455d854f03b21bbc37a92d10d3205f43a5823f04fe027415582e90fa6373415e423fa54208fa0b8c1e306f61c542ed8637085214cc56581710c3a16520b8c1711ff910a60f1837b0e2a176c31b842903361a140528abb82b609cc238442983c60dec38a903d033210a404e82f5079e23e443d835115760eb25f2c7230ece414c2e18f4117ca2c8a829cbbd179a06545da503d86f6176c31b8685014a16e400483c10341407623580088853014497241e383c610a43d585db0b2a166c312829d06dd3dee7bd917304b24522734c6331cd13d9e1a3814f069d2fbe16c824c8f230b742f54763869e0d623a7c11902151be687a8f9922fa426c3a791568be3407457344e597c20e0c5d04429a07a014421492e488c32fbc2f8442983c63a5c38a85db0c6e09fc1be87910ec614cc565861d0a8211a414e82a11ece118c0048415085613941d28429056e10bc2e0831707621184101875f0df209a23b1c09d03c6176c3b1859aa07b078c92d4c6b8aee31ac62447918bb615f40f185948ec70a847af41e380a61c5404685db0c6e1e445d4903d0a663ff41be822105420a940b885f310864bc41ff85e90062078c08e81a082e33464029808d0bb6060c31b809d053a0a84152840b0be6210c2318009082a10ac1ee808b07161f4c0b8838d26420adc2308391093a0e4c23e8762a08709fc8f186b8a07b3ff43c885db17520274110903d0bce12a27edc64d1fb618a281ec4a901a2122c2d78883049540ee3e787130ab140be2e88c629433283450c8383143d3d06591876d166d363e10b8cc08713363c7a0838921f9097610b825ca05b085c2e14b4795fe09945a3501d997609945f0500d9a7e1ae27edc3071fb53d9e7b386848f23) (q (ReplayFast.packedGroup 6 0x4b6298826724f6061c09681cd099e159c0ed83b90f963c940c38e93087643320edc531039a133c31c8267086a036493d8187071a04b41e283af0a9e0f4c0a09065035a076c378933526f2151c20b8f288a8f105c01a8073218a3c9c12c92f521790f161dd8974825b099c93d812d20d2133c21a818726f2105c866412d8a6207344da8267086a062c0c3927b0aba04b49bc90211dfe10ec812412d839a18e42988267086a49ec0c3838d091a0f141e7805706f21a042ae805d075e153c38483ff082e39ac1b38597025a15ec2a34e6b82820de434080830afe165c6a3922f1e52418486290d51cd642f2787c1af20bd04b607b81010259020e1b9803106a2020a384c05700ba10d406c83af081a00bc014802d07ba08b40a08f0f035a076c37893351e4e105e86f843b1e5d04b606c80851e1e01840d681db0de21af499a92fd025a3c9c270841721ae431c15d87089e4f3ca485c90c5006a096c0394f0f9e1e418c21d9060878b0f144ba426784ce1a040e69069030e3c9c84383d302824192843c2670d0219cc298863912e93c9e83484cf24f60ebc2a784bb1e4d0b1616280769fe7138428442e985060adc1744f27835a04a40c380d91fe6076c37893350e76421428484e11e523c86220937884cf03640e69069075e153c13390850d521af40ed81a90a62133c9aa856684cf14c406c927b030e41a431c838d24621a1402b83af0a9e3c9c0d781db0dea1a6413390871e460a0c1438f2127423c7a843c38d0c72421a133c38d04ce421e4c58f2484cf0ebc1338f229e4f3c9c1dc8f24a10b00d403a4ff381b23cb48318035035a3fcc0ed5069839a49ec084c5310a2205bc2b3816709aa0d440e38108a077005c81d436386060d8a116c05900620ffc116434186820cdc1e8503b805a10327bdc04b04560894169c5df0b29082e10582d304950ca607a844901010c9663185111951067e2ee819e854f0ca41928061054d3b6616d82509d27061c86747eb9d2617dc3f54e93a1d619522aac53b0aa9094e16d8252921318cc484422d80b208b272dc24704490c961928329037204b272cd1f109a532c60f2839d07a124c61bc9366923f177471e49118b42463a480c5d5196123c61ec80450021236e0e092c49027023c0468197102523060dd84df03c522a62418e5a8d1b03bc03381c90d19222e04782d301a521d623e83db08411f2e22087ca82fb03ec0d5817c90b715440d881d6877b0ef43424833889e03bc2ae8f8e8eb31d9c3ac480ba6a638dc6a141cf8802177c70b40cb81ba08bc01b891e818f031c7bd88f109e218fc48889012489031e063883300d2019c0b381cd039e23c448884fb20763962063c83310ea236c06580c6839f493c49840cb91e2032c086891100d601a4090880b249e24c431f885b1cb20bf417f87d111161c741a8834f1db222a2065c91100da01a427d8931039e054c26f84dd0aa241a2063c8db11e220cc488806900ce031c27d893124ea048490d816c818f23c406580c70a96230484248db91e204344888e9311b6350c37b87cf11e239647bdcf7b126142160368069210e464c270918c906720cc7bdc901039d20ce4888833222a24c2491c4f119961aaa419d1091066073c498483391e220cc8848930918301b4034918b09d24212419c64b0c92222c02e88c10a3e248c03580691ef620ca884c9012212244207fc48503fe03fa665c5351995445627d88f0a21318ec92245bf82ea16fa85dc113103541d629a812120d9413e18183249fe74cdc03a4833a0ea20ca7bdc06d00d613a426f8923106608e48a74f57880221f2002c00502593c7633583010d1d3c2e181838306493c1e2ee82f50be53a6e74d85409ddf100470b45a98b523e92207c03d081d12562e784949daf14d495c4e338b9e38ca46fc0d911bd0cfe2ef833e9a5718cc78e46fd8c960d5469543218c660c8234ac0610d2903fe2d0842301fd001e37e86a900e6001c11e4defa22205ea146cdef051719bc145828d222937be35c86930e86492c88483b69ba718bc8274d038c62340a176c2f305da034a6cec05708152f96079923695d749349a94ae58a2222da495c5111ba522f67778c130a0a313a441c2b305620bb413e48218fe63e6240acc83195214ec64b4805826e0d2a00ec377011e030406187ff0039200e071931c8f1715f41ff85948d6b036c35a45f19e16166a064c0c30191160696380088a7f189430b834888e31f1c29f92528853122425441718c9a16c2011c0230a6a17c41be817110050ece2348008867f15fc11085968423084413e40b98bd209f2011c3b30af6176c74b85f11752088c20583dd004600a4679923d04420df405c81710c6e0cfc5758def1dae0abc29188050b0209cc238433f876615ec2ed8e970be22ea4111840b07ba008c0148cf3247a08841be80b902e218dc33a853308523fcc17785230b0224ac9c3881511060cfc2f381eb0a4205b22c0c3590c9a205419685b0885314cc1be858108520abc7af826f150a092c2d8861b06d510a61be93870b62186c41243b38be20df40b885db07660abc15982071eae10a46f78d9c88533d5c2f881710bb60df41d982af1b9a09fc31b91110a4209cc3c543b38be20df40b883b31eae10a46f785230be20df42ed88208853176c31b81f317c90ece1d985f106fa176c31b8ae51b86) (ReplayFast.packedGroup 6 0xdc07c80df025d27ee4da8c6e825f01d43528d4b13f604bc754831707820d623b1c60b0c2618d44ee83c91ace1d8a707c9b50c6a18e421a827298df18d431c827297cb315c10d8a3c936b31bc31581ef136a2f9428181130946264a5f2cc6f0c5607bc4da86370c722f926dfc6411bc23ed26a7c3591d2931be31a8639163231bc5974d478c56051c74a4cfb9b522c9a3d4c9f51672086453b462b8c561ea431a8da9165e2c9c637c503187f128c58549a9a0f241ec567462b8f52044c3158941136a26a44c0c21b187918ae08687a9097e19ec31b867d0c6a069c049862b0a02291c63d821b189918ae08687a9097e18dc31a8c3f18de26043d484bf0c56086c2ea904d148931be96f8a40987f19f433d81a7012630fc31b8635189a260663d8503130131362ea84791c1e164261fc6370c6a31bc6398c3d8baa1faa60dc605061d1ea63d486370c6a18e46218be5987e2d045f247a98c722c62351c6a30f512f963f585cf18812d0631b8639146230fc10d8b1895e718dc025822b040e089c33e86790e2a148c157474d8e9a1dda54cc6370c72313451a821b163521d6057822a82ff05fc43a49578bae255a535c1f50acd271e2208eb4933f18dc31a899f138d27ee0dc81e2936b18d44da49a98c6e26a459449e98b9e41324dfc67b03ce07242b349b5965e18d431c8c43022626c2355c6350c72034c35588ea933f18dc31c899f0a0226fa4d4c113135526062518c1a928b044c4a2496988921c52463c5e917c9217631c89a9164e044c61e47fd8c72231c3fe811310b9172627084df1d7d14b6296845d0b92180c77b452d8ba2117429645a58c8a1692381ced91b1617ca12ec70304b9258604e82b287d318e41be83e892af08743f5493999f6336a449c27106dd1ede00c87b690a3086c3f548278bbe165a401c239209d20063e588271e991f2e3e5825904ae447a3e5d10704b645123bec05f0ef91f0633b8673055608fa3bec06100ca3c5a3b8c63f0a76491239dc51109b51c2633f8683055d1bd629a8e588ddf011c40146ed953229b410d89da8dbb40741ef80088d7b140436e46b180ae134a2cec855095a1dc2096c4b11c8903f62ce80fd02591a6629a84d88cb7023c16b8be48b3f19f433d81a08b3b062c0964579831606147dd454785ae09f2259c64504723c2a218c48b0861116e891917504aa452a22cc3f50ee5115e0798566884f143c9274415a2aa470c2d091d6878b0f140c481851fad0f167e2818b215508f611e8faa83bb07747d1439190a2224a19cc7bb05d3006c04042e59f5e40940c390368487407c0c39030847b40cc0c3902083bb405c0c39028825b3f4c0c28fc081fb0624853409794b627ec10e89e88107085c10c8b4080bb017457982171511017610d821914d500fe12c8fec800f00e403a40018a8e0734834927b0126119474980fd0002002421592cf0721000611e8e930a6218e49188685039a036493d812d20d2151c1d7854f03ba1bc437786b108ca1cec6a784cf0dda4cd401f80fd0dea1a6400382b500ba020c04d8035000206ac78f408381263f9c0418f3f08764462041c2831d4210ec886405d899e03640e683af1a8e05b41dc82e505d20bac19c82591ec9001e11e85311d2618e43429231039a036493d812d20d2151c1d7854f03ba1bc437786b108ca128c39d8d4f1cd6133c37693351c7a00fc07e84cb0dea1a6435e8415078a01746a382e505d20ce47b282b904b2001a02ec0d9084e07341e8805d25fa133c02b83af02360d441ab8243081a020c2c281fd012d090e06c802f049626d41748242884f026c4ab895b006a11747a3409781263f9c7f29307010a025c22c89b9130226ec132845b08ae13f4213910c88b319a422e8459100227444bc89690af21a2c31686410966196a20ac3b902d90f162cf86b101b207341d783d104f20b9417483390f823d9219cc7cb1e9d0b96172914484f30944126833924ed090e85a906f1c9a198211ece930a6218e49188685039a036493d812d20d2151c1d7854f03ba1bc437786b108ca1cec6a78e6b099e1bb499a8e3d007e03f437a8699267a015c131859d02da0ee41a893a1136a09ec0fe823d04f20ad41218415047224f41e28938882b25841e2896e8487036404290b3220206ac12143c5856a03640428cc103560bac121877d1e89090e032841900ed00060428001006a01dc7a2847d1e8d03f629884cf0c7200cc121403f9c7a00fc04d827f050a03f41788279082a090e4c5816c81fb00fc04d827f0486021474f8709078a3c8c7b78f6d0b3a03f41ed8dbf1ea11c26142827f042a024c384859d1fce10ec8ae4e93839a3a4c8344e9fa0fe3c5421d907c9d2714c426785670d0218e4246867312ea4d0c1e74e6ba0d2133c2658cca9a9f128c9bc473b89464de406c83af0a9e04b40ee86f1266a421439d854720d2133c93d84bb1e363e647f98f9085cb03646a7803500e63ecc84082e52191353e7b48f2305ca3c523e5c03501360a0c89d423d81b216749d087cb136a08f479d9105220210ec842423d857208f412c8f431e220b9478f49b5a0e2445c85b82e521f51f2e06c82430e123da47918f1505ca3d42384c03f210a01cc6a7877d0876450a2a3c1cd20d214c42678567038e4d521e2c03f04863a7c04d4267a0b213a482a412d825a41a20edc43b2131)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16ce240846f1d6d02d61f28d3501ae0f9469a83e5015e0a5c78584691da211bc72b85ef1d6e00d403a86a50e561792057c3e50202017c33e82f705de0bd42ee827f0562345c047808501ae00d447880750eba1a940c185ef015e21147168e151c4611bc2438e1d091202d46bf81bb00ee0b241638e111c0207040358d7c8847013c093417380a618dc31c817287cb0a84713410185de0bd408080dd01ae37549ba8d1287bf0164208423b80ae049a0b9c3df0821040617782f5015e04046ea8deb26ea0a5c6898f0b08d211bc6f84101815e23c42f7860f0c160bbc17a827f020216b42d5806b0916007c0b98447047638549ba8205169a34a402a875d0316358211dc1a900be00ec11d82990542381471682c3092238742d98074847701bc11d8205270e2d3402a8d94847709fc68b875d030e36ba0b9c48b0c6e48bc1f2802f003608ac70a8e1d02e60a642378d1682e738b431b86391c0a124470e85c1185e0fe460941018202370c7134101815e23c42f782ef05ea389c9ba82971e1604042178eb51a9e3ba47238e651d860c5c1eb84850ebe16842114101815e389c14b82f505de4dd4785849f08d63ad469a846f1da102be31b80af1d72389a057c6370c720064057401f8c6e19f417b85dd19a639b40468e08802318dc31a82f705ea005c69080110c22040400f835902a6046418b81731afe36bc6ea866101ba48ac35488f1210a4b5c68b41738c6e18e40b98011003e184408c8153002e0bdc343823b1d691a1e06e80d725ae344a11dc2f50c6a007c1ac83170c220404008823b05ea18d400f8359062e18440ad8101002237244788d9f0eea001a11dc43d000e1a946a5802b9b4a19846e7401f8c22040400882f505ee00ac00f802519a608ec0378da102d908ee08c81ff894207ea015c0cf0c2204046c68dbd0c6e34847058011003e009401582ef047607244ee8e911bc603746cc8e811d321a1c35281ff1a9638d433083170c19366631b863902e51a1e008801f004a0bbc0158611020218dc6908e0b1b7a08ec4ee8de301ba3634043803900be03dc74c86a51a961a1c36283d91d0a1244744423b9b1a182c30983491cfa092c71a825703fe08ea308c6130c223c6c6cc4f2781ba3c8e91586a91e2f23c403a4d999b32007c0128da119a53a6647880069b4318d431c849f094214826cccd991db502c618b80b1015a06e44db8ea3066239026b6c6351ad9366600f802505ee0bbc6b180d30c26184478d4d638c6a18e424f84a104e5327654c80f0965735fc2708e18953318d431c8b2b153213cc27d8b2095332cac31a8f1715312cae31b863516562a6427b8c9d04362952595c6370c6a18e427984fb17c903fe31b8e0b1d023a647468d8d1d0a38d41eb84e10b4203fc595821b18ed004617b8d0105ea0bbc00845c989c213746d0413389be03c2022cd991d7a358c2e480f08023005c0408637003e0094015860f0c1618e42f784490266127c2d580d3049a06a409a8eb50c6e348407b8e270c1e182c2d580451a9e3ba46d28ec31c8e0c5c030812b07ae07fc2d0922b124a004278fc63506b2339a78dc13502153c5e27b8b3c9e2b182c3098139069d3bfe6e68dc3056123c647884350c6e18e42048eb491e30bd413f8eff00be10f421c8edb1d86353c18b8e95029e056c0b08da51ade37ec07c822f16a248ac69a8299054239947138491011208044788ed09e23122c09c922f0052197277fc4350c1e182c309867d05ea17746808d4f0bde2bcc38a8eff0b560ac47618dcd086e3b6c0b1814d0695353e31a8d4e9e1700bc00d89589dff10d417b83389def006c3dd4ebf82c63a52750c6370c7210222f2c2c30bc93a7e891914b04ae3dfa749cc11132a044c5894e718ac60d32735c1e70acd00fe7fd803f1df536b66d68f389cb30d3c729c11f044d375e8228f0d04b240fa5e2cb77177a0e0c5f84b2d978a2e0c1c18bf691c7123481e854a91a703b4467c04d0101232e2e88b2c90e3005401388d319f5218e22085948fe31fc427b850111c51fc646584fb119d1b0622e8dd684cb0994048808d011e02647f88fbd08ba05d444d431b90c61fc4438845d06350b9636082e486370244046831b1ca642bc0c58fc89ca70244046831b20451436298850d19ed393644b845d11351f96046808f0fc938ce28688b69c1f11742e88fef0a5112e601480250971377e014922e9a8f19249314cfb86e6414a637c61b0c4a16aa23cc09908f1025604a901498573f348508189204d2fd623e8dde8a5712c429548fd912e099447e4beb811e0c141b74b4183123f3a469c2250c4a165a11ec8d3047927ee2ed85f2936b030c06285ea924700a400a840c91d719242ae924e914f031442ec0c10a951ff61b9836c8ec70314060854c8c57173c72946058bbe101c73845a98562039c96b43c987f238ca0efc6130cfa19e4047808d20a60abc2a24149840a16a2097c149069103c609780f11d2904be4da86350c221ff449188ea81e318ac09783c905c226d40e686350c7231bc0788c4316822fac1db87430e8a1c8c3e48c2a81e326d4637862b025e0f2417081cd0c6e18d425f80f10a0231ec5fa8a4704360edc3a1879d114e18142c640f1936a18ac09780f113f6351c42e88e303be127c3b14c6f8c6a18e467d8b18825f18ac0ae8e0f1a8e18d46808da51cee) (ReplayFast.packedGroup 6 0x19c07884e109be3a14748801f8386007a01cc01300ce00443058613008e05740b1814b1a8a37d46bd803901e2138426f834f1bda37dc0e4801e808f00446f1804702be3a32023c0131ab200446f1806701e205140088de30c16184c6c6834909c2137c0e08e851d22007e24b801e805738846bf8e1907ca3522009c01102ae05446f1401185ea004418b8d4e8023004c00880070c1e182c17782f50bde011c01585ab04a2053419b8ce68057111c0158f111e3d011e0098007008e01841948d0080c3111c77b40478bde004c00880070c1e182c309867d05ee0bbc2ee85ab1b863bfc6e6824d04a200640fe80610692011c25180811a0101860b1815b199e33c43be8cd919c23334020808901f208bc366868907ae0f6c676817319e9011e1988811089e339a009ce950026001c6804013802601160ab8d6e8027055c31a82f500220d64198833704fe00e46cf80131d46018407c822f05320a843668e5f1c424c440448201058209a4020868907aa17bc2348ee10b823b2201cc2f50c6a0d6419b860f0c1619f42ee80f10bde00ac2d58dc31dfe1c542518c9d165500ae2db801b06510046003827f002233740158e411c6a055c0a58d4d1b0603c45a884e11a3625a471d402b82c638d2008c007002200ac01c814f19cd00e603482f5000e3c7c09c801f1ac633e2015c011027e052c6ac81cd00220bd409f814d0072052c00382ef00563a3201cc0690cf6159c25081c7003d00ae0e6867b0cfa0b8413f8c9d1c164dd414b81a71a46394406c818b11be00f43c2899f0d664cf43328d851ce5004613f8011007200ac02281631b1a2d440ac81631ab101160b18d22805700e400882f504fe00ac30586131ada004c0ab834a805700e493d85ef0c1600ac03380110c260bbc17a8d63003e03040238d4f069e1a3402285c900f203c406c8d0880f317240788d731ac235ac6a082c70d35011e305861302ae0d2c6a7403980560044003860b0c260bd413f8f1f199e33c4664834b035a2d44666815b19f2138409886d50eae17bc47884251a0900ae0038d010c16183c17b85ef091611242d68081003610b2009cd2f1b3e2d446b440118022001c4b48d00802317bc305860f0b6223c415080071a021c5493d8011089e03fa008c67b0cfa0bdc03380470e2a055c24f801f1de24b5a003c02b01ba3a5417a863506b200441998331062e004c14c80af11e2001c3528d4b25a600e412b86651cc900e66c186611b6500ae74a82f50c6a0d640088331013e0c5c0098299015e00e46ee8dd904ae199496986a500f1004604f8dfb00563a54008814f0162364406e80af040209fc47880070d4a1c1c3b08d76816302bc01582f50c6a3a541ac801102b609fc05a80dd015e0bd431a8e9506b20c5c01c8f23045d00ae17a86351d2a0d64008814f02b6027c18b8013053202bc01c8d871aa23774793822e8023004c14c8e65002618d417a8e95013e02bc14c83590202049c18b827f040200ac06e80108057379c6bd802b1b550046009863505ea3a5404f80af05320d6408081271d5202bc100863505ea3a541ac831704fe00446cf8dc9005702c43304011815e080401c827f002235dc3b0870b266a3c5a008c1af002601bc31a82f51d2a027c0b386390022108c0c18359062e04ac0eb86f125fa00aa095c1af015e0bd431a8e9506b20c5c01c854f15323c8c0984127862e050419b8d451aa235746a680dd058226da080c09f05ea18d474a8359062e004c14c80af00de04340b38d9500d20cdc00f8d631bea397c72080dd057e26da04fc2f50c6a3a541ac801305320234305861305ee0bbc0a3809f03ce0dbc46d834f0942359a05acd4104020c5c33086cd0da64c4495487610201027e74a863505ea051c0b0815306b20c5c0098299015e09fc04f8d691aa234f454c8201016a060c6a08661122e1b4c1af92a90203357419889ff1a9902d646681a9038235040988d5d01631b349888760813f3a5431a82f5028e05841ac831700260a64057803900be09fc64e8e5f1b3e022410080f9016204ac36693110d12027c46681c11b921d84751409f87aa18dc31c809f08223ac41eb83d91d7a1244764407991e201e2009c8f10bba19f405782150562004417b82ef05ea09fc05a80131a6a1d746fd81871b9d004e047815502a604f40ff81c10026060c0f7875d1a5e2a646b186aa802718e40938013020107fe30586130692082c6c68d231cfa38d406b831f241d04060e081ff1af902d6478867d00be184c17b82ef05ea09fc05a8d090bde021406b875d210a35cc0c186a5020235144228d6b090e35040db807705920b1c6ae8d4d0382236c035890703f504060c38d40816b23c42ee867d015e0854158867b0c6a0bd413f80b506b20c5c08081a70b6604e46fd8d3516a236922d9c5ef11e2177433e80af042a0ac4047860f0c1618e417b82ef0cba16ac77f85b3093e39b43f682571c8d16ce307860b0b5618e47498ee91d861684723410185ea18d41ac808f05de05840a381010cba369476d8ec307cb138407841018c26070472e8dc71e2902d6691875d031236f2057c3e5015e0a5c78586370c720f7c31b80af1c0e0f9408082ef11e202d42d985ef1a72121c2428d31105a2d522d9c8f1016a0bd408080af07ca0a5c785827f0eba060c23485ef108a16cc76a84871d99)) (q (ReplayFast.packedGroup 6 0x1d2294c5d50a51348e2888d369a37199c1ec4d1389d24272637c25b1eb5313666e908c96f307c45bc4a09842a3caa435c3f51899188631e8641141116c6312861b0c42189c2d892a718dd0c4643583110c02181c7634d09a49e185c2cc4d058a6a136a67ec0eb02be233c26d4ce98c2e18642898ce899ef176c28b8d1099eb14540a84c2b8afe08142cb47a986021c8c2e187bd042a15a47fc418593521ea204ac185012917262e483f316390616615818b030a3ee235ac1870d6933c69108b3e99df02140458fc899ab0dd41b447a1840a33547d2804b04561e8411285df0be523f631f88fc99cf0224042808b1fe1338e29884da99c347c426c4cdd99ba13a426f919c99bb467c27091a499b307bc299828299ab49ec102804b045615ec7bd4ccf89ee14045204105820a35941154ccd809608aa664d0f721e6168487444cb89964872426c3550c96213265ec66b17c132c620d823c836b3eb47ce41b3836a06cc0d681b9215106d665881ab036a419a658cf0f20b5261e5b18b8d08362dea4b4c969130d16362b5821b0b1932766db8652837746f48b385c1236906c60d881bb20d5222644489fd1837086410d8a7e980f4664488914a97eb2cc427b8b2297d300dc06e807297b7037406b8fd89453177c514833f1c050d7e2eb82e304320d7a3acc4dd09be422a21fc4f5247e1d6421f4bbd842a170a37dc4f9096214ec37d4235861208d25aac37d13a92d4671b8e4286c705d41b149e98c5e27a259cc84f26a52cae3168e8a962314047214b038c7a195215bc9c30a02269a070c2b701c21a8a575c35902d12a8e46d86a8953f140c5174a6b811a065a514ca290b2927764ee83148d5705d408986aa9453335c111859a93ff0cfc94c49dd9602261c0898bbc931f062435a496992d2263a4dbd23d0475267e83b8b00930719ac1c1877a86c70e0c1b14969870625f24b3c625013d24e60898dfc925718c431989ee922f2ce44b381d116051aae57586aa920b2d244c1811317710c4e71b8312820f041c03648fd8c822e0a478c647174122a608d812300611c2e2ea902a80f303cc385403b807601e2148c5d305211f0633687c0821307e408446b5836a1ad237fc60f0dfd0a3e1aa828e80cf03b4033438fa59e0e3a445c0d72109067e17a819e90871374454417d830a05f2035c06b11151a461a88cb0803b00a400e419b8bba066a173c1c101e60b7417388430e163b4c6e8920b1dca149433692c71cf219dc04686730cb60abc34888fd1ccd236e0748b5e80430c2c01046098c621822441c379110523362ee8ab890df18cc65e486d8baa4ab2435c6311ee5216e2ea8fbe8b07175c437423f8cda08fa00ec0150039066e1bc819a860f0c1c2c14845844e08ac1038708905b03945af42c787761a12120c2c704811bfe30b86250c3a104216cc2d904a114a61fc8501127113b635d90350dfe13b429446118c220aca415c3ef23cd200e28a8cf68fdb12ac311929509811ba637491e68f0b145c92747758bba0fa22d3c647083615ac11c85a68ec31914401475f849a370c2bf85968ebb3c842d747558bba0bd4308819a8e9b19247678e6f17520b6c43044598ad611620e1c37b1ab6070a39ac1750e691cae2998a6a832b140c0ca47258c6e21b2385c48f01691c1e2ee92308daf14c449546d58c7234ea369d24721251b3611c915083530de40d446ab82260632242d27b02cd090624285a104810a5604c91f905291aa6159819706ea151a351c08926911a6e105825105b20da232bc7191b81027e1a4834b05b2027a2e2c45d0cae1712346c63119c51a2632086878c5a4d8a12fc70104bd199610d858a860719ac18187bc8b1718cc34b86710d961c642c546618bae08743ce87230b17306c2c5465da49202c2308c227045617749d445e584da48ba2e4cb110b670fe458445099b9614241f98a288a130fe46e544218906154426e84210e9a14222d2c38317d113b6236875480f310f442d933700f1131e0458bf488e702dc06081fa88a71a4c2fe8588885b0fe4482442590061a8c2d2442383021e441b443eb8baa1744659404f809e1e321f2c3e507d6145c642441184da10ba1f5c3eb07ca14c427884110a2e481464c44118a2e32aa1f5c3e50a2e32ea1f2c3e5192e14c465484f10ee2320a1f2ce2f09e20f662e88db887ab17e4849428184360a0418a435f8dae162a194c3eb08d10ba631991ee8533456c89b82571f3d0a3e28f864b08a50a162fe91fa85070df40d0428190561632100c21b149d07fe8c0916306be434a057c0af1ff63fa41408ff483af0dcc1e641c386f633ba0d4c2f5079505ce2e8845d08e604b20acc11309da131a0aac28f06460c3a0a8c40109ae188c43e41318bbe1502095c725227d049e8ab831f2135040627b8f6a81ff189430b8346816b0b746d340b186f60f3a057c0af22c20a1488f40af850e0a0c889409fa4ee0932034c0ef00d101e606e807480db071409d406988920ba490340679fba0202030c0fd10d5011e12d91328073301c5ed83831739007e5cb8c0507062f5a009caa315220e0c54f40118962383a003c0070022004c66a803902a605840a38ccd19f2333c07884e109be33c467e806d003d00e60038ce70027004431a82f500720d646f1801302be35b2009c2f50c6a00e41ac80111bc605146c680131ab2) (q (ReplayFast.packedGroup 6 0x4acc2e540c79a72395c631837d0ca220640634e579a72190432a87c90c5a0fac6978c969c0334e460446bd8a0212bc35e890992120fbc5e4c5690a810ac6047808d05612ede2e98db8975b128c0114b5d85fe2d72161c45d058525863f28cd312c2034a24acc5909ee31f2161ccff092a2f24161928e96331a0c3408e9a96172c2c28184fd16312c2e58584f7161126865d684fd176d2676328816a93232adc89f8a3e8a1b26744d0841b132105ae286835902d537f666b8ff89637395c58c84fb16350c2e1ba9053061622a223bc45d08ed33f617f8e0082d714c428884db02d633f46fe416b8a2222dc0b7816b096e079c09d4e799cde19522f1c6670bc539be3e38e5f8c5a3d8a185c30b04e248ca700c767095a215470087bc9a73174456dc6410cce1a1a092cfb515b6049489f8e5e95b7279c69c8a1494b3296489f8ada8d3f315451d825584363ed2092c6411f6a1a7c12a8c0e823b049408e8cd6818f14d40118be71452100419f8223018d39b62ac8ad29b97372c4e245e38ba61ae22d1c56f0bc6107c2d14e6384e2398a733c5d915350f9e21783e709a50c361868f1a9ccb18cc7b14b798c663c723b9c5010ee523c61bc8b788ee318fc47842858bea0a12265c4fb0ee10f861f084ca99df021c6774107867a041a055c6770ce60acc05582b0851b18cc14647358cd61cd2229c62f08a510963228424898f0194263442d8baa10b2010c027004117162e885c48ebf0b343af42858cde0a12118c66b0461084e90c82129cbf0e0c54d4dcb8e16268a60bc5dd0da92df68dd91cb08723e725b6cc1709fa140c62245898c5a1a4c343873d0bee18fc320858916f90a0e090853505052dae5b58dcb16d92dae28084fb16d5395e2808f8897cf100492d4135826a2f9a6e5c4f716f535ce6e5850120312d062e88c9a8f3f0de42ee879f033d00b61ba802d002e35ca412c375104916c630985b083bb07742bc8b41214539463358667142939167d38f049c8712bc7224e418cce307c2808ca89c77317c2808ca496e32e342808b709ac317444a44b4f969e358271cc66713a538de2ec85d115c138d63cf82aa9c5b044c71c4e2587de0f52711c21524b9387631c891e81cb03941574e199c323d7a555c5d90ba22aaa70cc0e9055d0f5670883d49c2b283445789fc9c2317fc2604a3189fa28c2264c6370b261322704c37d0e4936be6e68dae9c0b014402a81a69c0715ec73783dd093135f61ff8d7c9c0315a47754dfda4f605ba4ffc5df13fd37de3338a669beb02f45af4daf849a0b341554ccf999e36ba6bec57b080e35f26f8c5d1190537b66b188a915c92a8e19f8aa30b3537ae25384a11319379e20091b69bc7356417784e29bbb09347d290b09bb317446234345a12e43848f1909282730d441ce81390689374622e91d0823304647f042498c9a17a412485ac9b9f11143d08e6e9b97314c27d8c449b93314428092529b8317445a444c9899218a26ded03d24d91e7e3cf82ae869318941a4411f8c4a047a1a4c6170691047e08f85969b6f14ec652434b9e0e01e40d44349869636dc1a44dbb8afe22a213cc2cd04f136de6158bee9af70fec6bd4db3819e17aa0b4c16902da28d60248f08928b251451a4c29983a30a24bbc97704111d561bc8754871f00341c7433382ce0ccc0b74d7d8c72358c6be44e3893e1294069434789c60d1a6d7ca3109f628d26d5c5dd0be5369e34085f29b430e7c1d080d2985f30bc35c46b18d6213522f2c48b0bc90a562ec829483af0e540eb48058612201228dc3510a36070a063c11d018d130e1ce80d2862712b408983130985011e7cc8fcb008e18348be4d9f821a206c5a4418d831a00040c84d9996d230cc3208d5b0baa1a1a6cbc5110a62159a6acc67f0be5305e6ac8c169b2b086c5174ba383ea02c25aec1131d1d070e0fa87f503861caa4c9c993132116966ca8b5d1b2a16945d14d95976a0e0c5b44d918c5e384a6c6c53b1b7530be2ea8c2e831f063c2974d8786023a3a6c2c547055d360e29a81a495530fbc6824aa78a76155a53dcaa909f62a9a42bc53514f6048428881ef1a0a014c42b4993933213dc4c94d7f8c7e1a1a670c0e7014d1c1610c8d9305c61e9438291e0818f031c67048a9818e22a2514c0c7145127fe06389fe80f3031c03c41c3818e070a32ec0c70cb902d606380b49afb031c7ed4cd7818e335a116c0c704591bd606386f4918f031c463465b818e196a109c0c704250bb606382ec83d7031c0f547e3818e1f8a6bdc0c71b2d241e06389069aef031c90b4d73818e487a6b6c0c71c0535ae0638e249acf031c7364cd3818e334a5d3c0c7174d2f3e0638bce8fa7031c3e947e1818e1f82353c0c70d4d034e06380d28063031c0184d63818e47c26b0c0c723e930be2e88c2e99b7085479e426784ce404a1eac3d51bc91dce1fc85290bee17e448687728e171c2c66d4d5d843615ac17f8fd51d81356e3338c389ab313dc61046a183a21a82618cc1507f230c2350c6a10ab1354633492009a9f0bfc0868e8e8d1b12b43464d4d8baa34ba6a2d1032282096c7ac4d41895a1822213c4270a1e186445b4d3da1ce3ce412b90e89a7736b40c5803e87d3177c1f44d39870643f48f648578342215c0ce4d3586fa0aaa698c5d10d0d031e78984a3018d34be33486929a53337484740ad815a) (ReplayFast.packedGroup 6 0x253c5368a750dc605d40c64a11973e361c50a8a1102e6284a5cfcb4913e205cc4f94b9b8ace4d0c1e84b8186f220b41e0813116e318941b54b658d122e342828b6496272c4c2828b3a961f2c3c2829224964f2cb42d2841b00712c3e59384fd161d2dbe10b8dbe90cb17d44324b4f9c221ae2441c8831bea09f2564c5d924a61db42e88ac895cb130492949e58baa2792569c5d11ccd27962ec89e4890b079c73581c70909204e04685c11025083e1078cd701860932057c08f015d204e7f38812815f02340574aa188ba2f2a057c0af1002204a4a9c5c11fce204c5e7495192a6255494b895092c317744b04a598d721cbc25949c1938236e2480c5d11201216e22e885a8a5b05d429649c193821a1a05ec5dd017a0bbc16a8e3494a7086446c45c582ea12c42e24a4d9e06315a525ca4b1702190c5cd4a4b8c8a191c63f4a3d8b82082c7f349e3999e295452384f3147903d607a84a88d9b106c36649e183a236324efc13b02cd276e4f189e113be16fc4ed4a1d82c2058c3f949cba21e30ea44fcc4318ba106c60a43c591da30c2132c9291012227c424826511fd090e1e282431f61242e1f1890a938b18fc31e8c76938318f43208b70935f0fcc61949a389ea26924cec9690b4a2cb4658803884db09b491492ae931f034479843ed8c32185c1f6490f8d2e340c6f286cb1c3d0e0e5e98c0307062e4a447c88f194924261fa8b6e8b5316a415548ed87ea0fcc62b431f863e2e7a46cc62f1e6d22ee9c48c8e91671fc446c890f09e623b2451cf531145223e649853b1901221e6558c990a7632121c6cca114a608e45c741ab83560e3241fc887087608f204ac095110d20862928f94903b1c7441047f9a2fa437c8b591a720ae263c80447f39a76375a3dec23d110e10e41e28fb10f7a061c80f47bda06210e481946f9a6720ec20eec5db0afe1502093d1a7024e1be204ac09504ae0772380c70123290d2e1a5887a8f3b4a146e183ca8d3f14c491845c18b8220747a48259223917068a18c6f220901ce15c80728697208c1a542eb9176223c41f87f904ca22ca06fc0d9258101ce06f825905d64fbc03941bb8b8206ec21c869e8e6f0a5c94345c19f2a3d942e08f9e8e3b1fcc75547019a4e3dfa35ec6230c322d3a000cdad000200fa34fd1cf238617048b4458988ba29322c3c0d12649114e5b98a3b0472316a130c70104c110fe1f9843e87ab18f471d41258a0a156492191f2818f04940638b9e86c70744807416b91fa1a1a092c5d10c5a199c34987c911fa1952063cd39169236fc06382170c820bfc747812502d625240898a3a82d734e45a482ff0c823a3c08683d5133a0d8a063cd3916920bfc32080c71d1e043409283d506c619444ad811302d62aca092cd39018e2d243208e010caa1f1c3e287d10e461cdc396871d024a0f5469c8b4905fe1904747810d0a6607bc1bb81a086072f2418143d587aa34e40638b490c8219543e387230fa21c743e2872d0e6e0494550913f14390f5669c80c706c62d2432086550f920bfc747810d0f8e1c8c7da821502f60f543e7871308a617642e68ad312b63e340e88ab319362aac2828e6c88b744fc4a444538c8234e432a87c70e462d240638689256a44fc3348a4a87ab18b455085d91a5e2fe21b1c0c71a722d2432086550f8e1c8c3e48a590c5a255c56492b11a5d0ade32a87c70f921e7422940c78c8219543e38723018e34e43288b491b7e085415b836307aa42ec230857506b228ec1278dff18b50f5669c80c7056e0d8c5a48dbf042a1944230857512920d641278dff13950d8e32086550f8e1c8c5a4881b0f3a1f241b190bb0d3d0d8e6e589c5134612fc2ea8452856f0adc3208e010caa1f1c3918d391692206c0868dbf05fe031c32886390a2214c457284db09560fbc0b586410caa1f1c39b879d0f9218b41ea845b0cde1ef4860858717aa0d8c646445b98d216221eac9c51a9a26e215bce011a722d246df82150c8219543e387230ca21af41ea82b72176313c75984610aea0b841ac8a3b049e116a294c71505650ade15b8d39018e190432a87c716920f5433786bd0bbe36fc10a87671382268c2808909135d0f5635e85df0c82380432a87c70e4634e45a4881b021a36fc10a80c719360f5465486410caa1f3c3898c1c87ab190432a87cf0e2626bc4e084fb0aa614ec4dc42b78d7a031c69c8e011912190432a87c70e462d243e7871307aa0adc29489a29913380469c8b491b7e085432086550f8e1c8c40d810d0d7a177c64d80c70f9e1c4c3e4862d1a5e274c6448c1d83a2307264dc515080231c62a0862309ad307660e855898d3114c95946bd9a72031c70086bd0c8219543e787130baa271464d8c7903a213ec2aa8c8c87ab42ec62783d518811af632086550f9218b469789b90c82195434487c90c5a34bc3e7871318d246c41eac4fb0dc1040630184c4818f190432a87c7018e34e43918d9f19b1031e08085df018e190432a87c71a7218b41ea866f0d7a31c427b8cfd16911af62ef86410caa1f1c3b38501169236fc10a86bd18d22426256890910a90f5606381011a720f5463884f7169246c489c43d58bbe190432a87c70ece34e42808b491b7e33141ea45298c8219543e387671b7e388c1ea41018c8219543e38767018e34e408083eb0a5104066388101193514a6320852918f2)))) (q (q (ReplayFast.packedGroup 6 0x425c47086531fce1f1c3b3877f12a2016c4db82e503ee3d7a02dcfe70c6e1664311861d0c4a185c2be809f026e0d2434189db00b6217c1de85c1027e0b9202dc6170c6e18743118625013e04dc1e880ff028a04f402d820e86930f2c1e9885f028a04f4409805b00610d061b9839507950cf61a48596847f20f413885df06e60e541828daf10b20d3c0a38930821304242ed823f014618dc2a0861d0afe188419e8379055648c415e8563079d0cf631b80a3047e150431286170c3a188c181809f026e08fc2a0861d0c2e18dc31180a30c4a0c0c04f857f0c4209ec2be81f90d220cf448c8341085e0e6c34188e1094e12f4373814312a6159a25ec4bd01011b9e02d803105d70bac3de880e8c430dcc7c2434386a2246211fc23f02130dec084423f8bb648e4051823f06f20aac1c6819b11062e041ca83ce867b07e41a883d0847f26dc05184a7119e16e411f83510c6e07e41e8816507360cf41a189d7097b00546f5445389fa31d21c6c379056620b41e9430386a2028e32880a30452031c0c6830323fa15d41c68ce513810c0e18180c7031b15d40c6819e8607028c181865104510c0e2ba85db08a60e34051817b21c21904316865513823a943e3925315a637243b38ac907de12f41814453871a028c0bd8641248e2bf4343438d814604241bd80c684532f9c011418d9e0e04a624781808213176c31b937f1595028e0518575025230640848e7916e504260c6812901461884063810903360aa417a81290aea028c230824f0aea317c6318239189616e422e8d44831b15d40518129183219543e2872d018e04240cd86e7045206342e88453117a0e34607462195b628ea1c4ca3114410426051857508c2093c0948229031a238451f89a7156e042462f418d8146031c0c6819b0dce2c2a0c6c0a3025215d460c8a710bb20632114c0c70f32066c15486210aea028c0948c190ca61f143968461049e346c17a8a3b08a617041c48c0f02c208a23ccc6210aea028c0948c190ca61f1c391862d0f3244fc2f18a3a8f33399455946e7894a2d7c92d41298dce13dc28180a302522d842518b6a8dcf1b9c0948dc512f91b9e09486210a06140457484a315e118865a485d1140104a631081291b81188609480c7014615d4230824f0c4228042ba86510a0230344b289f51676129492d823916be066c7f6809914ed188609486210946190432987c70ece2c5c94b8b308c43140c27b8c3e825315d4230824f018e04a432086550f8e1c8c17f8e8f0226358489f857905ea066c15488008af317444ad4129814604a42bc86410ca61f1c3b38e2524b515e67208688825315d405180c70252190432987c70e4642ec3e2872d129a273c11c884f181e257c1c6c1f904530e0449841298ca2140c09484a3132504a63208b5c824b044c595412382261e6485d41098472085c04c8fde81472f9c09185df018e0de4084822903360bd438a812509e2028c1e7838123ca13c432082ff0caa1f1439683270252353c0b340a3905a028c6384125818e048c0cf820b03361c5409282f5071208a41bc81090cb217043e38161079e0e342bc8e6516fe132c5c345799cca2e3a1c6c6590f8a1cb41c08c0f047215d43e787130f8e0e344478552871b39941c64229821208a45788aef09962bb2114c6410caa39bc5a441258aea188432a87c7024a39945334125821227d44f984cb13e1048e1148109024615d409285050af22aac4a74579903e2c4c2ec8a3c824b15d411481230212285432a87c9024a31444a741258c5a207c2ec897e824718b437381230cb21f1c7b18a8c82471b9c09192b50d11048e50886e7024620ac0848c51155615d46c586410ca61f1c391881b19c204942e88ae112b608e42bc46e79422048c2ec86e6909f1904427913e824728442ba86210ca61f1c0918e6513cd048e08485d91bee048a508d247140120ae08482290aea20ac5088a6d129f253c53785f50c7a2d92537c6550f8e1c8c8b286010d0d29b60848a11105615d45898a3d8c7a18b458186870f92356c282897e942320ac50892b51b71284641582290dce284250ac63d0c822e32500c62d14012846316882b1403196480687c692ff34bc599482b821220ac2ec8a7b02121414628482b955617642e88a8d0cb21f3c38982290f9a1b3c92380c70bb225fc2ac81cd0ba21f1439685750c823a940868ae10472303c1c083cf157e20ac58c497f821231424a7c94f0a0a356c3448a80929f2a1c34486691589207e537850514ed1b9e10b886e845315d431082291bee1a1a114c5750c4219543e3862d045217444f342298cde410a0c6cd3f0d0d048e6dc8689140a1414500410997ce14c4063810906f2177c392861d0b2d04260c681090a6203b446780810a2208a2084c531018e18dc2ed8e3d0a8a0424091811b1bf906362ba85310a22129c0c688cf010208a609184da831b031c2ed86370a6238f42a281090246046c66b859907de1b5c246881f021a14444708539246a28440c686e71b0e253c5e08a9512fe2efc10b8228929f13f45d9817317611b9e59c8a3d15362a540b98a96831b176c31b8531018e38f436b85390a222384084810d0a8a048c08d8cd70b320fbc91a8a11169206344a78a1514e6258c50986e6942b13f40b98b0c94272c940ba8962929f2be427e8afa831b031c3298a3d0f8e) (ReplayFast.packedGroup 6 0x2ea42bd8dcf023227fa351c203057e1a8a07fc40101fe1652121c24305ca10dc11e46e99b9a2fbc1b446058c4618146b140e581ca38d2373c669154d1b5629885111bda358c1ff84d28a9b2aec433854c8a5b2cd44b58a7d15fe2d245a3852c8627085c18946cf8cd22782361c5db1eae33d43c58dba8d33193474b85751c06016472d46918c7e2ca2344c6ff2502165232fc63313ed195e4e48b4302263162310c45d225917fe55a811312b916362c68ef91cf517f610d8f3c8bf337943018d908b1f18bc2c742c38e820b0a22cc3f50dd211620ebc4f50bf104be1828395025e075a2fcc4ad0c8618222c7c90f0bfa17fc486858e8bef2cf46d48b2088e30fe423844578a9a115c06945cb939632e22e0c62f0f350e2654f83888b4703346d94599811e29aa2bccd7b0de912f630a8ea6827300bc757409d821e161409c86390a6a04942a98e0705ea247c1a4809d0b0e3c1c05a8282827316142bc8139097915e62bc810f024a08542c2837b0a6607d470287550946024c4358d988af316142a9c2270249152e2eb8a528a373fb42d0900489b746842d0914c898b07e44984405938a1a1a1f8c4c507e235fc20244c5821e028c9594405821e028c63e43f181460faa1adc40309b50b0e1fc84c4852718b43a1874510ca1ae210fc2190525043e28d84050baa0d6c31689570fd6118415b821f07e238bc34387d70c7e1b0c4d988ef190631b408782c28a37146c5a48afd0baa18b434385f90c7e2bec5928a131195146e2ea885121c2146a15bc62d056e17dc2fa8e128a83026422e9006897b2cfc3b98b2288e30fd46084461965617d43008e8e88a7190c2d1410599d249ca081c103020910b63198eec87b7177c55143d58cd21bea1e4c2f50f3d0e9e3198d5c84f309e41a7409d813a21fa16ac5031b890a162788aa882730f5410d83eb027215b46b98bfc827332a43b98c62824b049423080a3027237dc52b83eb08e104e6051813907d6214209cd2b3193e0fac32f41258272215c0928285147e299c1e487a30dee128c54f83da850b10b409c812508c20a1410d81f50a660de417a819f0336128c43d89310e2a027c16a83a7075a2fb44df87da885b04e414287f503ea21ec25e8930827304941428139085a438422985d50a372c7c3434453850a114c09c442d8a62387209cc12508c226044a68a3f14ce044c1e4842d0cae1e92092c461050a028c52e812510ae0a1423080a314ba04941f592b318b21a2409c8b970a3630ca25ec53306f223c45f687e3091a1caa092c0a307d6272409284538c7214c448f8452824b4acc0928c5888e3172c524446181462d0c202c5d51a7e1012229c3790bba0bd40cf819b0daa371c15486f90855101674e8686873b33442a5428581460e7414292b112ae21444f5428581460e744fe8c1b050a4ac431692271ce62d221edc3f91e6a1c2a1cec0a3073a2b7c5a18a5d042e0d4489143d5947e1dcc52b439d87aa028c1ce43d587b6306c0518405050a374c3e383d4880b306c14292b10d122a421edc0a316862e5c5b78ade87ab19544ab8db487970fe42c8439d93d629744ab89fc871b14142a9434983da02c21a2c0ef1ebd0d0600c824e8483062c828413d934213dc5d741398a060fcc12040a38aea016e02d8139027a1f945148ff90146189431184fe827b04e45f3925b06820fbc02d86370bb637bc09e865908e243e209cc13900b50d0602d865117590cf633486671e6646c2181c63f0c7a239a13dc5d1023b3c64614405b80b604745f390970caa1f1c72f8aae80b7016c84b86530f9e1c4c13d8e2f0d0e174460489d30dc232a213dc11d17ce09ec18190e11b720fbc84b86530f9a1b3c2e88c83196e477c61c43038bb615043118d2284f7047429886372182478c84b8e2f0d0d09b63338c82848318b412087c70ca617d48a342418ece2d3a0eec5d1188104760ee8d730239077608e84a316d9047608e925a827f1744482411d827e425c817811c831b17445dc413fa12e0fbc32987c70ece21544d98dc5166104f61ea8dc91c821a1a08ed0930cce34fc60f8dc513a50426068873280b715d402d409f86f60d443c4405b80b62f9c04f40ff8c46047434c409f813e07b4051835100b6146c21a83170c6e176c7fc818d094a496c23080ff1bba0cf468c861d0c4a185c2be8a93080a20140ce8d6d245209b40a1813f0fe21e448e48e9f23b6455c8e983db0481027e051810900b6027c88584011752173409e839521c235cc6dc409f80b62f9c09e81dd077604242ed8537013d08fe311861d12cd0776051813d00b60e6c1ce85db24b611846ee84e3089a02ba09ec57501460d4407fc5db1ff211846ee80fe8213128c02dc05b0452077409e80a30aea04220eecb6d00b504f602d80a303ba04f4114d1c708a630b2107cc510a0a2aaa0eec65100b609cc051805b09e20d441a181f90d06159c2468b9a82731944011413783ea14cc1bd897680b715d402d82f501463e6c1a241318bb215e2084c5db02121d7c09c405b8aea194402d8229014604dc09883510bbe0de415581a9071a077415e41318bbe0de4159823f0c2e236c098413d8d22042209bc0a306060d041a24109a6aa1b5a04fc6371a3a165a02dc6510046028c02d85df06f20aac1a8846103520e5415e405b8ca2028c181834108c209ec2ed81090a42)) (q (ReplayFast.packedGroup 6 0x1641f78215026e029c06680a903b614e403584a30aba17bc93d852724fe1a648dc852d02e6218420585c300021c9c53285890fb102a62ad80a30ec6176c0fc826b26aa033406781c9038e04dc05484a30aba02cc09385a303de17ca093c4a3014649fc0358e970d320164430840b247617bc0938001145e13f452441f98bb6028c10386510ec618dc135854d094617cc01184a10fa61fac3aa41db8ec6076c0f781f904a60a4c3f08a8f04f3156c31b8975038e2aec14f8375104e15d431182790d590a4e2ed86370ab615744ba93551a220a7c55d425383b618dc2ed81f905e2128c03586a70aba156c0e38245931605a20fcc4670fc200220f7c4a308ce028c0f787df0a460e3a0f7c0a30bb618dc0f7829f242507be0f780a30ca2176c31b855b12ea1f8401181b483df0bc4051852300d6176c31b855b0d4e15744c58fe283b717844fd417397ba2f0c0b98bca827b127457a406b8aca01aa050ce2f212501ae2af82530bb6128c2b187c5027a01ac0ed807905ba008c31b86770bb60ef41c085cb0142094c0e681ef2182341a0f7c84103ce22b414983b483cf212440489290a8223fa0edc5db0ac618dc3e2813d0cee01ac1de85cb094e17cc14f8d88827b176c31b921510560b9c2c085f280d701ac0fc81ef0bb61a0c25187e704a6172c31b81b50446430419f829b027a07fc8c88aa117b904f60ff9191232a465c869813d0a4a225c36a41b5840e1faa035c24502a6051c0f385cb02ba128425180a1094e0b6c2bd8e971c063c8403585ab0bde231c3fc88c511ea06d40ed843b0713137c8e542db848a051c1e385cb04a6176c16d8dc3053e39641ac42db8bb6128c2188245078e172c25087e704a617cc2f582db06b2054c0a381ef02ba028410a883b069e22dc1828388848b054c0a381e703de0f1c2e5815d0d06128425180a10fce094c10a85db0c32186c30b88b70b2a0f0c02c8f210be6102c32d83710052115c463864f048a0e2647383890c7a375c01f87e50e92105c0c489b2871329a41c484ea8e931f9401f8dd7082e106c0c489ce84a7172c2ed8637117a165425184a10aca157c2b18f210a4e198c927815d0c2a192c25e8749078617cc0c0879104a623940a390c111ce00e45968a19100a1692473c2bd234e232c61048e58c3623921e1c61b0e6e0a7c1e188e583de0dc41bf48bd8c2e159492745cb8bb6172c28e8d108b97028c2ba855f0aca128c2dc8c99197611742188c850b9647048c491bf09be051c84a482b8c6e176c25085630ea910fe4d289b110ca10fa11ec095117a08f231ecc3b0c7a1f1c391882a91973e0421d91a089d7437c8be91d32012455c84d91c923b2036c23e884f09d51cc61cc8730918308542e18dc08d6b460486990ed22c645d435a8ffe90ff0d6443f48bd9972291c20d8a2c84e713c492782729177368482e4207840e0b2a02ec05d13da276410e8a069113222452e8adf042e2d0a445c00d1c1509161228ddc9107302c65581d113a921fe8a580ad197105d60ba8c9108de2f1a435c53f014510362bd8595170a1d321efc059081a144c1ef48659362106c4cc47dd88ba470a095c6330255162e6a987a50e320c3c300858a8eaf29546008ca715aa2f444288b3c8ea745fc7cf825b226d1ab61ac81e389ca4602056c9112331010e02187dd0ea61d5c91586ad015a078a42fc8c1245a210a362c0f90d8917de58d85f682ff10ec0bf4859887613840bfc17f11151f0661592928f5f35c46b78684872740e47868257207d0e3e004838f25ea02920d5c1ab072510b6257811308591cee298873a862318c4188407b8e2a01ea3aacffd0d091d0e783848f0f2103fe07f802282031bdc080467383ea14cc1bd819b1c0a1d5232ec0dd0f5d17fe5559360893b25ec0898b74857b1d0c626424b819e1f6c25441f18bba34d205ac5ff14f9025e32e81f101a5020e1138e27001b025c0068083214a29f2006ca5b01062b72001c01b005200bc336800310b2092c1d880630b720024231800d074a4a342c382bd011610ac1d78e870f8249fc13f931905ba1f4c05a898d093a4bbc990847f0e3d092e339860d272a092a42cc66d010202fc9458ffc8933085405143538ce2406c343412f8c960d4c097926481a315ec324849910c2034416d922f1d9d097611c913f05c609720d4c8130351214617182908647193431b866d1afa0c144eb4291842e0a44191902c909f1374274909a905b145c293482b962e170c5da463d8caa18f461a481fa12e19543e38723061e2c5a409c35903ee24c2407cb3113fa2d14402c41b0fc914fe1118221006109e630b862504f214fa3fac9a701322ada3f8cd7706e11fae1bf8e5306e11f9e2ed87c48d9336b43f98dd7007e00f436488de8fcb45e47c8825922a11f368a784df20e51f167798468860f0c1c5308a2d129632c45234307812a25ec4ae896b136226644e68217083608e488042b7956228dc58e42478cda0c1c1238e62850b0adc1428db88f3f0274063479b9ef23df42928f248f3322ec63e4789885e20723b9c3a500111d6610a82308e8b18cc47247438eb234a22f2c5e510391cce89a8f9d04ae4562395c7e71cb91c2e6c084d68b8b283c5118a2b127e171451246fb929224f44a189371c7e24ea37ccde106290abe66f9385055d1bd660a87bd134904662ef864d1c2e) (q (ReplayFast.packedGroup 6 0x2430a85110bb6185c2ca9239014e0fbc2cb82150c7618dc2a782250fb600442788e2f007e0f645a489b91caa311a01fc4f10cb21f1c3b3876d2126174419240118c6e002430a85db0c2e165c00085110946165491c80a7044a1f6c00880550a3a0d6430d8cf31aca102c1ee83ef042a34542788cb9169604dc72a8c648023000428e84a30012004401186150c36176c2888cf31aca185c2cb8595247a48e4093806b0c6e377401f870f16be02b446881650faa39842a3805111720a7c35a40ad8002128c00485110143176c030c61724f900fe00884a32296000428e80090c2a186c2ed851119e6359430b85970b2a029c20583dd0c7613c431b85f30ac202b43428cb9053e38dc05040118002144428e84a30bb6002430b85970b2a48f4053840b0022031c91c861b024e01ac011822511a2059409d806d1cba02ec4ea84e516be376a008c06b00c1002625185db0002144403580110b2e165405392390816002401f806190f649fa01fc05506a2000a004c0010946176c008803f00121444679851d024e00cc31b862906560d62004c0010a22128c2ed80110b2a00fc68a80090a3a33cc31b862906b20cb47018561000214741ac832d0bb6165c28884a30b2a48e4053822502b6102c1ee8215024e18dc45c82a5053e01845aa8a1d14d1018617e84f10cb2207c3e38723061e203a01fc5db0022165400085110946029c91c8d150b2e01ac31b803f0012089402888b9054a0a7c14d86b480a31584000403f8bb600442ca80010a22128c2cb8cf30a3a128c91e812700d618dc5d688d1014a059408386288023000428884a30bb618742bf80110be200fc2998e09044900fe01f805080ab14442ed85f10c6e08941bc8274807f000428885db094600442f8857f00d6056c01f800102b6050c30e86370c4a1444251801113ae15ec37f832900aa08fc06340558002056c08685110bb6128c2f882150a3a13c463580551c363124630889f08ba462202ac0010a3a32e42518b150002144428e8b49166a2c84597845d07e6106c8d64051800214442ed84a3002217c410a861d0c6e18944eb857b0dfe0ca42bf857d0ad233cc28e84f1024e01ac0288055006208d40638c951972292c0308b150f261ef437a89d11376219422e83f3235901860308c15184626642168b6680c31e4c3de86f512f626c41f982ff03ad01562bd86ff0652189403083030cb21f1c391831b011e015464e831506de0e443fb4061811a22fc3de880880ab0234420886f03cd014630e86370c4a275c2ed85f10afe15f467980510062023467d882305d50146085814f007f21ec11240118c4a176c008859b044605b401f83730ea100fe0b680010a3a18942bf80110bb6166c11180550af6377400a8051175a05bc7b385610bb615fc165857b1bba128c00086ff06521874093806b0c6e153c250803f131617bc06f8061127e25c46ff899481bf1ef40dd89d2807f0ebc19485db0afe0b2c673857b1bba1bfc2f983d10bc217ac0a782b50efa06cc0b987bd0df636b401f87e5139e106406f41738af61bfc0a7877d0ad230842e28a1d1b5a00fc3f28995083e037a0b7c12700d6176c0b783b907760594253838b0be505be2ed80010c3a18dc13a416d80021474312857f002e00442ed859b0446015430e8015175a0b2c31b816d06fe09d20b6c12700d60dc425084a7117601b47aa4011800214742518023002104de4e889bb10ca1f72008c0010a3a15ec02c80a31972014c2be84a30a223674093806b014615ec37f857f0bb6377411e843f133100062ed8011014e185c92785db0022029c00084a3003615ec217806b0ace00642988533024e04dc051925b11b636740b3816f02da0d6419b823d13a905b60cd83511bba0c1a09bc5db0022029c00084a3003615ec217862500d6159c3418019024e088c02c8277103a2aac61090e1116a1a1c61d40a79732165a008c4a30bb6000403585670a6214cc33a84a7024e18dc2f880110b2a04dc2ed80110b2a000403585670a62128c20583dd247a48e42f884a70a664b5c0938663249e1bf41ab89b70c36089488d806d1cba05b405389691196469a0b6c5a51bb6266a09bc40b247208944db816702de04dc1ac833b065e0f8a053c83f05c9004603584a3024e00042b385330a62176c2f886170afa15fc927857b085e164c40e8c210ad21f146ee80a7197228b46118c3708ba10542f085ef00223d0426e87e4826f208c783838b1261029e053863f1ab634c2093c4a3000201ac2ed8637024e165c92d861d0c4a185c0268d9713ad049e251804b094e0202081cfe91fda095c77d40a796922ab46098dc5132d00069aa810308ce0724004806b000224c4053876303de09e2081c6370002119c0e480090fb601ac49881c701760cfc05387630bb6128c2f985a30aba156c1ed8e97044602cc0b68359090a1b5408188d0814f00040359355014e072449840a78002119c2ed9355019e072400480a70b460a4c2f940a78bb618dc2ba8e970a4e192428c8915081a088c701850f065a275a000c0a711d60004054c5db0a9a4d542d185f2814f09ac000854d0946008c3b185db0c6e17cc9aa849b0fa6168c2ad8575036a1d52000c00109461d8c233806b0bb618dc2ad85f326aa1f840e3855d00120912000c70d0ec609ac3e985db0b4615d410387fd1d2e) (ReplayFast.packedGroup 6 0x36c44394009922624cc48190c30a2e147c278808701160b7446480091d750b7629d84b106ae430c28f851705ba1e0439f84f1122a249493388c285bb021c0458bc723d2232216dc5d11259025e058809685b30e6c26142d58cda1dca165d3a905650b160188d771125032e0658da484ef09dc59f42a58ba223520ffc091011e07fc726919083c315ac2a540b183c202c214dc77119090a0614089c285330a646c58752852f125c3ad4293842e086c4d486ed10162ac2142c06305890836273820d05b2335213dc42f2502392a123c21b05a908a6159804b1089071e1bd8df8836b32045ce8c5f186a12b427a8ee682d7273c0898c5e82a318bc32f41218fa60f3a049c0930242054400088571906071c63e415182a238bc6bf41518ba2024c2ea8001196504860a884f7183e04842ea8d7e8243054427b8c1f024231542e88d7e82a3320c0908bf5092a31142e789e9097e1182090c001012735cc08e8093067a05aa08ec0930f3e047428284fb184204842e888e90d8504862e88c78823b024c59f8b931b7e085405182aa8127024c0868121045205445a48247036a0472123c10d08c223a42ea86c318f105460498121038e05443338093021a174434384610d2105463338093021a028c10a811d0ba207bc598411d89f618fc37c8b3e81270cf4123815104f60854049811d0526173c14283f084f705441238b3f067a0aac0f74151848e2cfc278833d014608540f7815104f5091e28284fb184233d427d850518420cf404982150535024e04984f1067a18e41f8817b1a0a2fac20185790596091c142840481270cf404982970a0a13ec61083f1042a33d414dc29b054a07ba14dcb491e7a2ca214bc093167e2f4c1f882150b861c643e886550c7e31d2049c33d0536024c9588d7f050a0a5c5948a4305ab085c55e4093853613c468283ef067a18b41be8d8301260b2c34b8d7f050a1b4463c847718cd0b2e15284fb055717545a042a58ba2175463c429b89e2332c29a833d0146379c10a8b0f03de083c1be9211096e12d4435429783de1a443434293a10630ca144ce2f1e022edc40a42818a7626f213cc27f0d4509de2e18bd2845f044c080c21b062a0a04080872882fb034400081e6824f49ac28b85db09e205b428f8a2f0d1205f409389ef07e609da093c5db0b2a185c29e816302b6053c0b0892b0ad205b4278822f0bb616542b48df70b36085417f86470e063ed439087290d1e1c4c2568559024e28e2117ca0307e608ba0beca2f02da13c41f7817d1ff215a4495822f04ef27b44fc89ef0c8e106c2ce853b13e508be6fb816d09e208bc5018a0b095a17446f2422f9bee13c432382ff1a8228e41ea8a3282fb0fbc2788215141a28fc4fe8d0d10a9049e20d9055024e42648a886a51a960b7c117831d07aa05f486e42738cd210b2135cb511035099e18484fe84c318e434f425782b62872129c37d12c109162ec8478847f13c438e41c386ae14740e1423d850e0a240c94237874a089600183b2844717440f7c62d06a503462ed80d083af328c6ac401183b6177c0eb801101a33a5c2ba874d07ba03420ebcbd3167e498c30b86491ff20e0c10a8ca51726170c390872d0ec2295a008cca503b62cfc00883590862238c0f7823d18a6075c321864516f5075e5e982230bbe10c45a98011067e093c11b83a5044a136c0eb42258cd618cc2b486031ff216543d4821507de1cbc2e182250ec21ca4278869d1481075e0eb84251481075e33584ad03ae2de41f78721177a1e5a11bcbd3044619ac3198881110a28145bd898709ea12b48e5915123921ea411b814f02c6056c0b087a703623eb413390f3171e044c229865c847b2cfc5a98bd303de076c00883590a2e33dc9278215074a18ec2e187210e5a2e4c112c3270ec2337452042238cd618cc5b18a271842309c32287610e5e1c8c3d485c3095a085467b8c5283df076c2ef81ef0f2e21f4111857d07020e0c0948375042507be0ed8b3f07020e0c1ba81ef16e23fe20f7c38306ea0fbc1c085df042a088c0948cd504260bf430d83fd07fe314c13988990eda322a008c33f049e177c8a580c703de14f430d86171ff200448c0838319aa04a614b81290be500461d2898f06ea108c00841ef990e2e420d4c34b06ae06a417a84a503dd07e600b82f506f224c401685b51b09079e783848f069a1d0c49841db83b60d2c1ab8caa83b7208c2ef8b3f03ce3a5c2ba82151e0e179c2f487c103f224c45c9864103b60e6481e8bd3039e35cc64e41db94ae0de493d80330e4a194417a882301a6138c0748023185a270c0ed84d10fe507e60f288c683cf194417a81a903ce07be3a1834905ea3c1c1ed83790f260f2416b83190a6e1c920f3c34b0ca21d0c40941a985ea208c2ef86c31ebe1d0c0d441db85aa314a0e4c351069503fe2ed80fe838f336c1f841b5842a0fc2029c5f100a623320d9c21b05c61984130417387ea175410d8ead04a905be293816d8bb63a5c3a6844307ba03445d4416586f20bd470c41438e46095209bc51b2015049e82a90f317d23e42085cec308723ad2083d0f321e210e479c40df84164a2415540ada34642447c09001234221648d3406b804e0054417822480ab1f8c6d080c680a3044c188403f807e11fc24391c4807f470424091cc802320942f9400987e63082000c4a30002))))) (q (q (q (ReplayFast.packedGroup 6 0xda43f385430b4a2cb401c8107083617bc7d081af1f222f6c01f81bb22a209e48b443038862176c38180010a8646a444784db0bde46aa17ec5db1c120b4417342fba352154487742f18932170a175c973131225044aa896304ba26b2173cfa10be50b9605d8abb1ebd039e3ef80e71526166a16fc52311a6166a16ec5db0b2e0004291834485b7438415ac6d3193a2b4c6dc42a792b637145594221856a3ea40e782a7010a1f1c39181dd8b8627720e7c1cf0d320a9c04287c70e4615ec05182150b860b6c31b864d044218140ee8675235e18a216dc7ef1136024c1ec41dd814608842ef8215054e02143e387230c0a07740498e970f163b7c26782350a7d0ad632881cf004507762bd86370c9a35f4314862705fa343c26c41cf8af60ad416983ef054e028c0e780850f8e1c8c10a830f0c0e18043b3862d0d72024c26081dd0002314c2658dd8856b0ad415380850f8e1c8c0518215061e17ec30386010ece024c74b83ef15ca3dc215ac0850f8e1c8c0518215054e0c540868eef0cfe200a153c57b054e3d5c15380a30c9a000474b8b3f161e380c3d092210a8600cc8ec9197065a1322153c0850f9218b415385cd1a7e1a4a153c0850f8e1d9c5988bf5164621541f78e16851f02143e3862d0d7219a40c842858a0a314a0f7c1ef0bea180498f400980120a12130c009054d097e00492c8849b002434a422980124e7a03bc00900ed0846004868a841b002438f40c981920932080c3f9020108061b98e5306d106c61fa85b283131c54114415f8e824af20a6c33f0bb608442a382ef0be5050e0c48c99029a050c612815f020a323c59b81911712149c64981b1159a3edc39386cb1b26293a0d8c1891932050c612815f020a323c2ea814d0a4e324c2b581b1249e185433190c317f6322c59b8191171218cc3ba89bd03a2260c5e6820d149e086c11c8e4911b106c60a184a31849057e625815f191e00046258c8b18da13cc10081b1149d080659b8633249638bc64b85d10d2506c60c88b890c8e062464c814d02be323c59b82ff1f6a44fc10a8acd1a12209c1f78e2f0ad235020a6c1891932050c0a64191831232640a1828f1849062659b8189191e028c10a8e2f0446325a0c4c2011879050e5278143193206246478981166d06260a18c99031219643e38723032206c410a8fb5166d06c60a180a3193106460a18c990146050c64c81890cb21f1c3918b37042a170c5e68b890f9e1c4c21a8f9b17f6008c00089bd0dc2322a0a1c1430322145c625926902da057c64741918a4e050e6498191191e050c5c486fd191611646364143949e06446478c93166e050c3d381b083ab08e40a1821b04bd06c62d38c6c8323324c52784350bb649ac3818b8918da1a2436641898312326427e8c6c8313293c2788189171206446478c6d0a4e324c2d387a702862cda0c8cc6d09f2000464541898dfa322c27c8c6c82bf2cdc527815f166e260464c415f949e057c61283f703122e249348c930b1a31b20c4c173149d057e63684ad09460a3c931851f19162e2432484f319263b741d3414d8a3e30920a2d17d04b2455a07ec0ef00121c547ff80810166233c0249123230e41240c4919704c2463c24181910d661bc40a29195029a057c84481b121da03f407c84e901b2103c46f81d51aea45d413f83af056a0bea0a2c3d7097e10dc42f84212112051487642618102006c130922e8313020400d81890f86463a0c4c0b30e2a233c040804903120b6c824918722460b7427884bf086e34145178b09042e086c5528797186506268248fff0312434a16dc0810036123416d922f231d0b6e467918701660b6c16ec83323290b6e27884370cc60fc44cc4261919e461c38a8fff091211bc8c84191a60e4bf44219195029a1b14844418f859633320aacf5d1f2216847cf4099821a1d12043c6310ce1003e4b5809914f90026004800f0012021c43b400980122482043c21b106900260008009010e240c4898bd911e5003e007892c81170e5c1cc84e281130e5441e83730e6e3e0a042c0930cb1003e73987ad19fd0026007808701160214481880d001223745e387870dd60552004c0091226003c4068903010e022c04288f3096214bc3c386eb032204340444009801e203400480870116021448188ab03a2063c25888f282ab331c43b40898e76236c2328cee801f24cc0aa800f02f6003c42588a1010e022443b8d8f1069003e0078775197e021c045890311ba18c45e3925105b61f5a0aac53302aa003c6924155801e0024251851d02aa214c41b8085000221a429389250ad60d7c40b41558a3a055423a8d5e82ab0ddc42b884b02aa2244446889509ea149c1bb888d112a021c49284310836436a0aac0870112330410e8217000220a2004c00902aa087e28e90c282ab00241728475124e002467f87b30f621c6c10f884705ba055444e88d70cda098210fccff0f661c5c2e78831010a022410f415582aa201c04380850db2331c4394155924e21cc16f8155001214cc1bd82e7123633fc3d9871b1b62227433683990e0e184c48342e78002002216fc847124e21cc00482df05cb000448d42df810a022467f87110b050556439800903ea24c416f889d00122e8c170837b010a02244238831042e055417e836a85bf36c439c924b05be211c816883085bf00240fa893085bb) (ReplayFast.packedGroup 6 0x9430b924f0a7a032400e80c50bbe02fc0b1833f0af63774400879324d6147c81e88f9074600d2064c0250c2e1e12029c5df0b360cfc1be83e900a502fe49580c8806b14f492784f124d600d409380cf14321a844a0403584ae25a47d94025806a177c2cb8025053e49ac2f9848f00020344056c8f90bd500d62ef8597004a0a7c169927b06fa007404b8011067e0004082844b0a4e493c6ee864b074a1f9c2a18119165a035c7d989f0804b00d401280010a6e177c04b802524d602b400e82370f6902b693180bf097900d62ef8035097a1e1201ac2d3099a149c012801d020a134413d924f0c96025c46d80011b7a267400e8097074a00042a18ddb235233c414080d6804b007400082d301b249ac2ef809700220cfc2a183a50fce0b5445c80fb0a4e377401a8103015a00946f183a524f617bc08c8b2d1f66292208cc3a5020e3ecc8d384f3147d041e50c8bc509e605147a081431f2e149479640ad829a0b4c1fe8527012e0e942ef80a700220cfc5149229027602340df88a324f602b459684f31789040e0608135145100d6293803481f749ac28f816d006b025c1d285df0b2e00040eb82ef006a00e418140d9a2e23b5a008c01d0002004206bc00101b2035c008d26b0021036604b85df174a262406c82150b3634441f784f102b233dc5f840d9812e2fcc2e882311749035e06280970c66177c33583011be23fdc10a8d1101920c04319866b012e3fdc10a8575104e320430b8a590a7a035c1aa897281af19ac3198f8b06aa2cb2064c4f10cd6049c0678a451282174420940c5803a43845ef80c50c66007405b80710bbe0324278924f1a22192c10a869324963ed45ad40c9818a18cc00e800117a602dc038809701920b845d5841305d249ac4b440c9818a007405b8071012e177c2f983db042a2eac319800117a6104c7fb82ff24d625ba062c01d160102de00e862d010a028c3e48215016e1a4c0f78afc816f194403880010146085400e80f50c5a03140e7811d212e02dc64e8bde816f021408387c680e305ac00e80f5067e177c03880b70c0a2d2c5f08efd0462043410a88270b36101c11a8cd6816f007405b40c5a1c2021405187c7042a1c8c35c8dc10b8604fc18a40b7969643845f0816b13aa24e4632407180e2031405b810280e301c401480c5037e0cfc01280150192000404b84730186030407a805f003a035c16986250c2e036422883a9068d036606180c107523d9a06bc091011a00940478401116608ec2259157239240248b590df23b243d48e9905701b200f415f8203036e03ec263407181ea00742ef857b1d2e15d4326807102e216b470184450886179c77780d70bbe3bbc21a857b0492000413f8183023202344598cc2823307ac08c40718bbe0cfc00e805f01ea04a4326857b04923a5c31b832d066201c424f8eef02ea1b74314890b097204d42714175803a03d406b857480e304a419b8331065a15d43d0857b049209f474b864d04420c5c0008887187618dc019862907c246a48b6909f1f3a416453482c1037203e4038824d08f61ee477a91cb08fa4752094c2210002221c8cb40f5812e00741ac80c7074a078a02fc0010a85015600088e2803b025c2ef80550b2e0b4c00e805f01ea380c30d86490c9a0d64063882514d249ec6f440f580aa177c2cb837501ea04a41b640f5812e03d400e8a85131e040e00084a881eb0154182836f0bbe04a42cb405f86ea0cfc02f824f060a1ba202fc5df014e0b4c1ba833f00be35e4105836904260f742d8405f8bbe029c169833f17d60c8a00ec01d00aa00047ab80f4803b01542ef859706ea0b4c1fe80a7012e00746bb8a2924660a741378d9b09c5002602f8d3d091e002414c405f80be2d12004c10309b60e4c0c5800880ab189402a8e5c819f049c50d40bf8002041429b4055812e01544c7926b017e0dd431290530c46008c1338a28817f18dc86083750c4a414c00080bf0d8614da05fc63700aa025c4c7926b2182000405f83e50a4102fe0678097017e00040fd86372182263c2be86250bbe123c2f982df06660c2c29b40558c4a15ec30b866d0c6e4abc2bd83750c4a108c8298617012e00042ef85f305ee1d7c6698da100aa40f4931887e82d7174465d41078c5a43847b08b4881ef0dd40fd872b07420daa07ac6370a6e430206bc001012e085406b80850f8e1dfc3b387230dc606445f181dd167e2c1c580896d0a0205d43b640d7812e00040c88c6517c227545a588830d55026e71a854700324b5c16540978392025c0be85df0c6e0de404d8f0705ae0bd404b802307b60a7418c8685042a123c3e0800103b6208c13f81e70a6e39c42548e9709761e2c26880ef0a7e03dc3648a2f14d2141470a40b98e2a066a04dc09b012f208c2ef8a29094a0cfc783848f012e067c1e480b907161e442bd88630b621af43a740b9891e0de42ef863703f21d5204bcf07091e208c5148017067e129417a83790002177c16b80d7012e1f8c05c81a881af0b5c000863725ae0c6434285371dde17aa04dc0010bbe059203bc0931b71017e0b581b4806b4dd42ed82df060610c438180010306150c004c5ef1f4203d4277813702aa09fc23d81bd00be00d406b809b0d5e01dc00482c922b500fe2ed82df060610c438180010b3616549ba861d0c4a185c29e924f05fa053c0b086830efa)) (q (ReplayFast.packedGroup 6 0x4062805b018e10bc04e80330166164c11f8f8f05122df2019c06b0bb601fc02d80c7013a081c3c5842f042a48d400080c50b2a0b740198f5f05c2016410090e1056a14145e98b3f14ae2b5c1488ca880b3001c1df82c700b213348ca409d85f23e4a03fc06b0ca203d202cc06b018a13c402c870080d701ac063407b8a22121439d406b8aa601fc04e80c500f601ac1f88215019614146df8b8a81970fc410a809d115e2e5a035c07b013a031464f91f30f8e1d9c041806b18b1020e0f6828280f7020c04e8007196614cc0fa85dd0fb6444449881430412161c991807a810701fc04e92b307e208546df8223172901fe04e8b4280d706540a14059814603bc059404b87ea128c06240458bae1daa021c3f7018900ee00390c0805707442ab40278baa0a3a003c0d1000e009c74a86790cfa055c0b1814b0cf61ebc76d8da502663b8a003c0271d2a19e433e802b0c6e089c0258b4d02ae001c165814b01c6381c0ae87a1008a182c30987d3069e020a015c045004e113c02180450076009c31b86350c723b6c01584451c4e3ad425f8be5164100ae0218edb01e204340228e95004e052c01584a31531011601380070cfa19e402c8529008901665798026808b009c38a80271d2a055c0b18045018a00ec33d867d0c6a18e40d3805900d601fc6ea8d171c42062c4d180f080ff00ec31b8635001901ae0038d491aaa0a1c7d84059818a18d431c8ab5016a35a427a8ac0808b3a540ae802680773a54013815d0076126c003867d008a01ac02c885c808b00ec021810d008a020c74a802700fe052c30586130fa60d3c3d0859f07e1020e013807f1d2a052c0b180070cfa18d457581df0241011602180c5008a3a5401381631db5011627e80f080873a54022802680773a54013803b0086058c31c802702ae35cc6b44043808619ec33e810d0341010e74a8043010618e431b810f0cad020e33d867d0cf21eba021c157004d00ee74a80270cf6058c2b340278076128c2a18026807700ec02180ca807700ec04180cb8076031431b86350c723a84676809311d900ee01d8cf9004e1574408403b804e4fc401d4043818a18dc31c84091072009c31a855d0a4100ee31b8639081203140678eda804f009c31b86390812009c6808eb50c7218dc0628439000e19e401d85f31d86142412c825b1c8e0524713403b800e39da013ce951a02009c771844b088e10d40a7815b0cf619f433c8ec31d6a36943d7848309d2010a013c03b1db6128c22880270196389a068c0070cf217ca01dc9c700763b8c25186370c6a18e476d8da509be03441fc8c4480773b8c6808e95094600ec74a81471bf500ee4e38edb0cf619f431c86790aa200ec6298b3f022605043d740d781e635aa041c48b018a1ee406740598cfa184c82980070b3218d46f983f104c9009e02c86370c7221d2003c5ef000e020c06280271a0203b446980811d6a006c2178ec3086e3afc76d4027800e020c8018d0101da0ce2003c0d7004e020c31b860f0c161eec218848b005e001c2f785ad059a18347d0855301f5035e04180c50c6e18e4204810a819f10f475a40278cfa184c829808d002a023c0138959215a15141a88015011e009c0468959215a18dc7038125019d03467228a4c819718dc31a86390bee278c54c821b1c8a31ea041c083086a19ec33e867901a20c5c74a80d702c605840ad814f1a0237ec06587ae81a3128c31c88fd0c6e1e7c72286530f8e1c8c0688b3f1716294489f8007159d034631c88fd0c6e1e7c72280d1248903ee33e8351019e0bcc17682d903ca0f3206cc3f90b1d020e003808281af024c76d40d18c6e18d4443879f0f31033e31b8635044e222a041c6370c6a020a064c5330191031606280cf06aa033c69980c4819f03140048c331872173c58b8b6905fe356c6ca8ff6819319b47e140c5987603143168d5b0bfe0212062cc3b018a30cc3168d5b010a1f1c39186b90ba200745a482f11765031661d80850f8e16143168d5b185d02fe04287c70c5a1ae4337866703de2d22056c503050902a60b180fc81430d7429540618ad60c8202ac4f5253d014e8e991d90a4a437a012c2a1024900269358053253605bc00480a90049014e02a8025804a4344004929b06ae028429e4025a4d60004004802511f6176c0b78703004a002455d88b1215a219c28f926301ce1f9c6888617042a49fc1b380a70b2a0b44103875b0276113401f80ad165a00e4277841500a6018426e8d12815b344493f87f080c316848ab813702aa213c0bf4053a132478c02989fd1bee342c5064053a392137c1368ac3170604ac598403f857a320401ac4db2355009601280090bb617cc935816f091e047c0c0879106e1009600485db24d605bc012835721a24a6c030853c804b002493583a50bb617cc3e08001136a00d428f92630d861f9c688861706ce165443185a3004900d62ed85f3091e000405640258276113401a8fb3004900d61c18107165900961d28a1900230af452440098002176c04b801d004a002430e86170af6382429e814d06aa498c029903d11f2164c1d1803f03ad00260128617249e14f40b08001012e0044012861d0c2e493c29e80c90a6e007406285df0f6a02fc02f8163067e15ec6ee803505ee0bbc14f82a30b363c84225815b207a49ac25483a3001100d600080970022) (q (ReplayFast.packedGroup 6 0x1a9c00380c504861432058c5dd0d5217ca056c9731282258c0ea89aa814b03145968b27178a23dc00f409b967e2f4c0c2823080ff0c0417f80be80f30ab409a406380f2018c09f407986ea01e400e807f010a199c011856d2466068c18280c3035e0c8405140899fee028a03cc143003a008c042806b84c61b02031c5dd06ea19b4031802500d60e840e28359094603440b4406b8bba0dd407680bd004a0eac182890680c7018c0358025039a0e0400e80231a56056404281910b9e1dea031c06300d60b841c0801d0046009404281910b9e0ba40a2406b80c60704012938480c7018c01283a500d60cac19a8089014a057404d85dd01e6128c25085651ad6031471a86771b4e041c4918078814b01ac0ae8063004a17740a1837d03820424157920b26461d2c07a406380d60dd403180a5105e054c0d280791ab1018e056839f00c601ac1ba882f013607045d3813f02ba0584271848b018a102440e40ad804a0d6403540a580c60704012926c81370004044c1c1004a022204bc5dd0c2101ae0e0802500d6022607981fb06fa20bc03c8daa80c719b4031406b80d603ac25184a101ae02cc041c19703e20aa2035c5dd094612842b285f3018a01e46ef870080c717741ba80ba804b17741bc8063004a208c17a8f071f0e128425382d701a607a4398809a80c7000c04b806b034e008c17a85dd010a02242b68f0702ca3d7c2f0826301d2171c504819a80670de404b85dd006602e2001c1c906f2020c2988c1701e2021403584c50006050c1bc82f5075e177413f92cf0b0e037c38a846b014a10ac1d8846307820ae4031845f264206ac1064083815a01ac1bc82f5012e177405880f10732062404180e901e6066c1658d2116ae04ec1f2816681070bd403580828163161c94584a8815b24c403581f705ea020e2ee8f5e80d70214783808306f20bd42ee849f0f2224c4035818101c901ae1bc806b015a02c40cc865b0e11020e04b80230ada128c78385e1036a020c0a1819f0346383a0dac5dd094a3c1c2f48823093e034c17a837901360794398413f80e234ac04281310286067c249407180e20df409f412783a2049a011c0231969016e011805a80e3008c038400f8046003a09ec023027906be011829a8353008c3ab40b5804602d2006c0230019069e01183c48347008c635419f8046221a0cac0231979064e01185768323008c64a418f804646e20c6c0231539062e011893482fb008c49741758046141a0b8c0230a1505be0118bc282db008c639416b80462cba0adc023129505660118b0482ab008c590414f804629a20a6c023156905260118ae6828b008c605413380462f82098c0231909031e0118caa8187008c5d040c18046319205fc02316b102de0118bba8147008c5a5409380462612048c023142d023e01189d4811b008c4b5408b804626c2044c023012e2402042c023197501fe011890080ef008c00083f91969017e86c91a90a4a468a019c7150a46063a013c2b702261fa2011c0270046025c013805f00ee43fc0518093042a2d2464e81ef00662b4a03bc66723c601da019c02300be009c2ed8033014621c4103808b0401017e02f80270046025c04287c70e4618b405182150112170c8708ad30d71017e0118027012e02143e3862d00fd008e01380bf0046023404287c70e4602dc02f408d804602fc0998027003a02349238c511c62044c098408d804e007405f80850266210492986c3018a083c62887cf0e260a241c640238266009c011801d02f5008e0138651017e02143e38723004602341be813f014623040c6408d908203fc9294023804e02fc04287c70e46008c02fc0a315a62ef49234023804e04cc05f805f0ca2008c06380850f8e1d9c3918a290146085413b85010fda099a02fc4bb010a1f1c3b38723011e023404880c101860a943ff80a3042a017c13b814303fe2c44029816115c504fe40c80fe817f009c0518215017d04d63c480c482670004013c0271686024c0138c7d0c7e194c3e38e65196504ae6598adf17ae30144288b42804f009c3cf409f8baa0f2a035c02506f619b433a814305ea07b404f83cf07a6161c2a493230342055c3a5402583ea14cc1bd81c303b2128c04b812b078a01ac1a18025034504ae04b84a303b2102407d86730e2a10ca094c4f50189049e092828d032504961458ecb0dca1b649258747062a08f41db4121895e13b208fc0c5043617541fa85910e7a18bc6978142823b253409184ad149104661f98908821f46148c1852521950186258864300c1042e1fa80c4800f001c1254107800e1792081c007082103ee00387da81eb001c3bc40f1800e247a076c0072221038e00381f281a3001c13a40cf800e1ada065c00712e902ee0039214815b001c34240a7874a00fc04ecb2d070600e429d84ee80bb1d14948805c80b72d2c1808be080b34394850852521c500ce0358651018a000401980ad004603d402c8b491a7e36e42e9805a80b302b432c87c70e46016471c8db9013a25e422d82a6813b174c4af407f9692178c53f40599b8a016202dc65101ea29fa02cc7c70c5a016c02c8b2280b72dcc2f18a8280b31f1c3918990806701ac03f85db0002047c019857b0aea3a5c05380c7042a38ac1b3822d2742081447e80930eba17a42f384a901761fec10082da806701ac2ed878b00fe) (ReplayFast.packedGroup 6 0x1dc706801300ea1d1203bc06f00260234118813280df021403b814f000201bc0288019010e05ac25682c30045021e0008051003204040114077829e000403780510032008c0aa80851fa2128c0d34041832a19c438c804080a3028c043805100ee03040098e690cd61aec37b813110aa13cc063405180a202a4049813280a301dc00980c100a2023a043c0c10146000403b801301361c64048866b010d026e0008023013622940a7409b800201dc009809182660144040808e80ef051406080a300ee02a40498013012217741f783f90046166c3ac8132812301dc05480930026024405a80230086128c009809a816b02a404980010351024e1bb80b48123153c046819507de024402d8ff68123085492d800c80ef004c04880c100ee031c051814900ea024c3a28127042e056a049c6010262053c04784f3062501de03b80c08123030400e81951cd2028c00980910d261da405b80931a8605ba05bc013016e028a048c01d1cd2028c0098091016f01d477e4091832a004c0498bd30d2600049258023062a086c04840b58cda22e404040418b86024c18a400b8d8e4c4477e82310082145418084bb0cd6060c6658de7022e12ac011800b02f247dc022826906c901ae8c690cd0a4a4622031cdb7190100760a1808500c60074011837500d60db2059c1af032647fa03ac075018102c601189e90109017602e89fc815b12ac0a1853b1aa102ae0948d408127024c08980b68153004c0a186690a6a39a43eb9251015202ac7218084815714d406040a98a66067a052d20301090206040808c8113175c051821d01110206051802301020874042886d10ae0302040c08d010202140008023001a21b442b814c811b05ec040c66d01f6050c042801d004604fc31780c1095e019c90140758146044c047401989460064040821f00020094011800d016a089c2eb8409034e164489087a30f4a0d443798719027a3ed403a4081821a07d4299837b0341006608686d700324d5203ecf9d10423cba03dd0d11b7901d6122808c80df008c10d80a280d3002452e4067818e14ec09840658002012c0114055886a01d2029c43502e900fe21a8170806b10e4062402d88760312014c4f901890066298807a802b002407f40138ba20212008c067007e0054008802d17ee00a4935800914922b0c63e8705170500460778663029600440098019083603142518035114e1f4c01ed1a709c2424201ac84f213e13848ec40198022004c9358663029600b403380692342472484c87950711004e004927b24d6019c0348ed90cc6055c927861909ae006401a814b0bde00a4377805500a6107420f8065109e004c8be909b22ae415c80482bb037208cc07c803d01b6097a009c4e10026427a029c61909ae46cc8e4900520aa12fc3fa40358946031420d86cd023246ca00cc66302ae49ec927861909ae17b4016926b0012286400c84a30192142404140198cc6055c93d924f0c32135c01480091112299c52b8a5d02be28fa009c5a324110046016806700d200a4935803f00fa493c331861b0032128c24f80130296004401a8a4900a613bc904839d1576369a029c84f00a500d66c58da70d3500461d28a19006a094406692090021004e014924f0c3249ec251849f086a198c0ab84d7005a019c034926b0012089c0ae814b0102004c004861b073a1a6c037408180121a046d3870315764824037c4ef1c5e3c040f0879880ab198c0ab815d0339004e1d280132122412c8d091a7233643bc25f818c8027007c0098383178a2cb410c806e803303bc9358067007e01f4331815724f6493c30c84d7005a01a401480810e2a057400c824f199204dc0ce80c50fea015417583f30481020e51f8a0d023a27f203ec06901de113c0b180810682301a033c52702c6245201fca63005249ac93d800901de00fc25180c5010202cc28e804919c6019c65784710432449a033ca8b14f205cc56c403f990200a493d8009007e031422792631fd618640ab84d700ce17544448ca518be13cc06c406f89e644ca01fc02d00520024077806f086a02cc01f816300ce01f427c8889226501f659f8ad103662ffa033c009195d00fe21a80fc805b00548614029800e0d2c0b190c2800f001c00ac44f0151001e077866302ae49ec927861909ae49ac2ee85270e0601a4003803b06ea19b4004806f02ba052c00a8715031217bc2dc802909523e3c4c7803f005a050a029d09909be4722016c0c5005a014c652888f00ce13e46e84029818a357c121802880cf2d2452f811f1959014e20a84ef0836117484c831f0f9900b6640841508ba2d24522811f18f100a601480ad190100a606289a700aa273a00ad26b0cc6149c927861b02ae49ec30c800706ea414c03485dd093e01f400a8029084617cc458830d058900a6927852700d249ec2dc83ec802b0dd430d905306d200b413885b907da00c2003c007089e198c93d924f24d617742938449093e0e94004815d02960054014813907da014c03385f30396334a033c5ef1eee020a029c0d5000d0056003844f0cc6055c93d924f0c32135c935849f09460e9423581430a86017c1c18b2d178a13cc0294007a4d649ec00480ef010202cc38a8019002a006c02485b7015602c417785ef01521c2c03385af074a03bc33180a502ba052c8d3919b209612fc8d085af007e)))) (q (q (ReplayFast.packedGroup 6 0x560a18001001225340238a3f1dae18640008047147e49cc0008047147e145c524802714ae14ec2a1803713d627f4014919306aa283417f804500d100260008037008e28fc524802714ae145c0038049021a050c26a85430a76186430f86270012149c9318889044e040c00a4049801e287c0138a5713fa00dc4f581d1024a42fc1b140378002011c51f8037129a1dd430f8ed6806f003c0008a67001229742e785dd1bee011c51f8a4913fa18cc0138a57143e00dc7c580e3109a2862023ca49004e295c25684f3000637dc8208a5c804f37dc251800314ba17544fe8027008e215c51f40478002000c52e810b13fa299c2b686fd141a0bfc52486470155010628e8000804f00040138a3f07f2147492f8082804f00044268a0d1492050c013882d14c500de0a1800709e21b3a01ac00725020f9a019cd81000100be41680008057000400e8b77164628fc0048c590c56318a013c66900c1008e3c18000803b49ac00040198baa162a007c00106ae009c5248027001e28fc0008019004e4a6c011801d001200aa00ec033004e008c00e876f0e3242ec4a64019800200cc013800f043e007486184f1003200ba019c027141a21e4000402b8002007486184f1005500be7e38c52804f0004004802300660d2c0178001003a087c0078217030a091c15b80271cea0a4c0978a88804f007400780268067000494d801b0046003c1d780350082089c6908d1f06f200cc17a88d1208e3dd43ce916f006e01cc8a540418002007410d929b006a003c2049120806b000494d810a805f0d2c113912280330064011801d001e2512015c8551cfe010c4a3402586020bfc5ad40238002087c0118879038e0dec0f683d3059e0d2c0bd903d0759008e94d8000803b000494d80010012003c591801d001e10245a1800106ae3a0c86184f10baa17e200ec00f0362172200dc915000100460008251019e188c762400fa1a20002005c10f0f3600d4035400780020044000801d249e186400d800709a21a0c004800b0cc6192c324867f0e06050c29885430c3614d486188db094a119479080970bde008c00781671a422094036809d00bd008e00085432186051c07b80a6803b000492786190036002c00380090a6a14c486187b7045636f4007401b8002493c325861b0a621a0c33f90c3003600741728d2c803b000400482270a6a14c444488e10a86005c00e845108ca44cc89a8fe922563d3489784dd02fd007600090c3002e129424f801b249e192c324861b028619a4341867f1e421d6c385802f021a00742f98da31b120da200ec0010012089c33f87030bde20044f2805c8037050c2988001249e192c3318009044e22242a1801b09223c84385815300b2000486183a5226644d489285510705006e00090c3074a44cc89a91252256137459640178022000200ac001225244c401680111e95004e2938000801f001c46d80010d0619fc159884d0012001c2688531001e40ec4698167207a04ea007c00707f6127c00086830cfe0acc426800b0b520ac4293800709a2430c669800f00620c3455c400f82861b7c6e685310a86134413883a524f6017c4b480951431001e2698d3709ae393c0058001001a000c027810d02861a0c33f90c3000e149c2a180971dfe493c03c864b005e04e40a9800f1a7a000433490c30026245c1f59291172d004e02387330aa22cfc1558664801f00048618a5d02a2003c4a68a5703a2287a007c5d514ae1b9c524400d8cc60002005c0010036002c293840309ae0124156400b801a135c024800a801b000435885350a62005c268804d00f640f4927864b13bd002e000801b00ae149c09a400380120006000800b00e2004a000c003028a050c0c7800d0cd2002c0008067011a003c0b5816d011618cc015400f8962002c0008067014618cc052400d8016004c0998001031604c40518067002a12c43198735011d002e01185d50016023c00680c70c5e003c0a4801d032a04cc09887d724a216fc0a1400f84fe002c007400d89460142005c0810026014400580c700b6028c0998195004617543df8231021a0034719837d0c3e305a005c00b004618bc2ea81310dce050a005c081008204cc0128385070e0654011862f0baa1f5c9288013026205f402881d320ea050c05680a30016115411440418102065401280230c5e04cc2ea87d724a219c438d854f002614d4098818b02fa014483a8143015a0104051805b00ce04b4295845503fa0ba43bd8361011205dc070402580060512007c08f029200340018145004618bc717829505c6053a001c143004a000c00c8001004601bc042856d001a012c032800f10b5012e000804b004501be42b80128097012c7e840418a2a12d46b188a906b5000e0098003008200341138085033e16e42a1862102850146011810b016101062ed80130f16050c042846900ce150c22e91d48027050c051806f00ea0234020805106a201fc0ca8e69004a004c349924b061e08540068ff90ad202ca03ac07500a200940098077026203046a184f30ede1a3438c8601014605248b2814e80ef01bc063404180a2009403b8227010e028c03b82151cd2004c0208051004a01dc2ed8373040e394c9194087814601dc10a8051004a004c1bd82270bb61eac0ca81ed07a6039c04c819c80ef028c0a78077042e0144012814880ef) (ReplayFast.packedGroup 5 0x9cc2b78cb2802b0074004800b000e000c56f804b04ba2e5a005c0070012086c00c40078012001c0018b42800f00040038585002a089c005888914fe2d142eb856b1c52236200ac4a3000217740058b3f003a01143818b2315ee2cc45a2823909e6455a005c05500c20004003cb49036227a2002c02b000300bc00284a3000a000c0358049001634dc00087b716ad0006002806b003601240058d371e42009c00285310006000401d8888800b002c002801500360202002c0050002000c00f80070076005a00fc0150069005e00a8889044e009a003c015000d001624f814300a2001c005805909a612940008005019a00ec232854300fa186c33685a300ee48cc3a880cb0b761f2c004400580020144003803b0016134c1fd80590c2e186c02b84d50d6201a402f8681000a046c1138703015e0084018400b8c32005402c4005803a01cc0328d6706e1000600e807b0002153c2a181430cd2002c01f80690002013c002806d003e00e425886430baa0134038821b004a1702002c0510009002e00a805900aa00d4000854f009e238c002806d00fe00a48e4400585f6469a000c00500de002c00b80490a62159c00080590c320154358807f21e6215c3c68067200a061c86e4017800a128c037400b800a01bc0248074800b00bc0028033009e10c463a804900d628d47c091a7005a4682002c04f0066014400384bb00b2186483684d30016005c22691a721223e04877805301ba06b43bb80371a960012019c04f01060144003803d001600ca01ec051000e016430c84d3088200f2041c04f002a001c02c861900aa135401a8082807b00f48d04083a342002c01e400180923c8400084b51a6d01ee00a807480ef1a0403d4075802e001c019c03309a9002e0a0800a80b7016c005401b82ae002a00bc15300150046247848b002216ba006c043135d002e00e801b001a01140048077002e000c0418085044e04e46f48143001a000c03a82f7085e10a47c7800a810b01dc00b8e9f010723e41284081800e1352026c99f0099003e007812a80ff003c593407b801e0b9a000c297000101e600782d480ef355c000407587be0002039c00f116101c60078a1880df003c1c1406d801e2cb2035c427000101a6082800080cf003c4b4401f801e007a01cc00f00710196007886680c3498c000405f801e34b202ecac70001016e9a6800080b3493c00040578c96000202ac649000101462898000809f003c1d2404d801e2c1a025c00f180901262878000808f351c00040458a3e000201fc5bd000100de02a86bf007d009e8998f4d005a44aa00ac5170001002601380370012253400a817b1ca1)) (q (ReplayFast.packedGroup 3 0x95410d87270d96027a006c00d000900060008c5e80330004631401780023162006c00d000e005c004400d800200ac00e89c9172e0034005800705fe048c71684ad09e2004c6404017808608bc2fe89d2802b007402d82248017000c00a800b009500560018019003a005c00a800b1392017407d846700f100660058c9f0002002c62c801909e631f200cc0010016316400e8007001218cc0a1891d172e19a413582ff022a044400d80192022048200dc2390c8a12bc33484c10c121d943b385710ae64944396878f0422098425986db0aaa14ec050401988da33ac63e4017800200ac003800b000600745cb86450286) (q (ReplayFast.packedGroup 2 0x40a1866900c6175409040078006003400b8007002205ec00780088023008c00d40078036004c020800d0036005c9598007003a00545cb88f9207a0044129821507d6342a008c0550021005e00b801b002613c40a184af1c5e410200bc007002e00242fe80188037002c0008007001600746578b9d0012) (ReplayFast.packedGroup 1 0x380470016000400384a3194900060048001000e000c0058047195d000600380470016001431880008013001427884f30026002c64040018a9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34453 : (runProg 6 (evenMask 217) (s34453,get4 s34453 0) p34453).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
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
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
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
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h52 h63 h64 h76 h77 h84 h90 h102 h104 h107 h109 h116 h117 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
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
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s34453 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4105 u117 117),(R (R Z7007 u52 52) u116 116),(R u1 Z3 1)⟩,⟨(R u1 Z817 1),(R Z5090 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1752,Z5636,Z1752,Z1752⟩,⟨(R u57 Z2944 57),Z6350,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z190 u84 84),Z4341,(R (R Z7246 u52 52) u116 116),(R Z190 u84 84)⟩,⟨Z1077,Z5210,Z1077,Z1077⟩,⟨(R u7 Z1993 7),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3208 126),(R Z6538 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4646 u63 63) u109 109) u127 127),Z7494,(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,(R (R Z6022 u52 52) u116 116),Z2254,Z2254⟩,⟨Z3509,Z6733,Z3509,Z3509⟩⟩,⟨⟨Z625,(R Z4971 u109 109),(R (R (R Z7739 u28 28) u52 52) u116 116),Z625⟩,⟨Z1553,(R Z5479 u107 107),Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z6180,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3737,(R (R Z6854 u52 52) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4154 u84 84) u107 107),(R Z7061 u77 77),(R u65 Z26 65)⟩,⟨Z897,(R Z5128 u84 84),Z897,Z897⟩,⟨Z1787,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1787,Z1787⟩,⟨(R u121 Z2960 121),Z6386,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z294,(R (R Z4419 u63 63) u127 127),(R Z7293 u77 77),Z294⟩,⟨Z1114,(R Z5243 u117 117),Z1114,Z1114⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5843 u117 117),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3337,Z6580,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4691 u63 63) u127 127),(R Z7523 u28 28),(R u76 Z479 76)⟩,⟨Z1359,(R Z5380 u90 90),Z1359,Z1359⟩,⟨(R Z2289 u107 107),Z6060,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3563,(R Z6767 u77 77),Z3563,Z3563⟩⟩,⟨⟨(R Z701 u77 77),Z5016,(R (R Z7780 u52 52) u116 116),(R Z701 u77 77)⟩,⟨Z1591,(R (R Z5508 u63 63) u127 127),Z1591,Z1591⟩,⟨Z2632,Z6222,Z2632,Z2632⟩,⟨Z3780,Z6887,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4234,Z7121,(R u1 Z43 1)⟩,⟨Z942,(R (R Z5158 u84 84) u107 107),Z942,Z942⟩,⟨(R u104 Z1845 104),(R (R Z5757 u107 107) u117 117),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z3022 57),Z6434,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4510 u63 63) u127 127),(R Z7334 u77 77),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R Z5283 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2157 u46 46),Z5906,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3388,Z6644,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4912 u84 84) u107 107),Z7582,(R u76 Z575 76)⟩,⟨Z1384,(R Z5406 u90 90),Z1384,Z1384⟩,⟨(R Z2427 u63 63),(R Z6106 u77 77),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3613,(R Z6796 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z739 71),(R Z5038 u117 117),Z7820,(R u71 Z739 71)⟩,⟨Z1638,(R (R Z5555 u107 107) u117 117),Z1638,Z1638⟩,⟨Z2735,(R Z6260 u77 77),Z2735,Z2735⟩,⟨Z3840,(R (R Z6922 u28 28) u77 77),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4283 u90 90) u109 109),(R Z7181 u77 77),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5185 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1888,(R Z5784 u117 117),Z1888,Z1888⟩,⟨(R Z3120 u128 128),Z6480,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4594 u107 107),Z7399,(R u7 Z342 7)⟩,⟨Z1182,(R Z5303 u117 117),Z1182,Z1182⟩,⟨Z2198,Z5982,Z2198,Z2198⟩,⟨Z3451,Z6698,Z3451,Z3451⟩⟩,⟨⟨(R u76 Z591 76),(R Z4937 u90 90),(R (R Z7641 u52 52) u116 116),(R u76 Z591 76)⟩,⟨(R Z1469 u30 30),(R Z5445 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u104 Z2491 104),Z6138,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3675,Z6820,Z3675,Z3675⟩⟩,⟨⟨Z787,(R (R Z5065 u84 84) u109 109),Z787,Z787⟩,⟨(R u65 Z1694 65),(R (R Z5586 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2825,Z6308,Z2825,Z2825⟩,⟨Z3878,Z6947,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4116,(R (R Z7032 u52 52) u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z5097 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1759 u102 102),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2948 57),Z6360,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4356 u117 117),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1089,Z5216,Z1089,Z1089⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5819 u109 109) u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3318,(R Z6546 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z428 65),Z4651,Z7501,(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R Z5353 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2264 u12 12),Z6030,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3519,Z6744,Z3519,Z3519⟩⟩,⟨⟨Z657,(R Z4982 u107 107),(R Z7748 u28 28),Z657⟩,⟨Z1558,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1558,Z1558⟩,⟨(R Z2581 u52 52),Z6188,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3754,(R (R Z6861 u52 52) u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4167 u84 84),Z7069,(R u65 Z30 65)⟩,⟨(R Z913 u84 84),(R Z5132 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1794,(R Z5689 u117 117),Z1794,Z1794⟩,⟨(R u121 Z2964 121),(R (R Z6395 u52 52) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4466 u63 63) u127 127),(R Z7298 u77 77),(R Z298 u102 102)⟩,⟨Z1123,Z5251,Z1123,Z1123⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3355,(R (R Z6594 u52 52) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z493,(R Z4716 u117 117),Z7549,Z493⟩,⟨(R Z1365 u28 28),(R (R Z5384 u90 90) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2316 u46 46),Z6070,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3569,(R Z6772 u77 77),Z3569,Z3569⟩⟩,⟨⟨Z705,(R Z5022 u107 107),(R (R Z7794 u52 52) u116 116),Z705⟩,⟨(R Z1603 u127 127),(R Z5517 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2658,Z6232,Z2658,Z2658⟩,⟨Z3792,Z6892,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4248,(R (R (R Z7135 u28 28) u52 52) u116 116),(R u65 Z63 65)⟩,⟨Z961,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z961,Z961⟩,⟨(R u104 Z1851 104),(R Z5766 u109 109),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z3046 121),(R (R Z6443 u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4555 u107 107),(R (R (R Z7351 u52 52) u77 77) u116 116),(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R (R Z5288 u109 109) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2164,Z5954,Z2164,Z2164⟩,⟨Z3415,Z6658,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4917 u84 84) u117 117),(R Z7593 u28 28),(R u76 Z579 76)⟩,⟨Z1390,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1390,Z1390⟩,⟨(R (R Z2451 u109 109) u127 127),Z6114,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3619,Z6802,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5046 u63 63) u127 127),(R (R Z7828 u52 52) u116 116),(R u71 Z751 71)⟩,⟨Z1649,(R (R Z5562 u109 109) u117 117),Z1649,Z1649⟩,⟨Z2743,(R Z6278 u77 77),Z2743,Z2743⟩,⟨Z3860,(R Z6926 u77 77),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4291 u90 90),Z7195,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1046,Z1046⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z5792 u107 107) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6492,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4608 u107 107) u117 117),(R (R Z7421 u52 52) u116 116),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1206 u56 56),(R Z5315 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2207,(R Z5992 u28 28),Z2207,Z2207⟩,⟨Z3456,(R (R Z6710 u52 52) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4948 u90 90) u117 117),(R (R Z7671 u52 52) u116 116),(R u76 Z595 76)⟩,⟨Z1495,(R (R Z5453 u63 63) u127 127),Z1495,Z1495⟩,⟨Z2507,Z6154,Z2507,Z2507⟩,⟨Z3710,Z6830,Z3710,Z3710⟩⟩,⟨⟨Z794,(R Z5071 u84 84),Z794,Z794⟩,⟨(R u65 Z1701 65),(R (R Z5597 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 Z2858 120),Z6316,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3935,(R (R Z6957 u52 52) u116 116),Z3935,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4123 u84 84),Z7049,(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R (R Z5106 u84 84) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1763 u102 102),Z5667,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2952 121),Z6366,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4383,(R (R Z7263 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z5221 u63 63) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2016 71),(R (R Z5828 u109 109) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3322,(R Z6558 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z450,(R (R Z4670 u63 63) u127 127),Z7508,Z450⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5357 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u76 Z2281 76),(R Z6040 u77 77),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3527,Z6750,Z3527,Z3527⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4992,(R (R (R Z7757 u28 28) u52 52) u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1578 u63 63),Z5492,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2586 u52 52),Z6198,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3760,(R (R Z6867 u52 52) u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4183 u84 84),Z7074,(R u65 Z34 65)⟩,⟨Z919,(R (R Z5148 u84 84) u107 107),Z919,Z919⟩,⟨(R Z1816 u107 107),Z5696,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6404,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4478 u107 107),(R Z7303 u77 77),(R u7 Z314 7)⟩,⟨Z1127,Z5271,Z1127,Z1127⟩,⟨(R u57 Z2095 57),(R Z5858 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3373,Z6614,Z3373,Z3373⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4730 u63 63) u127 127),Z7561,(R Z518 u12 12)⟩,⟨Z1372,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1372,Z1372⟩,⟨(R u126 Z2386 126),Z6090,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3575,Z6781,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z714 7),(R Z5027 u107 107),Z7800,(R u7 Z714 7)⟩,⟨Z1614,(R Z5524 u109 109),Z1614,Z1614⟩,⟨(R Z2663 u116 116),(R Z6240 u77 77),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3808,(R (R Z6899 u52 52) u116 116),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4260 u90 90),(R (R Z7150 u52 52) u116 116),(R u65 Z67 65)⟩,⟨(R Z968 u84 84),(R Z5172 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1868 u116 116),Z5772,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z3071,(R Z6454 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z332 71),Z4566,(R (R Z7359 u28 28) u77 77),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z5293,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2180,Z5964,Z2180,Z2180⟩,⟨Z3427,(R (R Z6666 u52 52) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z583 76),Z4925,(R (R Z7616 u52 52) u116 116),(R u76 Z583 76)⟩,⟨(R u76 Z1426 76),(R Z5423 u109 109),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2461,Z6122,Z2461,Z2461⟩,⟨Z3645,Z6807,Z3645,Z3645⟩⟩,⟨⟨Z774,(R Z5052 u117 117),Z7837,Z774⟩,⟨(R Z1657 u128 128),Z5570,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R (R (R Z6288 u52 52) u77 77) u116 116),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3864,Z6934,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4300 u90 90) u117 117),Z7204,Z160⟩,⟨Z1054,(R Z5198 u90 90),Z1054,Z1054⟩,⟨(R u38 Z1934 38),(R (R Z5798 u107 107) u117 117),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6512,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4618 u63 63) u107 107) u127 127),(R (R Z7466 u52 52) u116 116),(R u71 Z368 71)⟩,⟨(R u120 Z1217 120),(R Z5320 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2242,Z6002,Z2242,Z2242⟩,⟨Z3471,Z6716,Z3471,Z3471⟩⟩,⟨⟨Z605,Z4954,(R Z7690 u28 28),Z605⟩,⟨(R Z1499 u77 77),Z5468,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u57 Z2521 57),(R (R Z6164 u52 52) u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3716,Z6835,Z3716,Z3716⟩⟩,⟨⟨Z798,(R (R (R Z5079 u84 84) u90 90) u107 107),Z798,Z798⟩,⟨(R u38 Z1718 38),(R (R Z5616 u63 63) u127 127),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6326,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨(R Z4060 u90 90),Z6976,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4128 u84 84) u90 90),(R Z7056 u77 77),(R u65 Z22 65)⟩,⟨Z877,(R (R (R Z5114 u63 63) u84 84) u127 127),Z877,Z877⟩,⟨Z1771,(R Z5673 u107 107),Z1771,Z1771⟩,⟨(R u121 Z2956 121),Z6374,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4405 u117 117),(R (R Z7276 u52 52) u116 116),(R u38 Z267 38)⟩,⟨Z1105,Z5229,Z1105,Z1105⟩,⟨(R u71 Z2022 71),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3326,(R Z6566 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z467 76),(R Z4680 u117 117),Z7515,(R u76 Z467 76)⟩,⟨Z1352,(R (R Z5373 u90 90) u107 107),Z1352,Z1352⟩,⟨Z2285,Z6048,Z2285,Z2285⟩,⟨Z3545,Z6760,Z3545,Z3545⟩⟩,⟨⟨Z693,Z5000,(R (R (R Z7768 u28 28) u52 52) u116 116),Z693⟩,⟨Z1582,(R Z5499 u117 117),Z1582,Z1582⟩,⟨(R Z2610 u116 116),Z6206,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3765,(R (R Z6879 u52 52) u116 116),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4194,(R (R Z7093 u52 52) u116 116),(R u1 Z38 1)⟩,⟨Z926,(R Z5152 u84 84),Z926,Z926⟩,⟨Z1822,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1822,Z1822⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6416,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4494,(R Z7313 u77 77),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R (R Z5277 u107 107) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z5868 u63 63) u127 127),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3382,Z6628,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4905 u84 84) u90 90),Z7572,(R u76 Z525 76)⟩,⟨Z1376,(R Z5397 u90 90),Z1376,Z1376⟩,⟨Z2401,Z6098,Z2401,Z2401⟩,⟨Z3593,(R (R Z6791 u52 52) u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5032 u109 109) u117 117),(R (R Z7813 u52 52) u116 116),(R u7 Z722 7)⟩,⟨Z1633,(R Z5547 u117 117),Z1633,Z1633⟩,⟨Z2723,(R Z6248 u77 77),Z2723,Z2723⟩,⟨Z3830,(R Z6918 u77 77),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4275 u90 90),(R (R Z7170 u52 52) u116 116),(R u65 Z71 65)⟩,⟨Z976,(R (R Z5179 u84 84) u117 117),Z976,Z976⟩,⟨(R u38 Z1876 38),(R (R Z5778 u63 63) u127 127),(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6464,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4584,(R (R (R Z7368 u52 52) u77 77) u116 116),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),Z5298,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2187,Z5974,Z2187,Z2187⟩,⟨Z3443,Z6692,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z587 76),Z4931,(R (R Z7630 u52 52) u116 116),(R u76 Z587 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5429,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6130 u28 28),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3653,Z6812,Z3653,Z3653⟩⟩,⟨⟨Z782,(R Z5058 u84 84),(R (R Z7849 u52 52) u116 116),Z782⟩,⟨(R u1 Z1666 1),(R Z5577 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6298,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3874,Z6939,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4322,Z7232,(R Z165 u12 12)⟩,⟨(R Z1073 u117 117),(R Z5203 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R Z5803 u107 107) u117 117),(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R u126 Z3204 126),(R (R Z6528 u52 52) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4632 u109 109),Z7489,(R u1 Z389 1)⟩,⟨(R u120 Z1228 120),(R Z5328 u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2247,Z6014,Z2247,Z2247⟩,⟨Z3500,Z6727,Z3500,Z3500⟩⟩,⟨⟨Z618,(R Z4962 u117 117),(R (R Z7716 u52 52) u116 116),Z618⟩,⟨(R u126 Z1541 126),(R (R Z5473 u107 107) u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2530,(R Z6172 u77 77),Z2530,Z2530⟩,⟨Z3727,(R Z6842 u28 28),Z3727,Z3727⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5083 u84 84) u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u38 Z1729 38),(R (R Z5628 u109 109) u117 117),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u57 Z2940 57),Z6340,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4076,Z6988,Z4076,Z4076⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4108 u117 117),(R (R Z7014 u52 52) u116 116),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R Z5092 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1753,(R (R Z5637 u63 63) u127 127),Z1753,Z1753⟩,⟨(R u57 Z2945 57),Z6352,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z194,Z4342,(R Z7250 u28 28),Z194⟩,⟨Z1079,Z5212,Z1079,Z1079⟩,⟨(R u7 Z1995 7),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3209 126),(R Z6539 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4647 u63 63) u109 109) u127 127),Z7495,(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),(R Z5346 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,(R (R Z6024 u52 52) u116 116),Z2256,Z2256⟩,⟨Z3512,(R Z6738 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z652,(R Z4975 u117 117),(R Z7742 u28 28),Z652⟩,⟨Z1554,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1554,Z1554⟩,⟨(R u121 Z2548 121),Z6182,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3738,Z6856,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4160 u84 84) u109 109),(R Z7062 u77 77),(R u65 Z27 65)⟩,⟨Z909,(R (R Z5129 u84 84) u107 107),Z909,Z909⟩,⟨Z1788,(R Z5685 u109 109),Z1788,Z1788⟩,⟨(R u121 Z2961 121),Z6390,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4420 u63 63) u127 127),(R Z7294 u77 77),(R Z295 u102 102)⟩,⟨Z1116,(R (R Z5246 u63 63) u127 127),Z1116,Z1116⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5845,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3339,Z6586,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4706 u63 63) u127 127),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u76 Z481 76)⟩,⟨Z1360,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1360,Z1360⟩,⟨Z2308,(R Z6062 u28 28),Z2308,Z2308⟩,⟨Z3564,(R Z6768 u77 77),Z3564,Z3564⟩⟩,⟨⟨(R Z702 u77 77),(R Z5017 u117 117),(R (R Z7785 u52 52) u116 116),(R Z702 u77 77)⟩,⟨Z1600,Z5509,Z1600,Z1600⟩,⟨(R Z2634 u52 52),Z6224,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3782,Z6888,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4239 u117 117),Z7124,(R u1 Z44 1)⟩,⟨Z943,(R (R Z5159 u84 84) u107 107),Z943,Z943⟩,⟨Z1846,(R Z5759 u107 107),Z1846,Z1846⟩,⟨(R u57 Z3032 57),Z6436,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4511 u63 63) u127 127),(R (R (R Z7341 u52 52) u77 77) u116 116),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2159 u46 46),Z5910,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3390,(R (R Z6646 u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4913 u84 84) u109 109),Z7584,(R u76 Z576 76)⟩,⟨Z1386,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1386,Z1386⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z6108 u77 77),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3615,Z6797,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5041 u63 63) u127 127),(R (R Z7821 u52 52) u116 116),(R u71 Z740 71)⟩,⟨Z1640,(R Z5557 u107 107),Z1640,Z1640⟩,⟨Z2738,(R Z6264 u77 77),Z2738,Z2738⟩,⟨Z3854,(R Z6923 u77 77),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4284 u90 90) u109 109),(R Z7184 u77 77),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1023,Z1023⟩,⟨Z1897,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1897,Z1897⟩,⟨(R (R Z3123 u116 116) u128 128),Z6484,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4596 u107 107),Z7405,(R u71 Z361 71)⟩,⟨Z1193,(R Z5308 u117 117),Z1193,Z1193⟩,⟨Z2200,Z5984,Z2200,Z2200⟩,⟨Z3452,(R (R Z6702 u52 52) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4943 u90 90) u107 107),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u76 Z592 76)⟩,⟨(R Z1470 u30 30),Z5447,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u104 Z2495 104),Z6142,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3677,Z6823,Z3677,Z3677⟩⟩,⟨⟨Z788,(R Z5066 u84 84),Z788,Z788⟩,⟨(R u65 Z1695 65),Z5588,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2837,(R Z6310 u28 28),Z2837,Z2837⟩,⟨Z3879,Z6950,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4118 u63 63) u127 127),(R (R Z7036 u52 52) u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z5098 u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1760 u102 102),(R (R Z5652 u63 63) u127 127),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2949 121),(R Z6362 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4366 u63 63) u127 127),Z7258,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1092,Z5217,Z1092,Z1092⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3319,(R Z6548 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z436 u77 77),Z4654,Z7503,(R Z436 u77 77)⟩,⟨(R u121 Z1279 121),(R (R Z5354 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2266 u12 12),Z6032,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3521,Z6745,Z3521,Z3521⟩⟩,⟨⟨Z663,(R Z4983 u109 109),(R Z7750 u28 28),Z663⟩,⟨Z1564,Z5488,Z1564,Z1564⟩,⟨(R Z2582 u52 52),Z6192,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3756,Z6863,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4168 u84 84),Z7070,(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5134 u84 84) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1813 u107 107),Z5691,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2965,(R (R Z6396 u52 52) u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4467 u63 63) u127 127),(R Z7299 u77 77),(R u7 Z303 7)⟩,⟨Z1124,(R Z5254 u117 117),Z1124,Z1124⟩,⟨Z2083,(R (R Z5852 u63 63) u127 127),Z2083,Z2083⟩,⟨Z3357,(R (R Z6596 u52 52) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4718 u63 63) u117 117) u127 127),(R (R Z7550 u52 52) u116 116),(R Z514 u12 12)⟩,⟨Z1368,(R (R Z5385 u90 90) u107 107),Z1368,Z1368⟩,⟨(R Z2318 u46 46),Z6076,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3570,(R Z6773 u77 77),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z707 7),(R Z5023 u107 107),(R (R Z7796 u52 52) u116 116),(R u7 Z707 7)⟩,⟨(R Z1604 u127 127),(R (R Z5520 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2660 u116 116),(R Z6234 u77 77),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3801,Z6894,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4251 u63 63) u127 127),(R (R Z7143 u52 52) u116 116),(R u65 Z64 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1855 104),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z3048 121),(R (R Z6444 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4556 u107 107),(R (R Z7354 u28 28) u77 77),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R Z5290 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2171,Z5956,Z2171,Z2171⟩,⟨Z3422,Z6660,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z580 76),(R Z4919 u84 84),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u76 Z580 76)⟩,⟨Z1391,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1391,Z1391⟩,⟨(R (R Z2452 u107 107) u127 127),Z6116,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3620,Z6803,Z3620,Z3620⟩⟩,⟨⟨(R Z754 u77 77),(R Z5047 u117 117),(R (R Z7830 u52 52) u116 116),(R Z754 u77 77)⟩,⟨(R Z1654 u128 128),(R Z5564 u109 109),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2744,(R Z6280 u77 77),Z2744,Z2744⟩,⟨Z3861,(R Z6928 u77 77),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4292 u90 90),(R (R Z7200 u52 52) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1047,(R Z5193 u90 90),Z1047,Z1047⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5794 u107 107) u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6496 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4614 u107 107),(R (R Z7442 u52 52) u116 116),(R u71 Z365 71)⟩,⟨(R Z1207 u56 56),(R Z5317 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2208,Z5996,Z2208,Z2208⟩,⟨Z3458,(R (R Z6712 u52 52) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z596 76),(R Z4950 u90 90),(R (R Z7683 u52 52) u116 116),(R u76 Z596 76)⟩,⟨(R Z1496 u77 77),(R Z5464 u107 107),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u57 Z2509 57),Z6158,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3712,Z6831,Z3712,Z3712⟩⟩,⟨⟨(R u76 Z795 76),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1704 65),(R Z5608 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6318,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z3939 u107 107),Z6959,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4124 u84 84),(R (R Z7051 u52 52) u116 116),(R u65 Z19 65)⟩,⟨Z859,(R (R Z5107 u84 84) u109 109),Z859,Z859⟩,⟨(R Z1764 u102 102),(R Z5668 u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 Z2953 121),Z6368,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z247,Z4384,(R (R Z7270 u52 52) u116 116),Z247⟩,⟨(R Z1101 u30 30),Z5222,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2018 71),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3323,(R Z6560 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z459,(R (R Z4671 u63 63) u127 127),(R (R Z7510 u52 52) u116 116),Z459⟩,⟨(R Z1312 u28 28),(R Z5358 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2282,Z6042,Z2282,Z2282⟩,⟨Z3531,Z6752,Z3531,Z3531⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4993 u107 107),(R Z7763 u28 28),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1579 u63 63),(R (R Z5493 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2596,Z6200,Z2596,Z2596⟩,⟨Z3762,Z6870,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4186 u63 63) u84 84) u127 127),Z7075,Z35⟩,⟨Z921,(R (R Z5149 u84 84) u109 109),Z921,Z921⟩,⟨(R Z1817 u107 107),(R (R Z5697 u63 63) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6408,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4484 u109 109),(R Z7307 u77 77),(R u7 Z316 7)⟩,⟨Z1128,(R Z5273 u117 117),Z1128,Z1128⟩,⟨(R u57 Z2102 57),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3375,Z6620,Z3375,Z3375⟩⟩,⟨⟨Z519,(R (R Z4731 u63 63) u127 127),(R (R Z7562 u52 52) u116 116),Z519⟩,⟨Z1373,(R (R Z5390 u90 90) u109 109),Z1373,Z1373⟩,⟨(R u126 Z2390 126),Z6092,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3579,Z6785,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5028 u63 63) u107 107) u127 127),(R (R Z7801 u52 52) u116 116),(R u7 Z716 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5528 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2664 u116 116),(R Z6242 u77 77),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3809,(R Z6901 u77 77),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4263 u90 90),Z7154,(R u65 Z68 65)⟩,⟨Z969,(R (R Z5174 u84 84) u117 117),Z969,Z969⟩,⟨Z1871,(R (R Z5773 u63 63) u127 127),Z1871,Z1871⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6456 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4570,(R (R (R (R Z7360 u28 28) u52 52) u77 77) u116 116),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R Z5294 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2183,(R Z5968 u77 77),Z2183,Z2183⟩,⟨Z3428,(R (R Z6668 u52 52) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z584 76),Z4927,Z7619,(R u76 Z584 76)⟩,⟨Z1427,Z5424,Z1427,Z1427⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6124,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3647,(R Z6808 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z778,(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R Z7838 u52 52) u116 116),Z778⟩,⟨(R Z1658 u128 128),(R (R Z5571 u63 63) u127 127),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u62 Z2781 62),(R Z6292 u77 77),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3866,(R Z6936 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4307 u90 90),Z7220,(R Z162 u12 12)⟩,⟨Z1060,(R (R Z5199 u90 90) u107 107),Z1060,Z1060⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),(R Z5800 u107 107),(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨(R u126 Z3197 126),Z6520,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z4619 u63 63) u107 107) u127 127),(R (R Z7472 u52 52) u116 116),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1222,(R Z5321 u90 90),Z1222,Z1222⟩,⟨Z2243,Z6004,Z2243,Z2243⟩,⟨Z3472,Z6719,Z3472,Z3472⟩⟩,⟨⟨Z606,(R Z4957 u107 107),(R Z7693 u28 28),Z606⟩,⟨(R u126 Z1530 126),(R Z5469 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2522 57),Z6166,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3719,(R (R Z6837 u52 52) u116 116),Z3719,Z3719⟩⟩,⟨⟨Z799,(R (R (R Z5080 u84 84) u90 90) u109 109),Z799,Z799⟩,⟨(R u38 Z1723 38),(R (R Z5621 u107 107) u117 117),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6328,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z4062,Z6978,Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4132 u84 84),(R (R Z7058 u28 28) u77 77),(R u65 Z23 65)⟩,⟨Z879,(R (R Z5118 u84 84) u107 107),Z879,Z879⟩,⟨Z1773,(R Z5674 u107 107),Z1773,Z1773⟩,⟨(R u121 Z2957 121),Z6376,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z268,(R Z4408 u117 117),(R (R Z7288 u52 52) u116 116),Z268⟩,⟨Z1107,(R Z5231 u117 117),Z1107,Z1107⟩,⟨(R u71 Z2023 71),(R Z5839 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3328,(R Z6568 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z470 76),Z4687,Z7516,(R u76 Z470 76)⟩,⟨Z1353,(R Z5375 u90 90),Z1353,Z1353⟩,⟨(R u76 Z2286 76),Z6050,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3547,(R (R Z6762 u52 52) u116 116),Z3547,Z3547⟩⟩,⟨⟨Z696,(R (R Z5001 u63 63) u127 127),(R (R Z7774 u52 52) u116 116),Z696⟩,⟨Z1584,Z5501,Z1584,Z1584⟩,⟨Z2611,Z6208,Z2611,Z2611⟩,⟨Z3775,Z6880,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4197,Z7100,(R u1 Z39 1)⟩,⟨Z938,(R (R Z5153 u84 84) u117 117),Z938,Z938⟩,⟨Z1827,(R (R Z5707 u63 63) u127 127),Z1827,Z1827⟩,⟨Z3018,Z6422,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z320 71),(R Z4500 u117 117),(R Z7320 u77 77),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R Z5278 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2136,Z2136⟩,⟨Z3384,Z6632,Z3384,Z3384⟩⟩,⟨⟨(R Z545 u107 107),(R Z4906 u84 84),(R (R Z7576 u52 52) u116 116),(R Z545 u107 107)⟩,⟨Z1377,(R Z5398 u90 90),Z1377,Z1377⟩,⟨Z2402,Z6100,Z2402,Z2402⟩,⟨Z3596,Z6793,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z723 7),(R Z5034 u109 109),(R (R Z7815 u52 52) u116 116),(R u7 Z723 7)⟩,⟨Z1634,Z5549,Z1634,Z1634⟩,⟨Z2729,(R Z6252 u77 77),Z2729,Z2729⟩,⟨Z3833,(R Z6919 u77 77),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z87,(R Z4276 u90 90),(R Z7173 u77 77),Z87⟩,⟨Z982,(R Z5181 u84 84),Z982,Z982⟩,⟨(R u38 Z1877 38),(R Z5779 u117 117),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨Z3107,Z6468,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4586 u63 63) u127 127),(R Z7379 u77 77),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z5299 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2188,Z5976,Z2188,Z2188⟩,⟨Z3445,(R (R Z6694 u52 52) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z588 76),(R Z4933 u117 117),(R (R Z7632 u52 52) u116 116),(R u76 Z588 76)⟩,⟨Z1447,(R (R Z5430 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u104 Z2482 104),(R Z6132 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3656,Z6814,Z3656,Z3656⟩⟩,⟨⟨(R Z783 u12 12),(R Z5059 u84 84),(R (R Z7851 u52 52) u116 116),(R Z783 u12 12)⟩,⟨(R u1 Z1672 1),(R (R Z5580 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6300,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3875,Z6940,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4330,Z7240,(R Z166 u12 12)⟩,⟨(R Z1074 u117 117),(R (R Z5204 u90 90) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1977,(R Z5805 u107 107),Z1977,Z1977⟩,⟨(R u126 Z3205 126),Z6532,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4633 u109 109) u117 117),Z7490,(R u1 Z392 1)⟩,⟨(R Z1229 u84 84),(R (R Z5331 u90 90) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2248,Z6016,Z2248,Z2248⟩,⟨Z3501,(R (R Z6729 u52 52) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z620,Z4964,Z7719,Z620⟩,⟨(R u126 Z1542 126),(R Z5474 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2535 121),Z6174,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3732,(R Z6844 u28 28),Z3732,Z3732⟩⟩,⟨⟨Z808,(R (R Z5086 u84 84) u90 90),Z808,Z808⟩,⟨Z1740,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1740,Z1740⟩,⟨(R u57 Z2941 57),(R (R Z6342 u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4082,(R (R Z6990 u52 52) u116 116),Z4082,Z4082⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4114,(R (R Z7020 u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z5095 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1754,(R (R Z5642 u63 63) u127 127),Z1754,Z1754⟩,⟨(R u57 Z2946 57),Z6354,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4343,(R Z7253 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z5213 u107 107),Z1082,Z1082⟩,⟨(R u7 Z1996 7),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6542 u28 28),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4648 u63 63) u109 109) u127 127),Z7497,(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),(R Z5350 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2259,Z6026,Z2259,Z2259⟩,⟨Z3515,Z6740,Z3515,Z3515⟩⟩,⟨⟨Z653,Z4977,(R Z7745 u28 28),Z653⟩,⟨Z1555,(R Z5483 u109 109),Z1555,Z1555⟩,⟨Z2560,Z6184,Z2560,Z2560⟩,⟨Z3739,Z6857,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4162 u84 84),(R Z7064 u77 77),(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5130 u84 84) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1790,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1790,Z1790⟩,⟨(R u121 Z2962 121),Z6392,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4434 u107 107),(R Z7295 u77 77),(R Z296 u102 102)⟩,⟨Z1119,Z5248,Z1119,Z1119⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R Z5846 u63 63) u127 127),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3351,Z6588,Z3351,Z3351⟩⟩,⟨⟨Z484,(R (R Z4707 u63 63) u127 127),(R (R Z7537 u52 52) u116 116),Z484⟩,⟨(R Z1363 u28 28),(R (R (R Z5382 u90 90) u107 107) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,(R Z6064 u28 28),Z2310,Z2310⟩,⟨Z3566,(R (R Z6769 u28 28) u77 77),Z3566,Z3566⟩⟩,⟨⟨(R Z703 u77 77),Z5019,Z7791,(R Z703 u77 77)⟩,⟨(R Z1601 u127 127),(R Z5512 u107 107),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2635 u52 52),(R (R Z6226 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3783,Z6889,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4240 u117 117),(R (R Z7126 u52 52) u116 116),(R u1 Z45 1)⟩,⟨Z954,(R (R (R Z5161 u84 84) u107 107) u117 117),Z954,Z954⟩,⟨Z1848,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1848,Z1848⟩,⟨(R u57 Z3033 57),Z6440,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4512 u63 63) u127 127),(R Z7346 u77 77),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z5285 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2161 u46 46),Z5930,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3412,(R (R Z6648 u52 52) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z577 76),(R Z4914 u84 84),(R (R Z7586 u52 52) u116 116),(R u76 Z577 76)⟩,⟨Z1388,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1388,Z1388⟩,⟨(R (R Z2449 u107 107) u109 109),Z6110,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3616,Z6799,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z748 71),(R Z5043 u117 117),Z7822,(R u71 Z748 71)⟩,⟨Z1643,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1643,Z1643⟩,⟨Z2740,(R Z6268 u77 77),Z2740,Z2740⟩,⟨Z3858,(R Z6924 u77 77),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4287 u90 90),(R (R (R Z7186 u52 52) u77 77) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,(R (R Z5188 u84 84) u117 117),Z1032,Z1032⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5788 u63 63) u127 127),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨Z3124,(R (R Z6486 u52 52) u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z362 71),(R Z4602 u107 107),Z7408,(R u71 Z362 71)⟩,⟨Z1203,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1203,Z1203⟩,⟨Z2202,Z5988,Z2202,Z2202⟩,⟨Z3454,(R (R Z6704 u52 52) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u76 Z593 76),(R Z4945 u90 90),Z7654,(R u76 Z593 76)⟩,⟨(R Z1472 u30 30),Z5449,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u104 Z2498 104),Z6144,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3707,(R (R Z6827 u52 52) u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u76 Z790 76),(R Z5067 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1698 65),Z5591,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6312 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,⟨Z3881,Z6953,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4119 u63 63) u127 127),(R Z7037 u77 77),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1761 u102 102),(R Z5663 u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2950 121),(R Z6363 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4375,Z7261,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1095,(R Z5218 u117 117),Z1095,Z1095⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5824 u109 109) u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3320,(R Z6554 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z440,(R Z4660 u117 117),Z7505,Z440⟩,⟨(R u121 Z1280 121),(R (R Z5355 u90 90) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2279,Z6036,Z2279,Z2279⟩,⟨Z3522,(R (R Z6746 u52 52) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4987 u117 117),(R Z7751 u28 28),(R (R Z675 u30 30) u46 46)⟩,⟨Z1574,Z5489,Z1574,Z1574⟩,⟨(R Z2584 u52 52),(R Z6194 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3757,Z6865,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4170 u84 84),(R Z7072 u28 28),(R u65 Z32 65)⟩,⟨(R Z915 u90 90),(R Z5136 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1814,(R (R Z5692 u63 63) u127 127),Z1814,Z1814⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6398,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4468 u63 63) u127 127),(R Z7300 u77 77),(R u7 Z304 7)⟩,⟨Z1125,(R Z5268 u107 107),Z1125,Z1125⟩,⟨(R u57 Z2086 57),(R Z5853 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3359,Z6600,Z3359,Z3359⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4719 u63 63) u117 117) u127 127),Z7554,(R Z515 u12 12)⟩,⟨Z1369,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1369,Z1369⟩,⟨(R Z2319 u46 46),Z6080,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3572,(R Z6775 u77 77),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z710 7),(R Z5024 u107 107),Z7797,(R u7 Z710 7)⟩,⟨(R Z1605 u127 127),Z5522,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2661 u116 116),(R Z6236 u77 77),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3805,Z6895,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4252 u63 63) u127 127),Z7145,(R u65 Z65 65)⟩,⟨(R Z966 u84 84),(R (R Z5170 u84 84) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1857 104),Z5768,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z3059 121),Z6448,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4562,(R (R Z7355 u28 28) u77 77),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2173,Z5958,Z2173,Z2173⟩,⟨Z3424,Z6662,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R Z4920 u63 63) u84 84) u127 127),(R (R Z7603 u52 52) u116 116),(R u76 Z581 76)⟩,⟨Z1392,Z5418,Z1392,Z1392⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6118,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3642,(R (R Z6804 u52 52) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z758,Z5049,Z7831,Z758⟩,⟨(R Z1655 u128 128),(R (R (R Z5565 u63 63) u109 109) u127 127),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2772,(R Z6284 u77 77),Z2772,Z2772⟩,⟨Z3862,Z6932,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4294 u90 90),Z7202,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,(R Z5194 u90 90),Z1049,Z1049⟩,⟨(R u38 Z1930 38),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6500,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4616 u107 107),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u71 Z366 71)⟩,⟨Z1210,(R (R Z5318 u90 90) u107 107),Z1210,Z1210⟩,⟨Z2210,Z5998,Z2210,Z2210⟩,⟨Z3469,Z6713,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z597 76),(R (R (R Z4951 u63 63) u90 90) u127 127),(R (R Z7685 u52 52) u116 116),(R u76 Z597 76)⟩,⟨(R Z1497 u77 77),Z5466,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u57 Z2512 57),Z6160,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3713,Z6832,Z3713,Z3713⟩⟩,⟨⟨(R u76 Z796 76),(R (R Z5073 u84 84) u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1706,Z5610,Z1706,Z1706⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6322,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,⟨(R Z4050 u84 84),(R (R Z6969 u52 52) u116 116),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4126 u84 84) u90 90),(R Z7054 u77 77),(R u65 Z20 65)⟩,⟨Z864,(R (R Z5111 u84 84) u117 117),Z864,Z864⟩,⟨Z1765,Z5670,Z1765,Z1765⟩,⟨(R u121 Z2954 121),Z6370,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4387 u107 107),Z7272,(R u38 Z263 38)⟩,⟨(R Z1102 u30 30),(R Z5226 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2019 71),(R (R Z5833 u109 109) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3324,(R (R (R Z6562 u28 28) u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨Z460,(R (R Z4672 u63 63) u127 127),(R Z7512 u28 28),Z460⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5361 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u76 Z2283 76),Z6044,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3533,Z6753,Z3533,Z3533⟩⟩,⟨⟨Z689,Z4997,(R (R (R Z7764 u28 28) u52 52) u116 116),Z689⟩,⟨Z1580,(R Z5495 u117 117),Z1580,Z1580⟩,⟨(R Z2607 u116 116),Z6202,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3763,(R (R Z6872 u52 52) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4187 u63 63) u84 84) u127 127),Z7076,(R u1 Z36 1)⟩,⟨Z922,(R Z5150 u84 84),Z922,Z922⟩,⟨Z1818,(R (R Z5701 u63 63) u127 127),Z1818,Z1818⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6410 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4486,(R Z7308 u77 77),(R u7 Z317 7)⟩,⟨Z1129,Z5275,Z1129,Z1129⟩,⟨(R u121 Z2117 121),(R (R Z5862 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3376,(R (R Z6622 u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z520 76),(R (R Z4732 u63 63) u127 127),(R (R Z7564 u52 52) u116 116),(R u76 Z520 76)⟩,⟨Z1374,(R (R Z5395 u90 90) u109 109),Z1374,Z1374⟩,⟨(R u126 Z2393 126),(R (R Z6094 u52 52) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3589,Z6786,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z719 7),(R Z5029 u109 109),(R (R Z7806 u52 52) u116 116),(R u7 Z719 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5531 u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2665,(R Z6244 u77 77),Z2665,Z2665⟩,⟨Z3818,Z6905,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4266 u90 90),(R (R Z7156 u52 52) u116 116),(R u65 Z69 65)⟩,⟨Z971,(R Z5176 u84 84),Z971,Z971⟩,⟨(R u38 Z1873 38),(R Z5775 u117 117),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6460,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z334,(R Z4576 u117 117),(R Z7363 u77 77),Z334⟩,⟨(R u71 Z1169 71),Z5296,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2185,Z5970,Z2185,Z2185⟩,⟨Z3430,Z6670,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z585 76),(R Z4928 u107 107),(R (R Z7621 u52 52) u116 116),(R u76 Z585 76)⟩,⟨(R u76 Z1430 76),Z5426,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6126,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3649,Z6810,Z3649,Z3649⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5056 u63 63) u127 127),(R (R Z7840 u52 52) u116 116),(R Z779 u12 12)⟩,⟨Z1659,(R Z5573 u117 117),Z1659,Z1659⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6294,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3868,Z6937,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4310 u63 63) u90 90) u127 127),Z7223,(R Z163 u12 12)⟩,⟨Z1070,(R (R Z5200 u90 90) u109 109),Z1070,Z1070⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R Z5801 u63 63) u107 107) u127 127),(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨(R u126 Z3198 126),Z6524,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z4620 u63 63) u107 107) u127 127),(R (R Z7484 u52 52) u116 116),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u120 Z1223 120),(R Z5325 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2244,Z6006,Z2244,Z2244⟩,⟨Z3473,Z6724,Z3473,Z3473⟩⟩,⟨⟨Z609,(R Z4958 u109 109),(R (R (R Z7695 u28 28) u52 52) u116 116),Z609⟩,⟨(R u126 Z1535 126),Z5471,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2524 57),Z6168,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3722,(R Z6840 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z800,(R (R Z5081 u84 84) u90 90),Z800,Z800⟩,⟨(R u38 Z1724 38),(R Z5623 u107 107),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u57 Z2938 57),Z6334,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4064,(R (R Z6980 u52 52) u116 116),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4142 u84 84),(R Z7059 u77 77),(R u65 Z24 65)⟩,⟨Z882,(R (R Z5123 u84 84) u117 117),Z882,Z882⟩,⟨Z1779,(R (R Z5676 u107 107) u117 117),Z1779,Z1779⟩,⟨(R u121 Z2958 121),Z6378,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z287,Z4415,Z7289,Z287⟩,⟨Z1108,Z5233,Z1108,Z1108⟩,⟨(R u104 Z2061 104),Z5841,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3331,Z6572,Z3331,Z3331⟩⟩,⟨⟨Z473,(R (R Z4689 u63 63) u127 127),Z7518,Z473⟩,⟨Z1355,(R Z5376 u90 90),Z1355,Z1355⟩,⟨(R u76 Z2287 76),Z6052,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3548,(R Z6764 u77 77),Z3548,Z3548⟩⟩,⟨⟨(R Z699 u77 77),(R Z5012 u107 107),Z7778,(R Z699 u77 77)⟩,⟨Z1585,(R (R Z5502 u63 63) u127 127),Z1585,Z1585⟩,⟨(R Z2612 u116 116),Z6212,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3776,(R (R Z6881 u52 52) u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4206,Z7103,(R u1 Z40 1)⟩,⟨Z940,(R Z5155 u84 84),Z940,Z940⟩,⟨Z1833,(R Z5754 u107 107),Z1833,Z1833⟩,⟨(R u57 Z3020 57),Z6424,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4506,(R Z7325 u77 77),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R Z5279 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2145,Z5886,Z2145,Z2145⟩,⟨Z3385,Z6638,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z573 76),(R Z4907 u84 84),(R Z7578 u28 28),(R u76 Z573 76)⟩,⟨Z1379,(R Z5401 u90 90),Z1379,Z1379⟩,⟨(R Z2425 u63 63),Z6102,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3609,Z6794,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5035 u63 63) u109 109) u127 127),(R (R Z7817 u52 52) u116 116),(R u7 Z725 7)⟩,⟨Z1635,(R (R Z5550 u63 63) u127 127),Z1635,Z1635⟩,⟨Z2731,(R (R Z6254 u28 28) u77 77),Z2731,Z2731⟩,⟨Z3835,(R Z6920 u77 77),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4278 u90 90) u107 107),(R Z7176 u77 77),Z88⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5182 u63 63) u84 84) u127 127),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u38 Z1879 38),Z5781,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6472,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4587 u63 63) u127 127),(R (R (R Z7381 u52 52) u77 77) u116 116),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),Z5301,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2194,Z5978,Z2194,Z2194⟩,⟨Z3446,(R (R Z6695 u52 52) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z589 76),Z4935,Z7636,(R u76 Z589 76)⟩,⟨Z1459,Z5431,Z1459,Z1459⟩,⟨(R u104 Z2485 104),Z6134,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3658,(R (R Z6816 u52 52) u116 116),Z3658,Z3658⟩⟩,⟨⟨(R Z784 u12 12),(R Z5063 u84 84),(R (R Z7852 u52 52) u116 116),(R Z784 u12 12)⟩,⟨(R u65 Z1689 65),(R Z5582 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6302,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3876,Z6942,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4334 u107 107),Z7241,(R u76 Z182 76)⟩,⟨(R Z1075 u117 117),(R Z5206 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1990 7),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3206 126),(R Z6534 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4636 u109 109) u117 117),(R Z7491 u28 28),(R u1 Z398 1)⟩,⟨Z1235,(R (R Z5336 u90 90) u117 117),Z1235,Z1235⟩,⟨Z2250,Z6018,Z2250,Z2250⟩,⟨Z3503,Z6731,Z3503,Z3503⟩⟩,⟨⟨Z621,(R (R Z4965 u63 63) u127 127),(R (R Z7728 u52 52) u116 116),Z621⟩,⟨(R u126 Z1546 126),(R Z5475 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2541 121),Z6176,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3733,(R Z6845 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z811,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z811,Z811⟩,⟨Z1741,Z5632,Z1741,Z1741⟩,⟨(R u57 Z2942 57),(R (R Z6344 u52 52) u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4086 u107 107),(R Z6997 u28 28),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4115,(R (R Z7025 u52 52) u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R Z5096 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,(R (R Z5646 u63 63) u127 127),Z1758,Z1758⟩,⟨(R u57 Z2947 57),Z6356,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4350,(R Z7254 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z5215,Z1088,Z1088⟩,⟨(R u7 Z1997 7),(R Z5817 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3317,(R Z6544 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z427 65),Z4649,(R (R Z7499 u52 52) u116 116),(R u65 Z427 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2263,Z6028,Z2263,Z2263⟩,⟨Z3517,Z6741,Z3517,Z3517⟩⟩,⟨⟨Z654,(R (R Z4978 u63 63) u127 127),(R (R (R Z7746 u28 28) u52 52) u116 116),Z654⟩,⟨Z1556,(R (R Z5484 u109 109) u117 117),Z1556,Z1556⟩,⟨Z2567,Z6186,Z2567,Z2567⟩,⟨Z3741,Z6860,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4166 u84 84),Z7068,(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5131 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1791,Z5688,Z1791,Z1791⟩,⟨(R u121 Z2963 121),(R (R Z6394 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z297 u102 102),Z4450,(R (R Z7297 u28 28) u77 77),(R Z297 u102 102)⟩,⟨Z1121,(R Z5249 u107 107),Z1121,Z1121⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z5848 u117 117),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3353,Z6592,Z3353,Z3353⟩⟩,⟨⟨(R Z491 u90 90),(R Z4715 u117 117),(R (R Z7544 u52 52) u116 116),(R Z491 u90 90)⟩,⟨(R Z1364 u28 28),(R (R Z5383 u90 90) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2313,Z6068,Z2313,Z2313⟩,⟨Z3568,(R Z6770 u77 77),Z3568,Z3568⟩⟩,⟨⟨Z704,(R (R Z5020 u63 63) u127 127),(R (R Z7792 u52 52) u116 116),Z704⟩,⟨(R Z1602 u127 127),(R Z5513 u109 109),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2637 u52 52),(R (R Z6228 u52 52) u116 116),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3786,(R Z6891 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4247,(R Z7129 u28 28),(R u65 Z62 65)⟩,⟨Z958,(R (R Z5163 u84 84) u107 107),Z958,Z958⟩,⟨(R u104 Z1849 104),(R (R Z5764 u109 109) u117 117),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u57 Z3034 57),(R (R Z6442 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4554 u107 107),(R Z7349 u77 77),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R Z5287 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2162 u46 46),Z5950,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3413,Z6652,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z578 76),(R Z4915 u84 84),(R Z7590 u28 28),(R u76 Z578 76)⟩,⟨Z1389,(R (R Z5413 u90 90) u117 117),Z1389,Z1389⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6112,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3618,Z6800,Z3618,Z3618⟩⟩,⟨⟨(R u71 Z749 71),Z5045,Z7827,(R u71 Z749 71)⟩,⟨Z1644,(R Z5561 u109 109),Z1644,Z1644⟩,⟨Z2741,(R Z6272 u77 77),Z2741,Z2741⟩,⟨Z3859,(R Z6925 u77 77),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4288 u90 90),Z7193,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1044,Z1044⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R Z5790 u107 107) u109 109),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6488 u52 52) u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4604 u107 107),(R (R Z7409 u52 52) u116 116),(R u71 Z363 71)⟩,⟨(R Z1205 u56 56),(R (R Z5312 u63 63) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2206,(R Z5990 u28 28),Z2206,Z2206⟩,⟨Z3455,Z6708,Z3455,Z3455⟩⟩,⟨⟨(R u76 Z594 76),(R Z4946 u90 90),(R (R Z7665 u52 52) u116 116),(R u76 Z594 76)⟩,⟨Z1484,Z5452,Z1484,Z1484⟩,⟨(R Z2503 u128 128),Z6148,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3708,(R Z6829 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5069 u84 84) u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1700 65),Z5596,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2857 120),Z6314,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3898,Z6955,Z3898,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4120 u63 63) u127 127),Z7046,(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R Z5103 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1762,Z5665,Z1762,Z1762⟩,⟨(R u121 Z2951 121),(R Z6364 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4376,Z7262,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1097 u30 30),Z5220,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3321,(R Z6556 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z446,Z4668,Z7506,Z446⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5356 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2280,(R Z6038 u77 77),Z2280,Z2280⟩,⟨Z3524,(R Z6748 u77 77),Z3524,Z3524⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4990 u63 63) u127 127),(R (R (R Z7752 u28 28) u52 52) u116 116),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1577 u63 63),(R Z5490 u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2585,(R Z6196 u28 28),Z2585,Z2585⟩,⟨Z3759,Z6866,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4176 u84 84) u117 117),Z7073,(R u65 Z33 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5137 u63 63) u84 84) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1815 u107 107),(R Z5694 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6400,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z305 7),Z4474,(R Z7301 u77 77),(R u7 Z305 7)⟩,⟨Z1126,Z5270,Z1126,Z1126⟩,⟨(R u57 Z2089 57),(R (R Z5856 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3372,Z6602,Z3372,Z3372⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4729 u63 63) u127 127),(R (R Z7555 u52 52) u116 116),(R Z517 u12 12)⟩,⟨Z1370,(R (R Z5388 u90 90) u107 107),Z1370,Z1370⟩,⟨(R Z2320 u46 46),Z6086,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3574,(R (R (R Z6777 u52 52) u77 77) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5025 u107 107) u117 117),Z7799,(R u7 Z713 7)⟩,⟨Z1606,(R Z5523 u107 107),Z1606,Z1606⟩,⟨(R Z2662 u116 116),(R Z6238 u77 77),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3806,Z6897,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4256 u90 90),Z7148,(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1862 104),(R Z5770 u117 117),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6452,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4564,(R (R Z7358 u28 28) u77 77),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),Z5292,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2177,Z5962,Z2177,Z2177⟩,⟨Z3425,Z6664,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z582 76),(R Z4921 u90 90),Z7614,(R u76 Z582 76)⟩,⟨Z1393,(R Z5422 u107 107),Z1393,Z1393⟩,⟨Z2454,Z6120,Z2454,Z2454⟩,⟨Z3644,Z6806,Z3644,Z3644⟩⟩,⟨⟨Z768,(R (R Z5050 u63 63) u127 127),(R (R Z7832 u52 52) u116 116),Z768⟩,⟨(R Z1656 u128 128),(R Z5568 u117 117),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u62 Z2777 62),(R (R (R Z6286 u52 52) u77 77) u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3863,Z6933,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4299 u90 90) u117 117),Z7203,Z141⟩,⟨Z1051,(R Z5196 u90 90),Z1051,Z1051⟩,⟨(R u38 Z1931 38),(R Z5796 u107 107),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u62 Z3181 62),Z6508,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z4617 u63 63) u107 107) u127 127),(R (R Z7459 u52 52) u116 116),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u120 Z1212 120),(R (R Z5319 u90 90) u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2212,Z6000,Z2212,Z2212⟩,⟨Z3470,(R Z6715 u77 77),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z598 76),Z4952,(R Z7689 u28 28),(R u76 Z598 76)⟩,⟨(R Z1498 u77 77),Z5467,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u57 Z2518 57),(R (R Z6162 u52 52) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3715,Z6833,Z3715,Z3715⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5078 u84 84) u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1712,Z5615,Z1712,Z1712⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6324,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨(R Z4052 u84 84),Z6973,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4127 u84 84) u90 90),(R Z7055 u77 77),(R u65 Z21 65)⟩,⟨Z875,(R Z5113 u84 84),Z875,Z875⟩,⟨Z1770,(R (R Z5671 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u121 Z2955 121),Z6372,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u38 Z266 38),(R Z4392 u109 109),Z7275,(R u38 Z266 38)⟩,⟨Z1103,(R Z5227 u109 109),Z1103,Z1103⟩,⟨(R u71 Z2021 71),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3325,(R (R (R Z6564 u28 28) u52 52) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z462 u12 12),(R Z4679 u117 117),Z7513,(R Z462 u12 12)⟩,⟨Z1341,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1341,Z1341⟩,⟨(R u76 Z2284 76),Z6046,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3534,Z6757,Z3534,Z3534⟩⟩,⟨⟨Z692,(R Z4998 u117 117),(R (R (R Z7766 u28 28) u52 52) u116 116),Z692⟩,⟨Z1581,(R (R Z5498 u63 63) u127 127),Z1581,Z1581⟩,⟨(R Z2608 u116 116),Z6204,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3764,Z6878,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4191 u90 90),Z7078,(R u1 Z37 1)⟩,⟨Z924,(R Z5151 u84 84),Z924,Z924⟩,⟨Z1820,(R Z5703 u117 117),Z1820,Z1820⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6412 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4490,(R Z7309 u77 77),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R (R Z5276 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3378,Z6626,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z522 76),(R Z4904 u84 84),(R (R Z7566 u52 52) u116 116),(R u76 Z522 76)⟩,⟨Z1375,(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),Z1375,Z1375⟩,⟨(R (R Z2396 u102 102) u109 109),(R (R Z6096 u52 52) u116 116),(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3591,Z6787,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z720 7),(R Z5031 u109 109),Z7812,(R u7 Z720 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5542 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2722,(R Z6246 u77 77),Z2722,Z2722⟩,⟨Z3823,Z6909,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4267 u90 90),(R (R Z7168 u52 52) u116 116),(R u65 Z70 65)⟩,⟨Z973,(R (R (R Z5177 u63 63) u84 84) u127 127),Z973,Z973⟩,⟨(R u38 Z1874 38),Z5777,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6462,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4583,(R Z7366 u77 77),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R (R Z5297 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2186,Z5972,Z2186,Z2186⟩,⟨Z3441,Z6672,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z586 76),(R Z4929 u109 109),(R (R Z7628 u52 52) u116 116),(R u76 Z586 76)⟩,⟨(R u76 Z1439 76),(R Z5427 u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6128,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3651,Z6811,Z3651,Z3651⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5057 u84 84) u90 90),(R (R Z7842 u52 52) u116 116),(R Z780 u12 12)⟩,⟨(R u1 Z1663 1),(R (R Z5576 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2790 62),Z6296,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3873,Z6938,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R Z7225 u52 52) u116 116),Z164⟩,⟨(R Z1072 u117 117),(R Z5201 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R u38 Z1949 38) u46 46),(R Z5802 u107 107),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u126 Z3199 126),(R (R Z6526 u52 52) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z387,(R Z4630 u109 109),(R (R Z7488 u52 52) u116 116),Z387⟩,⟨(R u120 Z1224 120),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2245,Z6008,Z2245,Z2245⟩,⟨Z3498,Z6725,Z3498,Z3498⟩⟩,⟨⟨Z615,Z4961,(R (R Z7703 u52 52) u116 116),Z615⟩,⟨(R u126 Z1536 126),(R (R Z5472 u63 63) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2525 57),(R Z6170 u77 77),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3725,(R Z6841 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R u76 Z801 76),(R (R Z5082 u84 84) u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1726,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1726,Z1726⟩,⟨(R u57 Z2939 57),Z6338,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4068,Z6983,Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4150 u84 84),(R Z7060 u77 77),(R u65 Z25 65)⟩,⟨Z884,(R (R (R Z5126 u63 63) u84 84) u127 127),Z884,Z884⟩,⟨Z1782,(R Z5678 u107 107),Z1782,Z1782⟩,⟨(R u121 Z2959 121),Z6380,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z290,Z4416,(R (R Z7290 u52 52) u116 116),Z290⟩,⟨Z1113,(R (R Z5234 u63 63) u127 127),Z1113,Z1113⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z5842 u63 63) u127 127),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3333,Z6576,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4690 u63 63) u127 127),(R (R Z7520 u52 52) u116 116),(R u76 Z477 76)⟩,⟨Z1358,(R (R Z5378 u90 90) u117 117),Z1358,Z1358⟩,⟨(R u76 Z2288 76),Z6056,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3550,(R Z6765 u77 77),Z3550,Z3550⟩⟩,⟨⟨(R Z700 u77 77),Z5015,Z7779,(R Z700 u77 77)⟩,⟨Z1590,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1590,Z1590⟩,⟨Z2613,Z6218,Z2613,Z2613⟩,⟨Z3778,(R (R Z6883 u52 52) u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4208,(R (R Z7105 u52 52) u116 116),(R u1 Z41 1)⟩,⟨Z941,(R (R (R Z5156 u63 63) u84 84) u127 127),Z941,Z941⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5755 u107 107),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u57 Z3021 57),Z6428,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4508,(R Z7332 u77 77),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R (R Z5281 u107 107) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,Z5902,Z2151,Z2151⟩,⟨Z3386,Z6642,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z574 76),(R Z4909 u84 84),Z7581,(R u76 Z574 76)⟩,⟨Z1381,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1381,Z1381⟩,⟨(R Z2426 u63 63),Z6104,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3610,Z6795,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z736 71),Z5036,Z7819,(R u71 Z736 71)⟩,⟨Z1637,(R (R Z5551 u107 107) u109 109),Z1637,Z1637⟩,⟨Z2732,(R (R Z6256 u28 28) u77 77),Z2732,Z2732⟩,⟨Z3837,(R Z6921 u77 77),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4279 u90 90) u107 107),(R Z7179 u77 77),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5183 u84 84) u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1885,(R (R Z5782 u63 63) u127 127),Z1885,Z1885⟩,⟨(R (R Z3119 u116 116) u128 128),Z6478,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4590 u107 107) u109 109),(R (R (R Z7393 u52 52) u77 77) u116 116),(R u7 Z340 7)⟩,⟨Z1177,(R (R Z5302 u63 63) u127 127),Z1177,Z1177⟩,⟨Z2196,Z5980,Z2196,Z2196⟩,⟨Z3447,(R (R Z6696 u52 52) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4936 u63 63) u127 127),Z7639,(R u76 Z590 76)⟩,⟨Z1461,(R (R Z5442 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u104 Z2489 104),Z6136,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3663,Z6818,Z3663,Z3663⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5064 u84 84) u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1692 65),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2816 126),Z6304,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3877,Z6946,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4340 u109 109),Z7244,(R u76 Z185 76)⟩,⟨Z1076,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R Z5809 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3207 126),(R Z6536 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4644 u109 109),Z7492,(R u1 Z405 1)⟩,⟨(R u57 Z1239 57),(R Z5338 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2253,Z6020,Z2253,Z2253⟩,⟨Z3505,(R Z6732 u77 77),Z3505,Z3505⟩⟩,⟨⟨Z623,(R Z4970 u107 107),(R (R Z7732 u52 52) u116 116),Z623⟩,⟨(R Z1547 u90 90),(R (R Z5477 u107 107) u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2542 121),Z6178,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3735,(R (R (R Z6846 u28 28) u52 52) u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z814 1),(R Z5088 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,Z5633,Z1746,Z1746⟩,⟨(R u57 Z2943 57),Z6348,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4092 u109 109),(R (R (R Z6999 u28 28) u52 52) u116 116),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34453 ok34453)
