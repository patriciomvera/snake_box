import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s35901 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490133) (lf 1071978764487688286) (lf 57349)) (node (lf 106113677910173) (lf 7379562406379015110684) (lf 106113677910173) (lf 106113677910173)) (node (lf 8412670170696942895236) (lf 8486403099391829803072) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805189808295) (lf 792710507210866700) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 109960827576452) (lf 774704900767711243) (lf 109960827576452) (lf 109960827576452)) (node (lf 1417261) (lf 16643981366) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 1117019159478976588) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007715) (lf 7969876226739257507860) (lf 1007715) (lf 1007715))) (node (node (lf 11879587985) (lf 109960223064118) (lf 11879587985) (lf 11879587985)) (node (lf 12953460909) (lf 1116987273641377836) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834406084) (lf 134705074077790) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14093884496544365527102) (lf 8191120065332397817882) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10537361555) (lf 1035944471588290644) (lf 10537361555) (lf 10537361555)) (node (lf 140200686117051) (lf 109956934729782) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810645) (lf 7674737322161552801800) (lf 1810645) (lf 1810645)) (node (lf 3326251) (lf 7969849215037097885734) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1138823) (lf 3457381) (lf 1138823) (lf 1138823)) (node (lf 12013838499) (lf 954848888547278876) (lf 12013838499) (lf 12013838499)) (node (lf 1035937878814244998) (lf 1026926274868330560) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030211084331) (lf 8781650055176219508748) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 81000834017446539126980612) (lf 85769020735499) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 125357211287616) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989323) (lf 9372062998708729348180) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 7969714098252183502870) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 864793392096739386) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 900814489246040108) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 6272523563778688778248) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 909828290536620064) (lf 3318163) (lf 3318163))) (node (node (lf 10478164982626875768844) (lf 1117018061242564708) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 175926222913568) (lf 1117009263874179126) (lf 175926222913568) (lf 175926222913568)) (node (lf 6376071249) (lf 7010429357724455305228) (lf 6376071249) (lf 6376071249)) (node (lf 3506485) (lf 972878686393663536) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1409392645) (lf 3342703) (lf 1409392645) (lf 1409392645)) (node (lf 125355869642914) (lf 1116978477548617756) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120437257) (lf 1117002666804346952) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941733) (lf 7453178241490100633620) (lf 1941733) (lf 1941733))) (node (node (lf 1187975) (lf 1106006) (lf 1187975) (lf 1187975)) (node (lf 1433647) (lf 15435874380) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 134702523547656) (lf 5436448841) (lf 5436448841)) (node (lf 17114800375) (lf 891813891356016662) (lf 17114800375) (lf 17114800375))) (node (node (lf 954848892909928580) (lf 1144016568389681163) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105016045559979) (lf 9150539918246993887276) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120901705) (lf 8191029983444245594120) (lf 8120901705) (lf 8120901705)) (node (lf 3162383) (lf 936836690403262496) (lf 3162383) (lf 3162383))) (node (node (lf 8117414157133615939724) (lf 116558702215196) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5033730115) (lf 7379562422871689527354) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 6272586616372495335436) (lf 15369789603) (lf 15369789603)) (node (lf 3375425) (lf 999907981276201030) (lf 3375425) (lf 3375425)))) (node (node (node (lf 188423) (lf 3391869) (lf 188423) (lf 188423)) (node (lf 1035923583015338118) (lf 116559775957036) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455598217) (lf 1117002666804592712) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773452495) (lf 7453223277486374420500) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214731789) (lf 94567060308012) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 15301689444) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 747680009770287126) (lf 1744981) (lf 1744981)) (node (lf 1007725) (lf 8191291199919214952470) (lf 1007725) (lf 1007725))) (node (node (lf 5972959255) (lf 1144024265575612488) (lf 5972959255) (lf 5972959255)) (node (lf 12684992669) (lf 954865381221548086) (lf 12684992669) (lf 12684992669)) (node (lf 14967005387) (lf 828753600028393480) (lf 14967005387) (lf 14967005387)) (node (lf 3293467) (lf 101166076461092) (lf 3293467) (lf 3293467))) (node (node (lf 12819112095) (lf 9371720694350722990108) (lf 12819112095) (lf 12819112095)) (node (lf 55530505183301) (lf 1116994970222952506) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074083391570215076) (lf 720652913172807692) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162443) (lf 8191291221909447508030) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548869) (lf 3424599) (lf 548869) (lf 548869)) (node (lf 105563922088092) (lf 8486367050803601473564) (lf 105563922088092) (lf 105563922088092)) (node (lf 56630687899719) (lf 954868679756578880) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108012517094375590) (lf 936849886958714892) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 352267) (lf 837755296490422283) (lf 352267) (lf 352267)) (node (lf 59926403964965) (lf 12482871354) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132458639373) (lf 1144050653250650188) (lf 51132458639373) (lf 51132458639373)) (node (lf 811059) (lf 8191246162823429537812) (lf 811059) (lf 811059))) (node (node (lf 1204243) (lf 116553870131211) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 8486340038001930223660) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 1103496271069052996) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140203773386943) (lf 6272631663363885400096) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12550660251) (lf 1117009263874179083) (lf 12550660251) (lf 12550660251)) (node (lf 140200551866527) (lf 1117002666804314166) (lf 140200551866527) (lf 140200551866527)) (node (lf 6376054863) (lf 7969930263337716285448) (lf 6376054863) (lf 6376054863)) (node (lf 3457325) (lf 792726999885283370) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3228009) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 85769021128732) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 1026926275271098432) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288176133265261609034) (lf 6272568606372032331796) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 774698310208405636) (lf 1144000076319801372) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915728511141) (lf 139650862661696) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449862223) (lf 1117019159478976598) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 828752501456273430) (lf 2007253) (lf 2007253))) (node (node (lf 172051) (lf 102259682131979) (lf 172051) (lf 172051)) (node (lf 1573049) (lf 9150485875051465343020) (lf 1573049) (lf 1573049)) (node (lf 5973401685) (lf 5682263782215928414216) (lf 5973401685) (lf 5973401685)) (node (lf 3383707) (lf 101165808025632) (lf 3383707) (lf 3383707))) (node (node (lf 103914386186389) (lf 136348502524010) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691323553) (lf 7114244150) (lf 106115691323553) (lf 106115691323553)) (node (lf 5973352481) (lf 7674512144379207122956) (lf 5973352481) (lf 5973352481)) (node (lf 3424567) (lf 891817192172601406) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3506547) (lf 9463472261) (lf 9463472261)) (node (lf 125355869642884) (lf 9150611967044938924060) (lf 125355869642884) (lf 125355869642884)) (node (lf 57730333810761) (lf 9150539933640156676168) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826438324327) (lf 6272613642368306118676) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302667) (lf 15436177510) (lf 1302667) (lf 1302667)) (node (lf 7449485359) (lf 14227783764) (lf 7449485359) (lf 7449485359)) (node (lf 114912791167120) (lf 134699302060040) (lf 114912791167120) (lf 114912791167120)) (node (lf 2039929) (lf 101165136936982) (lf 2039929) (lf 2039929))) (node (node (lf 3691241495) (lf 105558217064455) (lf 3691241495) (lf 3691241495)) (node (lf 105015911211163) (lf 1116987273641639980) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762026697) (lf 7231844327605877866504) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293455) (lf 828755800930730020) (lf 3293455) (lf 3293455))) (node (node (lf 2214846491) (lf 10469851164) (lf 2214846491) (lf 2214846491)) (node (lf 13356277955) (lf 864793390150582330) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 7453178237092054122508) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 972888582535184458) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1237127) (lf 3506557) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 11543593004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936859236700815496) (lf 1026937269984591948) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960177) (lf 6494019607249497178132) (lf 16040960177) (lf 16040960177))) (node (node (lf 3288473609) (lf 1026915282369413164) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 136354877866086) (lf 16040583343) (lf 16040583343)) (node (lf 51133264076821) (lf 1103475377529241626) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007277) (lf 6125039693076896153626) (lf 2007277) (lf 2007277))) (node (node (lf 5972860937) (lf 125351037075467) (lf 5972860937) (lf 5972860937)) (node (lf 69823350956091) (lf 1116994970222805046) (lf 69823350956091) (lf 69823350956091)) (node (lf 122060556353738) (lf 7969786148149640167432) (lf 122060556353738) (lf 122060556353738)) (node (lf 3522845) (lf 828755801064947750) (lf 3522845) (lf 3522845))) (node (node (lf 14966579355) (lf 85767007682588) (lf 14966579355) (lf 14966579355)) (node (lf 97926681115941660810297348) (lf 1116994970223034426) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029942616135) (lf 738667311682322444) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391821) (lf 7969885260326791331908) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286739) (lf 3375457) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 900805692481929244) (lf 1335331) (lf 1335331)) (node (lf 98531217821732469624815622) (lf 1116998268757835840) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498697) (lf 8781505939988143390732) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1400971) (lf 954848891969896476) (lf 1400971) (lf 1400971)) (node (lf 59926403915789) (lf 126456320278586) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939107644646129676) (lf 8486529211176512684116) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2007267) (lf 8191327227616722354196) (lf 2007267) (lf 2007267))) (node (node (lf 5570256915) (lf 9328836662) (lf 5570256915) (lf 5570256915)) (node (lf 12550824099) (lf 864785691555921964) (lf 12550824099) (lf 12550824099)) (node (lf 52232641470535) (lf 972886379418288198) (lf 52232641470535) (lf 52232641470535)) (node (lf 140203706269886) (lf 828753601639006240) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 18143888236565) (lf 126452897726550) (lf 18143888236565) (lf 18143888236565)) (node (lf 9371810785588751483038) (lf 126450682921014) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 8523603999) (lf 5534689831825006821388) (lf 8523603999) (lf 8523603999)) (node (lf 3211569) (lf 101166479114282) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597587) (lf 3391851) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 8412670146501176623132) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 9371981922920320254016) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288176132714901618730) (lf 7969669061156398088212) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 385041) (lf 1105974) (lf 385041) (lf 385041)) (node (lf 103915460010125) (lf 125357748158536) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730831) (lf 9150621013826612281444) (lf 16040730831) (lf 16040730831)) (node (lf 8121147479) (lf 828753600967917590) (lf 8121147479) (lf 8121147479))) (node (node (lf 696341) (lf 102263641784378) (lf 696341) (lf 696341)) (node (lf 16644571321) (lf 1035922479140929580) (lf 16644571321) (lf 16644571321)) (node (lf 66526426882121) (lf 7674512142180183867400) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293449) (lf 8191210140623480274976) (lf 3293449) (lf 3293449))) (node (node (lf 103914654638229) (lf 1144050653854679160) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115288670369) (lf 125351439925302) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585318751787155488) (lf 8781316788803793485836) (lf 1585318751787155488) (lf 1585318751787155488)) (node (lf 3440955) (lf 104465953521726) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 1116978477548781596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99135754527527676485877828) (lf 109958277021768) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13503584176538449985582) (lf 7305631310497920057364) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1433735) (lf 16643981323) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 136353669906516) (lf 4228243495) (lf 4228243495)) (node (lf 5704933395) (lf 720652914447876108) (lf 5704933395) (lf 5704933395)) (node (lf 206716307046488) (lf 7674728322658879438870) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 86871553228934) (lf 1116998268757737479) (lf 86871553228934) (lf 86871553228934)) (node (lf 855787295844155546) (lf 9371972904725949218860) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 136354006204616) (lf 720650714149552136) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293463) (lf 828759099465662500) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 7379472334386467536924) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 900822185827434554) (lf 13624729795) (lf 13624729795)) (node (lf 13134568226422340206660) (lf 6125039685380314759180) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3227973) (lf 999917876880851032) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4899020805) (lf 3408255) (lf 4899020805) (lf 4899020805)) (node (lf 102816082665643) (lf 12885426230) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 1144030862041055308) (lf 1663051) (lf 1663051)) (node (lf 15973843120) (lf 855785094202769428) (lf 15973843120) (lf 15973843120))) (node (node (lf 5436219409) (lf 1116987273641295883) (lf 5436219409) (lf 5436219409)) (node (lf 1369121227842879504) (lf 139654620758136) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12544200349672429731860) (lf 134702523777060) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1941693) (lf 7305631313796454940698) (lf 1941693) (lf 1941693))) (node (node (lf 1269787) (lf 136347495530507) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 105558888153142) (lf 69823216705591) (lf 69823216705591)) (node (lf 122059885199514) (lf 936849886690279432) (lf 122059885199514) (lf 122059885199514)) (node (lf 3227943) (lf 882806693175001126) (lf 3227943) (lf 3227943))) (node (node (lf 1318945) (lf 1035913683047727132) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 9150620990736868098106) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 8191102043237306908684) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539277) (lf 7969930297422576746566) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 3422871587) (lf 8486403079600620503068) (lf 3422871587) (lf 3422871587)) (node (lf 127007486189767) (lf 8486457142587358347328) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621353597059760200) (lf 8191264172823892541452) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 42333143932933) (lf 85767678558219) (lf 42333143932933) (lf 42333143932933)) (node (lf 11068532859376786243596) (lf 109964048269376) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436465223) (lf 1035944469642133588) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 6493974572352735019030) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 136348502523958) (lf 14161191059) (lf 14161191059)) (node (lf 20669939748) (lf 8486367059599694495788) (lf 20669939748) (lf 20669939748)) (node (lf 103367511432038939215151174) (lf 5460866824533992112136) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3219847) (lf 828759099197227040) (lf 3219847) (lf 3219847))) (node (node (lf 85837127537679366701088780) (lf 139647037456470) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35738356162593) (lf 116554004594742) (lf 35738356162593) (lf 35738356162593)) (node (lf 17114587295) (lf 6124985642184786214924) (lf 17114587295) (lf 17114587295)) (node (lf 3375413) (lf 7674755355251759988778) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3162479) (lf 872488965) (lf 872488965)) (node (lf 10773348923200854310916) (lf 9371900838335818137628) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166964745) (lf 954873077803089992) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742765) (lf 6272586620770541846548) (lf 7315742765) (lf 7315742765))) (node (node (lf 647199) (lf 12885426187) (lf 647199) (lf 647199)) (node (lf 8707655931444491223180) (lf 139651399532616) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972615) (lf 9372063007504822370404) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 7969759134248457289750) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108525670533) (lf 102263641948218) (lf 117108525670533) (lf 117108525670533)) (node (lf 11585104751532957909034) (lf 954857684774584364) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 8120901717) (lf 828744803935240200) (lf 8120901717) (lf 8120901717)) (node (lf 3244301) (lf 7674737335355692335136) (lf 3244301) (lf 3244301))) (node (node (lf 121506572181645) (lf 102265050841116) (lf 121506572181645) (lf 121506572181645)) (node (lf 869299194036617376) (lf 1144040757645852726) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7181475939) (lf 6493929530858903093260) (lf 7181475939) (lf 7181475939)) (node (lf 3244351) (lf 972885284000301124) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (node (lf 95668720124038) (lf 102266124582956) (lf 95668720124038) (lf 95668720124038)) (node (lf 119311039013063) (lf 1026930673317609544) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040911055) (lf 720657311219318804) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695919) (lf 17046790270) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 868438) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 738671711003901972) (lf 14295916739) (lf 14295916739)) (node (lf 136905573990584) (lf 7969885235038023893014) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 2214780949) (lf 1144019866924613643) (lf 2214780949) (lf 2214780949)) (node (lf 12685107373) (lf 1144008871808679980) (lf 12685107373) (lf 12685107373)) (node (lf 14967087307) (lf 7231862342004387381256) (lf 14967087307) (lf 14967087307)) (node (lf 3162395) (lf 891813892295540772) (lf 3162395) (lf 3162395))) (node (node (lf 6375596055) (lf 8412490002516081475612) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 9371846811632964010042) (lf 15235375299) (lf 15235375299)) (node (lf 130307497435301) (lf 7231844329804901122060) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260743) (lf 7453367415764194721854) (lf 3260743) (lf 3260743)))) (node (node (node (lf 900799099506311300) (lf 9060139019) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 783720904639398026) (lf 704566) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 113263322349706) (lf 1035953265466703948) (lf 113263322349706) (lf 113263322349706)) (node (lf 1007735) (lf 972878684514615316) (lf 1007735) (lf 1007735))) (node (node (lf 14026940557) (lf 102258474139659) (lf 14026940557) (lf 14026940557)) (node (lf 106114751783085) (lf 954857684640120876) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311307530437) (lf 134703329247300) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826438225983) (lf 7010528444612839030810) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 87421711769747) (lf 116557292945492) (lf 87421711769747) (lf 87421711769747)) (node (lf 96114251527134608856825886) (lf 1116998268757737526) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 761885) (lf 7305793433487435923464) (lf 761885) (lf 761885)) (node (lf 3162411) (lf 972878685722574886) (lf 3162411) (lf 3162411))) (node (node (lf 2214830097) (lf 7084387479601361141788) (lf 2214830097) (lf 2214830097)) (node (lf 125908377182341) (lf 900825483691229248) (lf 125908377182341) (lf 125908377182341)) (node (lf 127008828350631) (lf 7453250294686092181516) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342673) (lf 999907975907491910) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 90117) (lf 3539285) (lf 90117) (lf 90117)) (node (lf 106113677893777) (lf 7822284264148849655836) (lf 106113677893777) (lf 106113677893777)) (node (lf 1026937276495052932) (lf 900825485704495168) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1108016365720846534) (lf 855785093665898508) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1138699) (lf 85770967105564) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 17046683702) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132727140421) (lf 1144040757645852748) (lf 51132727140421) (lf 51132727140421)) (node (lf 1007699) (lf 882786897804951572) (lf 1007699) (lf 1007699))) (node (node (lf 14027071633) (lf 9060319286) (lf 14027071633) (lf 14027071633)) (node (lf 11879686289) (lf 1144008871808253996) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406036) (lf 16443179112) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204310388959) (lf 7969786158045244817434) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12550643867) (lf 116555346771979) (lf 12550643867) (lf 12550643867)) (node (lf 140200686117039) (lf 1026930672914726966) (lf 140200686117039) (lf 140200686117039)) (node (lf 1810589) (lf 7969885227341442498568) (lf 1810589) (lf 1810589)) (node (lf 3375405) (lf 8191246172719034187814) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204359) (lf 3506533) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 85767678951452) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177416278150) (lf 105560230510656) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 59930564976683) (lf 5682272796012252938260) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 86321394720901) (lf 1116978478555529244) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915460059301) (lf 126456722931776) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731147) (lf 1035953265466703958) (lf 7449731147) (lf 7449731147)) (node (lf 1108019663920054450) (lf 720658410730946582) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161240211) (lf 864793387331960843) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 8412616112101741101100) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973401685) (lf 6493884492663606050824) (lf 5973401685) (lf 5973401685)) (node (lf 3449251) (lf 936849888300892192) (lf 3449251) (lf 3449251))) (node (node (lf 88521223397525) (lf 1144039658738401380) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691421873) (lf 1144030862041055286) (lf 106115691421873) (lf 106115691421873)) (node (lf 6376071201) (lf 7231790286609372577804) (lf 6376071201) (lf 6376071201)) (node (lf 3522869) (lf 101166881767472) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 1026915284114751620) (lf 1144000075715493916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745221) (lf 954873077937373256) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941677) (lf 7969687075554907602964) (lf 1941677) (lf 1941677))) (node (node (lf 1302673) (lf 15301640203) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 868428) (lf 3288719403) (lf 3288719403)) (node (lf 12396576851988690042896) (lf 1103489669972656136) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130791) (lf 936849887629803542) (lf 16712130791) (lf 16712130791))) (node (node (lf 116558702747780) (lf 900825487650652224) (lf 116558702747780) (lf 116558702747780)) (node (lf 103916399583387) (lf 9371900847131911159852) (lf 103916399583387) (lf 103916399583387)) (node (lf 729161) (lf 675614717875765256) (lf 729161) (lf 729161)) (node (lf 3211535) (lf 8191327234213792120864) (lf 3211535) (lf 3211535))) (node (node (lf 8117414155484147122316) (lf 10469687324) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5570601027) (lf 7822284280641524072506) (lf 5570601027) (lf 5570601027)) (node (lf 15504007363) (lf 7010456379322219577356) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 108864000032838) (lf 3408193) (lf 3408193)))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 11543429164) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 1144024264971468872) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203773452463) (lf 7674584206371291693076) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288473613) (lf 94563100622859) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 136354743648356) (lf 16040452267) (lf 16040452267)) (node (lf 48933972369429) (lf 134702523662358) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007709) (lf 936831192845123606) (lf 1007709) (lf 1007709))) (node (node (lf 5972877321) (lf 116557561364556) (lf 5972877321) (lf 5972877321)) (node (lf 864795044787617948) (lf 102260353220662) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 14967005339) (lf 7674593206973476683784) (lf 14967005339) (lf 14967005339)) (node (lf 3391773) (lf 1071957877390688292) (lf 3391773) (lf 3391773))) (node (node (lf 14966595743) (lf 837755296490635292) (lf 14966595743) (lf 14966595743)) (node (lf 55531042054213) (lf 9150539925943575281722) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099008066820014244) (lf 6272631652368769122316) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195211) (lf 8191327250706466537534) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155659) (lf 3490135) (lf 155659) (lf 155659)) (node (lf 864779649745649808) (lf 864776897476165660) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 56630687883331) (lf 105558888251456) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108016365720617126) (lf 101164465848332) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 614411) (lf 85770967285788) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 116560715481146) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 1026937269984608340) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 679987) (lf 891794097059708948) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 116557561364534) (lf 1543675923) (lf 1543675923)) (node (lf 450611) (lf 837764095804915756) (lf 450611) (lf 450611)) (node (lf 52232775721031) (lf 1103500669115629636) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204243271902) (lf 7231862355198526914592) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 12550627475) (lf 1117009265149542484) (lf 12550627475) (lf 12550627475)) (node (lf 864796144299262110) (lf 1144024264971190326) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 8523604055) (lf 936823496263729160) (lf 8523604055) (lf 8523604055)) (node (lf 3506477) (lf 855785095679164458) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335435) (lf 3309929) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 1116978477548535836) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 9150611986836148224064) (lf 48933166964805) (lf 48933166964805)) (node (lf 109412288176133265261609002) (lf 828744804740546580) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 774704907479523466) (lf 1144000075715018763) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 97318390243469) (lf 13422395464) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 136347495776342) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 7231862349700968775702) (lf 2023543) (lf 2023543))) (node (node (lf 237589) (lf 102263910137914) (lf 237589) (lf 237589)) (node (lf 16644571321) (lf 9371846803936382615596) (lf 16644571321) (lf 16644571321)) (node (lf 5973401673) (lf 5903624711100845686792) (lf 5973401673) (lf 5973401673)) (node (lf 3178761) (lf 7453340377673756033056) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186381) (lf 136347495776267) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557171377) (lf 136347495612470) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585318752055656528) (lf 7969660049559096819724) (lf 1585318752055656528) (lf 1585318752055656528)) (node (lf 3522871) (lf 909831590682116158) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 9371972895929856196636) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 9371900862525073948744) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438324303) (lf 828750302298767380) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433739) (lf 1138794) (lf 1433739) (lf 1433739)) (node (lf 3154468903) (lf 125358553464916) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 1103463281961631756) (lf 1728595) (lf 1728595)) (node (lf 1693419988264484952) (lf 1071957876451164182) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5838921751) (lf 105562445021248) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 8486529189186280128556) (lf 102816351084699) (lf 102816351084699)) (node (lf 136354006204616) (lf 7305631303900850290696) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326223) (lf 7674611236765148987428) (lf 3326223) (lf 3326223))) (node (node (lf 2214846487) (lf 136349911810076) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 9150449853951027707962) (lf 13624713411) (lf 13624713411)) (node (lf 59930430971973) (lf 693631315408535564) (lf 59930430971973) (lf 59930430971973)) (node (lf 3547567) (lf 111063023288394) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3539325) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 136350985551916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 972888033719779464) (lf 1035944469373550668) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040730801) (lf 7674611227969055965204) (lf 16040730801) (lf 16040730801))) (node (node (lf 5435957257) (lf 1035922479140667399) (lf 5435957257) (lf 5435957257)) (node (lf 8781505959783715651750) (lf 139653412798566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972254741) (lf 1103492969715548186) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007261) (lf 6272613645666841002010) (lf 2007261) (lf 2007261))) (node (node (lf 5972959241) (lf 125353654517836) (lf 5972959241) (lf 5972959241)) (node (lf 69823350956087) (lf 900825483422728246) (lf 69823350956087) (lf 69823350956087)) (node (lf 122060556353690) (lf 855785093397463048) (lf 122060556353690) (lf 122060556353690)) (node (lf 3227941) (lf 828759099599880230) (lf 3227941) (lf 3227941))) (node (node (lf 12819095703) (lf 954848888547098652) (lf 12819095703) (lf 12819095703)) (node (lf 97926681115943860034904068) (lf 1144016568389910586) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029942616103) (lf 6272640659568023879692) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440973) (lf 891820485338775620) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548899) (lf 3408225) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 7822320292945868685340) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768226848774) (lf 1144019866924712000) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755017) (lf 8191246158425383026700) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1663115) (lf 954848888546885643) (lf 1663115) (lf 1663115)) (node (lf 11068532859376786292772) (lf 12483117114) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100344827939109294114897932) (lf 1026937270387376212) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007251) (lf 7969687076654419230742) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 125351036895243) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 7822284272944942678060) (lf 12550824083) (lf 12550824083)) (node (lf 52232641470487) (lf 972891876976427088) (lf 52232641470487) (lf 52232641470487)) (node (lf 3162371) (lf 7305658338692754096160) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236557) (lf 7114244107) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019871287591070) (lf 7114162230) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69825364418639) (lf 5682263784414951669772) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244337) (lf 7305766430581369323562) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597603) (lf 3441003) (lf 1597603) (lf 1597603)) (node (lf 6778298403) (lf 8486457122796149047324) (lf 6778298403) (lf 6778298403)) (node (lf 57729796874311) (lf 1116998268758081600) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941613) (lf 8191029990041315360788) (lf 1941613) (lf 1941613))) (node (node (lf 647185) (lf 442379) (lf 647185) (lf 647185)) (node (lf 130303739076749) (lf 126457259802696) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 9371981942711529554020) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 7305658333195195957270) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946329093) (lf 102260353220619) (lf 1946329093) (lf 1946329093)) (node (lf 16644571321) (lf 94565114150956) (lf 16644571321) (lf 16644571321)) (node (lf 5973401673) (lf 7969660047360073564168) (lf 5973401673) (lf 5973401673)) (node (lf 3326217) (lf 7305793446681575456800) (lf 3326217) (lf 3326217))) (node (node (lf 121506840682645) (lf 1144050653250650123) (lf 121506840682645) (lf 121506840682645)) (node (lf 869299194305118384) (lf 1117018059967332406) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1585317652275527712) (lf 5903633720499123699724) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3473723) (lf 1071961177267748926) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 1144000075715657756) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455614661) (lf 1117002666804428872) (lf 114912455614661) (lf 114912455614661)) (node (lf 13503584176538181550126) (lf 7453205263087864905748) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695879) (lf 16644137080) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 139652204838996) (lf 7449468967) (lf 7449468967)) (node (lf 5839151171) (lf 134702523580428) (lf 5839151171) (lf 5839151171)) (node (lf 136905775325369) (lf 7969876227838769135638) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 86871553228934) (lf 1116998269764829248) (lf 86871553228934) (lf 86871553228934)) (node (lf 846779546229620890) (lf 9150620983040286703660) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16644776136) (lf 6272631650169745866760) (lf 16644776136) (lf 16644776136)) (node (lf 3408153) (lf 792723701350400036) (lf 3408153) (lf 3408153))) (node (node (lf 4228112411) (lf 774704902915325980) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 8412616119798322495546) (lf 14161600707) (lf 14161600707)) (node (lf 13134568226422340206628) (lf 6272613637970259607564) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3162439) (lf 118759604682840) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4899086345) (lf 3441023) (lf 4899086345) (lf 4899086345)) (node (lf 102815948431523) (lf 13422362678) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175202411205714526218) (lf 125351037157452) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130857723101360) (lf 882806691967041556) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 9731940489) (lf 1116987274916986924) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 864785690750533676) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544182333624451366932) (lf 101166076616740) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1810621) (lf 6272631660065350516762) (lf 1810621) (lf 1810621))) (node (node (lf 85231410240267290920763402) (lf 136348770959436) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705567) (lf 1026926274868150326) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810525) (lf 972878683709308936) (lf 1810525) (lf 1810525)) (node (lf 3260711) (lf 891813892429758502) (lf 3260711) (lf 3260711))) (node (node (lf 2214846493) (lf 85769020948508) (lf 2214846493) (lf 2214846493)) (node (lf 125908377215173) (lf 1116994970223198266) (lf 125908377215173) (lf 125908377215173)) (node (lf 108203214782563847118798918) (lf 828755799320117260) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178833) (lf 936857581124190278) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 1204357) (lf 1204357)) (node (lf 6644097059) (lf 900805694495195164) (lf 6644097059) (lf 6644097059)) (node (lf 127007486173379) (lf 954868681233039424) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282196222757368004680) (lf 909804097522712588) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 42334217805837) (lf 1026906483658555403) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 12885524544) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 9150621005030519259220) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 828750302432985110) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 136348770959414) (lf 10403111059) (lf 10403111059)) (node (lf 20669939732) (lf 864785693569187884) (lf 20669939732) (lf 20669939732)) (node (lf 103367511432038939215151126) (lf 5682227753418909384712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227907) (lf 855785095008075808) (lf 3227907) (lf 3227907))) (node (node (lf 10478164982626875818004) (lf 139646433148939) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 175926223028272) (lf 1026937269984591926) (lf 175926223028272) (lf 175926223028272)) (node (lf 139652943691934) (lf 6272559594774731063308) (lf 139652943691934) (lf 139652943691934)) (node (lf 3391797) (lf 909820590197129258) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3244399) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 1026906483659030556) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259986953) (lf 109956934762568) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693645) (lf 7010456383720266088468) (lf 7315693645) (lf 7315693645))) (node (node (lf 647215) (lf 13422878792) (lf 647215) (lf 647215)) (node (lf 8707709976289488486540) (lf 14227767372) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714439) (lf 1117019159479009382) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 7969786155846221561878) (lf 7986798679) (lf 7986798679))) (node (node (lf 85771907383428) (lf 102261695397899) (lf 85771907383428) (lf 85771907383428)) (node (lf 11585104751532957909018) (lf 8412670155297269645356) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 729173) (lf 7305586267904576503816) (lf 729173) (lf 729173)) (node (lf 3260685) (lf 7969885240535582031904) (lf 3260685) (lf 3260685))) (node (node (lf 6936696433977169445004) (lf 105563585773596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 869298094524989600) (lf 136347495776310) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7181492323) (lf 7969669056758351577100) (lf 7181492323) (lf 7181492323)) (node (lf 3277119) (lf 107764488405060) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583015338118) (lf 105564659515436) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455614601) (lf 9150611991234194735176) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911023) (lf 8781370836397368541204) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842271574581133446) (lf 94561624227851) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 16643981398) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 134702523645972) (lf 14295916691) (lf 14295916691)) (node (lf 1040507) (lf 891795196571336726) (lf 1040507) (lf 1040507))) (node (node (lf 1543675913) (lf 954873081225707592) (lf 1543675913) (lf 1543675913)) (node (lf 12685107357) (lf 9372062976718496792620) (lf 12685107357) (lf 12685107357)) (node (lf 14967087259) (lf 7305649318299359805448) (lf 14967087259) (lf 14967087259)) (node (lf 3195163) (lf 909828290805055524) (lf 3195163) (lf 3195163))) (node (node (lf 6375858207) (lf 8486276978811053899804) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 1026922976333365306) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260036) (lf 7305631306099873546252) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3293511) (lf 7969885257028256448574) (lf 3293511) (lf 3293511)))) (node (node (node (lf 900799099506311300) (lf 9060319243) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 837765199746654346) (lf 15301640246) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 44535388921925) (lf 125351439925324) (lf 44535388921925) (lf 44535388921925)) (node (lf 974947) (lf 101165002719252) (lf 974947) (lf 974947))) (node (node (lf 10805715081) (lf 102263909990454) (lf 10805715081) (lf 10805715081)) (node (lf 11879702701) (lf 94563771793452) (lf 11879702701) (lf 11879702701)) (node (lf 121510599237829) (lf 134703463465030) (lf 121510599237829) (lf 121510599237829)) (node (lf 14093884496544902529118) (lf 7231889373497756303386) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 102815008792731) (lf 116557561380948) (lf 102815008792731) (lf 102815008792731)) (node (lf 96114251522628260181950494) (lf 1144019866924613686) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6241820749) (lf 7674728314962298044424) (lf 6241820749) (lf 6241820749)) (node (lf 3195179) (lf 999900283486847014) (lf 3195179) (lf 3195179))) (node (node (lf 4362346525) (lf 7379535384781250838556) (lf 4362346525) (lf 4362346525)) (node (lf 1026937276696404162) (lf 7822320312737077985344) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 135805726941383) (lf 8191120057635816423436) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375445) (lf 8781650087062056714310) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 155653) (lf 155653)) (node (lf 864779649745649808) (lf 864776896133988380) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1026937276696404100) (lf 9150485886046581620800) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1108016365720846502) (lf 882806691430170636) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 106507) (lf 85765531074571) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 105565599039546) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 136347495776332) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007667) (lf 7674737328758622568468) (lf 1007667) (lf 1007667))) (node (node (lf 14027202705) (lf 9328754742) (lf 14027202705) (lf 14027202705)) (node (lf 12953460881) (lf 7379535393577343860780) (lf 12953460881) (lf 12953460881)) (node (lf 9002984002601856041108) (lf 134706147819630) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204310388927) (lf 101165405372442) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 102815008776339) (lf 116557561544788) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200686117023) (lf 1035937872303685686) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832803997) (lf 8191246156226359771144) (lf 14832803997) (lf 14832803997)) (node (lf 3391789) (lf 828759099868315690) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335431) (lf 3539301) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 1026906483658948636) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 1116998268757917760) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076801067) (lf 5903633724897170210836) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 95118293082253) (lf 1116978477548142603) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 12885770304) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 125351439925334) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 6272631657866327261206) (lf 2040053) (lf 2040053))) (node (node (lf 7748434236364146507923) (lf 900822189115768890) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 8486403088396713525292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106603593) (lf 7969624018563054534664) (lf 48934106603593) (lf 48934106603593)) (node (lf 3514795) (lf 972878685319921696) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397517) (lf 1144039658134208523) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389105) (lf 125351037157430) (lf 106115691389105) (lf 106115691389105)) (node (lf 6376005665) (lf 7305577262904345001996) (lf 6376005665) (lf 6376005665)) (node (lf 3359031) (lf 7969849220534656024624) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3359091) (lf 4630618117) (lf 4630618117)) (node (lf 125355399856260) (lf 8486529180390187106332) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933166948361) (lf 8412670170690432434248) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676909) (lf 8781343814799604269076) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433745) (lf 15436144742) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 16643981388) (lf 3288719399) (lf 3288719399)) (node (lf 14027448521) (lf 1103496267042521096) (lf 14027448521) (lf 14027448521)) (node (lf 17114783975) (lf 972878684648833046) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237015) (lf 900825483422728203) (lf 1237015) (lf 1237015)) (node (lf 105015911276715) (lf 1026915279752052780) (lf 105015911276715) (lf 105015911276715)) (node (lf 991321) (lf 5903651732698609958920) (lf 991321) (lf 991321)) (node (lf 3244303) (lf 972865487422292000) (lf 3244303) (lf 3244303))) (node (node (lf 8117414157133615890572) (lf 125354795368476) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5033746499) (lf 864793388808405050) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 7231817308207136849932) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 1071965575314260038) (lf 3440961) (lf 3440961)))) (node (node (node (lf 581639) (lf 3441021) (lf 581639) (lf 581639)) (node (lf 58826892337187) (lf 125355869110316) (lf 58826892337187) (lf 58826892337187)) (node (lf 119311039013001) (lf 9372062992111659581512) (lf 119311039013001) (lf 119311039013001)) (node (lf 1144045712428351662) (lf 7969732111551181389844) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 5435957261) (lf 94567328743468) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 139653278580836) (lf 12819226791) (lf 12819226791)) (node (lf 46734814781461) (lf 855766400827375638) (lf 46734814781461) (lf 46734814781461)) (node (lf 893021) (lf 8191327228716233981974) (lf 893021) (lf 893021))) (node (node (lf 2214764553) (lf 9060401228) (lf 2214764553) (lf 2214764553)) (node (lf 1564735) (lf 1026922976333217846) (lf 1564735) (lf 1564735)) (node (lf 14966939803) (lf 6494019600652427411464) (lf 14966939803) (lf 14966939803)) (node (lf 3440925) (lf 882795693897973796) (lf 3440925) (lf 3440925))) (node (node (lf 10671579287) (lf 864776894657511452) (lf 10671579287) (lf 10671579287)) (node (lf 55531042086981) (lf 9371900854828492554298) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 828752500785184780) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 972881980096708670) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286731) (lf 3318163) (lf 286731) (lf 286731)) (node (lf 105563922088080) (lf 9150449837458353291292) (lf 105563922088080) (lf 105563922088080)) (node (lf 98530627489893313900199942) (lf 1026926274868248640) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 7305766414088694906892) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155211) (lf 85767007469579) (lf 1155211) (lf 1155211)) (node (lf 59926672416805) (lf 12482953274) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344237589254090412032012) (lf 116555346788436) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13651140118577370775602) (lf 909808495569223700) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1812111379) (lf 9060401206) (lf 1812111379) (lf 1812111379)) (node (lf 483379) (lf 9371783753541599313964) (lf 483379) (lf 483379)) (node (lf 52232775720983) (lf 134703328591940) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204243271870) (lf 7969732118148251156512) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6862900449933387776138) (lf 1144030862645379156) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1144019871287689390) (lf 116553870311478) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 6376054815) (lf 8191327221019652587528) (lf 6376054815) (lf 6376054815)) (node (lf 3522861) (lf 972878685991010346) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597579) (lf 3342697) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 1144000075715411996) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 1035933474525855808) (lf 57729259987013) (lf 57729259987013)) (node (lf 109412288176133265261412394) (lf 7305586274501646270484) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 774704907278172292) (lf 11543085067) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103915728511117) (lf 116561655005256) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448519) (lf 139646433312854) (lf 14027448519) (lf 14027448519)) (node (lf 8523817079) (lf 7969732112650693017622) (lf 8523817079) (lf 8523817079))) (node (node (lf 5704491029) (lf 954865384644313146) (lf 5704491029) (lf 5704491029)) (node (lf 16644571321) (lf 954857684640301100) (lf 16644571321) (lf 16644571321)) (node (lf 8120901719) (lf 828743704423596040) (lf 8120901719) (lf 8120901719)) (node (lf 3211529) (lf 7674701306558673305632) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230797) (lf 136348770959466) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557171361) (lf 139646433148982) (lf 106115557171361) (lf 106115557171361)) (node (lf 1585318752055656480) (lf 8191020978444014092300) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3359035) (lf 936853188446388286) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 56628540203047) (lf 1035913683316555804) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874249) (lf 1026930672914841672) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438324271) (lf 7010483405318030360596) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1695883) (lf 16643981319) (lf 1695883) (lf 1695883)) (node (lf 4228243499) (lf 126458065109076) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 666609718919331852) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161192) (lf 7969849206241004863510) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 47832446984211) (lf 105562176667712) (lf 47832446984211) (lf 47832446984211)) (node (lf 855787295844221098) (lf 1026915280154820652) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14564360392) (lf 7674566185375712411656) (lf 14564360392) (lf 14564360392)) (node (lf 3227927) (lf 8191120070829955956772) (lf 3227927) (lf 3227927))) (node (node (lf 4228128799) (lf 139648446742556) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 9371810782835944980538) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 8781343810401557757964) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178821) (lf 972891881070067792) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1630343) (lf 3359103) (lf 1630343) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 139649520484396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 972891882211819656) (lf 116555346772044) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15906513073) (lf 7969759133148945661972) (lf 15906513073) (lf 15906513073))) (node (node (lf 3288604689) (lf 94565113888775) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 16643981418) (lf 1450033) (lf 1450033)) (node (lf 51132995510293) (lf 134702523744288) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007229) (lf 7010483408616565243930) (lf 2007229) (lf 2007229))) (node (node (lf 1261056276323024916) (lf 9060565068) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 69823350956079) (lf 105558217064502) (lf 69823350956079) (lf 69823350956079)) (node (lf 122060556288154) (lf 882806691161735176) (lf 122060556288154) (lf 122060556288154)) (node (lf 3162407) (lf 7969786164642314584102) (lf 3162407) (lf 3162407))) (node (node (lf 14966579351) (lf 85767678771228) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853827) (lf 1026922976736215098) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273252903) (lf 828753600296828940) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457357) (lf 936856481612562500) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 900805693153017884) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 954868679890862144) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500738633) (lf 8781541968785162420236) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155085) (lf 954848892238331932) (lf 1155085) (lf 1155085)) (node (lf 11068532859376786292748) (lf 136351925076026) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1695823) (lf 9150611997831264501844) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 6051252714582900473878) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 126452897726518) (lf 10403094675) (lf 10403094675)) (node (lf 102266595197074) (lf 864785692227010604) (lf 102266595197074) (lf 102266595197074)) (node (lf 65427317907527) (lf 134704133898320) (lf 65427317907527) (lf 65427317907527)) (node (lf 3187075) (lf 7453250305681208459296) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 136348502523990) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019321196232862) (lf 136347495530550) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 12913288357382309134366) (lf 5903624713299868942348) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3309873) (lf 7453340383171314171946) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3457387) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6778363941) (lf 954848890023739420) (lf 6778363941) (lf 6778363941)) (node (lf 44535120453641) (lf 1144019866924957760) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742821) (lf 675621314945531924) (lf 7315742821) (lf 7315742821))) (node (node (lf 385035) (lf 1138742) (lf 385035) (lf 385035)) (node (lf 6936768500368374268044) (lf 13422641224) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972619) (lf 1117018059967381604) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 747680008495218710) (lf 8523800679) (lf 8523800679))) (node (node (lf 5704491029) (lf 102263910219834) (lf 5704491029) (lf 5704491029)) (node (lf 1531963) (lf 1116987273641558060) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 666607518621007880) (lf 8120901719) (lf 8120901719)) (node (lf 3178765) (lf 7674728328156437577760) (lf 3178765) (lf 3178765))) (node (node (lf 103914654638221) (lf 94568469331996) (lf 103914654638221) (lf 103914654638221)) (node (lf 869299194305118368) (lf 1144039658134208566) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1859683) (lf 6051207673089068548108) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 909834889216999492) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 9372062967922403770396) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119310502125765) (lf 1144024264971305032) (lf 119310502125765) (lf 119310502125765)) (node (lf 110621361574202983892762670) (lf 7674566191972782178324) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433759) (lf 17046757502) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 15301640278) (lf 7449600047) (lf 7449600047)) (node (lf 5839151123) (lf 101164466003980) (lf 5839151123) (lf 5839151123)) (node (lf 136905708437720) (lf 882787997316579350) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10134634630) (lf 1116998270033264704) (lf 10134634630) (lf 10134634630)) (node (lf 855786745484361882) (lf 9371981911925203976236) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136354006204616) (lf 6493992579054663139336) (lf 136354006204616) (lf 136354006204616)) (node (lf 3424537) (lf 855785095276511268) (lf 3424537) (lf 3424537))) (node (node (lf 6375596059) (lf 7822194192156302082076) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 900822187169611834) (lf 15235342531) (lf 15235342531)) (node (lf 13134568224772871192612) (lf 828750301761896460) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3211591) (lf 1071975470918910040) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205138888510980100) (lf 3506559) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816082649251) (lf 622646) (lf 102816082649251) (lf 102816082649251)) (node (lf 99740291179273090748661770) (lf 7114244172) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15973613744) (lf 891813891221798932) (lf 15973613744) (lf 15973613744))) (node (node (lf 10805715085) (lf 1144008871808172043) (lf 10805715085) (lf 10805715085)) (node (lf 1369129474381430800) (lf 900814488306368556) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12544200348022960848916) (lf 134702523793446) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 134156258083004) (lf 828752501724708890) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 10404098780955983101962) (lf 139647037456460) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 96111964126363120197550110) (lf 1035933474257109046) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 761941) (lf 999900281473581064) (lf 761941) (lf 761941)) (node (lf 3309863) (lf 909828290939273254) (lf 3309863) (lf 3309863))) (node (node (lf 4362346525) (lf 1116978477548355612) (lf 4362346525) (lf 4362346525)) (node (lf 117111478853765) (lf 1144016568390074426) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143526599) (lf 7010528436916257636364) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211601) (lf 8191327255104513048646) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 9150485866255372320796) (lf 11208532131) (lf 11208532131)) (node (lf 927851487757353094) (lf 9150539929242110165056) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1621361843598311496) (lf 7969930265536739541004) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 80999653353768227677749252) (lf 1026906486276390940) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511147) (lf 116561118134336) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449747535) (lf 1117009263874359380) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 7305631311597431685142) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 139647037456438) (lf 12013723795) (lf 12013723795)) (node (lf 169328146415636) (lf 9150449846254446313516) (lf 169328146415636) (lf 169328146415636)) (node (lf 103367511405016791359471638) (lf 5903588682303826657288) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3252619) (lf 882806692772347936) (lf 3252619) (lf 3252619))) (node (node (lf 10478164982626875817996) (lf 125351439925259) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 175926223028256) (lf 1035944469373550646) (lf 175926223028256) (lf 175926223028256)) (node (lf 6376104017) (lf 6493920523659648335884) (lf 6376104017) (lf 6376104017)) (node (lf 3424565) (lf 855785096081817648) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 1035913683047989276) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852101) (lf 1026930672914759752) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693613) (lf 7231817312605183361044) (lf 7315693613) (lf 7315693613))) (node (node (lf 81605370723245044590002182) (lf 1138764) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709974640019669132) (lf 704588) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845519) (lf 1144050653250650218) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 855785094336987158) (lf 7986798647) (lf 7986798647))) (node (node (lf 116558702747794) (lf 1116994970222805003) (lf 116558702747794) (lf 116558702747794)) (node (lf 11585104751532957843482) (lf 8486457131592242069548) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66526426865737) (lf 7674521149379438624776) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293453) (lf 891800694129475616) (lf 3293453) (lf 3293453))) (node (node (lf 8117288054694580748428) (lf 109961632350236) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1597507) (lf 139646433312822) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 8781325796003048243212) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 936857586492899398) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 126455045701766) (lf 109962706092076) (lf 126455045701766) (lf 126455045701766)) (node (lf 119310502125705) (lf 9371972920119112007752) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114718415) (lf 6272631656766815633428) (lf 17114718415) (lf 17114718415))) (node (node (lf 1187857) (lf 837764092583575563) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 17046683734) (lf 16040468655) (lf 16040468655)) (node (lf 1728707) (lf 972858891627593748) (lf 1728707) (lf 1728707)) (node (lf 1007723) (lf 8781541974282720559126) (lf 1007723) (lf 1007723))) (node (node (lf 5972877333) (lf 109960223178824) (lf 5972877333) (lf 5972877333)) (node (lf 12953559213) (lf 864793387331960886) (lf 12953559213) (lf 12953559213)) (node (lf 14832787659) (lf 7969732104954111623176) (lf 14832787659) (lf 14832787659)) (node (lf 3244315) (lf 936849888569327652) (lf 3244315) (lf 3244315))) (node (node (lf 10805829787) (lf 774704904928591900) (lf 10805829787) (lf 10805829787)) (node (lf 55530505150531) (lf 1035930175722324026) (lf 55530505150531) (lf 55530505150531)) (node (lf 1099008066820260004) (lf 7453205258689818394636) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342663) (lf 8191264200311683235902) (lf 3342663) (lf 3342663)))) (node (node (node (lf 109960357789828) (lf 10469212171) (lf 109960357789828) (lf 109960357789828)) (node (lf 837764100167843978) (lf 15435874358) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 59928820162635) (lf 1117018059967332428) (lf 59928820162635) (lf 59928820162635)) (node (lf 974931) (lf 7453367392674450538516) (lf 974931) (lf 974931))) (node (node (lf 11879456905) (lf 105562176487478) (lf 11879456905) (lf 11879456905)) (node (lf 12953460911) (lf 1026915279751790636) (lf 12953460911) (lf 12953460911)) (node (lf 121510599237781) (lf 134704134553680) (lf 121510599237781) (lf 121510599237781)) (node (lf 14093884496544902529086) (lf 7453250302382673575962) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10671595675) (lf 1026937269984591883) (lf 10671595675) (lf 10671595675)) (node (lf 106115691405487) (lf 109956263641142) (lf 106115691405487) (lf 106115691405487)) (node (lf 6241820701) (lf 7969876220142187741192) (lf 6241820701) (lf 6241820701)) (node (lf 3244331) (lf 101166210678822) (lf 3244331) (lf 3244331))) (node (node (lf 532513) (lf 9150422815860589019164) (lf 532513) (lf 532513)) (node (lf 954873085387358340) (lf 900825484362317888) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 135805726941351) (lf 765688909446594572) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391829) (lf 972891875701358672) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 286725) (lf 3408215) (lf 286725) (lf 286725)) (node (lf 88521290514576) (lf 8412580074508629049372) (lf 88521290514576) (lf 88521290514576)) (node (lf 1630279) (lf 9371846814931498893376) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 909828289194442764) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 221195) (lf 85771235541020) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 109963645616186) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162573) (lf 139646433312844) (lf 59928820162573) (lf 59928820162573)) (node (lf 811091) (lf 7969885233938512265236) (lf 811091) (lf 811091))) (node (node (lf 7674638256168252833928) (lf 116557292929078) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 864788446912544912) (lf 837764093791649836) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002017000365523092) (lf 1103490773510832196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310257855) (lf 7453340374375221149722) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10671579283) (lf 1117009264881107028) (lf 10671579283) (lf 10671579283)) (node (lf 140200551866543) (lf 109958276907062) (lf 140200551866543) (lf 140200551866543)) (node (lf 1826911) (lf 891787499989942280) (lf 1826911) (lf 1826911)) (node (lf 3440941) (lf 7969786166841337839658) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597575) (lf 3424615) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 1035913683047907356) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 1144019866924793920) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 6124994653782087483412) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 702640716170477700) (lf 1116978478823964700) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 130303739125901) (lf 136352327729216) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 1117018059967332438) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 6493992586751244533782) (lf 2007269) (lf 2007269))) (node (node (lf 1220629) (lf 102263641702458) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 900814490588217388) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882133) (lf 5534689829625983565832) (lf 66526426882133) (lf 66526426882133)) (node (lf 3547567) (lf 999900283084193824) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 1144040758250029158) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389089) (lf 126450683002934) (lf 106115691389089) (lf 106115691389089)) (node (lf 6241787937) (lf 7453151215494289850380) (lf 6241787937) (lf 6241787937)) (node (lf 3408183) (lf 882809992917844030) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630814725) (lf 3391859) (lf 4630814725) (lf 4630814725)) (node (lf 1026915284114751620) (lf 1026906484061798428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259970569) (lf 954873079279550536) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 6125039689778361270292) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 15435874315) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 17046683724) (lf 4228259887) (lf 4228259887)) (node (lf 14027399313) (lf 972852294557827080) (lf 14027399313) (lf 14027399313)) (node (lf 139654621749478) (lf 999900282413105174) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 5838659603) (lf 900825487919087680) (lf 5838659603) (lf 5838659603)) (node (lf 105015911276699) (lf 94565114232876) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901705) (lf 828750301493461000) (lf 8120901705) (lf 8120901705)) (node (lf 3260687) (lf 828753601907441700) (lf 3260687) (lf 3260687))) (node (node (lf 1302559) (lf 126454307012636) (lf 1302559) (lf 1302559)) (node (lf 6644359235) (lf 8486367067296275890234) (lf 6644359235) (lf 6644359235)) (node (lf 1035953273856082082) (lf 7305604284502109274124) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3506497) (lf 936859785516154954) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122439) (lf 3473789) (lf 1122439) (lf 1122439)) (node (lf 58827831877675) (lf 126455380754476) (lf 58827831877675) (lf 58827831877675)) (node (lf 972891882211819716) (lf 116554004594764) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16040960209) (lf 828753600833699860) (lf 16040960209) (lf 16040960209))) (node (node (lf 2214731785) (lf 94563771711499) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 15435907174) (lf 16040452263) (lf 16040452263)) (node (lf 51133264076869) (lf 1071939182941552662) (lf 51133264076869) (lf 51133264076869)) (node (lf 208915397443676) (lf 972859989864153110) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 5972959253) (lf 9328836684) (lf 5972959253) (lf 5972959253)) (node (lf 35738356244535) (lf 102261695397942) (lf 35738356244535) (lf 35738356244535)) (node (lf 14161633435) (lf 7969759126551875895304) (lf 14161633435) (lf 14161633435)) (node (lf 3490077) (lf 891802893152731172) (lf 3490077) (lf 3490077))) (node (node (lf 12819095707) (lf 900805692213346332) (lf 12819095707) (lf 12819095707)) (node (lf 97926681079912863791333380) (lf 1026922976333447226) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273482311) (lf 8191093036038052151308) (lf 57731273482311) (lf 57731273482311)) (node (lf 3375437) (lf 7674737355146901635140) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548875) (lf 3342687) (lf 548875) (lf 548875)) (node (lf 105563922071696) (lf 9371810766343270563868) (lf 105563922071696) (lf 105563922071696)) (node (lf 98531217785703672605851654) (lf 105560230428736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 7453340366678639755276) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1269899) (lf 85771235721244) (lf 1269899) (lf 1269899)) (node (lf 59926672416781) (lf 125356808634426) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947084) (lf 1117009263874195540) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023669) (lf 936830093333495828) (lf 2023669) (lf 2023669))) (node (node (lf 1812127763) (lf 5771804683) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 7379562415175108132908) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 1103496271203270726) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204243140798) (lf 738678306798600224) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1286173) (lf 125353386082390) (lf 1286173) (lf 1286173)) (node (lf 1144019871287689374) (lf 125351037075510) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 8523604047) (lf 972852293282758664) (lf 8523604047) (lf 8523604047)) (node (lf 3178801) (lf 999900283755282474) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3359083) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 954848888681562140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 9150620994035402981440) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288167125515646877738) (lf 7674521155976508391444) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 139275) (lf 11543863340) (lf 139275) (lf 139275)) (node (lf 130304007577741) (lf 13422477384) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966989007) (lf 1144050653250650198) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 738672809240461334) (lf 8121147495) (lf 8121147495))) (node (node (lf 172037) (lf 954865384912748602) (lf 172037) (lf 172037)) (node (lf 2031801) (lf 1026915279751970860) (lf 2031801) (lf 2031801)) (node (lf 729175) (lf 7305577260705321746440) (lf 729175) (lf 729175)) (node (lf 3227913) (lf 7969849211738563002400) (lf 3227913) (lf 3227913))) (node (node (lf 88521223348365) (lf 139646433312779) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557105825) (lf 1035953265466703926) (lf 106115557105825) (lf 106115557105825)) (node (lf 1585318752055590944) (lf 666609717644263436) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3391803) (lf 972881985465417790) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 9150620974244193681436) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333745161) (lf 1035937872303800392) (lf 57730333745161) (lf 57730333745161)) (node (lf 13503516619794991923246) (lf 7231844334202947633172) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302663) (lf 16644104312) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 14227947604) (lf 7449468971) (lf 7449468971)) (node (lf 5704933443) (lf 1103466580496564236) (lf 5704933443) (lf 5704933443)) (node (lf 206716307161176) (lf 7305793441184017317910) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 84023517546408279781031942) (lf 105558888153099) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855787295844221082) (lf 9150611975841031946284) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16644776148) (lf 7969714090555602108424) (lf 16644776148) (lf 16644776148)) (node (lf 3277079) (lf 765702103586127908) (lf 3277079) (lf 3277079))) (node (node (lf 6375612447) (lf 7084324429206577840156) (lf 6375612447) (lf 6375612447)) (node (lf 15235326147) (lf 7822320309438543102010) (lf 15235326147) (lf 15235326147)) (node (lf 59930162274341) (lf 6051252709085342334988) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195205) (lf 114361558171728) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 96218878664867) (lf 12482723894) (lf 96218878664867) (lf 96218878664867)) (node (lf 972891882211803272) (lf 1117009263874179148) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15973843152) (lf 7969786154746709934100) (lf 15973843152) (lf 15973843152))) (node (node (lf 5436088337) (lf 94565113888779) (lf 5436088337) (lf 5436088337)) (node (lf 11215908654132681342992) (lf 17046683754) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544200349672429731908) (lf 101165808181280) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1941725) (lf 7231844337501482516506) (lf 1941725) (lf 1941725))) (node (node (lf 1261056276323024904) (lf 7114162187) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 69823350956063) (lf 954868679756480566) (lf 69823350956063) (lf 69823350956063)) (node (lf 120960373571738) (lf 891813890416492552) (lf 120960373571738) (lf 120960373571738)) (node (lf 3211559) (lf 855785095410728998) (lf 3211559) (lf 3211559))) (node (node (lf 14966841503) (lf 1026906483658768412) (lf 14966841503) (lf 14966841503)) (node (lf 125907571876035) (lf 1035930175990972474) (lf 125907571876035) (lf 125907571876035)) (node (lf 56631493189671) (lf 7010510422517748121612) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490125) (lf 972885278631592004) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 8412616103305648078876) (lf 2886000675) (lf 2886000675)) (node (lf 127007083520195) (lf 8412670166292385923136) (lf 127007083520195) (lf 127007083520195)) (node (lf 13282196222757368004680) (lf 7969903243938975268876) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 42333143965709) (lf 85770967367708) (lf 42333143965709) (lf 42333143965709)) (node (lf 11068532857727317475340) (lf 139650460008506) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465227) (lf 9371972926716181774420) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 6125039690877872898070) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 9060565046) (lf 12013707411) (lf 12013707411)) (node (lf 3422855189) (lf 8412580083304722071596) (lf 3422855189) (lf 3422855189)) (node (lf 52232641372183) (lf 118755511042136) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 8191120068630932701216) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 136347495612427) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 139646433067062) (lf 1581121) (lf 1581121)) (node (lf 17114587343) (lf 6051198665889813790732) (lf 17114587343) (lf 17114587343)) (node (lf 3326257) (lf 855777394668585002) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1089541) (lf 3539307) (lf 1089541) (lf 1089541)) (node (lf 6778298373) (lf 9150539909450900865052) (lf 6778298373) (lf 6778298373)) (node (lf 57730333745223) (lf 9372062987713613070400) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742797) (lf 6125012668180596998164) (lf 7315742797) (lf 7315742797))) (node (node (lf 385031) (lf 12482723851) (lf 385031) (lf 385031)) (node (lf 8707709976289488486564) (lf 136352864600136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714443) (lf 1144039658134257764) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 6494019608349008805910) (lf 8523800663) (lf 8523800663))) (node (node (lf 117108525670547) (lf 1026922976333217803) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576050203) (lf 1144008871808434220) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385289) (lf 5903633718300100444168) (lf 5973385289) (lf 5973385289)) (node (lf 3195149) (lf 882793494874718240) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682637) (lf 10469425180) (lf 121506840682637) (lf 121506840682637)) (node (lf 869299194305052832) (lf 1117019159478976566) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 6913040483) (lf 6272568601973985820684) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 936856486981271620) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3506553) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 11543167020) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 8486529204579442917448) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718439) (lf 7969714097152671875092) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695903) (lf 17046683659) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 15435874390) (lf 11879702699) (lf 11879702699)) (node (lf 1745107) (lf 675621316220600340) (lf 1745107) (lf 1745107)) (node (lf 136905708437688) (lf 7674737329858134196246) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10604437638) (lf 1144019867529101376) (lf 10604437638) (lf 10604437638)) (node (lf 12953559227) (lf 1116987273641803820) (lf 12953559227) (lf 12953559227)) (node (lf 14967087315) (lf 828752500516749320) (lf 14967087315) (lf 14967087315)) (node (lf 3490073) (lf 882806693040783396) (lf 3490073) (lf 3490073))) (node (node (lf 4228112407) (lf 774704903586414620) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 9150485882748046737466) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 7010483400919983849484) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227975) (lf 130854232637544) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79174032212100) (lf 3539327) (lf 79174032212100) (lf 79174032212100)) (node (lf 6862972516324592599178) (lf 14227767350) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12175328513094792527882) (lf 136347495612492) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15839396016) (lf 936849887495585812) (lf 15839396016) (lf 15839396016))) (node (node (lf 11879456909) (lf 102263641554998) (lf 11879456909) (lf 11879456909)) (node (lf 1369129474381414416) (lf 94563100704812) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 12544200349672429617172) (lf 134702926594110) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2089087) (lf 828753601236353050) (lf 2089087) (lf 2089087))) (node (node (lf 10404224882845061103626) (lf 139646433067019) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 96114251527134608856891422) (lf 105560230330422) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 761933) (lf 101164197412872) (lf 761933) (lf 761933)) (node (lf 3326247) (lf 936849888703545382) (lf 3326247) (lf 3326247))) (node (node (lf 270365) (lf 1144000075715231772) (lf 270365) (lf 270365)) (node (lf 125907571875973) (lf 9372062984415078187066) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526567) (lf 7305676342096147333132) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244369) (lf 972886378143219782) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 9371846795140289593372) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 9371900858127027437632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621361843598295112) (lf 8191327223218675843084) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 81000833945388945089052676) (lf 85770967531548) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 12885606464) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 1144030862041235540) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 7674566193072293806102) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 139646432886795) (lf 14161207443) (lf 14161207443)) (node (lf 20669825044) (lf 900814488574951468) (lf 20669825044) (lf 20669825044)) (node (lf 103367511432038939215052822) (lf 6051162634893771505672) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293443) (lf 891813892027105312) (lf 3293443) (lf 3293443))) (node (node (lf 10478164980977407000588) (lf 1117018059967332363) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1441187619047604256) (lf 116555346772022) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6376103969) (lf 828743704692031500) (lf 6376103969) (lf 6376103969)) (node (lf 3473717) (lf 936849889374634032) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630585349) (lf 3309935) (lf 4630585349) (lf 4630585349)) (node (lf 94569074278532) (lf 85769021210652) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729796874309) (lf 109958276939848) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315497005) (lf 7305604288900155785236) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187979) (lf 14228185172) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488437388) (lf 15301640268) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 675614719150833672) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 882806692101259286) (lf 7986667575) (lf 7986667575))) (node (node (lf 116558232961156) (lf 1144016568994218042) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104749883086422042) (lf 954857686116761644) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8120901717) (lf 7969669054559328321544) (lf 8120901717) (lf 8120901717)) (node (lf 3326221) (lf 909815092638990368) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615939732) (lf 10469605404) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4765294659) (lf 1144050653250650166) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 6125012663782550487052) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 972886383511928902) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3375485) (lf 73735) (lf 73735)) (node (lf 126455515504774) (lf 11543347244) (lf 126455515504774) (lf 126455515504774)) (node (lf 119311039013061) (lf 9371981927318366765128) (lf 119311039013061) (lf 119311039013061)) (node (lf 17114718383) (lf 6493992585651732906004) (lf 17114718383) (lf 17114718383))) (node (node (lf 1140957193) (lf 864785690750451723) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 126459138850916) (lf 11745452199) (lf 11745452199)) (node (lf 1728659) (lf 720658412006014998) (lf 1728659) (lf 1728659)) (node (lf 1007675) (lf 7969930271034297679894) (lf 1007675) (lf 1007675))) (node (node (lf 2214780937) (lf 109958276907019) (lf 2214780937) (lf 2214780937)) (node (lf 12953559197) (lf 900822184887795766) (lf 12953559197) (lf 12953559197)) (node (lf 14832722075) (lf 738665112659066888) (lf 14832722075) (lf 14832722075)) (node (lf 3277083) (lf 972878685588357156) (lf 3277083) (lf 3277083))) (node (node (lf 10805829783) (lf 9150359765465805717532) (lf 10805829783) (lf 10805829783)) (node (lf 46734412161093) (lf 102261695545402) (lf 46734412161093) (lf 46734412161093)) (node (lf 1099004218327990436) (lf 7969714092754625363980) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457353) (lf 7969930293024530235454) (lf 3457353) (lf 3457353)))) (node (node (node (lf 109960827576454) (lf 10470121500) (lf 109960827576454) (lf 109960827576454)) (node (lf 837765199679471754) (lf 868406) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535388921869) (lf 1144039658134208588) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 7674728321559367811092) (lf 974899) (lf 974899))) (node (node (lf 14026940553) (lf 105557411676171) (lf 14026940553) (lf 14026940553)) (node (lf 106114751766673) (lf 94565113970732) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307415701) (lf 134704671424600) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884496544902398014) (lf 7674611231267590848538) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 102814874558611) (lf 1026937272601968724) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405471) (lf 954873077803057206) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241755165) (lf 882780300735184904) (lf 6241755165) (lf 6241755165)) (node (lf 3309867) (lf 1071957877524906022) (lf 3309867) (lf 3309867))) (node (node (lf 4362346513) (lf 9371783744745506291740) (lf 4362346513) (lf 4362346513)) (node (lf 1026930679425286276) (lf 8412616123096857378880) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143297191) (lf 828759097855049740) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424597) (lf 999917871512141912) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p35901 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x211e43188470d1946461b48a6ea31f015c09d518d86020eda8c5c33706e946263978792a30f035c06184c8a30b0e6417a51038df2194a41ed10304a91eee41e87ba8eff20343bf50f7812243da8c1c11322fd460616e866482ab01a40aa517f80d207b40a9517d80d2044c8bb47d190961f428bdc21f057545e6034917783be054a3eec7bf0fb942f685e913a8edb1db405e5175843e08fa3a1c743017943d619b80bd21ea05ca8b9c3b1066545c616e866ea2df455c1d0516d81ee0c1a8b5c6c9065d45a6397873884d30cdc13450d580d643528b3c08904d145961b4839aa2c721c43d7c8630f5d45860f382e50721457e033804b202d418e033804b20c545763fc87bf0e7d107603684ad079210728adc77f101a1cf28acc0f705560c1a8abc8510f8945563bf80150e3f203438f425985b209628a9c6cd22a31b9c427886310c1453e06180cf00ed4536034811302a9452e323860c8e4b1c9440050d585b243528a4c6ad0d991d363a6877ca28f191c33851458b5a41d4367485190a621428a1c749017940963569024a283202c40c88748ffb218c3fe513f861a0c6a89ec60f17d91bfe35b858b0dfd44ee1868318a27316dc89bc60f203944d61878371067521b6437886d218144ce25880daa263079c1ca415180d207ac0a85129861a44a23bcc85b0ef144be10b85f104ad44b64258770a25707ac0ab472f90961cba0abc06902ad441603080bd220a053a894c319214a0cea3d6c86f0f59449e081820ca24b035c1ca51238632447e85e86cc815302340544737a23e1cda890c77b223f1e44178511d809601e288dc85d0e6d446686d82f0a0471a3437390231089445e39486fea22b1ca4860511390ba1dea881d1030ee14436031910ca20307240c980bd013e1db63a0885b0e691c864ed823514891c563b687750e2a1c8439587db22011f5e3a280bc8e3b02f43a087450e2a1c7439587d72203440403a511190961f5a887c775101a1f6a886c21704a1442e1e285170829442604e82ef0e6e1e4642e879080ef012c03b5107812612ac06d474d90961d32882c74d2207212c3a247958e421e52880c009081d43be03090eea1ff0b9487ec06b04b11d7e41e875ea1f7023405350e9a1d21db287cc85b0ed91d6e42e875aa1ef087c13f47d390b61f4a87ac75b10ba1d0a879c39505b60eea878c0c3060d43be0878719817a1d0c38c875b02e943b60798076a1d7044c0a8474f8e9e20f43b950e990b61caa124c0910491439e3908774a1cb21c4418c8631061438e3ba80bd0e421d22124c2e104f50906120801d04914386231807ca1bf085c12750dd85de436e05e878f10b61d0286cc0c3018a0e5286bc06b05ca435610e825880fb019c03e50d3a02a1b2a868c06d07921082867c01f219b00cc11f502d809e40b2865c6b50dfa1ca6436872910bf217c373501781f601da1c7c6ad202d0e361c780d507191eae32b870c8e4f1c9c3d550a5a14a1eb2864c22704521a8a36ac6a50a921b52863c4f1218b200436787258e4a215a861c57903ee16b2860c6ad2151426684c87aca17f0c6c85ec84f0f37218c3cd50bb909e1b3a85cd0a10b551c8e42887230f8a0e6a3f9c7150fe6130a85bc103041542b606c859a8b5f1b9c2d790ad10c142d61118034a1671ae437f50b183fa0e72857c7c10f4b21bc3d250ad90c6204a855c1fb073942a636d86fe8f3b1e741ce87230f89429e43690a590de1e62851c31b20931b9c824879ca14312fc337509f82960c9284ec7650fff214c3ff509b8d821c323abc7250ead4266437884ca12f040418350958d4a1b52849c7230f520c92848c519211f1fec402c86f100942361a78351062209e2845d0830d4542263b2908790a61e72842c30505fa036a841c02f0062171a840c22d05c609e283fc6bf0a5e052c28d507d86be1bd283dc2e104ed41e616f8278a0ef16ac83ac85110a62052839c6a70bb61bbc2805071899a13ba837c01b00620ff2836c059080941ae1a783530122087c1708278a0d3087c1518276a0cf0e041a7506580ce418e07e8076a0c31bcc104820703c20eca82fc1170275417682e8d890866360a82ec4491b1610dc6c04001800e0004162825120b70bc482cc76d10b61e3a82bc35906a541561ae86f4a0a7031c06b8206889311242188d86a0a301b420e407980ce03ec03c47d98fb2413e41e874ea09b03340698034a0971b9c40f904990a62192111c22104461a8a823c06d09661072822c06d0daa1b0c212504380ce040c2328078a08319bc33b82dd1d2312f406d4e339d2238cc2878e88a07f03ec0ef8206a07b03ec81dc06700ed40e607d806708c601e2107c0c1019e082a104c20f0186082236cc6a50db140de06a820aa06b019c07e807aa067078c1035031895a01b422983c9083d40be03384ad08b6107a816c06701fe118403c502b895a116c20e50298dce0e6c43088630f85409e35990258a8a1b3a811c86f10bd4086171827aa03f089413b501d8d9a174c427881d90c6207280dc6e70f12210c43350198bfe098280bc6cd0dfa4056426901390de21b2808c6b10a6a1b3a807c69d0d32182430182e704b1403635986ce89b3136426d8034a0171b3c804c67f0631401e36f830f06ce0ce2130c22505be0982228c52b09821142802c52d0a822ff2801c52d0a822e02228c40908a1) (ReplayFast.packedGroup 6 0x471291cc2ab01513a460f78e90a46f0efc206523589721092919c2c50bd6193a748c2e91d2148c625c8422a45f12e4828522d81f60832915c30d067148a6242809ea44f13349015225895a4142911c4ad099148861e49050a43f0f241fe521d80660ffa90dc6a50de948663788676a0b70b142f5861ba0b609421f4c2510ede1ddc3e787dd105a0fa420885270c35485e28b814ea42b063c09d51ffa3fe0e2a909c3c9084948468ad809ca41f09b4906c3350715482e2f28424a413014c87d52078446091a902c72f00e9480e38d8798a403013481d51ff85d21c2a8fec5ed23f70efc20751f9895a10928fbc3a7065147d602490faa3e70ba415cc4bb01b50ad615c86f1056947c6384859aa3df1c241748392a3db412c2ea51eb81ea02a28f4c05323bb03e487d51c781f202a28ddc6e70f920e728d2c1b5036e1bd21e7c3cf079a1a8a8d1c49d098544861618283042a4484135519f809640ea8c9c865102e16aa8a7c113229e054a8c2c0e300860a2c884513582061322897c8452253421c89d47378e6e027288bc4270aa5029e02881af014d443e887840ea22b063c10451038952440a877c1d521dd4426042910893f302144fc50e380c6438a41ec0631079442e36d9116a2030384880471d81161c72859c2c5233d416616290588e2b019438a506180c64772134c08904d14116163918488ef022c23b486f811646ea435c2d1234921a6032912e90cf128488548638db644521c7c6db071d2186352904490bb1614830485b80da471a429c0852345212e36f912890871b7c89a484180ae08fa41fc6db21651126225844880eb017c03a46318dba18c2316c6dd0c5918be36e862e8c571b7431546298dba18a20b9c08702e5093e031824e81430214050426b811209aa0bac08702e905de043817688230194208440f80ca103a04ec085013911d60458474881b0194206441580ca1052209c0650825094e031825284af018c12b425180c6094212ac06304a9053e030814e88e7022c239409f810a027a136c08904d91bee36d86fa86731b7c19c433f8dbe0cfa19ec6df06790cee36f833a8dfb1b6c37e47018db61c0203bc06900ed209e42988269013214c40447a990a61ea23aac8530ea9207e429881e9073218c43047e990c61fa23c2c8630f091d8e4318762802b212c00a4829909620a23b5c84b0ed5206642d91928e27216c38947e190b620e23e5c85b0fc11f263e587c88f6f1f2c3db47a38f961e8a3c6c7cb0f191da63e58768902f206440b480b9032202a400c81910011fbe40c87ee8ecf20643b34835908620d23f6c8430fd91f7e42187de9043210c410471b90de1c6a417c86f105d1efe3df8840905b1efc416480f8f7e203a3fcc7bf0ff12036406883e90572034415471790ba1c5a3e7c85d0f9d1b9e43586e690cb21a4373486190c21b9a424c8670dcd211643286e68d1b2124346471b908a1a3200ac71b00291c5e38b80148e271c4c00a51e7866e074c1668374a3cb0b841c0827ea373018c8dc425980d6096237fc6db0dfd478e36186d4a10302448405079812241e283dc09120f5417e02b905ea0d30244834502b80da40aa056c08d0159177635385dca03301ac80c4479812611e212ec06b04b9096e035825a84bf01ac12f427f812209fa13bc09104ed09e6048827884f7024413d501f8122407a13ec09104f9140e3548502883f01b420f407f80ce01fa055c08d0155054e03481528bb71a9c2ed45e38d4e178a2efc6a70bbd178635385e08a131aa428445058d521412280c6a90a01141e354850680f7019c03d46d78d4a1b5a0c6c08f031910860368420884701b421151e18d864252823c3d1208d40d60269034a073013c81c426180d60982875c06921d51e264218788a02f0d7415b41bd83be055a0ddc1bd0de606ea6eecddd032606446d34ddd9bba0654729479180d2077c80b477b8f221dea053c08d01ea029a179c2c705e510960368424a3bf078c2cd518ba0a6166a3dec80d0f79437e168806303a6462c3b890dea3bb0b440e9833721be0dec3b8c77110961ee23f2c7bf0fc91d6642d87588eeb0214071828b0086027238fc0150e3e1dd28edc031080545de0359176a3b3087417390fca3af077c06d4243843a090a810c0912041475635c9022a3a70b8c33251d180ce013403d51cf897218328e6c0f504191d1e2578672817b1d1c05e50ed8092019c87651cb809a40f28e4c04d20c9471e08284ad01b5471608291c3895e036a4fcc76d0141278e4f1836b13f1405e0a9801b202d02060278080a3831be457551bf872e08323f9c7d30e551d0605e87f30e8146f63ad87d4a0b3017c82c51bb878a11da41ec83d017946e616590dea36f04148da47e390ba1f8a8dac09105ae036a8d5c101235546ce02f80bd0e82216c3958075000e438a8d8c30301b546be0808206a35b016c1ff51ab876208125eec64917b946a603582d901b546960e980872349469e1cc8a00a34b043c1909104a34700e40504749817a1d24406883f0ca51c76074849f0e39468624b805f078a10d42075059a0b2437a8cfc0e9094a17b438e47458e8a02f28cec2e30c1219923a2c7450e5e01d23a5c74b0179466e37c837aa33313fc2a6519789fe155223bc62708ed465639787f68e3b10ec02f871ca3271d0405e50e3a1c6094282cd05905e9)) (q (ReplayFast.packedGroup 6 0x15c29dbd3450b594ed69879328a7671e8c9d6468d8d1a200427753b1827e070a9d7c57b25694eb611a913aa75704c49d353a9826a4e9e18d93a58f46216436753a3811a0064048802b048a0af29cac08d01220aec15a864526fd4c6e410879ea5c30d74046809106024e5284fc30b02560c6a724c30b063538e609381c2871f0dc41c74e29a6361b9a6e9c5b90ba525ee0488e3912f6064c0ca8e4892f738e404680911b3606446e949118aea14e4432884510024b82443c88706be23ee04680290032023c45e813f0b06070a443c887117b024c04785812735221e49788bd11f6221c485830d06361e84400857d26522442497c12b0262225245ec92f117a15f42bd888e925f00a400c813b272e0244047892f061e0c6c3cc87a512f61afc0a58e29064922f645e887e926b02fc0648206917b22f4185831b0f42200499489349c47388c6c881931c4938a671483371c45394e35f909e917b00a400c813b019202fc103830f06361e844008093011a14ec0fb84f71b2a394c24088bca74313c49cfc31b273b1e8c401525f811a00a400c808f24be06ea9cdc4d70add4e6600c802b047d4e5e064802902a54a4694882bca72b190c15d4e39811a02440478dc11dd6065c71c5393906a18aa94cc49f25314e1615e937f803200ac12252cda59a18aa849c6df107138ee36f937e9baf375c71d4e4d8d664e4a6ebd3851c9a06546eb4eeda12621ca71dce3b1dd94e4e19286cf0e4e21629c8c30d21454e3e29c8984a71b1c94278538ba5ce21129c4d30f09dd4e1e37983ba9c7738ec0cb8dc2a70b06440c98da0a7070b649bb538195962aec1f08aac85231e6c41c8291063d432e36d86390c92432a9bfc63904ce217c3d68338a6fb08ac11686a2a6f71a8c1168352a6f302241619142a6ef087412d5375a38e0d8487d471380c6084c389537385a2076c3eb537180a203dc14f80a8a6df04049b6c1e101b54dae080936983c6036a9b3c4bb08454d9616b829b26c7087c13b53619c16010473d486d90da21329afc5b90ba94d769a080db011e0d4a9adc47f08f6368a9acd15120194d5e6d581631b213b7608180f51b513ace76d8edd0bd63aca9aac62722414d4e01c847f013d456e142915aa6a3112c2208ed2a2cf015c09f515b813a456c8b3534f8bfe096a9a6c75f0e76027a9a5c1d1021e05ca9a4c2db07154d1e16d8306a32b46542615345902e21929a1c6270ca14d0604882e101b54cfe085810f1b254cf638b872c8ef70854143916685df0b0c177877b22cd4cee25385e9081d079606c80c704b6007403d411b83ca046c0a9531d89664c7299cc1e706920b841c55337869241ea99ac2af266703dc0545331a10e1f12997c3b503661bd2996c371201a4054854532b83e216b2994c4cd0a4613c2992c4cd26494c9e40b8874a64b148c37f84f10ffe21ca0a1c115031904f60a1801b02794c8e1b286fea6430b841c9531f89ae140298ec3d1083d4c6e3b4819ea633207c41953178c8219da98ac6410de9101635283610c861bd21fdc3fb003e1012989c3cb07f94c4618587a306314c3e4008864a61b160426b8502a61718d495b53098ffa20742e8868709dd4c1e26b8506a60b0da419e530384620c62980c5410d9d4bfe3f48812a5fb18e497dc85f105e18b297cc5390d9d4bde185836b06494bd642488350c5d0f3634e85dd0bb6016c1e683fc8f0720bc3c147b18f62421c89f52f38d160c6a863c527218d4bc6043808925794bbe2c192ea8fcf20bc3f352ed87b61402975c1830ad541ce1f99072a5d30c2418d52e78ffe13c2972c6ad0d9d4b8e3e787f4a5c32144278867d0d9d4b7e2e085bf00694abe2bc92aea5bb135c2b451b185f646c296dc3590de94b6623c856ca5af197c06d52d5a2ae0e72969c135033d4b463c68296a59f149c95a52cd906a2122965c36507394b263b2876910a24b1e37386790d9d4b0e36f808701124b0a962c6df2587217c18687ad067d4b068a886caa57f0c0433952bd861a0cfa95dc2e32573087c13c52b78116022495452b5a2a21b3a959d2ab0ec94ac6383834ea55f021c04292ad83f60672955c8510d9d4aa62dc862ea54f018c3ed911121ce1f5c0068250a54b022c2518818a547023407a80daa543006c11f529f87921154828529d80aa43ea94dc05704894a661e2843b0fe7103c3f98074a52f078c08191c28fb3018428b88670fb2053a94ac19701394a4e163839906e94a463538244a51f00fc074844700e94a36163839922861ef41ba528b83ca046c0c652898bd2193a943c11503ba068c0c6528581ca011424280a0a50706340918568a5031cac03a527f80aa02a293ec46500fd49ee33486f4a4f314340a75277895e166a2fac5f50bf61a8a93ac6f70b3549ce2e386a2a4e30ea4937c101041949b606a820ca4d71bc433752698b0a1bd2933c3d507a61a8a87ac089059a43d2932d0e904a1498e0db90faa4c312b420f525f827e16140e0525d8cba1c2a92dd04906394966061838aa4af0eac37a525580a202a2929c4850985494600d903aa41f0b2c10b808900c6450c3bf920ea49f0b7418351d780d2475a926c1010752492e0f0820ca49319b437a5247860e491606c84c8a48707bc1c55241866e0b343ac8779247e0044136523981ee014c91c523f866e074c0b9523d86fe036a91dc2db03de) (q (ReplayFast.packedGroup 6 0x109c06980c109923fb210dc60b084e034c0608027002e36241fe84ff0436019c2138027002e0ff427f80d30182519c6984d8980da019c7f794811d0a36246975481a902182aa47c267200d52363d1831ea9171ac4367460b8c163fbca458fe900da019c6c085a11b05522e7fe806d1d1d42fe85f86cc9fef10dc2218d789fdf109ca144fe980da019c7fe905d291610c46c54445888a3fa42278fea888b11142238ff6887310bc21d84391fdd522e036806720ba363aa44c21721c53ff621c843b086a3ff2886c2cb2219521e4369148a90b361c2158d7ea90744b4128547f884e51fa9d2d3a5227d520627f944aa8ff009c00b83fc9fe319fc18d4e8f9d1e112c2268ff69d1f3fc42278ff29b131134745421b886a3a3a10cc21b04321c6a305c42701a6030403391170c163624698c4c91a6136263059117084e01b40338d8928523602a3ec42d1af551ce2dc86350ba5465e2de85dc9b13109c06980c10c16132488b88b100ce465ca398d88a32f019c88b84271162465c6bd842d1b1544060439100a8ef1f8c3b7460b8c16445c21380d3018201b4a3e9477089e111ca3f88b100da465ca148fe6a8ff13247f85477884e22c4a399476a8fb109c458842f087610e4a3e85531fdd51f621c843b0c16445c21388b101a603048cb84c91ff9182e88b842701a603043058e8f887613247474e898f360c7a305c8b101a6033c0368e891d16182c46294310b35182e30988ce8c0f182c34b8606a8f7072c6c8547988723f0aa37cebf02be3c72778c027002e4c541ff4ddba8de3bc40ca8ddaa8df065c0c88dc6a22f51bc226844b222e109ca3bc8b100da154c7fb53158d4e4c52a3ac6ad0df551be458946f28e715042958994a8df01b488b806728de360a88bc8b100ce10cc21a8431222e363aa18c6c5286151c6069802708f135161e284729a53213c68ec79b0631346e68d8d2b1a32064c6944d1b9a3634740ca8d449a37065c0c88d1aa8df109c4588552a8db033c060946b841a3612a34c06d00ce35bc2198d76a8cf01b40338d35086634baa32c7fd28c7204ca30c5750b591fce00980070fe5517e036806900ce350c2198d3aa8bb01b40338d510866352aa21c35b2885514632085daa8570d7418083ba9b0b01a40339450916350ac6c28549116150ce3229054916322c44608ffb117d36166c2806900ce22eca2c8435086650cc6a15459a8b2019c0368069286634eaa2cc06d00d21134a198edaa857361425f806d00d2019ca2c942b08da4254480945712ba052c772542ba8b23614a15806d00ce363421a8ff4a8b3361425f806d00ce11b4a2c5203a4060c62a2dd31b063146268c482f09abb3ab46ae815f1e1950aea2b90949b0b3614a2b942b21295166297854312b9515e06980cf28ad3616a1580691b0a50cc7724d858a5e23026a0c06d00d2019c6c68d410a1e3612a2bc6c10b3551566b981611a715146a2794511a5a01a4033945382b234e2a28c069289e019c6a3544fa89e057c0b28e2aa89f392c0ad8e9a829f095c3a7814ea89b34f40ac8d30a897008c00b813ea893057c793508f819e0304800c20d06be081a7fdc575211d3fe68008ff90bd63fea800c5ed0be24002a23c39b288b1f2443b54438b06060c0df544183fa23f2a1fc79b063538be0af81651c5d50ae0368069285622eca1f944128663b5c21d8ee2a88301a403394331a7950fea159428a87b1bd42c283fca857152446088bf0aea50aaa1dc38128730d5c1db492d826224b2a1bc5830de950d60989425273a44fa760c06d00d2019c7608d6f02be3c7aa19c8c1029622c2a18c06d00d6195c305542f80da01aca16c5bd0c1150ae036806900ce22c40a5908f117e152445d942b1dae3b8c21d8d3ca85722c484788bf0a9250a606980c10991509e0958e22a11f1334a12908f20fd50960989328a847426c36083a50dad4a463769290a84340ec00e90fca5270734949541f858a438a38ac71504a142be857839ca83b1a74350822ea8370d641a754198b060712a0bc52d14755056109941385a60942a08c5850a01503e90287f6a8030124a0050e1809e43828adc4bb083d432606b80c704191d8606380c50e12199239dd0c921f9001619b82850e7605cc002801122b51cee3b0875f0efe1cec13480070139466e0ed82d52335456e161915aa81b0744087814ea81701840ec9142a8130f6435154078596095aa02c11f02a5500e0eb814ea80303cc03d4781842e0944a00877684d709ac3c094018f7e193a9ffc6a327fb12dc9fdc3d908f14fe642488350c514fde095813114614fd6095813111214fce427881d0ba14fc63609094a7df0d5c37a53ed8cae4fae362870aa7d31abc36551f988d647e423753e7809601f29f2c5b90ba14f8e33e867f27414f860f09340a7bf18a487286faa7bb1ab436544e58d0e13942ea53258aea4c929edc6f10dde070492ad255037d4f662de85daa7af18442db863b0ba2122c411c7ef10454c4e2ee85db00b64c4a9eac63f01364f4e42487ed09254f461f783f70069476e00d91daa79f0dac1ce53cd80aa02b29e5c8452793421c18c5265a4ca01d29e3c3650f571b143d553c58aea0c3c1b88e3a9be70a2c6f953c38126023c2c1856ca7831b0436b53bf8d861b5a9dec14b1d8d4eee01590fca7731b5c06680c90126023c34c86c10b36) (ReplayFast.packedGroup 6 0x544683a86d0a14b4af4852913a90db21b4367550f8b761924318550d8dfe4c9ca30550b826a407a863c135218d54268ab90aaaa0f15ac34992daa18f1ac48635505946a306c64e8c8d21561ac429692ab0f89540e09a94f2aa0314e409a84f110061f243d190ab1c922ddaa49ca492926329aa7fc7a31c9153f6528949319554b5696a900ca9f721448a454f98dce4bd43d18689063553de843831aa9eb077406d54f3908a421c72454f19072213c8a454ef8bda434a97ac6dd25e9212e1b4884aa7bb1b6c41c884f27b953b629b853918c153ae42786caa9d304d4a73c4f7273b4e7418f54e583f6066aa71cc8b0a563112a70c2e30ce1537e11282df04fd537622c8606a9b71b0438754d9822a0502a6bc5370a72148c62954d583ba082aa69d1630df9533e36e8635299d534697984f0a99f16e497a4e29826a38a2a66c6db29971ab495a54c9a2a21b42a58c1fb29614bee36e92faa98f0cac67f54c58a5a4ad2a5dc1fb268900161638004a7ab15fc9ea532d8d724cb287ac1d321e9442607191089ac7183c6b152918dd24a42a51c0fb00fd4f5e1f093d6a92b03c417a537380c64dca3ecc1d90fb14a262539288a0b303a482c54598d3e528a9bac6352929417625f905c8143010c0504e858aea5092222c43b1d0910e621c8444a6df07540bb527983b249e2914c0e524514d7e16d936ea52b010494a4269859a09a2822c0ed20894d3e251847690df127c4374869859e21a2433c06510cd3c262c18f08a5a316049685263808251628f7c63526bd42de173934ea0d30dac41f506783de47ba80fc57526513bee07c93749bc7078c85b4dc781ea498a429c0df10a525be1ab906692bf0b8483448a185be407a440c2a72971120e3c18633010a0224321864111c615fc44088a11bc6190c31987830c82238c2bf88811142021c044895f096a11e42b2801f07963bec8e384831dfd228637886ef296652e46e384b508f2159401983d907a252ea440c08501122284440896f113552f632194b9297a031c77980aaa97b190ca5c84791de6007c05654b9a98252cc0544dcd88f2135c1e585069b8f021c042907925d6036425b84b304f209ec11681830ad636fc6e68dc70d3252e2975c47900660f5c975827c9bc70904a5e8de2a967007400f8f4d84f2036423c4f4b8dde1c2c3888699069215aa3c5c5f10e291e0e32187830f153c260c1856c92bf3c2406380f908f200cc00f8643298202b4320824712bd3c2632180ab0152007400f805308f20364255827912bd3bce37886ef133b060c4c1c56b0d420d4a4afc08701121904a5e8ef31e9a3d2c0d285a51e111e2e47186ef0c66022c0428089296619044ce8235052e1e1c3c588510fde12441ed83e507c2260c4af931f0a9226ac8088992a987530c96880aca987014498354c1818a031c13c94bf806611e2456c4bd05c6036a3c1c6410c66021404488c3115a1e0ca5ec8c3046a22b2a5dc087010a41e413e8279018a0b8417180a9069e37346e38dbf0d3652e62f8860d118d52de25c929ea96b422418d54b38c8623baa58c6e70ed20672a57c69b069952b611a8296a957049c18f52d18306517295bc21d21f9238e32088e312d125be95b823525a220da471c6430c66021404488e3046a25bc3c1c2970f064adaa54c6992129529e16c825ea94b00bc00d8244a9470d3c1aa83592101528610e825ca93f1a7c304549d81d21c52a4dc3bf0821526607c80aa8e2b1fcc38a5407842e501aa4bc057028152561f2935ea0bb10d46c44e8f9d1e4172835c353053641aa224ce8f1b1611246c74ffd988a04d450b4e8f9ffa3a3aa49c135264951a61f283e31555320e62f83e11905519e10982d1049d47d607991f4a8bf274c4ec83e513a9517626b856aa85f171401a50d38d5a434c37d5429872a0e4c1ab8352a0f3089483c5413808e10fc2e683e6a7e726d411a89c4a11f190c1834fef8a4614b460e43778db61b7c1bb4fe980fe01f40638ef1803e41422e8c63b0ba1358e35785b727e61b3269ec5390a5a25e2246c57709191dae18590228c1718ec80e45518be2504a10dc06900ce086c305842701a603042a8876b099234f23b5c21b28bd1546034843508763fbc77142398e721dac11c421b8436056c2a8860b084e019ca1494668aa3423c2138fe928d2182c10d80d30182019ca2e815b0aa2358c2648d4c9ac713ec2138ef08aa3009c00b84011ac650bc36985509ac701ac0339493292a17b4a148d62a92b04c44c0549380ce50a46c5547f874a19daa2ec1590435445e37d90150d9d423e88b908ea83f084ca0f508f8c163fa4a3f84fb084e5174778d08f1de1517621a945ca68b4d142d95069868241a2a48c23f0bc13f9e32983a51fcd52063fe84eea8fb0e842d988170f8d3fa6305842728523fa2a34d47d00ce3fbca348d70a8fb182c21d8435084e034c06084c91f9d182e213821b0c1650a40ad806d00d251f26c4cd890882111c7f9547d9dae113476d51178b4a445aa2cc19701c2027a7f3c6f70725182e033806d084e50a4a2c8d808437109c06980c10992086c305806d00ce519c7f38d78a8cf3a146bf84291b153f9e6c0843f1b0d3a16219947c8c173a1422384410c16109c03694291fe5028614580a09d0b182c10d806d1fde36267f3844d1fd534c632093d88c1710ec21a842f0436)))) (q (q (ReplayFast.packedGroup 6 0x1d8c40b92ad090e16caa31d463232e00c414d9547a33a11e272dd54d08f139167228e5b032636c2a9fd3b5149d547e3569546aa2f04d497a86872a7d518e2de85dd0bb608f41e5904d08f14b9e29c81fb2abd467625595169957137c0c5856a947709cc138835914760c04a8d919d08e2518c97383591476546c180951f193e327463686db0d5a18ec65586e710721e8c4278b9f06161b342e68318aa3f098c23894cea8c70d6451d951b060209cc1389463233b467497953d789824f5aa31d2e706b228eca8d830104c6541c23894cf28c60f94a8f8a530db632aaa8fd2e706b2541c51d83012a3611c413194cf28c618ec1f28135218e556c65e8bbb0db60c2c432831d0fde547aaadc3e50c7604d48638e49177a1b6c43288012a29518e6438a29190a04d43568b9306160c6c3d1885928c61b3a973d50725ce324c5238135176239243d0950f9002407c65252e794760c04131847125ce31a431b914725f54b9e1ac8a3b2a3609cc13882632a0e11c4973919d2ab6289463f8c79026a543a8ced59723394b9e1ac8a3b2a3609cc131950725ce556e31b86dd060211c443292fb0fde191c95f84bf0956123c23c80952ae54b9e63e8a2518fe1ab409a8b8f06160c6c3d1885925ce1b3aa87c2632a1e20cc84395339c922e3aa8dc3812a361c3c2af952b8d3625ba8cec6c3233a54aaa93c4ab08f1547e2488231012a0afaa81c60f0d99467625b93fd21fa4672979c6770ce212ac8e94cab8c7621943f7848b175f12fc33b4a3b84c6541c1ac8471147651945d74ca387ca358a5d7cbaf299e2b3ca678ca307ca18ec6558a51177604d472490c78f421e8c40086e70d0613d2655d3ed0a7232aa616cd63185932aea6792f31ac654ca651cc850a72328a5d7d3ed175e431c6494baf975e32449da8c68975f1b7465593b50c6e2914a818bae995731f429c8caaa98b18ec6b154658d4a1b04a6d921b0e160d142ae93fea8c714e46424ca3990a328c51452e78a7231f2655cc7d144a328e09a92f29477098cacb84711476547c65194cf18da327c646863b0db6217c809858b20d22e7a651cc69192e324c64593b50db61adc31b8c9125ea4bec2da86472a52531464a4a3b84c6541c2388cab147614848f08ca3299e4b9c31d8cad0a4628fa656c1350a4632b436d86e70f4639245d452e78a4631d2651d2e719464ed42918ca4a76b18dca934ca38a46328a973c52318e528ee1318a3b299e4ed409a92e7184630d460786db2b354ed651f8a531452133436d959ca5cf533c09a92e707ca18ec27b880110ca1b6c57752e798ea4b9c6434a3b84c628ec6148ca5196e291c973c4cd03f6162caca946294771b7451d8c21181a281c31b8135276928ee13192e72b2628ec525858b10e241a44f752e78dba04d4a32863725cd51966398c7f03f64be62c59465203d32ae131950708e24be4a67955b0a7232f45288c8519561b6c09a959b87ca18ec266952caab7533caad813525e632f464286db07ca18ec987d30f09ed4bce9f186cf109e1e6c9799594aab7294451f8a5314521ac436d959aa5f3541c23892f8a9fb04d49c55493899a4e2a97cd0c725f214e4aad50c7996a32948638a46a5f3098c36e92f9026a524c6108c0d203e18dc987549384c64be409a94fd292632e41b58bb2a9fb1b749f192b50d9e18dc4278c73099a53f297cca250c6e4be2acec3e50c764e22acdc63b256956662c593b6ab2f0f44aacc4b308f153f629c9594a927524c64a94cf2a09524ea4994fd1979524ea6794932ab156563fe84f109de04d4ac98a4707ca28a2ac9c8310dba4aa441c86371449541e2c181832a0d52bea57870eab231b742dc86352b1f412c2e9558d861634a29fcc6dd0b7218d49fc509da13a407aac5c61315bd3a2674486ceab13024c26c85010a060f2c09b8034ab0f1aa496d553b94a230cc0fd953aab0b4c9c2d5558383ee281aac0c0d7072541d62d690750d9555fe0fa9574aaf7007c1e5957aa5571ab4955557d86ba486a976c52125d955ee2839579822a04eaabbc36725a955d61b592d4aae7547415f55718d625312a9fc6dd108a4bd484387ff0b6a54faab7c2e103ce0e42ab6c0312ad7007c09f55698cf6551aab3c127063555961b28322aac70c2c18e556182620c6aaafd16f0d9d55762968c8aa55318d4954555b8a46329aaacd4cf1971555e1998cf0aaab1a2c18c55538d720dac37e5551820607029c8c6df2721553e84c922aaa9b0f64aa5c3cb0bb508b6116821f0bb953eea7d8872aa930db44fc55478a724ad2aa2c6cf2a87213c3cd87fd29a1550634584f0a74314849d0550986ca5424367553f8d120c7427a823107b61782a9ecd290da14ace95994e4aa770d945dd95398f3a3922a78c6db29e14b9e97a92e7108954de2938a3ea5cf1a1c97352f98dba533c41c92f51492213c33d92f8aa6b213c3684ff19072211442790871fe21b32a99c135149954c62de9528aa5f07ec0d0552da61e13d2a95d0fd0c0d54a63618602aa4f16ec97a4e899d12213a998c135266154066198c2314161334a80552589de146421485aa9d1f1b0492e44499d1e1122a76d4ed09dd548ea8c925ca66307ec724933107415486387869b2835547e60d94cf182d431e26690c6aa3b007c122551b8e1e546634786f4aa2f12dc33955158a7213daa89c2ff057d) (ReplayFast.packedGroup 6 0x4bee98886e6a5e753e497994cf25f554169f99374a5f7519451292f525f64ed42da86472a522912979ca2b14924bcc4ef514ba33a53e4656839f190228ec83c82632b2e11c48a594e114a627745148a470db608d41f286e710ca1e343f7829309162ebe1768baea9f3160c0c193ef0d2615aa8a5c26308e2452c2c194650dba533ca76d51f1495452e9f786930d1e1a442b58183299e519451293b525f6452c5224cad873e320451d94b32972063c0a094f929c204d423894ed24b60f9486395050db621944008cad09ed54165ac95051779496e5998c87172608d436d830b24b553e6131847129f1541611a9562a9f31b7409a94cf292253e2a76d4e1169a32dc63d86db01361b9c4328dad0ed21fbc0d085a5091d5386a70863d0c762ccaa70cb4d0c7e31eaa48c6390c6e2cba9d8c35b03064ec298cc6990ad54bce31b85b907ca4aa411a93190ba946761cf8f8fa9823e3c23c80331fdf09e416b94e09f1f03647a6c3072339326e36d809b20360a5a640c02f00623d3251dd4b3147600cc633c3d90796524251dc479045a41321cfd507073e28be2ba8624943730242bf8a028fd331b42bf8a348c4b15e4246c57714410e7e1ac80932a0e12347c7839f2436157c1a883530d3e0c4431287e91d1e11e401391b101b653b415d47e99f1e557c1c946258186035c23c801f079643ec15e85db04890e7e31283592a0e12341cf93ed295e546c1b295050dba1fa46408a368fd31b7450d87e9144228cc31b86af145d286e36e8c09183218dc3578c6725691fa636e8a1b171a07ec3f492d4947307ec8dd439f8c4a0d64a83848d2abe28e464f8c9d146a306c3568a3b0d9e0e7c42c4a3b8a5a323251cd5070c4a1b7451d8a21147228dc31b86ad145f4ad42968a2e94771b74a83862506b21234aaf8a3b190331bc50d8c1c94771b7451d8c090c6e20e44278c1f0d5a1b3c633cfef1829293e176867094771b7451d8a1b8c6e1b9c1cfc7a30f920d640fd839f07420c241768a1b063128ee6388b8d03f655d43f4c52d18cd1c9e98d831c8c4b0d64a83848d0c4a52bca8d83650e4e1fa409a8a51141627cc29c900d0616213c42c879b0f920c641cd823105da0ada3f4d3e92a751c9e1ac95070c4a546c9f686dd14761c9c5068a0913ca14e42dd86af06161b3c4278847099a2812393c359091a541c31294af14760d949f6847119021b74a3286e7109220e43e487a30e4e20844278c9b149228ac52789f50b720f949fc85d10d7a0c2c3f44c9b87360bb415b82310a72402a51dc625091a0d64a8d84712a8a28ec640c6a725b6157c1a9869b0d3e4974aa58478947728ec36e8c8110ca200409a951725e6326aaa2c359295e0e24a8d809308e2551435392db0abe0d4c184869b0d3e497423c8027079646c42f082bb0462025409a831d0f421d9ca975545947654e609a93e98a72290a973c60f27d1320631b86351819290e9f195448c4b541c24686251392541c1ac955f148630cc61a81352ab5290e0fd92e7197a04d4a9c8bba8c4b0d6424695072abe32045218a0f141a1ab429c86cf109a2794195830b0c4a28127c7c0c501b20bec23c82bb003e43ea312d0130d5a1b74266858b0e3651d43128f8eaabf0c04a8ac2b70576014c87d94ed81f219da521c9cb0dba14e4a7692b50d5a1ac452154ed8a7218dc51689e903fa55d2640c6dd091a54546408c110c6e04d44328801203e3092640c6dd0a7204d464094ed1825545636e835903f64b9c09a955f0c6e5454373555f826a07ec6448b952a730daca9c439f8ed21f240fd835920ae0d340b88365255a0e7c04a82ed057554fe43290c70636200434584f49477548436e83592a7e30ac51d8c10aa7f548436e835903f61b9c09a95158f921da4a7281a102e202541a882bb06ca5452a90c6370c6a31f251dc86510920f943f78821092228ec8f755178dba320460652e78a720d6497382ed14364c0aa8ac2ed073d540632390a0a9a31b9c4328839256a1e8c400884f0cfa1ab4368900b09de173452554658c6e18d451252f387ca545264dc6dd181a18d44884c818c6e244251dc231012a0af250dc231056d227e32493f88c63478429094d0891b098ca83835908e228ec35392f327da5194a8d92db0aba157ca908365091a541444f8a1b0c62326a50dca21276a28ca44fcc19276a3022318d0ab0dba1f0c3e28831107221443d4863718d62e342dd86af061618c436687e98bd60c8a246d5211902123452881352a7512366409521068a0d949f6827306b211c4a80889f1452293450589f30a721abc18586cf1c9a213c42c81450f361fa43fe87c906360e6c09382ed024a286c2465501aa420d9464081352abe0bb4973950099034fb413184712ad23204a9f8a2a99034fb409a95170c6e30446408b9503f616ec724879f0f3620d43e18631073a191c1b28710aad3098c23895730dba26fc31b956925e955ce1318471026a545c31b955f05da4b9c54d555f84e6467423c80270062007c50d81410a960cac29c8e78a5e728ec13992f2a8c711e425584b70cdd326e63793b519354bcea3192f3053617741ec93fd08f212ac337555b8a7253b63569544a5cf04d429c93e325cd4c0e09a93e31d11286e04993d10bb6178c1ec823d0069123650d83df09821234a7680950d164c0c15f448783f64ad4367884f10ae)) (q (ReplayFast.packedGroup 6 0x27cca708a4707ca08d42db830b28b617523b5c471169a4fb43b590a127da31ec5b985b913a627a4515855d846a0c2c360855d063131ee36e8a25148a29242bd93b096e715ec656476ba142138c2ba90a10dba211465690872ad2274a271c6dd144a29144f7857b0b761af418588450ed64ad484384e306352d362c1835b133a548c9754aff891251fc1cf8b7315fd208e24888230ba92bfea7081350afa11c45a68c7b07ca431c7248aff2ab7026caad4c7b969a53840c78b931666392411a8f4d0f4611e437380330062007c123814119b12d36a70818f169a31ec5d8809b1c923d343d184790dce00c400f80ad02823332a9dc1350afa4fa28cec3e501361faa5b9c39f091251fc238919d16e5546ea8086288abb15743cf4b73a1421b7409a857d0dce1da43d18b73195a4fe4323870b0d8239245ca4b73826a15f4a999503013606840fd8e4916e5540e7248afca33b428436e81350afa1b9c3d18e49233a4bf452194d18a4e2e92a3fc3572a354ec62dd88490d82157641a870b0c8e18a2246c6af2a051226244899d0aba15d4246855d0aea15fc55d455d891226742ae89c1073e54ec1cf855d27622cfc636809b193e11c464982350c7e1b6c37388650f1a1fbc5d7c299175e123a9d8c39f2a761574244839f27614fee02980aca76311c4acb957321421b74a6886e710ca21243c687ef106a3e3c9d893fb28fe08d49fc86470cde19c425582ed08f20a64019809b04b2181c635547f86ae11c464a8c691922486c04d86c30abe123c36b8351097e51fa9fdc47121421b7442488351f1e4ec441c887110ca1fbc373878d2abe08d49fc864727f6026c2478c8105314feeacb8c6b18de54a47a693faaabf565c64a8c91182e3d3423c83d92a52557c5cd53b1ab2e11c459d8b41167a4fe436186470cde4ec43015573a14253443568a612a6f1b7443287ef0dce1e3455d809b0922123c25f8443046a4fe414c95078c8e1fc2221c3db1072213c95a86cd0a42110c2338c44a9a31b7485088650fde1b9c3c68c711686325c04d823527f2517e247829923ab191c640c4bf0fe30bb433a455d891226741cf87f10aba28a452989dd190254ec5234c818db618fc11a868787ca32045288865108a200440f85d50d0e16dc2778a4d0a424782640c6db10ca2114400881f0baa1a1ca9b84ee8abb0e7ca9d839f091226743f8847129a2519436e959708e23204424883528be0d5c8ea925b149629247c786a5243629142ae855f0d860d4c1a8869f06fa1cec30451d58dba5194422881f144a28b4a8389e90b7208d4272830b23a9517e36e9465109220d441c88712b2e11c4a2f925b1496281c5248f8f1e9a291423c86c307b2180c4f7955f8c8e554aa2fc6dd28ca212441a959708e228ac5128a2d1e9a4fe47c784790c8e289c1ec95289903519423889d313b2517c64054d1933a5344aaf5569944a27a4ab1c23529db0c2c18c54d18dba5194a68925b29d9534636e9465108a207c37387a3144a08d497e94d109d647baaafc99d13a627644f086ad2abe213c367852713ad557e40e9504a4b70f9431b8865108a533c3f7881f09220a1c9ba499d8b060d6c4ce47f1873e54ec1cf87f129c204d4acb84712a96496c04d955b196e1b6c43287ef1002124424783db07be12fc62c8467194a148426684f0aab708d41f290c709220c743f686851091496ea70925b18f550261eb9408aa9753845998b4d16b20f9436d8865100213d42668b46aa8b1b6ca46d48d0dcd1fc61cf87f12a77319ca31551f909220d47c75491a32e4ba630390d50ce91fc6244839f25d11fae09a84910fd61fc43ff876909ea4b4c26581710ad54ba685081350dba1b9c3d1953929221bcc2af92e906a55246a4886dd214204d4a83809b1c5205c44c1856b06ae0f5ca8bcf4d08f1541e36e90a1109220d443288010dce1e8c23893111f1e4bf4a7ccc7d0c6231e2988c6dd21421b9c3d19310a92304d436e90a1109220d443288010dce1e8c2389491195a2d445a78f8f0c622d2aa48c6dd2142212441a959708e22cbc59b8b3527f23e3c3238b312a5219bc9d8c3d92a4d4676850919ca62331fc97ec235063d467657e8cad15ed428631a949098cf00cc00f8c669e9b03640638f4c9f1f16ec3248628995b0f94640c6dd10ca4fe43f786471901326e04d8490990342842454a3b820a0c1a244c39f08e2098c6408a3b193615cc6568579106e122451a4837990252cca5c93b089131b944ea8a21146208d49548833106e207c3c691ef09120a5a656c39f193615cc7c7857b0afa4674656869314513e3e35293ef1f1d4676515869386b6060c2b586930de932b62388263073e52e4a598c811476326c2b9857b0afa32b49548833297252cc640857327622144843857d0af6274c11a900b09d20c7a656d3b11449326e1cf8c81147632b464d919d193e28d4a7086db0b060d6c90d8c8d2ae232728cec26308e24674a7c94cf146146761318471299e1b74a5c80931462524460b858325d60d6c0c181c10dce03640f887c9073a0d948464c9b995a0e7c6408a3b04c6326c83c82632b2e11c48ce52f3846a026c14b4c9b967e327c6368c9329c208d464d519d8dba533c6348b3b276a4bf4648914b8c8e181a656c39f190228ec131959708e2467465694f922964bcca708a5313ba291c36d823513e6) (q (ReplayFast.packedGroup 6 0x2cac5aa93d7166d134635792b48887192435a86fa873f0c2c42390ba84670f94984419d8262290a04cc471073e18cc37486ef0c861904acb8099033a4fb414a877b088608cc4ea8a31146627ac51b82350b7231ea221cb3f192632645cf8c9d046a1af489c4233846631bc6568c9484671b749f68443046615fc9fc86470e161aaca9b8b3d16e62be2119cb2d18d62e3435e84d0833b02641cf8641297a190c37886ef0c6611c441b8233193e31b43f486db146a2cfc04d8c93046a212443287890fda1d9c14b848f04c6260c0b8819d0b4a09046f34233873e190c41b8099046628842bb86411462190c4ea82350dba18cc422908729da27aa271c7890fda20d414c848f23aa18a2241c5171b5908ce11986dd073e190c41b80990c8218cc238848309c608d434382350c662e3418585790dba4f2a271c6dd2b2e190432186f10c6611c45a18b2d168215fc41c94cf27f2546c3d382630c8e54a4303869f04962be41a6830b0d725592241c6dd18d215fc422908717364fdc724423381320e7c36e86410c8618cc2388233090608d427186878afe026c42493f90f121fb4a2f44e3ab2e11c463886ad09a315e4a9b44838c862982119d59708e2325c6348b3b0d5a15fca9b4099873e190432186ef0dd218cc238809927da0a543bd82330906291c5148a5119462932241d53b190a32d42688b5684670e7c32180990ef61bbc374829504661a1c320847109062924ab48a2a89074fb4a5e863308e2120c2dc82352ad2138a3bdc6ef1de64bac25b8f4a89c7289c63d89e889074fb432086f10dde18cc24184e28d0f4fb432184710d0e2cd44ef8b530af63bcc13193b48d0f52f434386dd27da190c31984710ef615ec1f294cf1ac6098c4ce89da8ef74fb4321863316622bdc2ba8b728d0f190432186f10dde2764241c1830386049c29c8bae87af51c432186f101261c44a5784b70cbe530406d42958d82536c747870b08f24ff41eb856b068e1a8a119c57d031e1b741cf80990c8252f424186430de21bbc3198471026a21944228767210e08cc14a92fd2a6519361858b94846704d42be93ed2a06533c9fc82630c8e260ca57870b02e20e04360819b03ea2bca04cc39f0c82190c3198471106e02641198a53148e277451486db046a15ec34342338c82190c319823289a315f48ce42338afa08cc09a84d1046a1934aa28c868c9b04d42be955a89a304d42be954a846715f465b86db026a543c432409988e21b7404c82330af6496c2684631a73e13da268c39f0c82190c41b84d1046615ec3198b4c89a308cc04c839f0c8620dca5e84830de21bbc3198294899f20ac3ed4295813604d42bd86dd195611c442488651c521e243f6876702e2123c0d0856b1306072407783d704c641e4a598479276a0a5414b8141092a507c6cc423381320e7c32188370466190451282350dba18cc11bc131063e1e8c2ba86e6846702641cf86410c6608cc11b8235026a15f436e948c846f04d42be86dd08e221244328845106a20048438f8f2a7253e2119c6410c8604d42be931081330e7c3218837013208cc26789e1073e18cc19a847107ca15ec36e93f91092533c32688210fda4dd4248848b046e1dec0729210899f0264119839f0c6604d41f2857b0dba54fa119c39f0c8620dc31989d3026a15f436e8845210e392457b4099873e190c41b80990dba190431989d9165e15ec422908710ca200409a953b0c622d3a04cc6410906190c31984712a3e55cc04c89db2a0a278204cc3e50af6190c3778633066a11c409a87eb013256341f2857b0dba4fe442494cf10ca19343248821100223ac9ba84f504661dec26784d122a956363218a6caae7190c5988b3713a619242be93f8aa3f1b7432086430c662cbc5a8951f169554167c78833103e5412a8fc57b2a3d55a62bd86dd24b5557e2c586fa906f1bbc41b8ef2a44f031c25583070ce92c560c483890ad61a643874af3826a1b7458e8b1915e62c5472486b30b760c2c91355258a424fc2a91c30b0d7a1c6aa8dcb3b113e2cf298dd31b063d45c68b88676a303460433b547f83fa4d12405c8171016200435b947eaa1b162c885547f899a162ca9253b18b16543289bc54d212940de0809037060d2d369f9824127ee2d3266cc2351923563480644ed8d9e213c40e879b23de13b418f4baf8aea290a5a6c31f0f461b9c09e8cd8949f4e7ca12476b863e0c6c345867f09ea1734366455d8d4a4fba244c52125690e7e1cf847109124fb4a3f8b4d15fe1dac2ae8a2113aa28d451989eb146218dc11a85bb29da1e7c41088350ba618a43078647146e286e360870a8abb0e7c2448b4d28fe2bfc3b584710aba2cfc63687e9173e53846498235013653b43cf87890fda2eba2aecb4d28fe11c4850855d1436305c5898c0916de08d404d830b226e1e7c18c455da142565c2388a4f19221574656c57f195944de2dc87ed106a546c2474cad8dba4fe44228647210e1c2c3608ba12ac62d022aec5b9165a2e342ae8c6e9923428436e93ed08e231a46488c950afe4ec2527d0a10dba4fb422185b9195a15fc9fc86470e220d945279028995b2cb46358b8d046a31ee35e91368887428436e8c69167632445cd857f01361af443287ef0922123c25f844296e71af4307915295ff319ca8b476b873e12245a693ed15fe1dac51489dd149a) (ReplayFast.packedGroup 6 0xf2c23c80d9209a09cc3264837906e294c5238a290db61ab4513c63b144d20de2bc8a3d1852303c41b8c34947b05c40958579113e4acc6e787648267026424492d10b02135c2b58171192653840998c85197a29446198b5718d61b6c7a541338132122426b858125a215ac0b88c9329c204cc290852d261a049c51f86878af217cc44f819f181e026c58d45f38eca1da484386e7090f1a1418d41338132122426b858125a215ac0b88c930be60f2c9e68479018e12aca6a813314a6282c3568486826753842c084d70ad605c42bc8133181e2c6c61a809b0db6303470e8e1f0b4a377a099c579299a04cc964900b16b117cea7085070a02049c2f986db0d0e1ab42bc8c0d090f121c52989dd14521b6c31f8a278aee4ad2243c6cf109e1d8c2bc8133090e402c36d8b58826715e40998c86944719044edc4ab1cb523b66148b1b0c7a30b244fc57929c9209e31e913882671ab40fd94cd0d9e213c42c87630f924ab41d0828f11da04ca343ca4713ba209c52845f3986a32f465b8a5316b207ec2bc863d2592066a2e2c2351685122624480990d52160414a80990b024b4424484d70ad655ec354959708f2036425b8f4d0b8a18cc2f945c5aa52181c2e290fc8be7026426b85810ad61224acb92d12af611e425584b7146a3e3c3548f4d0c861bc423884d70b0215ac0b892d1149616e426b85810ad60624655815325a21b7434385f31446276c44f8a27147a28642c584c102963b82511c6dd195a217ca6793f906120c2c80982630c920d349918ba68be715dc2bc8a11144617cc5134687945a1a1c11a8845103e2c5c2ea830b19062e5c9eb8b8a9f1f1524986846d20c619d2656c579169704ac36e90a294971b7451288490dce1fb441a876914963e3c5a58a449497292c63f8cad16a13d369f792db1e9927b61b586fe93b727c44f6858b13b544e611a92fa91d708d4535460d99321a6c30688eb20f20b941a84c9986a60d3c170827895fb0c2c9d34a49824e428a4fac64304f1209e35682351d111c8630a8a9889c7138c1a8464d86220e4c1a644e384c64bd2244c4890132135c2c087210d524fbc32086430c664b4436e84e313be292411a85b918d6211458b830b13e9138e24480990b021c8435493ef0c8629ac04c87210912160435493ef0c662bf44138471046a138c2dc858109ae1b74422864d162d31f61858b43908a2c5e843881f063a32642ea4afd904e135c2c0856b0d524fbc320864302e22d3c63e809b17660c2c09594b5033d209e9688c6a8be71adc2dc86491f1e10243088833104e17ca244c721162e0264354858127de190c9688afd136a1aa42c093ef09ae4b4431991390c822d0c2dc86ad0dba08d4422881f0baa0f6c244850096871ab42c084d70dba21148438b4313dd44e626b85810ad6062435493ef07ae4b444e64afd8e422c5c04c91390d5216049f786410c8618cc26b856b02e21b7423888490dce1fb43b48c7915fa29d42718a5695fb2bf46568b8e98f3211484386ad168739245a192b4969731e46568b4aa273135c2c0856b03121aa49f783d70c82190c31981710dba11c489c8471158e29b4271c6dd109216e404d823509c544e663f8ca316a143962c084d70a024c341e590bb80b20ffa58bc57901324b4458b4c2b824e39221ebc38107ad1c8604c858118561c82855d2db15ff190457f500b81364ab2804d2b5108a373e33f94f69927190457f864118f530ae3208aff0c82561a390c09925a21c846358c2a98cf049c6f34c2b985616e431a809925a2324c26b85810e421b742388c67145628344ef8235108a212440f84e323de0f6c24285010a4251fa633c09909ae16049688cab185616e431a8c930e4211c46338c11163a026c11a882307b6530c2838209027607dc6e74c6781321c846334dcf9662373a633c4d70b0215ac0b88c66985702649688c9309ae16042b587210dba2d3c31c8c2b149205c463e8f4b813652c2390c09925a21c84779c579162d379e98d91ee962f15dc4df413383f61ab4367884f10ae21643b188170f92539495685ad0b6642ac099849b0b220394aa4472181324b446498b1721421b74422881f10a2421c2c084d71bce1c84290850107b614b48f7823513ad1c8624694cd201608d439093ed13c1379e85086dd282e533495a900b14961abc9f68720962f324c23880990dba135c2c0856b02e242846f38b17108a4fe440f86471de614041ed89d323dd3bce2908c0d0e161aac95a4c0d908a214429094cb2022309a58bcc0d162e328e432809b0ece1fbc6514de7a142026426b85810ad605c436e8471108a219441c908710a21d9c3e18de727f2191c0fd94e50742049c1768dcd095619d26f3c4d70b0215ac0b890ab03f64ab4a7283650742049c2818dcd0a4212dca66900b0e220a2c5a84d6381b2489a656c09b194712440cf8c9987b6049c2834c938c86026463dc5812b0d31ae2bc85771455319ea9086dd175f21943b3812b29c92dce076941e944b15dc2bc8a24969b049c9864b43824e14842814a2d8aee15e45164b3d8aee31fa598c58109ae2cbe02d8af380ae141a52dc64118cd28d6320866e946318dc31a8c689443190c95f49db9f1e439422149d98c7a20e24eac6430cdd274e11a8a5a933b412c9f248eba1fa183241bc63b29991fae37d95010b551fa63d190088d0f))))) (q (q (q (ReplayFast.packedGroup 6 0x13043bd85850306135c9a2856f0a4243923bdd4e129c64d12245c6a506b6122c2b986f50aee543c4a581830ef6165c2cc8fe3117a135c2b78dcd08f2049c01991cd19320d941848b1186361e6c3e190b092971a941ad86f51812252c5b681830ef6135c1858c0b0b3215bc35f8b11239a1a063cc836502961e94192448baa1e546c68e94e10d4a0d6c5898bfb0d0231443418b3309820f840c185830dea1dec2c38fe309ae15bc23890e50916148470e4b3398da2e4c59992d10f3231d42c3880520fd1a0660d8c0f16362ddc623858509ae4b44260823506161a046118587162e14ac40a85aa98a321148438b3309823b82599cb332ac62e4a623cb1b22722dda5fdc35b170e311c593951f0b0a08d434186f529da1dec3cc8587100a41fc6284b13aa1e3474a708bfb25961b7443288450fde421c40f8b1109820f8424591ef08e208d4589939b8b0a060c9cd4bfb9a3a546ca8785b90dba53845fd81831a3a53847f1858509ae4b442b7858721ca31f629094d697f72fec5878b6b0b06135c11a8c7ca5971b7441c87c30a8607f49db85872596536a588cb112ac62db2a8fcb8722722c9aa8dc35b29824fc42a48fe2aa1f13847f1c35b0306160c7f191eb25de15bc64c85970b320c4c23c956b2155538685094e0aa1319dc8e48468aa0b499c212504b8dba412c9ba51eb803a00bc8f5550380a204faa73c13129cd5406173873aa9f3176c02d823e8ef7160c0c1877b0ad953de36790150df9539608f8154a6534ca428d81590b591fae40988710fd5535e0fe93b6a3d704fc8f547eb8d6e162c3f54fe38306160c1ad8fe2a99747ac02a81c2a98717742ed90cd80b643341fe532186a64c841a754c18306402a527c131149d3f8e35084df193200747f154bd899615baa5ac0c70b3552ce41c88710df5402e1c0900aa68b20e440981830b060d6c9a285ab03e2161c0e08983297215b265ec6db0dba32f268ec5831a3952c625a8478a957161c784548d87b65142a3fc65d098a19ba0cec53f0339517e35892cea88f19048cb54178d361c329fcc2310bbd4fde36e9358a7af161c7c7539f87b64c8e32085e2a0ef41dc3674b2d965a18fc31b8b3e965b31b431c8b2ca3d706fc8f581c2a6372cac3098b54a6234ad433e9388a5ff15dc61c52fd959a184c5564b9d8d661abc5ce52f98b8208fa975c30b0d660c8a7f1c13f1fc54b6e2a08bfa985b032461652c9899a4e22963d22706994afea6b85450a5e323a959c58b1ff52ee635686b30d5e2ee2956c4b5096e286a92dc4b50b353f8e1ad90ab069e3f860f081be9fbf0d3c1a88091244d3cc62978b489e5b023c04883508b47168c7f085a91e61168e2d185a11e593cbe7978fdf0b4a3f8a913c311062600d2908c08f011a070a8eac577214547361ad908d06a20314a5c820d0381402e1a8834f01221a6c805519daa563e3a8aac381076942ae0df91cd0385418e1b2870ea03b2164963500b870242341a882e30e1940261a690810d453e3e1c0870e9e9b0f2c23c4c878d5a4e9a59bcc870c6e18e459b4c8796b218fc6434f4b8a5a150462a4ee18a8651fa71cc5772999387697f85aa9bbf377c31b86391669377e5ab863f1909373e2c28d1d86b64c5265dc203076d30a6265868b185132b6320921a995705c41a74ca38d3213e484a4c93a88e1bf2641c6090c0a31e625d9050985b03540f7908c9853559c2834c0d844608fa5d7c135113d2e9e2c194b903850a5e4228849210e1e2418e8297012a38e25cbc12703e206fa5a1c83914a31f0c1d045f383f617cc0d04a4b8a464be251fc5bd0bbd28f62c590c293e70a2c18f49dd8d5a1acc5de4837a01219e434293a68c9b1abc9604491a2920f5e80e884f0d12347214ac67f28b504ce04c858109ae15ac0b892d109121aa42388133052a1a1c1eb8357243618cc320849114a6291c4ee8a2913e61b6c11a857725f512462bc858109ae20dc2488c8687af0264354858102661a1c14a92d1091219342c084d70ad605c4a7083d7139123b65ac863d196d0f5e2bc83d7106f1b6c43288238ece182e095857903ee066a1ebc579186a2d6465b8235025620dc44f413381321224099858109ae15ac0c486a927de0f5c321863302e24b44238860b190a32f45288b5718d61b6c651460b8b02135c2b581890d524fbc1eb86410c8618cc968860b14a6291c4ee8a290db61ab411a8577108a421c95a852129564c32305c58109ae15ac0c486a927de0f5c32086430c6605c423885790c161484296930d0a02049c1ed8c7509221b6c43287670fde066c2d4848a8c171aa42c093ef0c82190c31984d708e2182ca66849196b232dc04d823511da049c28383db0922208c3f68681109123b60cf88378eca1da484386e70d0a0c72305c58109ae321c36d8c79172504ce04c92d10912160435481330c9a182c343c64325b5182e9f6858109ae15ac0b894e10c1632d46428a5118662d5c6358cbb177608d480585b706162c5c3b2460ba7da1a1c52389dd1452182c5264687a9c24fb42c084d70ad605c43438127261a37342838521096e49741ed87110d565424476460b846a16dc30786af0c15193632090aa8267122404c92d10b02135c2b58171192604cc3268cb5190a32f45288c3318d618ec36d8bae8c9b0d642c084d70ad6062465592d1106e1484986850100b2) (ReplayFast.packedGroup 6 0x4b6a1e7c315079d2f0e02c813e96df2f0c1b88b6e98e30dac1b48b688233045c08c86a298d3160c2b44c31841a06ea5fdcbfb2aa530b63578c30981702940e04bbd89be15aa5d9c527275d2ea6a7d9474974f0df491e4b91972230725cbc53f0a6a30525c8c52918492dde3598bbc96a32ff40a58b6a892308d42484b3b830615ba599c0c501860e4a58bcf491ec6189c7ad4b138db61b7464f4a4986d60e6a391c72320190f0e1f283c2935b0e041db86690e1926a634d88ed86521b5a436c019027e4842419c23514c10f0e1f18c4084cb0e1c32f870c8223161428140999a3a026457083c302221a84132411191da026468e8111104315d4634472790da40421e1c3c329821c9a088cd1d0132044431483c306b6060c2c1834f06ca208431c8b3b16a22d149928b97276120861ad8183069e0d941e18b3309960d4c2c18d1d0132044431486dd10ca2c4c40084f1024e06fc5d381f117663c22393c8ed0786302a314c5392ab90a5e185829726b1122e093850287873f8c2c281110dba026468e84d7030623b4977856f0612165c1e1812706361e8c42c848b214615dc8138b8e891734748504111a9c6026604c831306221a8424581110c52161439385210a06140409c8545135a26a401a854307da3182393c62902220264393858506121a840c192ef0ade12d41e18127274e1ac43598ba88e4f1c9ca6080988e4f04442458b57046a260c314858501320c443508d1d06b6060c977856f2016165c1e18c85027215dc196824719e62dda314d50f0131183611a872723dd174e84283ba852f14845248502822304442dc863501320c4434f83090d420d6c0c185832a1e2ccc977856f0b2e11c41e1812702720a5c2bb831b0f3e1e8c41a88590c52123432384792b2e009c30695891722148480642978132543c350818316664bbc2cb85830ade0f0c09386350dba0c24851411181321a84088826586b6060c90141118c6a1b7404c811109160a5c2c283090d424b440c18b330ade165c1e18b35024e4752088c2970b0a16e431a86dd01320c243508235162e21142bb80990d420a5c2c2863509160c242dc8235162e20cc18983111a3a0d6c19a92d1030615bc616847102a64aa43148265022231dc35f8b94878716146e641118b0a18d42dc8b1710664c2c36e818f06321e7c3cc88210e36374c8f783c307b6141c28081390aa60cb412384271dea3aa4088806126961d748888015267600fc7ac845d1aad0a5614a85d298db170ca174c0f8c6a1b7411a8845210e207c9e54b5983060d3a28dd1410a352ce631e8b7690db213c42688570ffa201440b932889d31ab4436409991da2d6427486ad0db63f8c1ad818316660d3c26580990a5a14e459c8b99191a08d42dc91ea81333f8c5998365099602646078b4718a31bfc9558872981f1b6c2dc839f14ad02661b28fe31666132c36d80990aea15dc63685b9073e29da59cc52d0a722ce204cc63d0b06060c356910b0b0e02625dec2350c7a47ac2658bbc98170d6c0c18583264230b404c4bbd846a1acc18583190f3e1e8c41088590baa4bb43674b77846a2ddc4224bb38b0e4eda5bbc81f210e0c7c18c81270d12303c2834b5991da0a5a580c1fd02963a6a476c18306b60d3c35484d725a22ccc3838b7689d334747f188ed052e2c0429c857517662d642748bbc976715d436e8d1d1fc623b4541913914d923b631a88ec96033f8c56946818aee31c214bcfe30916347465e829719722d3c64a8cb50aea18e434086a10d3e0c4441c887117661ae465a835b0306160c977856f0b0e110c37d8cb10c8e565c3064681852e122c68e8fe3197a32e464a8cb5169e18e42ba883910e20d6c0c1834f06ca1bfc65342978916260c9c98fe3052e2d5c2dc848b16b615d465e835b03062c045998b490996162c6284297a7263f8c14b848b13060c242ba8cbd0d010a5e9c9848b1fc615d44c18cbd06b6060c2c1834f06a60d941318e1d18162eec11a829698170d6c0c1835304c60d3c1b285830aea260c41c8c0b299e21c433f8471295642a270ece1d177d543e7f194c18d422cca4c1c63d0c6a2d5a14bc58303061ae4185835b052e442c131858713054e4e2458fe3197a4d145a0823527264bec5d04fe386b653047f14c698aee31a2a71cd1d09162b8aa2dc0f10985379e32b93ed0ce248ec33744ed81e20b2488c439f8d660e7a274c23506160c643d1901c89cf13b427384e91bcd4f2e8f784eb063d4e4e31e8635167d4dee36e92faa68b15dc63752cb9976036a901d00b166547ae1859202a39b15349f850a786524f02770c30b2ac1314641c88710d7220fc811836518a1387611a830b052d122e245835b0306160c59986a109ae47ac64c4c8b82e206fa63ac81f102931ce1898c9898a30c241a74c478a7604c4611c84521461ffcaa04c0f87b61752605c235052d2fee85394ec9633192458c462b8b7218aa5bbd37b1931026604c856c9667160c0c1835b25de15bc616925a9627325c64586b72a19267636e899c92d708d4a2d8dd2929703ec0e24849909216e49c947538f361d4a3bdd09b097a536a15cc06d0571122e1ad94c109151a0611a93ca891734742458ae10916543ca8d8d1d0ef615cc2bb8c69171e25ac0c184d725a20c2c639856f0b2e166435f8dcd024e4734340831a8ef71b7455894e1157e)) (q (ReplayFast.packedGroup 6 0x525642787fd20e15186320945387e64f629f2cd3d0a46261a38fc2130e3e519a997c2c929292cee2c18b3a8c5718d4315531f8c6a4f92050c0e301414a560709294977b160c5de516f8c8a45ba5fac6db17e94a362c0931ea2070b54881510f86be4cba877c1cd2519294604390ee93e717c48878550852327cc147c6e1051e0a4452849f3907221143e1908713e60e82993c5ab264e42a217cc2ff05f2036aa27c381076e0bfc805543d8b864142a17c6c10e160ba4a6d46638d8a198c38653df8c82379c3d553dd820644ca9e5c12b274d4b5e32e92d6a763197406d53af85ba4daa9a2c3850706036a8aac35722a94cae0fd85790b5946068c0866ea63739e46b9815b1d89363e05295129b07023c049856e9afb10e46be8d831b1d3fd67ff8ff508763632618c08f011a02fc0648c30a5ff1a6434d8124a5f303cc054526d8b7e0fc42ed400581c60012923c5fd0d45480e2ba92fea32315dcab8479d86ce1e728b7c5c104761772116c22d04fd0a26144912f86c248f2866c0c524d940768c88c369f0b07840dd4f4ba6ca09fc06280d905c6132433a4d63857a0afc17d827e8df7162c8c9429384ce0a4a144c2890df63d2c57846fb81324aa46b186fa9be7030c8788e1c9ac715141444d1da89e351ca298d2c98270c344884bdd85060e6a144c2890b0619045ee84d70a0e176c2f1813925f12f7695482890b062f725fac6df0dba2fd25f8c6df225d2f765ee84d7182615bc0f48bf1060e166a5efc63f0c722f7a37dca6b154e1bec54a4bdd9e9a12dc6b146fb8df615dc56246fb861a1bea5a9c26324552bfe047809106a51bee54a8aed06d238ea144c28915e20a2465e92a91bbe2f744229087107221c499480990c822bfc1e68b530bc608c463485871a3a1bea5a9c641079a2bfc95482891bbe32f45ee883910e24ca404c858316a643342ee85bf07fa016463485870df6191c98d8ddf17ba20e4409924724d64cac0e24bdd8aea4d1257fd2a915fd2f567c28df31e912f367c18674978f024c9014b5783de0d3a144d32905122c66320931a92230da419d464da4ee15b2268c5750b6511f6026807c85134aa418382ed0b062d4c320924726524ccc9278289079a49ac23e81f109a22cdc1d087c90d024072268d16f25c911f604c81c5024e31a42c3864d08fa2c64268861315d511f623e8b5709a1193636d92e50d5a2f54658884d25fa404c854836917ba193431f891085134aa4994924f060e4ccc92380990b062d4c3208bcd25ca215c40b83cd24d62f1c0f88c690ade161c0b8828928c24bf25e3c099179a4b94427879b038207140b8812718d2161c144913f178d2ef60c08bbca7270b5c13d534b8b3615b2999ca5b08f10c1e06c8306a653190469890cd232d4c96027807ca637387497bcf830ce143c606a90f0a48f0414923524f9f06493a976c6410bb90c1e0638306a453011491452db843e09f2110c69f044253e2950c02f25414aae02d85daa5530d7c91ec6410d4e50da901c3cb006947be29c92fc9a673d1472b8d3302be38c2869c301057d3d166a78d3f02ca3a826a7c15902b6353a638c2e104fd1e763ce831897930b9412d4b5398e22d4c32090d300a608fc2e085da97530ba4332428988fa2ea41448c3304ce2f2a144ccb117920a22773cf451b1e057c7734bc7978e184c5e051eb82f206fc0ef8124a3ab1ae497b519197ee0d9c5df51418c7e2a6a89cc369073931c60528b530c8231c42f14d83885a360a88bc3331fa5434e5a99322a093160c26f818120924286a58856ea093160c634856b08f20604826502782fa15aa7fccb7f0a722e22638c2ab1c39318e55b84c115892de66388b7898bf0da45af4c4b8c7e0a62268cc4b18c6317c2ba86dd0c7213446324fe395062a5c1b38aa8950b2a148c88a709a3b44ec68e4c1389ae31a208fc11f0d450e4606280c307210cfe7d08f5f05063e32144d14917aa213c19f879b06320a249ee857715352d5e3688857102e1a042d584c1158d2d4e02a8c1326662d4a5aac433089a35ba5a9cc1316124c5a58cd31b16b52c365dc92b4961301548e3464d96121924585447d8c9a11f45868bd516ae19245a94b0d96322c6a23ec6db21a62d5c59a8b530df6377c2dd86b508fa4f7a326cb0d16b62d5459b86df0d0219327c1c0c5018e19925f8c4d717e13d8e25784c89827304c15580a50c8238727adc6650ce9387670e86769eb33fe47c14a8586d60dc45424ef585ce096a70ec4c9096219c26abc6ad29ed2fc62c1856f02fa166c25e84af0ce91c062cd80d50cc91bee37d87010d6a2fc41b48c2e99631ab488b4c2da27618dc824447d90ea205c80985770b5611f442f4bcd979a30b461b4c3583fa15dc61a4b7997960dc45bc4c35898216ca609c05519612ea66ab8bc917520c345e54bc9861a2f225e6cc37179a304c61a86df0aee18dc95a4dd386d242a48b1833c97ab4524869948710ae0da440b8bdd0aee2f542d54d578db60cfc6198c2f1822110c2bb86370e510cfe8a490d3109e1ebc19f8bc9979219245e34bd58db61ab4a43836925822f74260863717a92f765ee8bde9a3b2fcc3248bf0997313049e946818aea1a02658c3610c821a9c2ee85bf2879329e22f8b9786521b625c8cb971721327e2c284d9006a04dc2814c9586d2534c19e4b6386d20dac5b14c8d8a72) (q (ReplayFast.packedGroup 6 0x289c4c745ef8046005c2a4813e89e32304278846b041e01b40358069124e1afc185814b043624fc458858b29f215244c684cd02623a1466b8e2d1c4e1fec38d85b50bde18244d3493f924e052c06980cf0b3601a4a71832f1d8d249e48c94d3116113c62358023002e04fc27894e30a92544a278c0d3019e166c458832f09e1225e35b8eed0dfd13c603493bd123111ae23580d3019e166c0368069124e255c49f894d124e255c972884f0ffa1ab423580d3019e166c060806900ce4c344bc85751a6604c410393a509e2063c265889692af15144a6c94d0a5e083c4ab494d924e11ac06980cf0b36083c4a68957a12a26524a6c06d00d224fe2c58d411dca056c719492788d6083c4cc852f212a26c4a45884f0ffa3a14986898c88d7083c0118017024e11ac4cc944b0a5e04ec49390951361249e4cc80d3019e166c35893a525a224fa235c023002e11ac09f48d5a7ca3dea451c06d00d23b1c7e8850f1f8111ae06980cf0b3611ac4938d411162135c2c0856b00d2255c46a88a30a5e068c4a68ee492af350429684d70b0215ac0348ee50046005c09d81a3129b057c7a149279162135c093899511aa225c2a2830d190d23560118017242911ae06980cf0b36049c1078023002e235490a84d70b16225c1868c8708d523562a2846ba12a538a107c8d5041e1514107852f13290936a229138841f0934107846b124e22c44a6895692db1a6c34c818325de0d6c958494d9232033c06080691299255e107892711622652493c24d041e11ac06880cf00da01ac49389950d821b0c1c994d3132226641b5821b29f2255c7ed8f810bda3f924abc24d019e030401180170a921b4c09f946a929b08341968b00924f249c10788ce927301b40348fbf0a2e3b12493c24d041e249c23549319fa63efc2f68f78924f162c360891d019e0304034820d03fa052c74d86d31d4111ae4a988b10d82255c2c5894c841f1b24126806900ce008c00b846b0b02160c0a0820f0a9e34ca235c92708d5225e44b92ef1261249e34c858729f523862bb88388e0f21643e48857102e07fc2d880f1074111ae12687070dee0304067820d0d92034c03480670b360cb423547078d920934196946d0e0e1aac0938afd12191c1e12680c1019e083436480d3065a1c1c4ab859b112307f47934707849a0304067820d0d561b24367884d100a1e94427879b04360cb434d80690046005c7608d85024e04ec448913f0e061c1c47088f7122f060c481c35b069d2386185814b20fe0c74765832709a622fe253821313e52246034806708d73b1ca248d74849b261c2a2824d01a6033c235859b2a1d1c9e3d78588849b11ac12689870e4e1b24363806d00d6452c65847278d5626644c684cd0aea1c9a445c5ab0a3b12fc510446b849a261c235851d0e06224445f86ab0d9e215c40b888b217122fe28e8707130e11ac44888be911715e42bb888a917f1bc4377869b0d32034c06880cf004e008c01284790ade06344fa834c9153240c319857710721b7448b48918d1e0d7c2c186f50d561b3c427869928e215bc59d8171112218cc49c86dd107215dc49348918c661ebc36f92bd107215dc321896d04ce238228ec98708d61a6428e951f0d32033c011818d0ad6160435586cf109e1ff4448890d29de220c9d4890691230c2c9fa93a688d71b14296846b1321179e34380988a3b467412689870d561a642f392ef0ae616042af8d3d0d9e213c42b879b0ffa205c2d5851d112224343b888969123005c06090fb203e41c409a888b090a11ec70c451da1862242126c9870a3a09323b8c1351c91179e34c94fa88d7086c4ae806d00ce148469e896508d6086c4ae83db07e653144c7451d8a8a161c35586cf109e1ff42f387710296220ca77851c8ee3243444b830b0a39179e2c386992a3d1626186833a8a3b15149e543798c7655c2126c587130e1a6412688c10b16086ca7c83778a5a522c42b8757109e1ff43cd8e85131a16041bb81270256141c45483f325de25d44d1893f0aee18ec36f957086ef05b489f81f7127e4bbc454424d91821b1437b8587130e1aac296858d0b12093448a830b29163934427884d0f361e941938377099a543c4c04377872e0ddc16888050436147410c871b078e103c3ed90e704a10dde16886df06320de410994830f7109362c689870a5a1bdc2c383970d5601a403388bf0d9e213442b87a5100a205c28e840906ee0c2c1938e4d0bde09341cf86df0dc632fc9d3837900761ee4397807502ca03ac2d943778d5614b4367884d100a147442787fd0f360e5ca7785e70d5601a42f885ef06ee1c6c3828ce68bcf01ac0348ce10e36179c75a437780d217bc38d8ce506320ddc3b89466a9df1a3c34c8685061a23dc1ab92ef110615e4ab886330dea1604a858906917f161c266950f117d14662668518a8af17c4a7753e580d20c847634987a8ae235448c899527ca261c0348023002e04fc2a7814b2a5704c471848d591aa22c2a8fd47118d1546e2178fecaa27086ca7c48d58d8223544605457919e515ca87c6990b0253eea38856891ab162c46a54f992ba162c4b0507d8b0a41f2a7bc3f328a1538e4d8858b1329534e486858b123945162ba8539228953061978d8489ef15f427b528182b605646a84713807a1c4c940533da67a01d29c6d38d0d9552ae32183010ce1) (ReplayFast.packedGroup 6 0xd647658273258d3b2e01a818b1fbd3b1e2bc88389d8b03ec8e84ec18702221a75ac63b05291a26359911f29d90c66344831885f30be49654e99a2a212326a0c63d1a813a5e3e987cc933b18d44ce4e958c8e51d272dc131146d391e65f866e9c6b04c471a4e43826a26f271fc4c70ced38de32d86709c6b1aa4564491981e22462719c641146a2c043384e278cf6529c3384e19a55a396a6ecc1dd235d37160f181dd233937061a58563201136fe2be90a29b671b7c8144d858d520d849344d7587020eca6a0c235052934f62038a2699cf4c24a754ce5803a4872670c2e50e75337e32285dc99af03ec1034cbf897a4eba5abc1e916ad321e0748900990b1bbc37881c098a300cc0158025003a0d6c9634bc7843a4a6a248c6ad0c7a124259dc6a90b021bd2580ca1b2476426a28dc6b70a3642a257ec6ef0de60aea26cc58509b1012602492f88a0301642804a27a0e21334848433986e20c3c19c4a098b0a141a4fac09105c64f724d8c197032236fa4d3cfa90bda3dba4d1c2d104a91e2e253878a93430a1c2408a5e9333037c03a499585c609fa4c8c4ad0845263e9a2870e8ba30f842e8498d931a06540c88dd8931b37140cb8eee92f325e46d2497592ea36624c3c01f00f526066d58e430326395a4bcce51032638fa4bace370326391a215cda31b3236942538213077e10ac4f94965842e129c4f94961809a3032474c9a1046a23ca44ec89d11d20a1c4bd423980860a2c11c80a092bb4eec06d495ba8aa05ac0af8ec492af00e404e4953821e05d24a6c35f038109de9be82769287057c71a493fa6fa41ea49cc453083924b695a86b30d622e02493c4ab1e99245600d891486770c3c19d492583da055a490c05b006a0fc42f7491d8112021c6e049198592436c99742ef842a0a0c177491580620ffa1e7c03300620f3a483c1591b3d240616182f491fb03fc93e48f78c8a176a467c1fd1411168e2d18f2e9183089416f90fc91774adc02680c5207522c685581df037d22be025813e9153055c0aa80c3003601ea451c4b307a21092448c5eb282a1ddc416861891074a9c207887b801e21e600990e28f8318e43274757879652c232ac4a90ca91d5632190168e8b48641db467b85ce097a1ebc131287d0a561eb867b05290f5e1eb86cc8e3703a48c480748e27195c3014707892e130a2f7c05b048d14562bc93b68a2314b462843d98d3a15ac2b783d92961136626c850089e30d5c1a883b703ba4f7226ac35d2319134e02d8bc688d7190c9f7440b8a4e525497243c78be217ac7e14377858a5272193ccb5062f18ec642425384e2026210dc05f0e89086609982e3096e52fc13f420f8122023415a88ae82df11eca09414781fe019c0f791c2825f024416f80da81a7076490b40cf88ca03fc7b140698b02517200bc017118101762c1921a802f0ddc02e93f1002e14bc0a5805d00d20cbc762405d802e0ddc02e814b041e22c42c3870f06ca1afc10d830b064a1e9c3d4879b0f5e1ff43e28e85019e256c2c084d70ad605c42c489251f1e42c44a140cf8bde1524724820f1162161c38780cf01824fd4069892d1f1e0834a2140d38b060d9406980270b1205c496c41298c864152058c0e900e90176467801706160ddc2a7814b0a421afc10d820f20223934427884d10ae0d943cd87a5100a1d5c40b870f064e161c83f858109aa134c61484ff00ba05bc2d685b101d615dc648887b0e2501760f894c0802f086c06780c100d601a403380170b0e22c402e820d016214842a78879065a23f448c8d851d8207f480886b1024e13fc74d8d471e221c1c7448f1d028e11aa058c52f065a23f40fe8f2480bb005c2c388b1123214bc808884f10ae1ff440b8e852186241c44186a90b02224200bc21b06ee083c011802509e2005c02e870b1f1e240418a88f70162152405789068163153c354858109ae4ffc2b4405da882017447e40af8aea50d202ec4f10182033c1068377002e086c036806700ba145c6a58ec102b6394419685ef1175017627880c1019e083403680691d3a144428a80671a6e337c451852f0436017445490b10f8a1f043aa821902da04bc09480af00ea1cac87c824f04a602d4205933c815f01a466f821900ce34dc0368e9d01a2017405880af01d2037c1278e991b661dbc8ac87171d2a0f1c18b871a91530ddc1079062914701b403580691d2e145c78940179146083c00b8f8f11ed005e29780cf018201a40338023002e0834699813b027e22a40fe92d1124122a603680691229228e2978939041e033c060806d00d2019c45188a9041a3d14486895303fa245675085171e75243635893a4915301a4033870f12320e9c3588f452749228e107909489e30ddc10780cf018201a429784f111463504772815f1e8608341d3870e89e322c42a789190d5214bca45884f10ae205c86188830b0a13c4448c35f11521bd2278c8b1019e030419688fd041a2242235c3bf0e250dde23584f1121a0ddc8b584f091ab1f441f343778a42522c426901304361b2406980cf0b36245446a89610a9e052c26b8376922b148406980cf0b362474036806b0b1632c47e08f7b0c8e515c303891491ab01ac2c588d50dfd2436278846b0a42249c093899925ca213c3cd8e491219249e23584f1043625744cc86ad0db61b24290854f09ae160428383f312ca)))) (q (q (ReplayFast.packedGroup 6 0x334c94a8739222236fc335902d18be37746828cf91986116c67d8e43877e4cea6dfc3010d4a0cac66d82811a12334c1558cc119fa4a5439f87f901c21a9419586a90b52343c2a5845d08c6109c67d8cf90932494a6aac6a9115d343600f841e9a130aac18090ed19810aae352830106660aaa67fc01d21f50aae15581130d520c04a818d0d1a12309e67f86a50d52153a155cd5501d6317c155803d06060c041408fe5184e02749028738984f1a9419986a9031e309c09e8d0d032e056c67681df19c5355662f82ab007a1a94354830105020ccc7f28cfd01be2664396911b013a063c09e8d551a190aae62f82ab06023f9480b82ab1cbe0a6c6df86a726fe390c089830305f60c041408e6120c61214738c6a51ce1418e07586a50d52214c39f833322ce34343fc815b0986338c24a91d6a02f0c040898e431cbe1a94354833322ce343467e815b1a2a338a7f2c6a50666334a738c33319f1330e3548cc288eb11ec38386270fea1f8c23a4e618d4e1aa402d8402828301640a04e5f86023912155c3010556391635295569c870c047228e428e0f11ec3834e4582260c0435295570d5205948b38d0c9c871a941998cec99ef0b4c8d94cf18d4e1bb41818643236246d4046938482271a9418083330225332629c8aac822733c4721811319c633241818301041a057c6764cf199921a9ca528cf1007a390c0898ce3004600a401786a905f60a0406b815f027a33b40c7935f035e33dc66990fd01be027467a8739064244b4a334e4399920c0435283331a1a00a418182fb02b605946718ced2192475a6aac3010d4a0ccc0ad816519c633b468ac1df224d343e35294c69a1b1a941998cda9a13342471a4cc980360c0c1808cc89a131a9435485230a5a2b42683c4bb0849340e2938c4c999340ec6604cc5a2ba130a661ce431559317e18184271992340c6aa8c5f1a2a3424687843b0102331262fcd031aaa317c6868d07086e10ec68588fd1985317e2138c5e9aab35546818cc9084e1a9c35483fb1a11355621383032445340e3528301066635542238d029aab0c046aa8cc18d4a0ccc6604ddd8d4a0cac6814dbf8066007c9484d55884e2252664c4271aaa10fc22088951991355621386a70d520fec2138d0d089a22546614c5f8d4e1aa41fd4c278d5204f4102833319da059466d4beb859e4d0a5f2c57928f92ece82b81e7069928ce0988a32974708841204a4383fa07dc4dd47878f0e036a4c5c103075a078c1064985824206324c0c36b18bd25fe5d18be506ce307a4bdcbeb175a0d9c613496393a62a824aec63b25e524d625791870b35242e31d8b1e914f10d42148d7e912b03f403f486d803200ac436487f803200ac6aa8d2090c3114c2ed48018d622eca389c69d0d321c4a3b5c0930122023c1a883550de61a842b74623826a36fa27ad00d2132401a010c8610042023404788bd12ba06ec7224021917a2184010808d00520064047813f037624bc27a93e9112913d600c8029027e13d4430808d011e06ec497802112f624d4453887f271e1b74311883910ca428c422884f10020c2c843876b1215229e0478861011a0064014813f037624bc4c080210d92153a27ac8a70042218400c8029027e023404781bb125e4e3c27a853f112913d649a897b0c821b74311886521462114400868b0616421c18f82310bc60f6c27a890a926b024c046808f1bba3902453c861011a023c00c8029027e06ec4978021114e26144b18637106d229e5218020913b04ac41b487f8a7e25fa436c23f288d218649a8583019200a445e80bf10da0832010c0c9017e00a401088bd10c2227443f82070b0621b61af886c90ff22f44c5853b011a023c4ae81bb10fe07dc453495d917a00a400c813e913b22f44c5853b019202fc014801912aa08340fe813f10ff023404781bb1cae04b44534861917a153a3c3c0cd0192024c047934a804321fc066802d084a0334016887f20a221fc0668021011a00b40148019012200ac0478d89277e257443091e3110e0d4c7ef8459253e04fc34f83a7074a06ec4478787125e08fc2ef889c9c8b15e42ba88949b131b0c47649a1850e0a1472f489d93422272690c35715fd20b634d869f0c05187e01c861f133220b43994a398af228e24aec357110d23660ad8e70919700e488448c98876362243fc8d327720ca444380210192033405f80cb12ba023401480190122023c79d838106ae50a434d89050dae0e9c332925f0276232c46c88c910fe19240958e448f0f023400c809100560ad46908244852718e414991290f0d376e2bc86df03f62d0a6e8c1951ba1355611f869f0bb9348e3cd94ec92f3376c4bc4d21811a02443228e609a3f34846aa8d1f0506348a6aac285050e355273fc579297539f632086709cd7190c730c3590575259e06580c9110e0e2a482c69b293d223e00c8029027603240a9808d011e24144b3888f0296509a44ec08d011e06ec0498e611cfa173444e8da6934302349ad89a09cc7365c2e68da2934302340488e631cd636a44d08e7e9fb70dc48854fd18daa100a7e0d111081d3d1606680c90b353d0e4438f3b8122023c6a94d658122023c1ac83509aa70d5c1a8486790ce46f49b74d219a42354c1458d649e5f00cc01883149e4f190c90d4f138b0a3bbe1af93149ddb1b7431b857f10710be61b082f89dcb) (ReplayFast.packedGroup 6 0x78c0ee8d911b5a0c8499f80790ea2439c86d8213049d01e693c8dab08ba01e400f8c78a1d300842f685eb1b4a47cc6d850dba396365a0a7c5e505be366c16c8d9d05ce36c403082c126f2203432980d901aa1bdc37c859b1b5900460eb80610642002c3eb9105225a004412b400b801600340a750c18586377208fc153023a047a85cc15f1a3142ae1d29066a133057c30b50918a2e185a83fc7d3203209846d285e5082610ec6d7507b85da12fc0f89043020d418e6d48edd01fe11646ca8d1902d636aa82dd0d71b2d410e07d8d9501fe36a481cc45d204f16a46d5501d804236ba80bc06701fa036a7f2c1cd058e2062753c089059a1f5a059c0b30172126424b849b093a36946d38dad1b62024c4518cbf10c6367274dc2c5059636748db8d9a9ce302cc05c8edd0202126424b849b093a36746d28da71b5a36c443188a29cc30f448154e458852368c027842700f938962078d0f8bda36ba3eac1d903aa336c6c8461981f63b7468c8e45007a1c5a30bc1531b21133e6cd8d971b3a0ad41418a64845308a41128d9b0462031c07e8d9d056a0a0c26784571b5e177c7318a64899f00cc8284483894a343c6d642198762367a023c3bf1c8a12640108617042a17346ce80f1043217b46cc82e7008e103424184b71b4e1c1c971816e890703ec03391d701b636440f18482808f173402383bf0faa1f3c0b78da70fba1ccc3ed882b1c8a1c5c68c8617042a12dc6ce84cf0c311c5e0758074899f17a46d885ed1b320b9c03587dd0e664444010849900ca03c49478e251a3203ec06d81c703c21f5c1638da08433133c20742159b3e397c6d590391b4647246cb80470c2e019c0108cbf1b5a0efc722849900ca0ec493781dd03be364c6c88087021e145c20687d50f9e1c5c0b782151b4e08646cd46179cbe36ac81c8da3077e39146d880090bd24cec6ce87db239220ac73186170d9245cc6cf4e5f81f6101c25f85211cbe119c03f4e5f809e40f2722c435086210a468c8e359b5640e46d14e25810e364c0458da70112366c66585ed1b32537c83c855f0d0d377614182f09b7f17a46d18e63085a4cec267c4cf0c3109ae167826a9b73411c6d243c1878a0f046d28da308ae0202680c34512be41aa4f9c08929111f0699c8d9289db03fc276842723a113b627680ed23963652276cdaf05a6129c2f88db91076194c3c980ff00ce0bb444182f5038e0dbc6d08d0109da36b44f984af078a4d043e08da69b7317c42539111225a103c00985508f1703c416984350f151f066ce8d9b05961f0468c80e90f1610bc4938da28f8312ac6ce8d9b0596085c2f88251225a1e4c3bb87bf094e191c125809300ce03fc0268daf0ca61f046d082eb208a1be406d8d951b6b078c6d647c18fba17c425387c11b5a35546ca90431b56142c21b84129aab03b40e78cfc9a1f127c24c8da71b52024c0a347c18586085c2f682510eee1efc0f78009094e36a425787c09a0b34146cd910d0eee1efc32786271a1315946d34d05897207bc033934101f636540e5811b1b21340616285eb095233f42c8865289db17ac01082c500c608440068013000e085c6cd82e104f209fc140834905e2364c3c991110e5e4cec03a8da51a3213b46d684a903aa33ea276c06d05c212e40f78147268236a407d849d09da07246ca4cfd8bd633ec0448087001a366c6c9905b06920b84140827a99f70b1403190e3283e446410882171b2e0a046cd895f266e41ec1a28c9899ef17ac0018cf699f3076c0e98dad19e315946c948299b5217941628003199646cc24c849d093636946d88dad10c636540af8d9103da20a2001c003001a4992431c5e503c612e403685ff1b3236bc16280210cb64a5c06d8da901f6346422689a310c6369a4d1c08b092e46ca431cdaf01f634642ff8d990bca078c6658cf11b4220a46c888630642368c4d190e9251d33c625c8ced8e12477a666d0471b4d218e1e494b09053054ca02811d0be91f062f8858da4ea194a121cdaf001333b49978ced0bd210cc16480f10932019466682f10012103c3ed9111105620343fb86190c3a4a2432987c128b615dc4ec885f10e220bc98587d706de16448604009859203c467682f10bd210cc24c8065001e002420987db222220ac40687f70fae187432987c128b60dbc2c8857710c5002600782c901e233b417885e90866126403280090fee20ec3eb945b0ca61f042bb858d0d6e0dbc8854009877e368c0098009059203c467682f1050217a4219872f225a20a403a82510c3234646cc85c9009e090c6cb828320f2366a676c5e908660b2424c87930f1e44443f0933b0826194c1de83c50b16369ca588dac99c7129c9fe8db099b7046c6c947b18f621622669c361014a07123a3c0db25ae1d1c92e4cc39e4a351c0b18e9a96f32de480e474d82c605a40b58e2484d309a43a6940c97670d645d94cc199820a1c1418db8998336d41428ea698bf307409a8a0c8ddb160c81346eb81d6503c38342ab806608a4976840282270c041558cc10dd61a9c3528301065633b40898d0f2072472c47e90ed1c8a3f947388ddd19fa17342428abe82270c04352832b0dd633b43c88ce30226336c0338e350a1e143467d8d0103c612e4678411382263552375c2ab02261aa41808cc1115e0c041558cc10d4a0cac0f886eb0dda0a0466d8d09038a)) (q (ReplayFast.packedGroup 6 0x36b46ca8da109724d7a435c44d1b5d1f3e24e82d50fad142e6d081d71b22074c66d42199b4636941df849900ca024c21380eb002212d42858db1043236543e7806701fa405c8d491b505b636646cd8da10be207347e08ea68f9f12fc23442198022040410c820c8a1712d425f801105ba405c234444b8976004416e901d202d05be16280ed042609443b790e70f9e05bc6d6849b2816022c666416f8976411ca5b90511b4e368c1de816f1b5d10461748067002203f41d2901d27620e4a166c2dd226503be0448283223101e607f807e80e7004416082c9202e3672008c0731a3201e421380111b4a035c0618ef080e701e40398da90022369406b844b0882475c6d5407980e636a403c80111b4a125c86d407980e636a40778d1900f2365416684111b210b360088da5220605ae0b08daa81df01e46ca80731b52463472f407980e636a4075816b059a36640e3807903ba078468c8d931b42021c16891b281d703ac0778db482d717940088da500e636a40b58d19008e365481c80111b4a035c211416b8bca00446d280731b520b346cc8063038e035c285816b083e4c741e48da701164d6c3a0450b859a45cc6cc416b8bca05ac0088da5038e11546d1803f0436022c8a54461885248da008c0731b5200446c881df1b2a10460f68e5e802301cc6d48499059a366403181c7082236ac2308d9501de004428b8dad03de07a46d08d9305a2021c3eb911102be34648ce842708c636bc8fe8da2802301cc6d484611b2a00446d081ef1cbd00460398da908c2365424c80ef059a36641688d0f002111860398da909320b346cc807903ba078c0f08d191b2636b46d080eb0a2e21aa208c0731b5212641668d990a1e10446ca807903ba078468c8d931b4203ac435441180e616a46d4407380e634640238d950a1636ac20881611b2110462088d9d00e634642308daf059a366406181eb239236846cb903b05a2084c00f902f04a1142e2088d9d00e63464232889488c310446ce80731a321ddc3ee88951b5e01cc68c82cd1b32109c232845b08c236ac6d28da30bda526c285850f237a36b2208cdaf00e634640238d95059a36640e382c501da470c213846508b611846d58da51b4617b41df888322ba12943bb8dad0fba07b4208850f1b2140be2f285ed205e36928e1cdaf00e63464061902d00f647446d18e63003e4c8c558842d205636928dec1ed1b214676061807e80e736bc8ce80e91b3a01cc3358db0a33b46741668d99038e46f46d285ed0876220c8b9c2d122e636828dec2cd1b3246740e391c31b4e022c8de80731b6245cc6d091e31b2231e40188154a3c70b44190883d0bca4d9a8b9c1e103d645ca8ebd29f1b45470e82391bd88b205aa67bc2d319ed46de9be827ea33b035c8c68dad094a12846d28da707a211e28c6c1ed03c645ce8a88d90a2bb02ec1668d990bda129412a8dad03da07bc6c883211b4145460af8d94a297228c6d350b988b226426dfc0ed01d236d66ca80471a31107616482f4859b0b3406a8dbe859b10741668db100e63462166c0d521fa030c00e903b1a3242e46ca82cd1b6942e685c8d90859b08746cb803d044a366c0448227038e36540ee81e11b260d546d08337059a452c3358daf1b521134075849b0435452e6cd8d971b3a0ad41418a58a207035c061845d1de33bc403d441d81860354a10416b9b564d5c0b581df1b2901ce6d7841d1b2a077c0399356883b05ac6d580739076035420e8d9900e636fc6c8483b894e12742518da51b52369c22c9046883b17ac16981c7107636440ef8d9501ce33dc213843b088e11346d28da3083a36a241dc2d302be36540f181e11b5a368419082550eee1efc881407382be36540f08da103c636b437c84a9028a4d5c3238061229603ac0398da90e2245448ae883b222245cc55c84591b4945ce28b8412a29707846d082d503c636b437c84a903ba364c04381c701aa1d2c3df914b0ca545760f08da105aa078c6d686f90952194c8a8c0d52297179412f5129918202246cd50e980da008406d934105820b9416d8d9b1b32367410b90e904a21ddc3df9233223f189c86dd5971b4d16461698495097212b425986531b5a36a46d3844d01d616444d1503d81d6086a77ac4c52351397e2d28dac9b7f43f4017815487d343546cb404787d2369403c8daf008e36ac72f8da9205a368c1df91cb207a398c00e801b22ee364428790db1dea36fc6d850db947e2b521f4cdaf00f2019c07d83e91b5a078c01084b901b60b9c8d4807f08b619d271ac45b130e40ba1f4c0471b5603ec2d08da904d3116c9114215864246e43bb87dd0a1e526a03ccd991b5e03ec03c8db104d236748e4807f2076365c213804f042909a61348da51b5e03ec03f91cb084e115c6cb82159cc6224203ccd991b5e03ec10a8d9d04d2369403c807f2396115c7319323099d09a66d780471b56397c6d4902d1b460efc21b85ed058a03ec81d91cb006e365c731821307d1011e6d780fb11fa01fc8e58da908ba365c0238da4842b36bc07d826911fa01fc6d4845d042a3692134cd991b56019c6d78021197e36b416e87911b22143410c90970cd60a046d482151b4a12ec03c935f202e366c6d081dd042e0c841348d92808f011c72f8e348ea3109c223841f0792368a03cc4bb01f6019c04893e105c6368406d91d705a2) (q (ReplayFast.packedGroup 6 0x36c40068da5004600a40088495094a036c3b08dac82d736741ba800d1b4a0d046c88023005200440918da102d6125424c84830aa2036a0b5cd9d024636846df824f1b620d046c881d1010e00346d280150212008c01491050a2e36b43b08e9082470dd46df802f0c96048c0b585911b35192e0068da50682364401180290022125424c80db0c0736a407f85519dba17e21bac24f1b6202f46cc83411b22074400a810905d20b8c6d08d9b066e1d740bb424f817a36641a08d9103a200346d280150be2129c1ba85511b3a36fc12783210c9636822a8c375001a369405e8d99068236440e8810905ae0b6c6cd8da1066e0c84434876f0eb605da1bac00d1b4a02f46cc85f1068236440848023005200441ba80dd01d636fc0b980db1b52367419084af095636846cf8dad1b4e0e94906886686eb00346d284a7017a36642f883411b2207440438061002a450c3a590e70fba093c2a8801302961052127c00d1b4a129c1a08d9103a2005404380bd1b3217c441e4173801a36941a08d910212008c014801101ba03ac06d8da9095e12ac6d687d91b4d02f605e802f04b905ae1a08d91010e0744084801500c2450c3de87430eb643bc1ba81731b2a0e5c88a41238682364404381d10212005403091430f7a1d0c3ad923f066e479c0c790ef072e08246ca40bd868200340b880bd05ce09e205ed2ff105a180c34e8124801b048c1a08d91029202f46cc80290682364409183211b42005412785e502d6192c0088d9f001a36741d2838b10b636a407589f31b364ce46c9808721c6084c6808d96801b00546df816b049e17944f98d9b0682364409183211b4233ec0068087072e1f02006cdbf19f60bd400694830f25192e16d82e11b3a366c6df89f2817b05ac09183411b2201840178259118243f46ce8d9b05ca36fc6d081d7017a4de41b38795120105ae1a08d910036192c68c816b00f9192e24a8123068236440118029005e00449ab815f107636546d890b71b320c846d082e91ce2036a2c9cda12682366a2c6c3411b22008c01480110b19093e018824f0849163691d81051b4246a41908d98849f0d046c88031005e036424a84b9095a12ec12d8dad1b5236c46cc81d901d610846c8842702d6391468c4123868236440308015021200c40918495097212cc2568dad1b4e36a40ec808b01d61d2c88287f90a1a36ac1278421084e11543838da2849f048c25c8dad0682364424a81d9095a36a40758109002a12cc6d3808b220a01848a1880d097636c42f2858b0ca5048e018812320a102c602381611b29001e0588007049d048e1a08d910c9636843be80b903b207446d68d930242048c2c98d99002a00c40088ccb084a17942fa82551b621ddc3df858c8b270b942c9477d8c96368421383411b2200540188023005205ac2128d190bca4d5c0af84591b2a36a49af80eb01661df2325c4270682364400a80310046075c21285e502d634649ab815f08b236546d480b301d6192c3bec75f1b321dce2ff86748ebf000c41e416b808e11740b58d948c970d046c88061002a00c432582d905b60b5c6cc8da11b36075c0448fe70fae03ac6d4905108b2116c817474f8e9e501a325c3411b22008c01480111de117e68a88d188b270d046c8802f199607640e88dad1b26158c09085f904b502f62c98d9d017a36641bdc2d904f102f61a08d9103ae0224030801506420dec24a84b9097602f46d68db10f76466a1bdc3411b220c8410b85931b3a075c0448061002a00c4011802900223f9c3be87b90fae09b41bd864b1b620b742258db48b270d046c881d70112018400a80310ebe364c2c98da70ee636641908e9b1fce1ee43eb83752526125c25083971b2a36a46d681811bc53a6e24a84b909764de46d68e9b1b611dce3af8d93024604840178ccb0bf21dcc06c825a9d371ef48cd477399961d7c6c98121024617e47e045938ebe364c09181210062332c25985931d3636622c9c4b30ebe364c1a08d9103ae02240308015021200c41908fe70f721f5c1bd8565237236b43b98593209e500a7f3d12d2416501a3afc3411b22075c0848177068236440eb808900c200543af80bd0eba36647f382e71b6212746d4883b068200c4815902fa6ae34627f3c4950062008c014801101b610942ff8db1093a418c828475d8eba44b410b8321049d3f0601884249d3717e42124e4599ee36ba712c01121d236ba666cda70bca228a327c0230052004406e80eb01b612c46d446018bd636ba2fcc5f90c021a8a2c8c33504fd0d060088156802b00541608279805e43f205bc4351c8a346205ac5f7248d00561608023005200bc0088d99058a0b2c6ce8d9b002a46c413c40159b320b2c6cd82c1005e09fc1698db1096e369c25d8da5078a12f46d680230b2236a41658d9b058a36741688da1017602dc05a81090062006c0148335244e0d241a08d9326de1d74888906b1b2e084c00a803d1a323914712459185a636c400884b11d35095e2f582d304a21ddc3df8590804b00bc0088617093a03ac2f2803300c233340128d99044a366c04482cf2286203432786272ab2369a012cccd0056009400882570112022c6cd8da705ae12cc778d0171b6b036c68c8cdb8202454212bc2d300c21274075821100221f5c8a1912d101a095c1908d9f1b420b6c7f34ccd805600940ec81cb03ae) (ReplayFast.packedGroup 6 0x36a4822878f1032125c6d383d11a0d01ce6d7802100ce002c03985e50bd617a46cc8da504c2366c03c8da901d612740588d97009a08749bb8035018a0ef41e483d100f6368c6d3842708e902c66d780730bd236942f58d990bca02c4062822904b502c66d780730bca17a46d280791b5217ac6cc80471b2a40e403dc07b03ca343203cc0ff1c6901ce03980b11b5240b447e8dab025e01e42158d9680f302c46d480731b4a129c6d7902d1b4610b41df840f0fb6439c03c812f1b3203fc033801109da36740e7910d1b35073e26291b4825f04bc1308d9b294e52846ce82b51b2e0a0c533412f80e636942538daf016236a48168da3085a0efc207911100ca191c0238d9500160044303812f02a6364486a88c121ae072c6ce8d9b1b4236fc753412f8c8e01cc3038079016236a481680ff00ce004451f81cf098a04ba0e7cdaf016236a48168e6300f203fc01080111dea133a03cc0b100f236a2058c0731b4a36bc0048d9d112a073c6d580731b4a36bc0048d9d086603ac0238d9508c6368c12785a5222236b43fb82190161073e02385a91b2902c63838da680e701cc0238d95097236b425685a51b5101ce6d78021002201cc6cc80b11b3a03f48d440b1aa0e03fc13440739b5e008403980471b2a02c46d681cf03b2368419a8d9d1b7e0b348224335816236b40ec8da10df2011c6ca81cf095236bc010807300ce004407e91b51b3644344f9877701d61efc6d486550c4e39846d341d9895236bc01080471b2a00446aa8d9d05b6405a058cdaf004201cc0238d95016202e40e681c91b4234146c940b19b5e008403980471b2a07646ce8dbf059a411413c8da11b2233f441d80b11b550b360318daf0042019c00587930f1e44b49528251282a369c1088d9707a2013401a41d99b5e00840398067002203f48da90171b360b6c6d082cd06420762166d10d0ede1f8c07e833506ea41841664375a21a1dbc889821706d2447c1364335a1be0b366c985651b4e128c1e0847684f3011c6ca800b208a05446d04255808e365400585a522fe36b2127c499085247ea121c0471b2a081625e8e5e816f36946cc82c501d612541218db1097a36b405b87d51a1e220a0ecc3411b2103be6d884bd1b5a01940758495043a08946cb8d9b05861f54077416b9b3a36fc25d84b31b62369c12d821d044a365c9aa8d9a829f002c008815326ad042625f8dbf1051039e22f84c881a7346405ec0e71b2a36fc6ce80eb1b5200446cf80238762449a00ac01100d604bc6cd87310f2a1cac3f0805f0042036c8d482e705ca36746d88da11b7e128c952841d06de2faa006c1050599002e0068da5017a364c00584a5093e34246d6400b840a36640058dad001a369400a80eb1b7e034c6d48d9d01b2163416e82d71b62366c2f8940728ee076200ac00d1b4a0d046c882051b32002c6d680bd1b26008c01480150396075c6ca8da1008e05cc68c8db102124a5c6d4878b1b3a4dac1d490c88213031406c91df07060604a6a4015829e08146cc81091b4200346d28d0f040a366405e8d93068236440308015005e27cc8718d9b04260d2499b93391b2e4d94140839721ba3672084c00d1b4a0d046c882051b320c84084816b1a1e0054102883d1b3104260058dad017a364c08482051b320d046c88061002a1f5c896824f1b620b8c8dc8d9a849f00346d280150be20952102c00b1b5a09e416f8d9b05ce36c4044801505b236746df83411b2201841728da103ae1d2c3f281d9817a364c0068da50aca21bc6d34177a3e236820b9c4bd19d9053e0058dad017a364c084c08b1a11034e01180290022037407580db095e36a2005c02f0016366487f8da1001636641bd8d9d1b7e0d046c881d9005e09740a790fc80170d046c8800b0642093c6d0400b82ee36740068da5040a36c42f880d3068236440ec8517002a04240b9800b2209093e0bb8d9d001a36941028db10be2034c2c380111b3e0e941c98a1b0661034e0068da50682364408482d705b6366c6d083210e9e034a102c1771b3a0d046c881d9001a369428b80bd1b260054084801105ba193c0b59105049e0c846ca8da1075204041c5817f040905ae05e8d93005e02240b58d9a849f05dc6ce82dd0c9e0d046c881d9001a369428b8015021244140af8907064234642088da0824717c409141779b7e0d046c881d9001a369428b80151a1e048a0b5c18b04fd048e953887b082902f60068da5068236440308015010e074405e8d99090636740b58dbf0bca048c6d68517094a1d2c3ee88790829048e241816b017a0d040b892ff001a3694091849f1b4e338c3044123849e36c40918da10e12120c6ce8375002236fc1a08d9103a2021c030801502121d0c3ad8395066a05da091c4831b3a02f46cc83411b220c840914483849e36c41a08d91004600a400882dd0c9e3bc41278db1068236440e88087001a36940308015092a12dc25e84b10e96369c6d68da90fba15420b5c24f1b620d046c881d1010e00346d28061002a36746df84830e961f740b584b7097a12c46d38dad1b5215461e28517016e10320b5c00d1b4a0d046c88011049e36c46ce837502d602f46cc83211b4215446d685170052008c06d8dbf03a20054043806109061d2c4078f830dee16522a8c02900461d8406d44838682364405e8d9902d60c846d08375049e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x369401180091b32125c2208da70212228a013c00b002201ac05c802680e7002c00881490c2d01ae0048d991a1e003c68c8023058a36fc0398dae804f054c01180091b320b140078d191b7e36446cf80270bca36bc039871d094a369c6d685f900d636a42b285591316070c81940279b22008c0048d99058a36fc0138db10be2129c09188c7029620f2013cd9100d636a401180091b320b140078d19002236bc25885ed118e1c748598da71b5a17e40138d9b221a43e4395928f26ae039c6d1402793ea009ca58406b804600246cc82c5001e34646df84350932343c38a40158642185a004c00905ce008c3f880090046005416082e71b620b7c6cd82e51b4201ac6df8011016202dc3c7904505ea36541cb9126816f02246df800f1a32017c3bc87cb0fc2206432881db03a60dcc6d68d9304da1594009934f1b4d02c616082e71b620b7c6cd82e51b4201ac0078d191b7e129c25184a91b4a369c6d684531b5e368c947872b0e621e5482282f51b2a0e5c6f1818f248233c2035c00f1a3236fc213808900be002c3138da7124e368c01f80750e561cc43ca90451b2a45dc6c881d71032129cacb8da4802b002416f8d9b05ce36c40118dbf001e34646d780151b2e448486086270f26369c3978927251e368a00ac023001236bc0078d19058203640358dbf0016087400a84d31b464a3c398879505e20a048678478802b0874011800f1a32002416f8d9b05ce36c416080d9019601ac0058da70c4e00549478da300b600d41e48da508762ad2004c06b002200246d491071b4e02dc0588da4816f00246d4806b002212b405b40b1801236a40358011016236b425780b7a03a036a058c0091b5201ac6d78023001e3464008802101b612c46d885e905921f5438e400980d6008c17680111b5e008406d80b102d6369400480ef04b502c66d78023097e0bb405887731b4902c62f2800f1a32008c6df8011001236c425e84b71b5a369c8d087db0f2a16946ca820d072e321c17b8d9b050241e2011cd9d004636ba03dc62704d5011e01f804680f3230486a82bc80cf10d438b404788821baa012d0991b29008e01185e50162008c01080110bd617b46d88da505ba0ae2011c025118a367c012802300da01ac30380d1002242ac1d293ed0725008e0078d1900d636640368da5017a002c0088da105a201cc24c90991b3e36a40118d94804b011c6d88021001e34640088079004a366430382d300ce46d406d8d9b01a60b6c044910d1b4244b403d83411b224d5c0eb832110761d7a03dc00f1a32111c2278da31b5652dc41d93731b59009603c80471b6200840078d19002246a40128da521aa365c05e807a804b0b64010800b0022216c25c841b083236a46d680b7006e009482640b7801e346416c80210022216c6d4844d0e2e1cc4415861d0d9216842a98daa80f301e4058d4a71b3101ee0078d19087600f424a800b00224a6403a8da70e5612d43e98dad2122104a03cc0471b62003c68c801105a6019c8da8d9b01a6443487c872b00f23694253807280f3003c68c8751001e346403a803f0682368c9ab83c908aa107a033c2d30042003c68c801101b2125403380731b4a216c25c84b31b5236b46d3844d1346095c0ea81db042e364c6d08d9b06924d941098d9680e710ec38a4067801e034a023c021001e3464008800d05ba36a406d80eb092a12ec25b84bd1b4a369c6d691a101161f6c88890e7008e4a6401e8d97270636649b9910d1b42366c9b2895f06920d148354047802200840068da9001e346425b8da7097636948d087dd0e66444404584bd1b5a125422680eb05ba19840238d990e2e003c68c803d07d1011e0078d19001600449b98da121320e4c1d48d94801f00440338daf004201cc6d880b1001e011c6ce82dd0cb2036a023c00f0162179403c8da500e636c46d7802100ce002c00880471b5212c481680db1b460b9c17182e9085a36646cd8da111fa36ac10a8616808f003c0398db11b5e0084033801100f60b9c12180da801f03fc6d4800f04aa3642007c0b100e636c407f8da901fa367406e80c70bca01e46d28daf008e365400885a51b5a003c1638176801f072c219849900ca02dc3e98819001e103a05bc78f03fa0bd2058c0791b4a36bc0238d95016236642f680b701ba03f407f8d9d1b520b1424c843304aa51ec44140b79b5e02c40398db10042011c6ca8067002201ec6ce800d05ba36a410280da80f7366403c80731b6236bc0108067002201ec06d84b1016e36a203dcdaf00f236942f680731b62011c6ca82e305d2366c6d0807b221904be027903a816301cc33d8db080f302c40398db100f212ec8218422816336bc0398db10896367403c80ff1b5236fc0108067001617942ff8d99058a02c43c98797225a1fe412882110426365c026803507920f446d18da7087e1c1a058c0b11b3601cc6d8844b1b3a17fc6cc82c50bca01e407f8da91b7e011c6ca827905e23644140907b025e365c0b79026825f01348ba40b180e636c42258d9d0bfe366416285e500f236fc886912d0f2637746cb804d208601f203cc0731b62112c6ce84bb1b5e00840238d9500ce004406d82c105ce0b8c1748d991b36368410b80790bca094403dd12d0f26411203cc0471b2a01cc6d882e91b4207341718d9b0112112c6ce82e71b32018c1608dbf00f2) (ReplayFast.packedGroup 6 0x1064a4841e58d2e1a7c0f2474f827204dc636474385ca097a16ed3ed05ba1eaa38ec57707ca14e467347158a8a544486146eba272455c812467b86ea0afa330c4cb0d3a5234277465583f62f922f3c5830bcd194e3218d848ca30d9c285464f8d421a647c7856312dd192e1ab944e8c33096c9c185c10bb9185e338866f21aa180e49c86068c030c142ffc6411c7d17e62c58fda8a77052c29d45958b2e49722c9c64306020dd486945918d8654c4a1691d9232d1636237921308d915460f1918a8a770dc418788968a1b15d4405450b861e394a282c127191508ce2bd823289ef12c400844ed8cd60eda274d1572271134e74a8674899f2cc490340bd86ba02f225dcbc904c20d32259c13509ed066e09a857d03350a6604d857f20360a62250c2bf056a0d644ca44838c7e3b1a23bce470ced11d627f906c85df0bbc6608db688a74a84a4b444b9e5e499a0b6c14b02d910ae12f82e5069910761c68fae88373c44758815f1ac10bd617a870e882b1acc8a9441187020bd47c7440f86ae35d21f4c6df061e211a1efc49909850f5e1b494cd25ca13a442c859f0f9244e21e8d0bd25c90f062ba8c4680d7148c03543bd86d21bfa1bdd085001d0dd612082450c8645ea1b9c70903de12f42cd43418e1212f45d44335825604c450142f5876a0ecc65f870c85e306340f48568859b0b341688abe85df02546608ea505163ada174c095050a2f5216fd26720a10b76172924285a34e0416683df15610b36a349380857304ac519427981ea02aa136c57d29d109a68ff870e84af0d9c1b88c0684ab0cdc177425180ae014c0e14243817e03241054229a3a62ea41a642198c7618dc65b421586ba009a106cde109023cda102c05123b905b6095816d0ea639220f2d267084107665b18b7081c301140708193269a05d20e7c64327b505de36f92b482e707bc3d5416f8c6a21220b5c3810ef5053e32183010ced052633e86790afa4e2a091c6430ced0426018801f0275039e2a280e681df024c25a93688017002c7008de9050637f2075c6f10765039e297853b191d034e7618e7702b635c2068c1dd19ad030698d80c11c5605a469c40c182c6057469640bd86020eca05dc2cb13e502e64ad8cc2816f0fcc282869d28a102ce192850d107d02c62dc839e80e7191c3f8839a80e31614281845f141101b605481ba80d713341f2857b09dd00fe18583d7109e4042013c643167500965ab925a804707bc2cd401586b61aa4934401185d24db2007c35f076d002e0058f89050e3d4a005c28b050a3d3a004c1e71f09001e8e3801f2a4d000e1a08d91001e34648a88007000604046ce82c71b420b0c6cd82c91b620b146cc80bb068236440078d1900123694005872b20fe145c0b98dac8017000c0808d9d0012369400382c71b420b146cc861920b5002600382c31b360b246d882c520323662003c0030182001c00480b31db900261a08d91001e17e2003c007068236440078d1902be367c8fb8d94800f0d046c88003001e34640038cdb1b39001e00180dd001e346402f83411b2236840eb80230fae44b440c872b018e00946d1800b1b320c8441e800700121794038806724263692005c00f1a32002c01e8d97043a000c06290fc80170d046c88da103ae003c68c805f0006037401188190e56002c00890991b2a005476e40258006003c68c800b002202dc76e802480470d046c88da12252366419088b2802b003c68c800301ba21ac03a4009868236443018003804e3694001800909721f546d640098006009c6d2806d00123664011800f1a3200441a08d9103ae072c6d08d952682366c03991bf20b1000e0588da900d6009c6d2802300123664162800f1a3236fc00a8da3007e110410d80030116333200ac0bd1b36024403580271b4a01b401180091b320b140078d191b7e017c00883c9002a1f5c0458da70966036c1718db1017217940018427208d02e60048d990c02231a00ac0271b4a02e482880b900d6009c6d28023001236646df84b31b4e022c21085e5002a33ec6d040bd816236a403580271b4a008c0048d99058a003c68c8dbf00be0044044821713e64de43eb85e50efe203439780b71b460f2405c931d22b6107c6d38db101b2189c48c826d0ca20e5c1b4920f1b4102e60078d19016236a439780b71b46009c6d28455029d02de01f84410e2d02c603580271b4a01b401180091b320b140078d191b7e017c00884ad016236bc01080db05c6366c04480b70fae27cc39785e5251e40c46d140b78162009c6d2806d095a00446d7802101b60ba428540b1816e009c6d280bd0162369c6d880271b4a12b4008806d016e034405c93411b36189c0048d9900d6008c162878081a302c46d3808b004e3694256806b00da008c0048d99058a36fc00880d113e600542c940d1804e369405b80bd8bca264200ac06b004600246cc82c51b7e002c0088015107902e66d084ad0022076c6d692310f56166a05bc0271b4a003c68c8459029d02c600480231b6202c46d0806b1b32003c68c8dbf016e109c67c8e44816f009c6dc40b1804e36942568e2500d7003c68c834126ae009c6d2806d002220ec6d8806b1b5a126c2508da91b4e1164883865b263901ae41d8db10682364405c80271b4a008c6df800f296e368c0358da908b217e4431936680d7003c68c80b9004e)) (q (ReplayFast.packedGroup 6 0x3914703847f08f63812703cfb5090a381a722ce091f8e12047db4e43879e0c549394e3f92ce372271ac32f077533061ed8cc0985343949cd439f87b630a41cf43ff879e0ffa719c36703fa42bc2854e2b96be33645824e29823622c2712cf2f05bd38060f38fe080d701ac5564dfd8b2e1c4241dc3811e76003c41d820112da36e438647259d0a1c948084a15943a149c50a48ad8d62454a1bcc0f7015501ae035952506f222b49018d450b9e21143ff89bd15560b4425948ada40635146268c3d1ffa1334435938a86f301ac35285e706f1005e00b88ac98db005c6364bc9802e2f2226fc01709bd104600b84108ebf005c3af491d802e24723b9c0170ee51d3e00b874e89ef005c27b42f5802e0bd223bc01708ed03be00b80ee86f7005c1bd400d802e0032008c01700211d1e00b874685f3005c17c4df7802e3b926f4c0171d95379e00b92de8f0f005c3c3498f802e263a6f0c01727bd2c0600b8b009bbb005c7194921802e248226cc01709b127d600b89f49b9b005c9634dc9802e4d126dfc01727b936e600b92d6997f005c65f44f1802e13c25d3c017174d327e00b8c9e8ba7005c2e94db5802e489a6d8c0171fbd36be00b93e09b5b005c8da4dab802e4daa6d4c01726b9369e00b91b09b4b005c9514da3802e4a5a6d0c0172475367e00b91c49b3b005c8424d9b802e410206dc01701b500d600b803489cb005c807406ba57e480c2728d9b187618ec1f2806a9b37480c6a284cd1b3631042e795709b37480c95f8d452b39342e321879289cb480c272486b8c6e316233ed39d28490de68e68378878715b426e952686f30de46228c390c76480c6248d452ae2310a1bcca8706f221ac2ba92bf078601ac31d8c412a762842035cd45108a4e243ff867d256a01aa2e7c63b0c6a30fa1bcca87240613942e79203257e0f0c1bc45cf950e480c27285830c860d8437a83fb257e152c1e18d0a89cb351462d8c3d18b218dcab88c4c86f30de431e8d45108a4e24987881f046a13921bccd4516522c7c1bc8b2087874afc9018d4507860f9461d830d0b9e55c2629d2830ad901ae620806b18a5366611887808b9f173c2e5953c9b2f09fc4ca82e10e19242e31e890a9b2b183c5594233846654d26c9c35d0775364605693cd00a2141a6c7c35b286d0f0e62483c318b535d6189813a9aab2e0450a87711885278e29789e29a9f0e043d54d458dba2ad269cc5532619349e33c86832719346609893a4935b0d5c4d693ee9a1f16049834d0d85de057c68f4d098c8a361224fc1f525a90dde24f83769a0b14bc7504d018616293a5eec36717ba401a67ec361056d33ee31b91528e3b18ec38e4cf98c76454a678c4ff1785302e1018c0a86971a8c1a5827688230d5c1c08f2d082133b655b8ae30c222ba241ec83d1b16546c7f94ce78d5e1acc53e482d8d3e1a6c35086092a0220b2671cc591c762c8a434c2e110d120f682e883d1b0d336e4928ccda256536a665d0c706361a14345952c9987191c5fd4cc18b0a142265dc6970d3215248394c8b88fe214a643c1ef27d60e32636c08f29e900160c98004988f382c0cb8f2885070a0c6f24bf78e160e52127c485008a10a41df824f1d2e0f9a5f5c08501163722209c4a7082508361068f3e90931ac44244be5811202140458df897931a8c26fc4df09ba00d20a0d497028217825d6c05304892dc636d86df17ed236646c8d6a969f12dc23c48ad812222b24ffc1e7068e2612000c2c501d2000438d48c581d2462494741d3918a074c4ff4b15a17a1b2a51fc38106ae0d32519d00d202a554a507c1330fc1280e4e5860f138d28062bf857b142527e67eb83c71ef927de25e86728a5327dc294853f175527de5cc8535174126864d0800293e702240428df6923b191448e916f27a1278e2a2854318a5268e34d869f0c09260e4c18b4f0c7232d24ccc63b14bd262e0848dcc8ba318442db85d092d70d844e5495f93022f624adc7d90941255e0b08d26923b24742ed47218e422a8248ed2df047a178a462c1d313c50956074825483a72314507837113c907460e981d11d99125e23f849713f124660958e5a920f1b7c1b391ba92033b2475485cd1d7d23161b4836713ed229e72c92811d45220e4c2908b031914560fd851490f707f4ac148799832192460d44e989d24b92437c1fd140106460c8913890d7285ca9d8c5a90d31a6c34a86a1236d219e08e815090c70bc42b746ff86e21bfa42dc371107d212635986ad17591496796908c846718ec11944f7820613da286c5250a191bae0fe86ea908f1adcaaf483d8866229a41dc35f197520a624e945a8f7700bc3dd480f86be363a3c9c7930f5520362be92d2800b074c0024777893e3512348c4590eed079634881e488c31264230475586021d52405c03913311e0632187808fc3160496e47db810a24723ecc0f92539171631e85c48fab087c7a547c18c76412a3dfc57d26051ef62be8e288f77006c82447b98c7225aa3cbc63d29591e4ea188de68f1f03a494c478b82ba353a3c0c35d21a51dfe1ab900a8efb166458a477b8c825242349c5830d251de630a958a87a70f241e985068eef12b489a477386ae3f7a3b7c0f525391d7e02b90b48ebb04ec09e805925191d6e14289568ea70e8c37a473781c61cda3a4c42d1c85076e0ed86f90e911d4626286410cb2) (q (ReplayFast.packedGroup 6 0x55c2392c60f17ae464456044f38a8a13cc56a8725159513ce3078bd709e62b32600cc5d0c2632ca5ffc069096a2f425feca2517db183c2bb8ac097b3183c5754bd78c1e2b5a4a6c20106be160c0be894c97a7140c22f85068ef31de46ca8779156127464e88a86929b49544a64bd189ae16045e7c863022a15ba5e0c3050ced2eb60108d9d1c6e036a5c4c35f28312dfe06194b48b270d742c94b778d92154a5acc6a909ae1a8a3a7c0211b4e048a038c69d0e9e01c25a8c849097e2ca4658868120ed2d368478d9a9657131426380da8b9708642e58c7e965314e42968ac8964714846584b218de219c2528c6b115b9285e6d0866e942b166c0f4856e94273b0c0af8d709403181c30284b9287927ee15b8bad0575274630a8a8e92bf2ae430a8ae48a0314042814911999221be30a853d15951d7e3af850690a3196420c8606907f308430a8bfc899f135c267482f83de036a279c4cd02621ac4a45884f0ffa13cc2e68e888f5b1ac495a85cb08151bae31f8298899f1aa426745138aea06721f4c6db0dba32da192c6dd17d90c8e2c5852d196109ae36e8ae084af15d45008c38842f0cbc7e94177909a404c427879b0306160c1ad90690b0e4bbc3508b59264230ac70040b384ae29cc50a80b302ee21bc29087ad261a1e646154177a5ca21343d68bd3042a38aa059ca1514e620fc0bb882f150e21442bc830f06e21acc29f82170f4e21c40598c42842f424c31d8c3882ef285453986b304ae20fc972884f109a1ebc80987a5064a1bac1b8830f265a355c726832306722c842bc821709521acc6a2817713b218ec31a826b0b6e0fa42898c3a8dd720fc12b8a73142a0c94972884f0f361dc45e74325a5ca213c50b89fb06e2355c32394ab142635144e8857513b1095e41f806b04ae0c944888a1512be2c8c375900492bf4b944af8a1f8f5a2132488c06b17162d7c4f38b6b200607d42744325a57e0c92428cd031889127e3778670864b20fc488806b0d66095c24f92e5109a1e944af830f064a2d44aba81f510a1257e5e0957f13f5127e50f849f180d24460358b8b17062d7c4f38b7f0d5a15f44af8176907f244441f854514a24b944268b290f5a2a1a594d2e5109e35145c1821515ea2df42bb89d894a301ac62e8b8b19b20854595483f999220fc50a8a5125ca213480986ff155d2c8637f8c4c94a3244441f8a150d662f4c5288b2106ca2c8a590c4d51c5529465e781f1228a162c5e84a1580d62ae241fc91100d635145c58b8316fe3fe49728575109e20fc1b289d915ea13540f886ad16fe45142c58b80907f01ac41f491180d6095c50a8a51164224444f1818f10a12c860358257142a2c845284b238a222f42590cbc110de403442687a517a2052c8ea4a5180d6301c5ec8a510a6a3152528c30f0d663934abb8159274d24462888bfc90a30c3c806932d146613a4726884f10b212a43d787c9067224448b282c310a1287629f8d18942b01ac12b883f907e2e2a4afc63b16f920fe2888b808f5b0dc480987ad12be20fa4c5c14b112d257e2c3895f067526062c3895f82e201a2486c57716f921460768a50905f28545094257905e2dac4178257178120be4af836713022e2a2e7c98b296101ae0358297937a29cc0b68aae80d701ac329809900d61aa414b86c10ca6090426b832d02ae29742e28ab1150e29cc5578ab5046a052c1338ea48b8b4df413e448d8c6a4eda196c59929b6079c0344297956e0cb414b806b106e0e043d585cf105e21ac5088d45108a214424689470b8920be035829710d620dc50e45cf921a0cb22e2cd451d322e1214bc82f0b9e20bc196806b0b8a24342bc8b210b020a5a590cd4515ea135c2c08b388b8b0cb4417806b1a8a08542e28b2113a228444134b219a8a16145908577163e24b461f4b218b0a0a5e6a284d7052d171610a8d4516be2bd426b8581061a2e1c2dc8b7d0aee1712587cda308ed251e6a28827164920be4178946960b1aa483e494797a60cb44a38a1d942e15e472f889c928f2434591830d00d635142c28c59187a099c2bb92c519c605c41b287ab18ae1abc9da85bb08e252f4811490d842a01aa435c653013120de2e7882f90d630f2196c837105e063c104806b065a07dc486432d865a20ba486c5530b021df46824837905e351441b8c5b17ae15e4095830d214618d46304837905e15e4417832d128e2f040958545274a20dc357863312190cb60fa818f0412278c196490d8f263002417c82f142220bc0358653143a026448685771881243632989e30aa624345828b0f0f86213c80892e7189e1eac1b290b117f92c3e3cd93ac960b2f4411a86b1169a3a22486cb21160a2d344864a1d905e15dc61e492d8b722dda437c53517a120be4178a1d041221bc196c32d0aa63c92417c06b0ca620bc4968633002a2c3c72f863d0a8a2ca2587cbff0c7a2c3c5948b8916092ffe5ff8c5b17a62e260fe9576925b20bc4f1806b0ca6351449686e710721e8c427900d2ac62ca2496cd4526b2316a417c06b0ca620bc485892d164520be4f1882e925b18fc61e482f9a8a24b45c4416d83ee14bc0b6481b903620bc3154d0597fa2d440ab8d04943b151450e4e5f8a8a316a72dc57913cd28462bc8577142139664ca82ba9c8f06f47644e45838a015499a4e078406080400b81831aa522fe1e288be9c0b) (ReplayFast.packedGroup 6 0x1b7414c8d4f1525134e53f84d309eb22744db44d38dba211440f852109a629dc53d82350b7217541ed928c89a7303c53d446fa93211ba14cc6db1c5502ce36f86dd17dd02c614c80b11216161439082991216184c05980991e2629cc55a8a5d15322abc543853509e902ce14c890b0c2602c4364806b01662ad4269860f180219246148b2325a1242e30989bd15562ad431b857f14e63514664935889a72c945c28d4518ae134c2b9892c8c270a64058890b0b0a184c390c36113cd184e14c890b0e42026478985470c2602c4507cae714fa299c54884f51545242e30980b115ce29f44e38ac10dba1acc31b857f0a8e4ad229ec6cf1c02213a14cc299121614f24f3d3150ef114f605892fd0a7a35144de8a73156a0c2c31186371555274665882b6928f15f409a8630921b37245d4453d853214f4485c361247a1c8605887788a7b02c497e80b10c2614f453e86b30d9e213c3cd8771138d134e5c2894718ad0e6e118939e853302c497e91ef05323514539857515364d6214cc61314fa299c57385750dba18e49ac40b1873602c4269858505321aa4343439b87361b2405884d30b0a0a6401080b30b7a19148b7875f19be49b41188c9f0a421c84648890c8e43324439044d38736284414c84d3073616f466f86c90462242c4f18c90921735145c38b7d170218dcab848c981ea0aea41bc8c91c391c866a28b8716fa30b45af44d385320e6c05886a90d9202cc26988370dca15cc2358720906f02c41cd829909a6242c41b872092170e6c14c8d45121620dc11892fa89a701ac36480b317062e1c4f38e5b171618d410a8b6b03f6134c4afc587141d0a66364802113a23784144839b1536511c1188d3107b628444af829895372a6c58f8637164d2a6e31c863f187d257e6a292fa853335145c38af513ce2df431c829927aa0bb4630472180d635144af872106d628e44de49d187361b2405980991422398c6a28ab1104e297241fc3590c86373415d82fb07250e6e41f839b0d9227441958b730512290c2a982090a8a3c92464c0f905750e6e4e8883f16e617941cd4445919211146bc843f1b0129c65aa8d7108763ef230acfbf087635ca1cdc61514f61c844af85410735274641f82150161242ea558659029e1e0407c84c8907f008441f8de1016219049368d3109ae1604485865913a215a425784b90ef52746acb95270ef507fe53781ff14e1242e7a684d70b0215a42b781e9196d20fe2a3883f0132398435986cf109e1ebc48549118aee2f6a485c61514ca2b844e88e7104ce257c9e3922a907f18547308a6515c2271436e863916864d623d6c13d000513462be94fc82ef026c09a8002816302c4a23823102ee1eb42688aac82ef02c40bb9447046234c40108de10c8220fc29e85270c2e32345c08cc318a920fe0589447046234c41ed86c900423784144883f10df3244541483f907e1ab468192e48f5b324453b44ef8f5a1a0c277483f8afa2a6a3d6d31120e2298c31c8ad88dfb2a1437e46038c061a2c67146039a524b920bbce7902ed13de19784f68a63180c33744d18a622b2212bc395076d05de99480b1816200843c986e900d621bc30a8a7b15961acc3d593ed0d8a195c50082e50b0e2b541668abf0e7615ec69e8712816324444af890b016205dc2f28e8514f505de4af8acb25ca215c40b814f097e13dc3218c5d09aa07c426840b18c2a2ab44af8e890c2a29cc36480b310921b3c427879b04ae05dc30a8d45107e300c26680b084af18546a28d5504ae1eb2744c90b1cf345ac27b490b921639e45584e8587361c8227ac26709e939e64248e7892171b2430a890b016602646a28aad155e26f42be945e96e70084685439ba5ca21348099069146612a41b588590f921e94427879b118653b48ea92eb2aea0e6c0e58b729cf318544378e6315960c2c9d54e718d9202cc30a89d11cc62b84532837104ce553c9724e6394e6398630a8a7a990b04546424e5f9a0e48d4385405380a6015c0e24e4d8b7a50b41e48c829637450452f8637163538de2bb8a5e8e5315dc3948846953715ec4df44cb954a2a6c54e84cb153d38ae36e8aee98b719048c0475f80360fe462d926d0d4e00842ed869d0d2e1d7a700c6dd10723bb431c8a5e92b745bc4ad85e29bb704dc5044db3948616ca6d1cb372569365659586769a3315d42bb8aba9a0b341c2344d03909e1e6caaa90c509dd338e97294cd109e52045964cd99a0e19ba664c52d155d32de2cd93330fc132cea5881329963482415d4c61897e4c5a62ec365074a451c6ab4c5b8042178c2ee8c5987f2379a110c69f0441313e6b98e7902ca3c92626c47d264a178a622c20914863c92110c2210bb9200681a931689ef50ac01084e9a956053c27b80bc8417031c06b820a89971b74400448ba1060462237d3cd009211ba1ebc4cb09150f46257866e83ff4b9442c87c9109e1ebc1b483d107ae13a48b2922b1aae07fc310912087db0fb464f48e18c762382621c4df0ae12d0e2bf8abe89a71b6c41c85af168621c425f82ed09a5280e5fe8a03151e36cc5504a038d92183c5018a911bb62a8a61ec54517fa1b3c42b8817187a21ec2d94c3d8b6630ee364860f140607ec5514c398db62b32615c60f0c762b02603c4b10cd6131c63683b69647161c5914bd997b22b92192c6df06492b363928ad5144a)))) (q (q (ReplayFast.packedGroup 6 0x1cc6ab845f15063e9c3598534800300046b540539652190c1b086c906560f0c29e8b730502014c273838d00e63e746b58fb308be0b244628fa680a714f424f84c5098e0d8432182810042014c1ba8245054a00cc188821d08062ecca6e80db1f4235cc7dc82c11189014e1b0801d04a2014c4fd825318d90f0e14082b711825374303893908b62ca41e1453d88b622ec3034079898a0364321865910a219d493590fd19fe01e229ac5cb2569149e0c48c428a230624288856d0d422d5a288c1890add13b61ae864319621d52233c3890309105e20b86c906622ca42a78c44883b369c14d8bb2882f39e4038418586b200c400d8dcd1b6209c40c280da87873f547d08fb91ae60b24462439b826615b2187c6430042369c6dc8670847f1a54416407389ce1072038c30f00e202c4039809908ce02cca7080b7882e1c948c88abe80e702c40388073061e1aa41cd83c30c8253dc1f980b728fe1a7c34b85c126461484a82823f19ce54242b984bf0d9e215c40b8db287870e6c03894e10d920cc41048a4319de2b321cdc0b100e201cc18783c30a8a0e6a20bcbd715a90f0e35480210c8253dc1f9860128fe1a7c34b85c1264637244c7870d2a0a105c81995090de613b21cdc07100e61b241cd832f22aa103c6e291ae873702cc5fe94e126b20f0a19fc4c717810c3e038833f061e34645948ce701321442187c0b1067e28bc1cd85270bfe03dc1874527873628bc055830f965201c4673833f0d920cac18786dd19aa2724534809b1585144627a830e89df25d44d88dd11dd10e6e19f92a90a210c3e36792b5061e213c5968c910ffa0e6c277451180e60084058833f0c8251fc3008dc90d4e14443bf93ef0312156c6dc87108a2328bc0388ce7165213d495a8a2f165a54e40bb44f58dbe1b74549430f94ee295c53f8a790dba18e496740b38dbe1b7489e80b283ff12a461d81fb138901ce05881ff061e119c0398b370d0202645fa80710a8a2c32233c64100421614a7b83f30ebe1a746ed8de680e72ca41878073255207fa039c30f03fe02640388bb90162346403984c5266612fc367884f0ffa5334596866120ee161c634430f80e22f642a281ff00e213d4a70809908ce0dc418785111c722afa288c60f17da299c71d8ae689eb2ee4a7086db05564ad2233ca8f0c1e2a4219fc07109e50b7629f8c9683ff0b740588467016e14840ff8071145a0cfa233c1ff00e22f620ffc2dd00e202c40ff8521016e119a254caa10c1e2a8a05bd4f707e602dc2e088412645119e36d94e11599105e320823f8ebe08fa0ffc0711de62ee40ff43c3a9c213d216ecb2900e20b74517833e8717062c639433f939a2ee429e8aee85bb01c45dc8a2f03ff53340bb853d158618fc5344177937e18dc4e4407380e2533458d84a9141e2a1453f90cb14ad01c6058817700e607fc04c861327da1eac0f786570d8a008416e838b0c0a0b6c038867483ff15140bb8099016201cca3094e117ea161429a81ff067e15dc563433f85561acc50f86ce83ff0aac35986cf109e1e6c52c8911125a07fa155c57714e901ce594802100e64fb43d58177013209240f786571bc2179405884270c260e2c16e82db0c0e19d420b902b08b20cfa039c073288e08c4293824b16523242039cb2900e505f6595817d07861bb2125c5770aea2e320ffc235192244ec5b3407382ee026429380b105560e34273868100e61b241958d5725ca3ebc323884d29ba1e9412592eb03fd01ce293868102ee026415584e71aae4b9442c87c900e6144454f42ab804205dc04c85d50a4e25342b980b10d9209043018659098a1064428867504b20074155854f08cd180e1af86c90042367406d86230b36196cacb85690d321a7430186048c470d7c36480211b3a036c32d86070c070b942e1c32f0765149e29381770132179405884270042180c6f086c50cae1eac16e8c8707160924302860705b6170c33a8b2929ba40ac19fc6c9065609047bc8d731f420cfc00046039652180a293c0b10c26149c320802102ee02642ea8751129a2eb2301c527288e05dc04c8d31109208c41ed8bf50c06368a309c0210d8a1e4c32b87ab070a1ba41c18b2b0cea367420c88510e2633822eac0c50186031c101839506f5149ea70817701322fd459485348953403442c87c91466541c52441db8952076a273ca851fc5114e36d845288df2cac33a44538dba294a0bbc0b1004211bca308de11a62511c1ed93cd0462114c51781768817102c5c6857f13d5102e2be857b13d105de0bb84e714be102c596937b167d102e29389e10816275a293c30b0ee204d44a38527218e18dc5a344e796062be457d85270c0505de0bb94ed0f46421c2ea84e713921b7431c88448bab2cb456786dd0dcd139e09a8003218e026c269c639158505de4db8a7702ee29d2237c46f09a626d42bf8a5e89a7134c51285d50d6615cc3718235125a139c31245d5958615fc4e444d3936e15fc53a446fa9c211bc52b86b3136a29a418586dd0a7a188c8518521024e4c34530446f89a61b2419580b10baa148423786130e422714570830b16951c8626986c9065602c42ea852108de184c1208827046a33ca309c241136e29ec53a8235013637922eac24109ea1acc95a86dd19e608d45704535a99a294495a44d389a614d44228827210e427c4e245358dbe) (ReplayFast.packedGroup 6 0x453406181df00d900fe01f8c1685b32d14a478be685a705540ab811d23d50b3e5ef8b0a859707f44f2418580520612161c3811c7d08ce29c8232855b0d7460542a38ef233b214ec0df0eb509fe0438bea84b30d144344253836613f409e425186923702113c6dd2599018e031871e844b017c99e42139e7613c2108c2d90c3105be36e816e840b0bb417440ed81da3f920ffc76b1bd107ae2bd87c082fb35946fb41799e5a3732078d14d1c51038e368884f0f36207436e85b9073e4c7a05dcbd108f2035c0a18bfe80b3016420140b78a9e3f4a059c389070e36a2058c545299101e6061894c80e314e42968b9880a7049c6874043895e12c45fb40278d621acc5d2400180a601c43218d850002014c03886430162009c021947f00f249b41f98073084a542203cc00103d601e2021c00100e2009c0a780530c8602c40108043123a49b41f980730036136c05982fb2392456423480b72b2e109491a858101ae4a0c2b540b78536006c12980d7107d02ce1f9926d0cea3e0c81d8d0480870a640008179016d009e03886c909ee02c4263800100a601c43218281084e1b24010832b0086389c0f58079123a53dc1f9807300361a5c904903b004e19ac3868da10e15009e1048a43004d01e60bc80b31599010e02980710c86010c03c81eb0162131c364832b0086482400094a100a601c4140842701760fcc11e8209148640ec013cf191baa351c7888f1d008a009a05dcbf517fa05e425484e703fe46ea021c0b10002014c02182ed00e605e40f584e7140502d63218c7a80e70fcc9914043800201c432180431642256c0bc8c3917b1010e0008bb9097e01c432182bf0fb24c8c61e4027858a1c6a000c0710002053c02986430162514c5b985e50d521b24195802706c21614071865b00e6139c1c6804280e7014c0388643002a009a021d27b00e5009e0388001029e1b2419580530c8602c4a298b730bca07ac273838d004e010c32d807300f30aa459d40739f5a190c140921900f1010e7d6814f084e008433a92e91f660bec18191590536435420c849d01b6380c7c58f6f038e021407282cf00c633dc3a08d6b090a11fc22b95971fb1009e0388001029e2dcc0f5838d09ce1b241958f55004e48641568e0300863eb4072829d1f1601cc32c874f038e179414080b51ede018c16580bb092e12647d595971f5102d602980730cb643f42fb85fd044e2d62013c02700e101e67ce817d04a203c47b7821106ed01ce0388001029e2dcc0f5838d00a602c427386c906563d5433a807300e200040a78b7303d60e34364832b0162139c7d68fb3093a19d418185e5004201e405a90fb1b4e3dbc70181c705a6084c04280e521c501ce17d8fb31eaa190ca29801d00e609647d595970c0d038e0388643000219ba03dc6a10d361cec4d1400180e2014c32981eb0162131c02980710c86514c000835d060252ac128801d21f6164a000c1eb01621314038864316e6179414084270d92008419584e7071a000417d866b1b4e3ecc0e3807b1ede181c071845b2b2e3d546b58fab22b20a6c2518e031f16037c05d407b918243f47c580330422549c7d584a300f5038e7d985311ede3e9c2e6889080e700741fa827f1f4e3e2c2e6862715c100060f5807116e60e3402986430162514c27386c906563bcc26385e50502109c7ce82052412380c07180010de62c8415186471f1601cc1618521044a0914108821d0c363dba112c3f500ae1422000d2091f3a190c14089d106ea23040268000840b07ac0388b73071a014c32180b128a6139c364832b1f3a3bcc26385e50502109c18786f31642191c0398521040a3bec25082b51c06084411280e31ede0dde162861a840b00741fa84a1040a1422187cf9d0502274415f88c123ea00060008f6e83d701c41ac8027804e014a0bccc2b157e18dc5704053882e01c4058802100a62474091c0310f75014e2798b2900e2048c17681790c8e2dcc029814f03d6139c6ab8a830e462aa20f5c071082e048c08985e6824701c4029812282fb230487e821d056d05e602989d500e102d633a802100e2369c17d8b730bca053c14088c121fa089c0198211176611e4273838d1f5a3eac7d98f8b093a01ea029c0710d9213dc058841700e20084029891d0062131423c86c9065602d40be8b2901621b24195807106c24c54335916f0042247435384c5098e190c1bb830f02f2119c4ca82bb234a06e40f59451205a117c62741eb8d3a1a7c34b812503da07ac38743778cd6191c05884c5098e01c432180211772474c5d482b7030a08c4367884d20261bf4437417d80e2014c8b780b10042247401884c508f21b2419580b504ba109c1e18b2902fa0a6c212854f1f7e3f247ea8f791f1a0f144b24253862610720bec427264640c422f8fbf1f923f547bc88bf1ebd02d68b786a70c86109c2f285bd1a62511c430902d08be20b4272817d0cd602d45948fbf1f9235cc7d083771ef105f6321861680a701c436484f700e2105c1b082530162014c68c8545098a131c20b807100420f0c29a830f0cbe160c2cc817c8a6b191c05884c500e20d8432191d3175201cc62889fa878701c4188c6430ce1014e038841706c2014c129c1130b064922029c07116e602c420b802100a6191c32d858302fa161c5a84251932a27ea039c38d09ce0a64364832b0162)) (q (ReplayFast.packedGroup 6 0xa665168ac705320864167440b8432172a16ec25900e20b7463f42cf915a2b7212cc40b059e194c248876f0d5a09643678aba84b31ab436d863b04b11b3e50e86ce8edf0b3c10a849100e21ab45478a1d1595124620582cf0c861dba205c2cf0d921d543c0832f285602f482980f51b5d0ba65ab859a85bb325c2bd8c9705ba102a167c00100e20b3ca70879309221b6c52f82e914ad0b3e167879284672b4c1198ac68f2729b46a08ae4859f2afc2bb82ce8ee319b41db45c386be170a3b7c1830d26134c2c38695290e0d9448146e188f21abe797940886f30de4a4c8bcd015519fe11a8a6689a70d7ca1b44b39bce2d62241c15b1d3905062c0818b078504de34e81371411046608c8140881704c426941778b3649dc4fb40f18ede0eea038c071255200fa05bc4b123a501c605b8001288e01c45ce80f108162e345cf86dd19f503c605b8a2f02ee01c405b80f082ef511c05b8071173a0004366884f02ee2aec7768ace81e300040788ace80e312cc05b848300e114e609a84d28967120ca238001273e12ca269d3e32a861b2a259c4b3109e1b2c33f86af128e27c2259c7fd096626da241c48300021acc18590bf026a05da241c0b7145e1acc00085390d96213c3cd877127ee272205bc073016e085401f445189f6495a05bc001288e339c3208ef3016e454c34290bf024e4c340938d0f1a8a1b7c0008ce70d9a21543ef803f0d4e0f6c27d93ef151a2a442288a88816f0004a238ce70d9a213c0bb8483016e29a2241c6e10906134a3bcc10901751d7e6a28cc71a2210d4689475b8de60afa3a8c1e901b51d062bf8c9a859f1ab436d914922a6213c3a089d9133107d61678bdf03e91d3e2978a3c8e83299431f8abe8e4b0294aa84723888a11a4035420f81220084046800b041d1c862a28f308c2702b4055801b0c251c7e87691c905751c7625884af0e211bf64e58ac5013629aa376cd9d24f637f2374c81b28e51b46a53800e8d9f2a2c38e8a88864f54841934663a6fa365a1c1c3830cc51afe32180c505f60b844e846bda256055c0ef84d48d631ac45d586bb176d1ac635e86bf19511a065a4809b18ed198651294c88ca33c3c757815f1abd189e08284c88c4b035c0c64143979e11e4a5880d7028615aa311cb4118de026c51b46219c5e513230dc7030fc1186636f86dd17e5185e81082490e19184e061818c8c1f249438740678b321bb201ec03d00cd18164d08e5c8c07161c3f045fd8c761b9a279c1fd09e50c5ea90831689e707dc5064353869a0e4c1a681e706a50bbe177815b1a3d125e24b84f31a6917de06c95808833327420c8be283b325ec0ec837116c62f122f6c6db2965172e20a8bb48aeb25fc5b7836906d62d8229fc56b0ae21bbca3141499a4e052229ec8d91d790c867618fad06423dda277c4ef0642375a29ac09b189514b67a084351e79125e4538165128510e66be84391fee125a278c4f11a85144e4bc8d1b085e26340018513032638f2289ce4f085e3942200c031080113de76f93511a7d13ce9408d4289e33b8c2208ed488f711ec7e944a9895250aa274d0532269058e7bc81631d61136e81e821b01be3822265c4cb0bd617b47e244cb9ee617a47bf44a9a5c213a2250c0c501aa081a222c4451079125e21c948488f751e46bb43d787ae11ec226843f1ad911ee6bb84411f75119e5388d771f9e10d47e1445ba4624d9c50d441d83ee290220cc2671681105e06c912487eb3f147bf85ed1fad0f5e7e78d71088e3eda1e1c4d7033a0f2c2b7414982924b021cfc47b090a385a0c8cc13032244fa1c7c6df10890d16a688b9a867318d41cf43318dbe105215ec091011a0af216cc38f0c420ce2165c63929910aae32193a284b315dc8a9424b8d36265412c870c83eb18dc583419d89ae428403440f18d661b748a9403f8a8a00fc53f80f1007e000435986cb109e1e6c84f89c881e3067407880010d661b2c42c87c9109e1ebc3cd803f03ea53b45348bdd152507d604c819d80021acc365884f0f363b8401f8653159d03c6552803f81e200fc18786dd00020aaca6440f1807e067407880010d920cc41048f2903ea0b2a0cec0f1007e00044f286dd068a18dc5b640f185b200fc684824b01e218dc0ce8b8c81e300fc16c80011a12092c07842d9800200fc16c439f8c6e2e3a16cc6d1109e1b7453d8635055620e2071c07f28024f9c4a5403f807e000436483310412290c79440b78c6e297a01fc00101c61b24198803f016d04de09c81371bcd00fe01f8585288e0b6404c839f00021acc365884f0f36213436e8a0f0b76548c1eb8e48873f00fc0398b76816f000436480b685b300fc68480010d920cc405b40e384621a2201fc6c906620004071803f041221ec794403f800200fc07186dd104253242898a30807f00fc071865300021acc365884f109a1e943d7809905b2194454743458af25322071c0e30d6618d436e8d19256900fe00086b30d96213c3cd803f068a000435986cb109e1e6c01f80e3066a3922071c001073e15cc071439f800218d4078c6dd299100fe00086b30d96213c40e803f1542274ca39403f86c2000436483310786308401f858501e20e7a1e1c0010d661b7431a91530ae6038c265403f807e30821cfc14b1d910dde2178d76868b427c503430f8c7218dc57b42e98aee1052036c1570236) (q (ReplayFast.packedGroup 6 0x35847b5928f0e62011c4158f7511461794000861c81c30f14a5b8f71086225947bb80dd090a10f47b5810101fa3c446b0847323463dfc07088a30e0e3dd2070cf7112ca3ddc2428f7d078a030c67a85f516fe4f042b180011dee31dca028b9501c2053475844739e221fd488d897f12b510f61e294b71ee225947bb848519ea031c176847308ba358421e8047093a3dd47bf88a30ac217d2239d23105be17ec33a43c592ca3ddc06380c3018a3dec24d85a51e2203ec6d28d611bda0f1421ec43112ca3ddc06e919510150f161e28f730186031406389651eee3dec2d28f111b4a37b42d08f79090a261a1e2c0c3018a031c4b28f771ef616947888da51bda0f147ba89990186031406389651eee16947888da51bda04047b5843d0186031406389651eee16947888da51bda03ec6b0849b086203746628852878b25947bb85a51e2204047b580c3018a031c6d28ded01f6358424d83c508fe267464587350f9611ca4cec0c5087926664b28f77018e12147a68f708e5f1cbc405498d890a3dc41e58b4e807b358401e8f4692ff01bc06190eb083510f6140828b050a3d1c95c8f68886325947bb80c7084e25fc7bc843d08623dc49108f7292f725ec7ba497f92ca3ddc063897f1efa10fc4c3d29f1ee125fe4b28f771ee610cc7be497b8326159477b4979a5763da24b2c0ff1ac2040c78880c312c925d620d81652306399a4b2c41b02ca43ac733495ba4c6399a376c32f0dd9255e09589c0929b507426f494b807e30cc5dd836717e51b3e36f86e70f6e2fc4118902924560bb413186ce92870e040a794ab09622ea2496c27105752446595814e834315e4095909f03ee0682454c63f10891c662c59585108d129e0ca810d010e019425382c90e3120be257882e903f1a7434f812489e3052c27844f7884e207c8688421132200c40aa84f689e3109c454881f21a210844c8803102aa13c2454cedb037a45344548f3d1d1605946c346cf8c8633f2177c2ef0c0b1b3c302452d8a5a244421d84331a99244679c844d1a95242e1bd88eb8406036a46cc8eb15c5233e2a994f70a9d1fa637387e922a52326185836b16210dc61b8898a85cf16f43618c83256e036417390512a610ef69ec94b70b21093612683bc918b08c403841918f921e8c3db8190917f08f40be423b847a08ec01a452d8a5a354225bc641144619bc9fe84b71e9a5142456c6412a9a22b245dc4d506ba1eea456c479296212dc38848a7ab2e51442df952708d1227637788fd0ced04560e281c1022a22ba448c1f7119d21ee02d80551ac509ee04c827a90df33642344849a2b6498433747e781324b6a315c849085a111c6a544938c760f949ba8231029e52ac3aa8781097e191c13180950c561f9c2494869830650dc34a905690c33894828485d83da047a42cc0c524b10f7e21483de90ab05540ab801b018640ea3c5c1e103c6536a3a6cd330e9a21543c581671a6d21563a689571a5521367368d6702b63ae2424cf3308763522420c66b160120fe30889c68803006c200483da30e063493b8570905b03149224827946a493c98b48219caa35340ad8e9e903f108c21080c7130d207691893670e151f7e42e93868f8312f48e744a59ee612947bd4537980a30746178c250a6e30da09bc3f3026e176a376c6ed07691eee46489d08f4b16ec113479399321bcc2b7476f89ae1aa45988c0c83cb079486885da8e4f316409b45ef848e17bc57941a1a112068237dcb41026a277a376d1af076508de11a82368d9f000c4d0828b1cd11ab636d959887a704241e9467d83ee28da2fcc63d0bf1134626684d08cc31b6c37d45f9846a563a2e9c4cd0d761a3229bc5370d6a10242c58a268b9f07a493b44d981aa035c33243ed87da1362276c79b0f5e13b22e5d0f30769149e161870c8a0b00cca8e44eda27e14142c44491848201e2205c32f01790a56000840b07d208c414a86350d122e4a205c00107d208c475a43e980f200fa0a4c13502910f0e18586db21450c5e098867c8497172418b422b8456092a1c2c581078506762c0819c868732ec36a4331896a173a147c6b70bf109461a1825084d719144ad41db85aa076a12cc6e5051d086618084ec8313032429340e18392038203cc2190002062436480790c860c04970880f0b860e146dc94aa80f30864000818904b20264443865d06be1b2403c83311b71096610c8001031209641c28099110e0d7c364826b0d8a16541f4426b80e200040c4809929c2339c135840b1a8238da205c4f522a50fa66e483319b3a0b761018e3484d708646738071000206242c18259070a0d9404c888729c20d7c192826b02e20b3c2cb8dc9040645ac2e942cfa6321c2a135c6cd22a6213c393891084b3026444386c90b861c34347835f00f2160c3764189843206243aa87811de609ac12c82632956191c32b816f09ea339c67c8ac284d701c40c489c52a7608545654259870209c426a8dc51b4a197438e8a208313062403894e11de635045318a690dba22b2119c30b061a29ba0c4c071144a08640c494e1151e0cc453d41898d9253843bf81890c5209ac33041898d520e0479d83570312160459d86ed065e03aa10cc00100e20964167823305ba2b1c10c886b17ea2bbc2bb8ff129922674093852119810b7663f83e9167a102a119c25904660b72167c25900e2) (ReplayFast.packedGroup 6 0xec043810d011a3dac074822504361fcc1608dbf099502860208f11013a06940d78e67036a06dc0098f77280201242328f7902ba3ac425488b0813b0104788803d040e43b46b080411e22077c758815b013901860ea89251ef5004e00990ed002601047888061013b029c733406180823c446b0815b037a3ac2009c0131ee2028406e80d701da35840b1929f1bda010478880dd03c63dec07680a11d62004c7b88d6102c6056c73384ff03c23dbc04e806101ca021467a8f7d01c204f40d881b324f503b60098f71007a04ba06ec0a11d6202740098f711bda010478880dd1ef2058c0ae8d611cce44747be842708ae03b49388f6e81db3dcc287802100c2039404281d70b423dec65f8f7f09961f3c888841281c33dfc26581da81bb02740208f1124de02740208f1101423ac467a803d00263dc48708d6102b6399c9268f6f03ae01846f680e5040e063c0d1910f1dee043c06e8f7b093643d47b482d7054209ea06ec0e5010a00f4a5b8f73093243d47b482d7002e03bc7bf8f7505aa1db49a940d1a9b6153a050c041037a3c4204fc47f00c9027601e80131ee204bc6b0809d089a3df204ec09f031e37b401e80131ee204bc6b080391ed602747a3877522d21c5a04ec09f031e37b401e80131ee204bc6b080391ed6039402d880b0e5a446c14e809d1ed20a048ba409f9efa00f40098f71025e35847b58ded01ca0104788809f089a202c4de87310e661e543fc90331ef6126c261809b04120e5c17b409f884e3dac0098f711bda021425f80411e2200f46b08039013e40cc22a84a5040e071c0f084db058e3dba04fcd6100823c4403bcf7902c605a48be8e6680cb0394662809e802700f40098427088201fc6b040139bda12140208f11002601dc03280c9249a0284937406580823c44032848501ca03441408cc5250903460208f1100ca121407280d1031e331491440d180823c44032848501ca130c3fa87f9223648a40208f11206e0ebc67a924d1ede358402f8085235e37640e381df1dee1d2c0b1819505aa399c7bf825324f502867b7808f01223cec77b8f69066e24aa03bc0131ac23dac6f68077090a1ce43fb8853014220a414082851e8e25e47bf40778e5e3582009cded090a011403b8019003601340258f471cce3df42e680dd01a23dac05082390e72004c46a40d1890a011407080d11ee61f4422e83eb09d63de2068c0411e221ce4914818f032a034477b40e1890a01140208f11080e0efc12783e709961f3465f87d31ef6118428b91791d61019624e849b1efe32fc7bd4041807a01946b080411d6205648cf8e6680ef00f481d404180ca358401e80771cce059c7bc925122fe3dec06e84650081037601e807e80ef01946b0803d00ed019603781f102ca399c8a6841a807b00f41e240418b4a3dda01ec34b00ca0724788803d018603cc6f680410326065c77b8e67130a012c6ba404180823dc44b28f7701e637b4032803d03923c440e592290e6a1d6406e886713fe3ac44a98ef681bb03f47b58065007a0724788869f0d36030c67a8f6f07720e64502811f1d62052c4f2406580823dc40e48f11086225947bb818f00ca3bdc1a580fd01e63dac6f68045090a48a439f87f910523dfc1b98f6f07720e64163894917f244042d484991ef211747b940658696063c0208f7103923c4421889651eee037407e80f31ed637b42429229029a1cf439f87950ff220a47bf83731ede0e641794041807a072478881cb086225947bb80dd0796358407e80f3009e3dac6f6808501c23de4a5b84631ee6019424c81cd07be103c73381bb0082053404e873501da20647b782c906e63dfa207c46327cd0f7e0e48f110796358402780f31bda03847bc81cd08c652dc07e803d0d3e1a6c21883df1efa182450c876109950f7e7b58f111ede0ee48d341cd831e064c0cb8ef71cce13fca6c40e1839203820e5c1cd03963dbc4338eb0879701bc1a5c1c9007a1a7c34d80c319ea047c20d41c9807a1a7c34d80c7018633d407d8d6103923dc408f8eb102c6056c8ef8e6709fe4f042a741c9818603140638da51bda03ec6b080bf1b563dac01e869f0d3633d408f8eb102b6399c0e4828105160a147a38f690fce417a0e4c9651eee121421888530e5e1ce20a6c03d0d3e1a6c35080c519ea0a04142834b1ed103860a68f10807b03846b0803d1ef2058c0b48e67018643aa0a6c9650b523dda070c03d1ef225947bb80fb0b523c4201ec3c512ca3ddc06e80e11ee610f46f6803d01f63c440a68f71090a01141ef87f50fc6446c239414d807a03ec78880fd1ed610f46f689651eee03847b983c501ba013c231814d08fe3dd41e5856507fa3bdc27f81c91cce129c4c68f7e829b00f407e8f6b087a37b44b28f7701c23dcc24c843101ba05347a38cc50141053601e846301fa0f14218896516fe01ac2ec8676807b10f46f689651eee03847b983c5018e031405f8d61029a3c446d58561007a3c444b28f77093210c406e8cc5017e031c0628dab1ed600e406e8853013e0a04142818f1ed208249b1840f23bd00f67b58f47007a45a40504561878a10f46f689651eee11fc7ba84850eae3dc20a6c1f1029911ce06e809f0eee25ea21ec3c501e603d40a640ed86ca0e6407683b91289053678889751ac103861e2843112ca3ddca5b8f711efa03846f680f301ee))))) (q (q (q (ReplayFast.packedGroup 6 0x16f41a541638262255a053c6490789005600a8d1903ae029c9e086d715a61a5c9768231062d029e0538328802b075c05386410a920ee462682e703ca389c00a8209148614b48c38157214e2bac541840902963a7200ac015214e2bac273816284ef18ac16441d785ee029c32081d70a920ca462683b903ca1b5c233869728a213fc8c38157224e34720ebc641014e148468c87eb0ffa075c13b907107b6037e06f85da84ef29dc1b58a9c83af148432087eb0ffa1adc2c590a9264e21cc43a84bf101219bc33b864705da075c838850d0a320f6c1dc84072a12178a0ebcc931539058e2a48015065207941c68076814f148405383431a32058c3008277116a075c5414277814e14841a18d1902c6180432086a509a604f413b816d139909de352864109a6336c0eb80190192008481d8207092d075e36082391bb9058e1a186410d4a1fac0b18a7702da134c4e041638ffa5092053c16305ce19042a680a714fa10341858371002a2a42053c54d0c8231340b180a705ce079471383b90a421a942048b051de6075c33b844509f6495c23341d78b1612fc8c3871924ee191c7ac4163814e19040b18a8283ab1b5c25481d482c715340b68b051399029e2a682e70c822c14206827710122054403879b0d820ee4290816314ea26dc1fa84c103ee029c9eb85b082c70ee41738641160a10342048c4d0d82058c0f28e2702da052c27889bf1a763acc26084470cba3b5c76791352332075c716440d938e05b453e42778a420ee420486bb0c822c1470c8277081a0fd609589b684ef190470c8b0524da4f0436086a5081e22d46ee865f0b02135c0ce821527de495c5e782770c260fd452b440f8c8238641dc84090d7610360a586030a3d0fd63b78604849b07f412643eb8c7e1d02021c0d700850f9e2a18c3487bf04740aa43d582063d8a1e5cce70d610f1e45e8d18878b1b6c394404381b2010a022c0bf0ba900f6022803c851b15e4145828d0be50ee655783b9150e0f145568d1928690f1655783b9150e0c341e28ab906e229ca1e2c3c515320a5c789806a878b0ee45438aaf1c6629ca1dcca73155e0a5c1dc8ab9256621ac55643b9878a29cc5578297077201aca6d85871ff6373c55643c5955e29cc0a5830b06ca394c44b87a915721f141c090b115310ee655b803f156e01e400082310d1229ca173c64105cd0ebe4228ccb210e0f6c9fc831e85cf34c4a23859107920b9a1c5c5bb0ba502de14d8671016e19da0c2c38b22de0c049708645073217fc48e94ab029e12c48b784a925c21914197957d121a006c258830106ba13540c28dc71cb10e66a55814f096220b48c3913505e613548f2894307290e2e0a784a90c8a34c419789390b210d2e3618e4d0bbd04de320813705110cde1ac82fb12590c6e353943285ef47843208d310b2211541e482e7232d0bce1ae8301106e053a169c8c529d90b3e3408a4085933cf479b842f1aa10a862b682cf09ba2d3a14ec57716710a163208136849f0f3c85d42398cba36e42cc898e83230644373423389ae0f32112cba7007d086e09a8cca83b7056469d41d782ca120a0eac6972985073e95585dc839b18dc5f841cb947619ba0e4c5bf0bc1071e70f8ff50c3d070e1bf9438800b3ec47828f291f223e8c0028e0a836300bc1c5409d865602720cbc4cb13f1065610f8fee8327295c11a8a7a82eb505c1aa41698afa14e2089cc3703f6295204ec00d013a2ba2059c6430306160c343896d0d2a044c2ca8693122e02cc83387250ce5058e895860e829b4534a7282d2823f24643d6411581ae031c0668d9a821f035c06380d9019a2d32024c049022903ce1ab827106fa0d42076d31723921904a28950907aa21ba072c30721e236b2070c69d0bae141a02dd3d9232e164402d921e81bf1a5c47640dd9656369c98b40a784660c6a050cae916f201da04ec3c707e901de4d38fb080cb03240f4881f006901861a48c7080bf135c50440418eb205d201ec499090a10a4032403b839e486a009c641146a4f0425e93bf230100467b187e0801b0104788803b1ac201dc0068ded0076358406f805f010a004c7bb80411e2200f400882072066071c0f081df1ef63dbc7588061084e116422f8f73094a3dc428b83bf081a44443eb82d5058e3dfc3358f6a80c30104788803d00263ddc0089187040d00460098f77007635847be8011088e10ec7b889391ee5004600880411e22004c7bb80610d223df430384cb156501860098f7700823c442589134802300346f6803b1ac200e40098f7700823c4401e842708b2117c7be8021098a018433580111ed63dbc163871b05020a141458f690fce3d1a030cf711ee63df4213800d1bda00ec6b08f7f0e921f74399880a8077004c7bb88fd00823c4401d915f1ccd00ee7bc80411e220574758903f0b06049c0208f111ef20574758903f007a077c800800d0236070a006c0411e2202740d78e67036a06dc0098f77007a33d40508d6102d200ec7bc86911ee6003426484ab096249247ba8f7f1efa3dac2f4878e801b0104788809d035e399c0508d6102b63ac40b48f7900263ddc68a89251ef61a440ef808d1efa018400683a91efe1c4426594dd23823dba030c0131eee0104788809d035e399c0508d6102d23de43488f7308be3dc41df8f7d084e056c7588925094a069477b806103be) (ReplayFast.packedGroup 6 0x3e620cfc6c10116021404486171bf106664a7899b06d224ca096cdf11c4217c470940f391b61ae46e94017802e03cc352819f09c234643c184d3025a22ac44c92b3110904b6043808503ee04b40cc87650ffe407c0d0890e833f067c1ab86a5055a0b4459d42ad810a346448487830342134c449419f85f202140cf8889034223e20cfc19f258615e42bb888c833f0ab40cf89af0c6e25da156c63329c20c04abe835d2956053c1568995003a09246e38406855b0c041ae875523d20aea0cfc633033e0c04a55814f22de276c135899523d22f920cfc6e50c660104290819f0c724bc43d787eb1325067e37286330082148497887af0fd6239a079c19f114a160c4d580f3127a4bc43d9883526163bbc4cf40f3833e22942c1835f002e021c0458099030603cc156846b07361a546758b57096a1e1a0cfc579002e26cc36d8087010a0bfc47883090dce21943de87690fde26240cf830d00a50c26478863f12e10bfe00b89b30db60bfc10a898885ff021c04287bd12e218dc4d54017810e021417f8017127a4bc43d987b50fda1d9c18488a50af220340cf87831312049c687830d0d52160482a88f0861b0f6c04583eb12e10c2600b893d25e21ecc41a8309133e4c2c4d5430986be1a9ca1b89710aee1e0a00bc3570702193c4cb8309114a060c4b692ef00ce0d4438680171c0e192a184c087010a15e43c18b3b131204d484e880c85ff1b04043808b05f221f42bc878305fe0c24186813d11f23e3c2ae84830ab61564720430d8d4a16049f788f886130be443e808725e2208c3da42ff90fa02140d042f98d4a0d7ca1b82d18f0615dc47142c78b061012160c37d094250e2159c3e718ea1742153ca2b03f6304212ac621104109268bd82be845f1c5452341d18656381456241458c860c0445d414387d2082419984f31e3a3c846ea84811589044648c8e4a821b2a9c4e58af10db628e2084d0a3061a2a5207ec65708dd02a6100800e80eb07dc9f9406d8ac61404abc850280b32e9c1a7405183c6335a020c0590082042402885810eba135c946814102850166986805180820ebc09e81630a5e01444db89c102963fec9598e310b0e33344e640519a320ebc36c852f0082058c09e816d14ee5094a1a8a4f03ee200c53783091cae1da41ab83a71956182a020c3af0a5e0104352834a80830d7c1d7804100a25394895811b229a0f7c0a6834f022215cc544943515750146054804100da03f4028865300b101b655f824114be08d47564059827e54ac55d40518082478456080fd015201d41d7801f00a22aec0988e31081222bc02c91f907710106086804100a304e49864041821a03f403680a90082014416883fb1da5014603691e1212a1a5c0a28057115e014423941458e9a43b45c4410d81fa01b48f08041028a07445e183fb0e9a4254086812e83a302a41d7806d0082478423f807506be497c3298241261a3ab409390950d361a5c0e883b907da0264124822e83a3102433f8ade828b03f4054806d00823b4c0a294a9282105168f0813f059a1d3484a903b021b1b0423040fd80da4784054835f0082497c017801b0062327c8ed8ed3059a425436091f908c240ea036c1550d7a01b2074c50b09da1e9a03ac0a9008203a426a8a7500ea29ea074c24103263ab40aa806d803601b2054c35f0082497c1d7814b14f629d4054824101d2031406180c700ea0be2074c0a9294a09040a2804124021d34329916681530ebc0a58a7514f605140208075001e02a407e82ff03263572054c041075e052c53d8a7500ea13540a5814503263574786919f02b20f0a03ac5770c760ebc1b291e114fa1aec84a86c12a1a2a0a020c6d906be0ebc3528397074e0ec40de8201040611940208075029602a43c081b7080902a6140818f0d4a472c054810d01d234940ad800303661012086d1cb086239bc7d281a3178e4a6c7818f6d043e437c7c340e981d20b0416282c7256e3e02074d109006e0dd203ac281031e3b3475d82c700ea3ab48e58d3f0152232c6dd40a98566469203ac2c7031e46146dd90ed035e06948d282a71a7e3a4c12a884c808306f40f8818f048211647568ecd1d760b1c8c28dbb21da06dc0d781a524fe02a469f83c31d261424769803701d204340e882cd084e01d4020872a88b353840a58a750aee1ab45418db9213509261249393001d0f0e1208e311cca052c0c943af87862b2455e845915aa2b642bd81310dba18dc84a8697075d116655e83c3159229e456c830b07ca04c43068a630af6116424943c38786161453c830b23c22b5c55e8ad90dba126c1dc84051dde298c56a86110f71126e2c2909506861a6456a84050aee2ce453143c394f2270c095849b15aa42543608abd15ba15fc31d83c2893747844e18a7906860b245318abd0136068224cc30b07ca18c2241c12b026227aa23fc7430da111ceab691f900b22f0c64285dc88cb3cb44434461818a031c26383051eb510260a584090a6613dc76c914d1d0d1166a7f882488af11e443143d387a6414221ec3a1190216ba218cebb02b635a220dc78b224d104e0fe81f7139d103e17d865f0ce10c663d18318881b04c4665440789aa164c86c90fa87eb14ac33043998b6e17e21b8d2ad08f10d8e0918362869719042694317a0522fc437382ed04621edc5a982b6859345bc320839883af)) (q (ReplayFast.packedGroup 6 0x76e12a84970a5a113421981db1a5d061e05690a682831a5ca7b86c50c8249b442485dd039e176c36080ad007e2ba445e8b3b028200d410e832b2a2e186c0cb414182820d8a056c641160a0bf41f880ad0d321a6c34b85dd032a28fc2c08b3b033a0bfc95082f08243190416340ad85fa0c243208b0507f202b41f883f30d4e0c342c08b3b033a16549f782ff25160bc40c38d9d0176048430b8e1d0cee175c07f82ef85de295c4da816d14c50c36047877f110d0c261f9864104650bfe3209547074622b2090c3f1033a16045ac859502423d3417842fd8c822c14353858109ae343c9f78bcf14b602ea17cc05718190b4e4178d9a85a32c540fa94c8858f11f499285e0855b09041f44297829e36fca5541198fd219e4342912280c71a9c08c4007800e018a143c0070e9509fe003911884fb3eec1bb8fc2845b12f48ef420586ae2e8c1a641f78bee008a0eac64103a906fe493918082e705cc9f641ad8d824fb432b8a00835713247b18e8e834f109c0d2c54d087106866e2943a833f45bc320822d132a0bec338419997aa08141438f5082f74f24454414b9fd201fc07d80ff1f9e50047058fc327ce4c9473d8fbb188e00f2096ca7d15d62b5c0a5898b0b161a2c28d41018f1214d205ec6c1065e019a055c5970b323672033cf430d320ed41d9810100ce0bf445681110e2215c432e8c6c80f3433c950845680cf0ed41d981010d82019c05e80ab048201e446c86fd1bc904462cb8daa80cf04047a1869900ce36e46fe8d9c8117190c02e89d0811312bc3a8408786be0dfc0bd81c3037e07049b88d52810b0ccc09e820909e60442041c7790279005e1d38208800f021400b8083010e1a9c32084d3000e0a5c45986b32601021e00382951185021600b8007052a230c00380710002022c04286a70c0219042699209096e386a041c017109e04b40418215118620c43c2808501124c2c0cc40838f5e1d8c0418295000d020e0038083010e022c0428089033e25f44068969113615ec2c181830f064fbc66786930d2a33ac67484b5122e52e411282a5101d067e978893683331e5c477412d825a06640cf81a1000e01c432081a5054a0bca0d2c6a70c824fbc0d381a504fd069e2ac8132834b190400380010d4e4fbc04580850abe386a0d0c007000201c40418087010a180448e92090316372a0cfc00706021b24041883b0b860a241be837f122106660038641030206640ca80708333001c000808b01123e6a0c0ca5b196504b642787af25e21e6c00382d311f1005e01f8007800e005c45c4007800e4abc3b290871166427c003c87d11a2005c1638099000d03ce09888c8800f001c0cf82c7010e022c042838d01e604b44a088f906d63c1c70781ab035a022c0449315126e5384494893b0b7215dc97a412d833e001c079838d010e022c042812d123e0d9c19d8f071c1e1ecc0d581ad106a4c544d2930b135d04b6163819f000e03cc1c686a5010e022c0428089260a0da43db8f071f2a383c43b81ab035a0694795812d1fba42a42b186ab0b8904b60438089260a1edc2cf86df0dce18cc90d40f3810e248c4ac88ff10861edc43b86ff129d001e04380070b0e0604079892311fe210c8b1885a81e70b1c0038587030203cc0cf838d025a159445b8087010a02246e98369214a1ad435c8dc3046208d44638881232e244a079c087011203cc46e4181833e235a096c19f11ae22e40cf80070aca021c044812d071a23e41b58ef8825b021c0448369071a3be2003c089025a060400380851bf606b40cf82c7034202240968181000e02146fd81a51e2e06640fe892283330604044808703321adc6e988b88333253c0cf82c7030202240cc8087260a374c3d987b70d6a20d40fb88c68333021c04488df11ba03cc47a4181833e0b1c0cc81a70302162c4734181858e067c0cc81a70302162c4994181858e067c0c088c70332069c2c5808701120cf43d988350f6e07de36d86c3011602244c986390c5e07dc31685b51a32191ca9486d5208d07de31c86e6834f021c044895911ea250436f833d0f6e1ebc3e189af0c720e742cf86e68333067c0cc858b11ad06860d581a6830317940968007033e0b1c0428089114606840fb899b04fa06044f9427d835606b40d341f7810e02242c586b5126632544a741a7810e022413e41a18bca228c0968007033e0b1c0438089034206ac0d681a703ee1be413ec8f51282429411a8cad134907de0448f930bd23e5a0d3c12d000e067c2f288a30342069c0d681ab058e0e4493f8567141234643c1921a8343021404489f30be237ac0d091611be9068604280890332060628b811b1b6d04b6003819f058e1a9404288a1204255bc13d80d50302159c2e286c302a6228c46381a1025a07dc13e8def0be2383213ec6f912b225041b3891e83ef384470a8dbd0a2e07620d0c583110206ac90d4007858e001c13d827d01b252fa003c08701123c0404380890fb60b1c0038eff0d4a16942ce8eeb0f0646920cfc6a50d82067c95686e0833f1b0416386a5011602240cf81f7055a06ac0d681a7034a1bd43c18d1909ae282449f8b0903423c52156c2c70d82021c0458089055907de16386c1010e022c04481f7055b185c77e41f7a136536c163819f0d4a022c04481ab035a069c0d285630dea1e0c8108d191e2a282458481a18b4e) (q (ReplayFast.packedGroup 6 0x1a5c12a8da68173013c0c2912f017101960f680c322de191466f85e31ac616fc43d929d03720192002c04f030a19143798361033e0014a238cdf0bc61a7434b80d1021e1f6415a83030cd6037406482f8821f19140028cdf0d2e061437994470bc61a7406892190606166406ecd83034d034606080d7095e043c0bb40c1837e2852002c645055219dc33884af000a16f40608700800b19141548677095e19c437980290d4e23dc49380050d461c0c50a4005800a08f48b784de800b1914154867106e606141b086771bc60ac4118804f033e1bcc04780211e8a22f46c180050d3a23dc1ed902d272e0cac0e882f11dcd00a601486450d3e17741549219095e1a8437988f7124e2854060c361009e061405cd0a7013b00fc0e64029817200a46f0864522de1a7c027822b0bba0614353809d0e3e037434f8329062a034408b88cf01810376322840f0d3609540c290a7123a0374195811703c63472014c04f22de00a418a40b98d3e23dc0c286a716fe05e4097809d06521a7c34d86d7119e02e204ec69f0d362172027c1a9009e02740bf869f02f905fe1ac916f16ae0ba493b84b9097a1dec25d417983c608b493b8a34813b013c0d4835922de19145bf809d1e8a247400d80310626048c87d81ff16ae0cdc169409d86b206a4027809d02fe191405b80cd02f105fe4828607097a0ba20bcc04f03522dfc7b18645016e035c6cd40b796fe3d8c8c0409d86b2191425c859b05d2032434d869f0626247447b8e4d03c9013e0d48359030a191402785dd11ee02740be80b71c9a1a6c36181790792414463c922501b219d414d835282f300fc11886070c8e2a045538bfb15e102de027809d02fa19142ee81a906b206140f2803f02fe05e49368189016e26a41a641898656152c95f893115d105e61ac8645039e177405b817882ff061404e81a90bee2ea459985f7099228d20bed16f04ba19140e788f706b245bc87f88c1069a05e41e4823e813b013c47b83ef0c8a073c2ee813303520d648b78185013a22fc0c486bf072502760998f08809f027434f804f28360d6457f818b1239013e0d485bd013a05fc0c286970b7e0154476804e802b005411c821101ee4cc44e14055830a00fa027c18508420d6432285c902fa08f42f18c6b07b6013c1fc80550a6e152c95f82bf05da071c1128449097e19544e54225955e162c63241c79ffe071c6c6417f8d3e0274a0d835915fe1a5c0d4817f123a1c9c89b82888423005454f409d835206142fb869f0b7a1a5c35395050b7a06a41ac869f04522bfc34b81850c8a19c41818211044a23b404e423b811207a46cd41a983521a9c343869f0d2e08eca0d855b0e1d08ee322869706b21a7c57f82f90b2a16f42df869d225e0e241a08da70a7e4c5c0c5823b04d50be6338870d142e1c2a0d4c645081e45bc87e88f70352195c29841a991ee0f6c32286a70d0e0d6459d8573030a429c0d442f18a4203dc1368015138506a601f81d103510736635823109e60bc45b48b95039a2eea178c30b154e1e7454a4047808e35aa168c9d1132a007487d824885930cbc3ef40b1800202c2163c65302810a160878c5a8393072485382848393307c16482c71832306c60f88790d6a34640e485ec8593162c60a42c79b120a1601f8c1c839318dc60440d1a782018c1648328810b429c195406382820214068803f03a2018c1ed81c88473005453c41d18a424fc407341c99a32429c0d440d180c619040a081c90d8242548e6825508be180416180d1262e3d0c05541c983921904031808507960f6c11081411a32039c0d4800100e2345c1188195147e0b420d4cae915b62a045688aed06161b741c541a784aa036c6dc867105b61c32031c0850c82178c86785db0d2e397c9cc825503a205041428063034e0ee426382390a4d018e32085db0d2e095499980850bc64e6403190a703510a1632085db0d2e02142f190cf1cbe074423484450771074632082850bb61a5c0e84285809e40b4832931683a31a9c2f185db0d3a25820e5c1cb0ce107260a0854e81ef0054564408590da3782031d0a7065600fc0a086411c4e2ba403186990d2e514490981970e060a12031d0a7007e1904713832b15d2234c56d80851bbe050468c870d0e1e191c32f859916564c5c07b901703a216341ed83ef07ee484c290807700c618644a587a525921062031c70f0c821c3432f8599165611dc0a080991b6a072468e806329b251620e4c11b02a650140178792810b00fc0a088d30392216404c8084839300fc0a08641268e19c48338db903ce15b42c18084835305042a592bf0352000488b41a98c8237cc0a092bf0a960f346f0881d1a321a9c6ef81a90e1a1c3c32f858703924c5c07b90170ebe11246248aaf188213348c9839f2711072625f870f0b0e377c95f8d19010a363c30c91928353377c6f992bf0a9634641b281a9018a07243388341050b31a404241c985da28ec80b875f089240a460241a9a68e38720c3c3f1039105060d48073273205040d4807329ee1a740c380ad0d4e0a1410492a105f2258419981551a39074601f81d0820b19ac082870d0e160b6c45e882e83531904936814104aa11e40c381a90b02135c2b787e10aa601b20d4c64124da161498a82c70352067207bd23901ee49fc2f142c7830e34e204fcc47013d095632e83d124b9) (ReplayFast.packedGroup 6 0x393429885fb0cb23d340138b7f0fc1009e06883b91c3a1324013845108910406011805500e2040434b876e8203008c320805502821b24038803f021e0654936884900020a242ed8e1d0202081400a410181a20e943a9810109f63f4a087c30525ed015602a80228203008c1dc8521021e040208acd21110d008e01f8491077202dc2a083e90462008c14a811519222ed208ac3e904620a54972884f0f3604543df94ed042a2e6a08ac3e9046232444f740b781a202da087c07123a203fc400410188f6185421b844f1add02f636d80bc81ef18ec36d91ed063217f207ac0d10d0d03b61f183fb1d01037e9e78d230f8503460688c270d4a1aa407340dda5f62a02068c6a5065d033e1b491ba818318f411b40bd8dce1e8c41c87a71c920dac8ea8159237502e62be821a80d701ac057c023007d02b62db85bb196901ae03586c1014101ae03586c115c501ae056830b0d821b1457485b700d634643558adb15a213340578a950dbe1a341f28ac4815f1b04568830b00d62b1436083e5128e25b44e540ad8d822a02050c02900c501ae36080e680cf1a844c28f2f21410196028838106ae01947c780671b8a0e041ab80510dd90196028838106ae0194703870d00cf019c2e14065870237141ab86ec80a30104360806b07023e3c84d80650a92381c09e86a50d823e3c3c584110702426c70384a1206603d4028892507620d5c2328005052e09043bf825101590196360806b1f1e0104208892507620e0484d835708ca05ac3c586a507aa528c8e68e070c9e160481984a107a60cc407a856f000a195c14b872300ca094423a80ac80d7001405c80a1015e48c41ea806b2946111436080410d4a33941fd891509f2390a057c0410172152468c85870a4207c427a80af091a2b5453d8ffb159502be5678ad9015e2a4a05cd4db074e4f02056c2b505dd02863d583a7277d01e65ea8199050637fa033c3b100cd0196762850522b646b4391405d8702084ca1d81a113e9009e0a584668047008c03c8065042a009c38184cf07d1009e2a2800100460a540508a2500f2008c14a80270d96215c40b805d00ca22f405585870b5612fc33983250c664b02032c0790b0e008c68c800100ca0a54013862920ea1b2c0f8885709aa205c384888a81430d7c36480a105ba02841af88fb00f2165c3648dc90b8502861af88fb015601e614a8023014205c403480791a3200041f482310d122ec44f7834517360ce40a440a180ba01940118295064a0004050868f0d56151405b83e9144a08c405692c0816f160c09440a180ba0194000829500461c3c3858365014219749e1858306ca0a5402e80231b92080c0528cd3024e1ec45b286b306161b34427879b1b320c72050c00107d228940508231015b1a2419c8bb081430c9437387b7000210542c48b6480f3160c150856a80cb008c156405d87021dac1ab86c9065e02f417a40238002008c36480e70a9e1b2410b40238b020c6c05640158b02135c86792a100f218940ce401384123342002c00500c6005432082f7002628d48b884bd0cc9004e002806300260bdc32080150d4e019426983790aa20d0c09e8041124a389c11084c508be49dc06780230bb6229c0f4869d0b821e4c11c816300ba13bc711406585ee001403180150c820192009c00500c6005400980a10d8624d441340a18026005400280630c8242541de8065904e49dc06a84d90395004e02080130a9901764e489b5137227344e093c5136d004e009800500c600543208b7f1c3a0eac59d4013802a001403186410dae4efc00986990d2e12bc2ed81d50b02030200ac00500ca028417b83431a32010400a806305da02dc02e8231017208e407b8ee11a021e7c55e89c30202298a05cd2a900c902de32080650d4e02dc269864100ca02841a180410bc60f6c68c8521047203dc0b1830b0c6102de05084c500ca0bdc07683db068608c468c80410a42539c07b40a1814212dc3f040a180ca1534020409d83b60ee2032c64101be019400a8005060e0ca436c845f0c4d01966c48015000a28d4031924e80bb19042f1845f2301005600a805b80822e5a00ac6410cee23f400a845f0bb6229c34e805b0de615a202dc0050c8219dc33884b100c6005422f8d310bfe176c34b8ba909b21b5c19483b700ba081a00ac2f7000a018c58c4005800a1a5c0c288ec800b005432285dd000a0aa40c286770ce212c417390a7105a199200ac6450bba0014154867711ee06146534005813a019402781850c8a177447b83db0462016c85388ed07de0e3436180a1146a341c00291810416005423185a303a607642ba852304d9005698b82ed002a11b2050c645030a23dc0278065013a329c02dc1cf0d4e08cc989906f07fa016c1e786c1107a28d498b82850ae213640c6409d8c8a061404e951911d9027647b84fb030a2e5a032c64500b900a60278185005244bc04e4029830a013c195803f000a45bca238cdf04ba1a7434b85bf00521c3c13481e70a7d00a60068ae9071a2de40508fb11a0e17ac7d94005809e45bc06881ed03d2035c06480b9000a00a432280dd195a01742ab8065047a043c05b891d01060492087c6a70b7a1b0c5e440dd830a00fc05c80d1225e061402781ef03c62de419584f31e35034605c86450b3649dc08a40b9809e067c00286450b3202e466f82bd056e)))) (q (q (ReplayFast.packedGroup 6 0x195c3d593ed1b4249ac00082db05da1b140b981110b2e405c120829922da029430b80a904560a4c0f740a9804e0004059802707b611a4acb8333162d029601386dd0f560d940c681b1014a0cac0a88f5d1bca34742428c6680f70bb40b993ed077202a46f080ab0b2e369c03d828300020a643d58365004e1b7405a822b014a0a4c0c681ee816b0f84059c5b90dba15dc8f640a98cae02fc06684c90cde0f1c01080cd017e1eac32186410586429c013800104ba564204ac0b5016601641ac8643012a02a415b82fb06a607dc3508347026615c2059c3590c86025405482b706060af405940a9812a0d9402c8231004e013c01f86dd01b602a20b7c4c10771036e1ac864310d102a60008d1903c207ac05440a5844a28e4110409581b6025414f8349014a013c1ac81c100b20d940138573007e0bb436e9029028902ce1c4806b034d0296027803f00b2009c36e8365044628e40a24095804e0d241318359012a1bdc0278001014a09440b794cf0c8e11c424f86750a221932054c1c91472027a04ac027009e000431a86dd06b20d9402c81ad012a081405981e0812b02a41dc804f00020f8401386350dba0d6412280951971091632182bf046216e431a86dd23d9078615391bb0449070e06b865908dd02a6013804f000216e431a834905c2024413180a504a2009c11386470cea127c263882f07350296013804f000218d4139835901b6190c03082bf014a02a43298d1900b20662030c2a5048a015c03041998232051405e821881530e2405440db83c2036c02c926e81b7190c06d867681db190c33d40db83c2016489340a986c24e5432183870ca601ac3a34059802a01641dc81850002155495f819904fa04f407680ae802b0c043218677060202a4081801481530c0402c840b0152036c164816a81b7105c86c84c881530164180864307020bcc70e87d501f21e0202ec1190432076c147819480b352ac02c83010c8619dc1ae92e10602190c26284c7121a135405487bb05a209c402e91d281530d7409080a9036e27d457e40598332190c19f94ab0cb64b840a784c501b60c041ae82d1174e070c6038b0f00b204cc3508570858f0fd41dc42bb92be009c01480010c6a194c36e82510dce1da463e930d251a049c1c28171113e088a15ac1fb039d00060008ae2833300040cc40dd80020372056c00101590ac60008622855b0004279410d80020432153c001054d0426000810885530004167411f8002047a150c0010df5044e00081128537000457442998002236214bc00118c50a5600086fc8523000433e424b8002092a146c00108390a160008b70850700044c1427d80022462136c00112d509ae0008b7884d3000462f425d800223a212cc001197909560008dde84a30004635424f800225ca11ec001123508e60008950846f00044aa42338002323a117c00117d108b60008bca8457000459a4229800231da112c0011821088e00089ca84430004515421d8002277a10dc001174108660008af0842f0004466421380022c72108c00116b5082e00088f2840f000461b4205800232220ffc001195d07d60008bbe83e3000465041ef80022f820f6c00117c507960008a0c83c700044fe41db80022a520ecc00114a907560008ac483a700045a4419580022b6a0c0c00114d505160008aa68233000454040b180022902057c00115a1027e0008a3680e318441dc403f80020c9a013c00115d9008e460825d0e86314200ac32f1b25000601f8023030a008c00080710d9200549cc8136802b008c0008071002a027c0118001004e01c41f9803f015e1b241ab81b1117a343c59886c71aea12ca04fc023000251840134001804600fc0c28023016202bc4ee80710a8a08c468c8001162a046404f81f48163027c36e8d19000202c48a494f1109e1ebc0fa82d9061d02c60578b371a3202c204fc099007e0d5c01180010c82009c213860100e24fec43f819503620814a4b837d174e0dfc0c08b2b092a4c5c1d283a91c1639ec9b08fcb013e3f3a011c2ad015e074c01180010531008e0e9829500460004652858b045d008e0e980af03aa15e40118545007e00048a48857102e0fa40ec84d5028a07c487b85b305c614720ecc35d21b21afc87b8218804700fc97080230d9207643238a21098a131c5d3840a83b30fa4118829500024524427879b064653b45d241d583a651940e98001052a2894a7841d3855a02dc01f41ad8ae603d20bec05123bd01ee36081ad0f564fb432b82e502ee01ec38984b902f9018615d80610375073e0e782910be507461c08d528333063c0cc41cf8dca0964a9787650ece421c3e3831f051a0e820ccc96b0c8606620e6c6ef0eb504de163813681a3034435741cb81a2122a0e3c0d107fd06fe068844a83730344127419f81a221820cec0d10cc50666068943680f7034403d418d81a2179a0c4c0d1135905fe068888282fb034416f417981a20f3a0bbc0d119c105ae068846a82d30344804414b81a24fba0a4c0d10e7504a60689248824b0344111412181a21bd208bc0d10d45043e4198aca82030ee41eb827d00ab12b41e9402780461b241dc8027015e0a240148001015e151c68c805502d22c4c56782cb14c1015600080af08a653244e486391369009e01180550282190408085bd288e34c401f800127324a84490821d0242) (q (ReplayFast.packedGroup 6 0xf6c059c1d503024f54111403b8db6016c14d83db07e600042db80b3050607542bb803a8167025c02d80590289025e02d86db097e0f6c04b82a303aa018c11193d50052060204bc05b097e0f6c1f9800103aa15dc07b80970ca60a6204bc63b0aee085c1cb86f70db6088c08682ad27aa0dbc1b693d311c216bc04b87c30b1e09fc1d0405b80b602ae05580ad815a01c456b800b15d614ec0b68a9110d6271a056c00500162b54572853b02da2a3c43589c481570014054805b88be016a054ca7d00e229ea052c0911f9d028e21483b8814310cc1dc4093885e0ee2048c4350771023e22083b8811b11341dc408b88760ee2044c43f0771021e21683b8810b111c1dc4083803a21ea00cc005003101ee100808680db15e4a97404580160112035c005026d019e0058f5a80cb15ec249406380160a22030c22104a2089415381cf0db6002c1024051843a07ec109402195ae298c1cc8ad48017002c010404984ee0ee201dc29923d900ae00280288017002c01d864301ea00ac33786770cba369c1c48581009100ee02886c100d6050404c803a80a30264031805100c21bbc032818880a30264028806300c3429c01d4051801619dc13283810efe3e3c1828f3b047500eea708033804e0a6412886dd01b90066019801d1fa23392005c019001600ec132825e8077006400582610d3600ec378842a807700640058e268033063401d835900320e24028918700c219ac08287110d362d5a030c0f506b2190c1c48573009e030c005867113a2191c131806729b60182033c64700161c0c36a80618536009c056803f044d014600c8389009301ac2cc870e8077006401d80490d821b5c0d083288077006402480510cce00ec379877c8077009c36e80d5024200ec2b9908125724bb4141829901b901461c480c301aa03243888b2101121492024c019071219ac388866d01920be434d80c301aa02241aa896f01c900ee1c480d50a4a07a4a5740198032032c32f8265070e426c34c869700d6009c2c0882d00a203d4a7b8bd30076197c1c3871121360b5c0ba824105320cac2b28b168077099434b806b29ee21ac2c080f50d32364432f83870e221a6c84d8b2105d60d3c0d882750aca17bc0368cf102850066005801916560ee4028803b0c8606a407a80671c3a19c408180f901fe191c73581cd04c608c403080490536009c00086110dd1012611885730772002c360909529b648c40c680490ab601ea030c0f50c86387407c81cd046239ac1318359049219c432380ff020615cc0d483b900161c1404a9339212a116c03d806100930124a3280830f4a2912041c83f0dd101ee1dc818f00f60fec28981cb231d01ee27e84fb0a25019e6cf866b10820254388405187020194a1d871d1b3900ee853803a809328a45238a4d0566282a01dc09900322cac1dc800b0536009c03182510002184414c959080330064015c1a906b20aaa00cc091011e074451d80190056083c1188247000a0504013820b047a346436e863925f500b618a85c7022d008601d86c1000a002c2ca807b00ce022c04286d5012600840918583005a020c0288d9d06be11fc120837b009237242638675020e1c24051894d18d1020e853803a805b0064443813f1861008601d80850d821b5404580050106028400c802d011a00844438243125e100c746888f0006120474140a180761b0404280930b2a02842638db92136372485340a1814a024c01d80850152028433a8709214e01443a240a1812600ec36085950cd2028484d40a99b360cfc85340a5812600ec042808b0d821654387942f18a6259c05086ef1b29024e01d86c10b32165406480c3131e429a042c03b0d824254005803b0d82022c22d83b900ce01ec2ca8005010a024c50d909b06ca259c050849f0cea2c840d59135014a03e442c824119b6153426b856f02fe2e240dc82771a1a295c53180e914b102866ce93488127002c01d86c10a9a135c04587e10e12021432f8595117a00142c0856f02fe242c853408580760cb4042408b8d8203441b8406780761b0400580930116019c0df9260811700ec0458301214d022e049803b098e01ec045835d214d019e0498067007600141dc81ab07f603fc0d240938076053c853406780761b04002800b0ca6135c2c0832d02fe0f642b5806716b102168e6803a80f700ec36085950122067430b8d9709ae190c137807b29b616642ab8da72436486404886c1165644da03dc03b0d82185c6cb8091043e23b436085951b921e0407c814e8077075405080010c7601ec14c803b00b2076c08c8145120e0d9c36782ac80f7000431d807b210e076c2bb838e80f744ec0ed4079865e154c4f18f5e8017195c03d87ab00163b040b9838301fa0e0436293ed0cea12bc500819f0e2605da005c65700f639f4188800a807734643298250801701ec32b867500f200ac00c82470042033405f8093011a0244047807b0cae132424f8b210016239410591e1083600ec22f8413041901e603d86c50f5605cc32b8241010a4efc14c807908de09941708f49004e060413381da80f3021403c40a5905a051a03cd3bf0532090403d93ed0cae19d47b1882d01f237940c0829504f601e203dc6c50cae01eca1188ec80f70bb43d5836500f60f1c12780270dba18dc7609029046d01ee9f680ab00f6342c0138de10506) (ReplayFast.packedGroup 6 0xd6000858500221b5c34c850702720d7ca8c803504020ed41dd81e7266a070201ac00106be4f0401a85cb0952026201ac0010b0a004436b86990a0e4f040284011800216141af921b000200fc01a858506be010427f92110a923c9c435804524fe071400886750cb2196c0654011924e004201fc001000a00fa01ac001006a010427f858506be0ec4722403f800201042a48ce5122a00d436984f910d600b60bc802c804b022c0128d6e806b00040208549277e43449e0858506be13fc07184a9006a0094094886b299620b489880ea804b022c0128fc2806b35dc6b7803b011500ce9df800080572b5c297812c804f43444c880271f4d00a62f280771146115485c845d1f563e9c0238fac804f023c7d64025811a3ef200acf6701263d92009c0050003004c0148000802700540098225002a004c109802b153e08dc000863f0016081c0358251006a0172009c02b0b02135c01f8d910016005401a8025040a00cc10881ff02260764297816f0136004c73f4025807e00d4013825504a2002c04a82510db61b9c3b4802b058e009415480b107b6014c0364027807e00d402b804f004d015e0b7822a809f1b6c01f8035002a00ac31f8061024e027c68740278db600ac0138d0f07b600fc01a80b2804f00fc12886db0dce1e8c42f9013000219040158127063e08c4a238187053600ac01380bb12be110a01ac02b0b02135c6c1800129ee01cc2e085bf01c22cbc01a80ba807f00ac2c084d71b0601ac00040338016084431f82048003025c031800b00020054019863b050608a402780a6806700fc12880330016005402780ae807f00ac3298033812e1b6c03180330e4201e401f94d6806700cc05e80cd00c6025c000823500b2015a05ec033019a02be03181fd00c6025c36d80cf03b5029e12681ee80f315dc1154063802a2a7c00582070b1608942bb8063009e000431d86b704d6442a031c001002a089400582070db6084c03180cd045a15dc9d985fc80c7005400082250016081c00a81e5042618ec36d8a9f078a191c03184bf046a1fc43754063802a07941288213002a18ec54f858b0db616bc0f9823903f20f1435b910b05aa026c43287ef091e128c14387e527aa0f742fe878d269e257202ec16f058d0166015913b0f32404c1b4884b02e2065435b80bd21510056005801480a3135c2c081a3040601a42b7805101dd015e2bb81ee804b094436d82c705524f4a00ac02b002a015c03180790532090402c8357004e00943f080510b02135c50a805d0d361a7c0a487c080bb34841ab805105d2196442881c320f20d341d28b16804b565c244823f00490166053825100b20172053c02b0b0a033400a806300020a1401584d701b901e6031802b002a0a641208078812b0814163822880c7015c015801528c2018c12880ae80b300ac00a825480af016404a802b014e02fc9cc92a100ae01ac09d40bf812a00ac039806304a2002c057c181043206540ea82970c7e0b1a053c095001600ac32080e5014e0f6c1f980630165029e687802a813f0f6c05940958056002c00a8283004e0a6c10c81d5014e065201ac03503160252028c0d5215900fe2c581d2805702bc098800b005603341428d1900a100ae09e803f04fa3464015854f01ce395c66e829129260a32028c02b021100fe01f805904f200fc02c8d19005609f408f854f01ce337461182b0807f0514057803f0056002c0668285078100fe0058251007e02bc028809f04b20ad4111409f801600ac05f86db0781014600582110542014452581d2807f0944005802b009e0a1401f81f103da064404f403f8016013c1428251005621143ff803f01b6407c117403f805609449c8800b009e0a143218251005602fc09a836904da0c5a015c255005600fa05ec58700d1029682983d28117029404580a11ae102960528d76812b15bca58856a809f03dc07a804f0002009c31a8259012a032412880bd0d42506c0b880fd000218d4373876901f208cc5d78a9e817b013c12c80f701ea032400080270c6a02f407ec3c1013d02f606482510002009c31a8865102e1b9c3b480f901fa040c05e932b03f6161c07f821a820709440e48269184503f607e8a9e81ff04cc0cd81710ae103f601386350192094405e852881f3000431a86e70f92217c809858b108e191c07c8b9103f610f207cc51509a2072207bc0f5009e0004013863504b2032412882bb10ca079454f88170e9d03d610382bb0192013c00080270c6a096412880bf29e607d205fc0bf03e103a67d380931f5103961428581029502ce14b80b281bf002c5e640dd83020a740ea40db83c604d40f640d19e1635640af8eaa819b032404c40cb840223aa064c04f0002009c2dc858303060d6c1258095069e194c3508d190ade11c427140819cf6032473990d11cea022c0508d2d1cee03fc04040c98112021c73b89911ce902fe09a81d8816b38247cf828b1eb9016e76181591e4500ee02d803b0d86002c84a8ca309f6249c2b785cf0b0215a202dc3db00b6000400584bf0432075436d863b0aee02d402c818127aa088c435805c816b07542bb863b0016066202dc03b097e0f6ca308063012e1b6c02d80590165016ea23823128c2018c0a282ad01be046201dc05b0076025e00582188077016c04b803b054602d40c28144816b0a8c03186db097e))) (q (ReplayFast.packedGroup 6 0xb3475f81591e39007e870805e802b00b40288045003e00cc0168051008a00e427f84fd002900e601c8d1c80a304f401c816300a2392a013c0271ad5011e0748d6a8013011c004400181560002007c00f2199016e007889080b3003c27340578dae000202ac4050001014e0078a8480a3003c521404f801e258a024c00f2459011e0078b32808b15240004043801e2a82020c00f039100fe00789ba8077003c1c64039801e082201bc00f16e900d60078b7a803b003c5ae401b801e2a7a004c00f2495001e0058020800b001c0028d70800f001c79180091f9a05840b38ec3229e39da004c0010012001c2a493c10036016c73b804b115e04f481d8b7f1779006e000800f0012152487680071e46453c08d8e77037607f419a4009800e4f9c03e807f1cee006c061815300b5001e00780fb21da457c3c894a3239640ec0978e771d863d7400e80371f6e05740858fcd08ba0824866922d1f7a43f400483bf001a3eb41908006800b003c000806f006a3c8c10490cd031e00ec7048039000a4efc12f800d007e003c000909724de10140ef81b301a500fe7048f9f058a1cdc1408241016900ee0078209036e06bc0da8e2901a500d603781651426453473b402d8db20002010c00f15522b740168021139a026454b8e33150500b60168ad30042194c4e64021800200140108ae4805b004c5728ac707ca15ec31d840c8043003c563857f155204ac31d802d15a62b7429780210f42121c432402d8c760f9405c40218ece205c30589812655007e99293e71a1d005e194800f8002003c002801700422afc55d8131003e030405b8a5e8043005c0078abb14ea28bc6808abc802f00840168035002e0d74a5586430602545432382630076206c032403b800200b431b80210262007c2bd800529e629ea01ac0b7002f00040108131003e15ec00280410a42005a016c001004215ec09880050082148453f849915c100860078d190002003c002800b15a61b6c53b830b00420004007800b15a60104290814f295612fc323871915910086010817b14c10086007810e803f000437186850d064e840204019a64a23f403f807d1ce639dc063801f0146107c73a4017a9c2308a008c02115aa01c456b400f842a00040208549001e20b40008017006a01042a480110032003c49c823f022a4c9401d86d309fe13e40a48607007e36fc24b4017801e00fc0ab400f8002006402080350da600442a4800f023605540ab912b005e006c01892a101aa43f43b981d7038d003e0008019002201042a48035264a1b4c27d84ff09f2003c0218017076212840528f43047e00b40a481170c0e42046c882ee8087000400880410a924c9427f809d296e027482387e08033000402085490022434401a932509fe006401f80430762001448a81550139010e00c80d5007e035c033403f800201042a491868033000400880410a924c9427f800f02ae006401f803b09d2125a01fc00100821524008803502ae434499284ff001e00fc8d5809c807f003c16080010082055c2a4801121a24c9427f800f013a414c033402da54204944904019800200440208549006a1b4c27c80130032245401640358022003c01a93cd000200d4020801109f6003c1ae921b055e03c201ac0350002010400884fb06ba0014321830101da05ac0414035806600040088035205a00ec002800100821524120801109fe003c0408d771ec201d40ad8e471e5100d600080110082152499293bf21a20092008c0010082152400893e700fa23f403f88951fd2007406280c7006a141c2728066806b000402085490022225444e4011800201042a4800f00221b0c3698581002b011c0804011800201042a486d700220eb400786f306ae014400a805500920d74002824100ea00d4328401580ae0112008c5810002003c020854900a20054008803f208e014c1e940118002005400880410dae152400780170762414c25080a5008605ac33a8067047e182434e81688087135c0a440158002003c020854909d200040208549001e486c008801507a6014402480010082152400783d3002620b40b58667048201d40278607008e194200ac0010082152400780d920a612b42588049009e181c009816b008e090403a80151abd0046000800f24360044829805900861dc202cc0010082003c008905300a2152402bc03f208e014e25c87e08023000402080510a920044022817d1a1e4a1c0344051a29a5394283404f8002097c0a4869d2a5100460058010806b034404280871ab5004600080410a9220b48c391350c4e095a007c001008215241af85850022053401a86d301c6003c06b820100f6461c022c19f007f00fc02280571fd901160298085010e360201fc03f011a02240508d78807f00fc6bf80a31b0d003e00080410a9216141af803501c61b4c008800f008a014402780570146023c6c340579fe6024c6c5404f800201042a480350da6013a028cd7f1fda02440278fea808b00040078045008215242c2835f006a038c369814d00220144029808d0142013c6bc40539af63b440af8f3480a3000402085490b0a0d7c01a80e3001e1b4c042808701123604027c86b208e06fc91787e0801f21ac000800b008a16141af80410a9220b40948395001d01160058044808f000400280ad0151011600880511a1d00fe04780911fd5) (q (ReplayFast.packedGroup 4 0xcc0028bbd0572016c725400580060554017803302ae035412d80d7006210940058665032d00060018155023a00cc895914d10aa001c08d800500160204010800100a6240c09589b706d600fa000c03300263ec402380010801001e0018033000a000c42a8024800b1084211803101ae054a001c033002a00b400180451a320014003801b00823fec0168521006e1aeca1a9425003a1fec0119013100a003428c85f1108e0022003c003000a00b40228d190a4207f42d688130ffa001c53c942514ed001e016852103fa16b4408901320d2001a002c02d0006011400280068013002c01a40058b16006c53c80f31591000e00180150016004c01086db000a0024a70800f0032346416688391eae21c40c9804f13da004200cc00b10d600ec02c8027008d003e009800b002a00b41fd886b09fe00ec02c853c8013004c016865300aa0fec1668d6d0012094ca3740099d7e35b40ad8e72800b005400982410b060152001c02d0006012c83288fd01be40ea001c015001200140014009802643b4026824123920d841ba4005801600b4a518049001e002402b81dd04be1a6c4818059005200aa001c013005a23f400290ed21c2063c00f801908ba000c01c8f1d1e3e00f46ea40039cea000c01e8e72807305640fe89010085006601690e10032) (ReplayFast.packedGroup 0 0x2e00b4000800302aa06f48a68925008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35901 : (runProg 6 (evenMask 217) (s35901,get4 s35901 0) p35901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h26 h28 h30 h48 h64 h76 h84 h90 h91 h102 h107 h109 h112 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s35901 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3713,(R Z7852 u116 116),(R u1 Z3 1)⟩,⟨Z787,Z4979,Z787,Z787⟩,⟨Z1762,Z5593,Z1762,Z1762⟩,⟨Z2659,(R Z6990 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4055,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1076,(R (R (R Z5100 u20 20) u84 84) u91 91),Z1076,Z1076⟩,⟨Z1931,(R Z5745 u102 102),Z1931,Z1931⟩,⟨(R u57 Z2942 57),Z7148,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4322 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 Z1223 120),(R Z5220 u91 91),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2183,(R Z6558 u28 28),Z2183,Z2183⟩,⟨(R Z3235 u64 64),Z7340,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u109 Z632 109),Z4570,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1583,(R (R Z5445 u91 91) u107 107),Z1583,Z1583⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6864,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3525,Z7601,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3780,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z845 65),(R Z5002 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1815 u107 107),(R Z5619 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2723,Z7035,Z2723,Z2723⟩⟩,⟨⟨Z270,(R Z4107 u117 117),Z270,Z270⟩,⟨Z1106,(R (R Z5121 u20 20) u84 84),Z1106,Z1106⟩,⟨(R u7 Z1992 7),Z5788,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),Z7198,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4370,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5249 u107 107),Z1358,Z1358⟩,⟨Z2242,Z6719,Z2242,Z2242⟩,⟨Z3326,(R Z7447 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z678 u30 30),Z4688,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5471 u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u48 Z2459 48),Z6892,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3569,(R Z7693 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5027 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1831,(R Z5661 u102 102),Z1831,Z1831⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7062,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1129,(R (R (R Z5143 u20 20) u84 84) u102 102),Z1129,Z1129⟩,⟨(R u48 Z2041 48),(R Z5990 u28 28),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u121 Z3045 121),(R Z7250 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z491 u90 90),Z4419,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1475,Z5275,Z1475,Z1475⟩,⟨(R u48 Z2259 48),Z6761,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3382,(R Z7481 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z702,(R (R Z4911 u20 20) u84 84),Z702,Z702⟩,⟨(R u1 Z1666 1),Z5509,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z6920,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3614,(R Z7751 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3874,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z969 u91 91),(R (R Z5063 u20 20) u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1857,(R Z5703 u117 117),Z1857,Z1857⟩,⟨Z2868,Z7089,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z336 7),(R Z4210 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,Z6183,Z2136,Z2136⟩,⟨(R u62 Z3181 62),Z7284,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u12 Z553 12),Z4510,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u126 Z1546 126),(R Z5421 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u109 Z2332 109),(R Z6808 u28 28),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3447,(R (R Z7529 u28 28) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z739 71),Z4936,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1724,(R Z5540 u102 102),Z1724,Z1724⟩,⟨Z2611,(R Z6944 u116 116),Z2611,Z2611⟩,⟨Z3661,Z7788,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3719,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z807 u76 76) u112 112),Z4986,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1773,(R Z5598 u102 102),Z1773,Z1773⟩,⟨(R Z2663 u116 116),(R Z6996 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4067,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1083,(R (R (R Z5104 u20 20) u84 84) u102 102),Z1083,Z1083⟩,⟨Z1942,(R Z5752 u102 102),Z1942,Z1942⟩,⟨(R u57 Z2946 57),Z7155,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z387,(R Z4331 u91 91),Z387,Z387⟩,⟨Z1235,Z5230,Z1235,Z1235⟩,⟨Z2188,Z6610,Z2188,Z2188⟩,⟨Z3257,Z7399,Z3257,Z3257⟩⟩,⟨⟨(R u109 Z641 109),Z4583,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1595,(R Z5452 u91 91),Z1595,Z1595⟩,⟨(R u48 Z2406 48),Z6874,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3531,(R Z7641 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3795,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R (R Z5008 u102 102) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,(R Z5639 u117 117),Z1819,Z1819⟩,⟨Z2740,Z7041,Z2740,Z2740⟩⟩,⟨⟨(R Z296 u102 102),Z4118,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1113,(R (R Z5126 u20 20) u84 84),Z1113,Z1113⟩,⟨(R u7 Z1997 7),(R Z5809 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7205 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R Z4379 u102 102),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z5256,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u12 Z2246 12),Z6732,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3341,(R (R Z7451 u28 28) u116 116),Z3341,Z3341⟩⟩,⟨⟨Z684,(R Z4714 u117 117),Z684,Z684⟩,⟨Z1640,(R (R (R Z5477 u91 91) u107 107) u117 117),Z1640,Z1640⟩,⟨(R u48 Z2472 48),Z6896,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3575,(R Z7734 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3840,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5045,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1835,Z5670,Z1835,Z1835⟩,⟨Z2836,Z7070,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4172 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z6022 u116 116),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3071,(R (R Z7255 u28 28) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z499 12),(R Z4425 u102 102),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1487,(R Z5283 u107 107),Z1487,Z1487⟩,⟨Z2282,Z6785,Z2282,Z2282⟩,⟨Z3388,(R Z7502 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1689 65),(R Z5517 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6926,Z2560,Z2560⟩,⟨Z3619,(R Z7755 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3878,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1044,Z1044⟩,⟨(R Z1867 u116 116),(R Z5711 u102 102),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2908 120),Z7107,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z340 7),Z4232,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R (R Z5185 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2149,Z6246,Z2149,Z2149⟩,⟨(R u126 Z3204 126),Z7294,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4531 u102 102),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1557,(R Z5429 u91 91),Z1557,Z1557⟩,⟨(R (R u109 Z2342 109) u125 125),Z6835,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3458,(R Z7568 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4955 u91 91) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1736,(R Z5557 u107 107),Z1736,Z1736⟩,⟨Z2619,(R Z6957 u116 116),Z2619,Z2619⟩,⟨Z3672,Z7799,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,(R Z4991 u102 102),Z811,Z811⟩,⟨Z1789,(R Z5606 u102 102),Z1789,Z1789⟩,⟨Z2669,Z7008,Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4082,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1095,(R (R Z5110 u20 20) u84 84),Z1095,Z1095⟩,⟨Z1949,Z5774,Z1949,Z1949⟩,⟨(R u121 Z2951 121),Z7167,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4336 u91 91) u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1279 121),(R Z5236 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2200,Z6639,Z2200,Z2200⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7413 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z653,(R Z4602 u107 107),Z653,Z653⟩,⟨Z1603,(R (R Z5459 u91 91) u102 102),Z1603,Z1603⟩,⟨(R u48 Z2411 48),Z6884,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3546,(R (R Z7650 u28 28) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,Z5015,Z864,Z864⟩,⟨Z1823,Z5646,Z1823,Z1823⟩,⟨Z2745,Z7049,Z2745,Z2745⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4130 u20 20) u84 84) u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1119,(R (R Z5132 u20 20) u84 84),Z1119,Z1119⟩,⟨(R u71 Z2013 71),Z5855,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3021 57),(R Z7217 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R Z4386 u107 107),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5263 u102 102),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2250,Z6743,Z2250,Z2250⟩,⟨Z3357,Z7458,Z3357,Z3357⟩⟩,⟨⟨Z690,Z4730,Z690,Z690⟩,⟨Z1649,(R (R Z5495 u91 91) u117 117),Z1649,Z1649⟩,⟨(R (R u48 Z2479 48) u64 64),Z6900,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,⟨Z3593,(R (R Z7739 u28 28) u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R Z5052 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1839,(R (R Z5676 u107 107) u117 117),Z1839,Z1839⟩,⟨(R Z2849 u56 56),Z7075,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4183 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R (R Z5155 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2093 57),Z6043,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7267,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4461,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1497 u125 125),Z5302,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6791 u116 116),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3428,(R Z7512 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),Z4925,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),(R Z5523 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2581 u58 58),Z6933,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3635,(R Z7763 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3882,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1051,(R (R (R Z5089 u20 20) u84 84) u91 91),Z1051,Z1051⟩,⟨Z1871,(R Z5716 u102 102),Z1871,Z1871⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7128 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4247,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5192 u20 20) u84 84),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2159 u58 58),(R Z6362 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 Z3208 126),Z7300,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z599,(R Z4547 u102 102),Z599,Z599⟩,⟨Z1566,(R (R Z5434 u91 91) u107 107),Z1566,Z1566⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6843 u28 28),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3501,(R Z7589 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z758,(R Z4961 u91 91),Z758,Z758⟩,⟨Z1746,Z5579,Z1746,Z1746⟩,⟨Z2632,Z6968,Z2632,Z2632⟩,⟨Z3679,Z7823,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z825 1),Z4997,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1797,Z5612,Z1797,Z1797⟩,⟨(R (R Z2689 u20 20) u56 56),Z7024,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z265,(R Z4087 u107 107),Z265,Z265⟩,⟨(R Z1102 u30 30),(R (R Z5115 u20 20) u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1984 7),(R Z5779 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z7191,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4362 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5242,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2210,Z6713,Z2210,Z2210⟩,⟨Z3320,(R Z7434 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z674,(R Z4618 u107 107),Z674,Z674⟩,⟨Z1614,(R (R Z5464 u91 91) u107 107),Z1614,Z1614⟩,⟨(R u109 Z2443 109),Z6888,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3563,Z7673,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3818,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z887 u20 20),Z5020,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1827,(R Z5653 u102 102),Z1827,Z1827⟩,⟨(R u62 Z2781 62),Z7056,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4139 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1125,(R (R Z5137 u20 20) u84 84),Z1125,Z1125⟩,⟨(R u71 Z2021 71),Z5862,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),Z7234,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z484,(R Z4406 u117 117),Z484,Z484⟩,⟨(R Z1469 u30 30),(R Z5268 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u48 Z2254 48),(R Z6754 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3375,Z7469,Z3375,Z3375⟩⟩,⟨⟨Z696,(R (R Z4907 u20 20) u84 84),Z696,Z696⟩,⟨(R Z1657 u128 128),(R Z5502 u91 91),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u57 Z2512 57),Z6906,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3609,(R Z7744 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5059 u20 20) u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1849,(R Z5694 u117 117),Z1849,Z1849⟩,⟨(R u120 Z2857 120),(R Z7080 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4188 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z6115,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7274,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z547 12),Z4467,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u126 Z1535 126),(R Z5309 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u109 Z2323 109),Z6798,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3441,(R Z7524 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z723 7),Z4931,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),Z5531,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2605,Z6938,Z2605,Z2605⟩,⟨Z3647,Z7770,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z3915 u91 91),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1072 u117 117),(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5738 u102 102),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z2938 57),(R Z7133 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4315 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1210,(R Z5212 u91 91),Z1210,Z1210⟩,⟨Z2164,(R Z6538 u28 28),Z2164,Z2164⟩,⟨Z3231,Z7334,Z3231,Z3231⟩⟩,⟨⟨Z626,(R Z4554 u107 107),Z626,Z626⟩,⟨Z1577,(R Z5441 u91 91),Z1577,Z1577⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6856,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3517,(R Z7593 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u48 Z773 48),Z4966,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1758,(R Z5587 u102 102),Z1758,Z1758⟩,⟨Z2655,Z6976,Z2655,Z2655⟩,⟨Z3696,(R Z7830 u116 116),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3715,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z798,Z4981,Z798,Z798⟩,⟨(R Z1763 u102 102),(R Z5594 u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2660 u116 116),(R Z6992 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z194,(R Z4062 u91 91),Z194,Z194⟩,⟨Z1077,(R (R (R Z5101 u20 20) u84 84) u91 91),Z1077,Z1077⟩,⟨Z1935,(R Z5746 u102 102),Z1935,Z1935⟩,⟨(R u57 Z2943 57),(R Z7150 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4326 u91 91) u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 Z1224 120),(R Z5221 u91 91),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2185,(R (R Z6562 u28 28) u116 116),Z2185,Z2185⟩,⟨Z3254,Z7349,Z3254,Z3254⟩⟩,⟨⟨(R u109 Z635 109),(R Z4575 u117 117),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1588,(R Z5448 u91 91),Z1588,Z1588⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6865,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3527,Z7615,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3782,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R (R Z5003 u102 102) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1816 u107 107),(R (R Z5621 u107 107) u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2729,Z7037,Z2729,Z2729⟩⟩,⟨⟨Z284,Z4114,Z284,Z284⟩,⟨Z1107,(R (R Z5122 u20 20) u84 84),Z1107,Z1107⟩,⟨(R u7 Z1993 7),(R Z5802 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7200 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4371,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),Z5252,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u48 Z2243 48),Z6720,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3333,(R Z7448 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z679,Z4690,Z679,Z679⟩,⟨Z1634,(R Z5472 u91 91),Z1634,Z1634⟩,⟨(R u48 Z2461 48),Z6893,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3570,(R (R Z7695 u28 28) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z913 u84 84),(R Z5028 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1832,(R Z5663 u107 107),Z1832,Z1832⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7064,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4167 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5144 u20 20) u84 84) u102 102) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2053 u56 56),Z5998,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3046 121),(R Z7252 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4422,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1481,Z5276,Z1481,Z1481⟩,⟨(R u48 (R u12 Z2260 12) 48),(R Z6762 u116 116),(R u48 (R u12 Z2260 12) 48),(R u48 (R u12 Z2260 12) 48)⟩,⟨Z3384,Z7483,Z3384,Z3384⟩⟩,⟨⟨Z703,(R (R (R Z4912 u20 20) u84 84) u107 107),Z703,Z703⟩,⟨(R u1 Z1668 1),Z5511,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2547 121),Z6923,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,(R (R Z7752 u28 28) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1023,Z1023⟩,⟨Z1859,(R Z5704 u117 117),Z1859,Z1859⟩,⟨Z2869,Z7090,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z337 7),(R Z4211 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R (R Z5181 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2140,(R Z6194 u28 28),Z2140,Z2140⟩,⟨(R u62 Z3182 62),(R Z7285 u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4516 u102 102),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1547 u90 90),(R (R Z5422 u91 91) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u109 Z2334 109),Z6813,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3452,(R Z7530 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z740 71),(R Z4952 u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1726,Z5549,Z1726,Z1726⟩,⟨(R Z2612 u116 116),Z6947,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3663,Z7791,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z808 u112 112),(R Z4987 u117 117),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1779,(R (R Z5599 u102 102) u107 107),Z1779,Z1779⟩,⟨(R Z2664 u116 116),(R (R Z6999 u28 28) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4078 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R (R Z5105 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1945,(R Z5755 u107 107),Z1945,Z1945⟩,⟨(R u57 Z2947 57),(R Z7156 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4332 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5231 u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2194,Z6614,Z2194,Z2194⟩,⟨(R (R Z3258 u125 125) u128 128),Z7403,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u109 Z644 109),Z4584,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1600 u91 91),(R Z5453 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u48 Z2407 48),(R Z6876 u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3533,(R Z7643 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R Z5010 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,Z5641,Z1820,Z1820⟩,⟨Z2741,(R Z7043 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R Z297 u102 102),Z4119,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1114,(R (R (R Z5127 u20 20) u84 84) u102 102),Z1114,Z1114⟩,⟨(R u71 Z2007 71),(R (R Z5812 u107 107) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,Z7207,Z3018,Z3018⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z4380 u102 102),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5257,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u48 Z2247 48),Z6733,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3351,Z7455,Z3351,Z3351⟩⟩,⟨⟨Z686,(R Z4715 u117 117),Z686,Z686⟩,⟨Z1643,(R (R Z5479 u91 91) u107 107),Z1643,Z1643⟩,⟨(R (R u48 Z2475 48) u64 64),Z6897,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,⟨Z3579,(R Z7735 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,Z5046,Z917,Z917⟩,⟨Z1836,Z5671,Z1836,Z1836⟩,⟨Z2839,(R Z7072 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R (R Z5151 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7256 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4428 u102 102),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1490,Z5298,Z1490,Z1490⟩,⟨(R (R Z2289 u107 107) u112 112),Z6786,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3390,Z7507,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4919 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),Z5519,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2572,(R Z6930 u116 116),Z2572,Z2572⟩,⟨Z3620,(R (R Z7757 u28 28) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3879,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R (R Z5071 u20 20) u84 84),Z1046,Z1046⟩,⟨(R Z1868 u116 116),(R Z5712 u102 102),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u120 Z2914 120),Z7113,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z341 7),Z4233,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1177,(R (R Z5186 u20 20) u84 84),Z1177,Z1177⟩,⟨Z2151,Z6270,Z2151,Z2151⟩,⟨(R u126 Z3205 126),Z7295,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4532 u102 102),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1560,(R Z5431 u91 91),Z1560,Z1560⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z6839 u28 28),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3491,(R Z7578 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z748 71),(R Z4956 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1738,(R Z5558 u107 107),Z1738,Z1738⟩,⟨Z2620,Z6959,Z2620,Z2620⟩,⟨Z3674,(R Z7801 u116 116),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z4992,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1790,(R Z5607 u102 102),Z1790,Z1790⟩,⟨Z2674,Z7019,Z2674,Z2674⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4083,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1098 u30 30),(R (R (R Z5111 u20 20) u84 84) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1950,(R Z5775 u117 117),Z1950,Z1950⟩,⟨(R u121 Z2952 121),Z7184,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4347 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z5237,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2202,Z6675,Z2202,Z2202⟩,⟨Z3317,Z7416,Z3317,Z3317⟩⟩,⟨⟨Z654,(R (R Z4607 u107 107) u117 117),Z654,Z654⟩,⟨(R Z1604 u91 91),(R (R (R Z5460 u91 91) u102 102) u117 117),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2418,Z6885,Z2418,Z2418⟩,⟨Z3547,Z7653,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3805,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u26 Z873 26),Z5016,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1824,(R Z5648 u117 117),Z1824,Z1824⟩,⟨Z2772,Z7050,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4131 u20 20) u84 84) u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1121,(R (R Z5133 u20 20) u84 84),Z1121,Z1121⟩,⟨(R u71 Z2016 71),Z5856,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),Z7220,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u26 Z457 26),(R Z4387 u107 107),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5264 u102 102) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u12 Z2251 12),Z6744,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3359,Z7461,Z3359,Z3359⟩⟩,⟨⟨Z691,Z4731,Z691,Z691⟩,⟨(R Z1654 u128 128),(R Z5497 u91 91),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R u48 Z2480 48) u64 64),Z6902,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3594,(R Z7740 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z941 u20 20),(R Z5053 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1845,(R Z5678 u107 107),Z1845,Z1845⟩,⟨(R Z2850 u56 56),Z7076,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4184 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R (R Z5156 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2097 57),(R Z6062 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3107,Z7268,Z3107,Z3107⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4462,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1498 u125 125),Z5305,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6794,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3433,(R Z7520 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z719 7),(R Z4926 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),Z5526,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2582 u58 58),Z6934,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3642,(R (R Z7764 u28 28) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3883,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1054,(R (R (R Z5090 u20 20) u84 84) u91 91),Z1054,Z1054⟩,⟨(R Z1893 u45 45),(R (R Z5719 u102 102) u107 107),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z7129 u28 28),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4248,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1206 u56 56),(R Z5209 u91 91),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2160 u58 58),(R Z6363 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3209 126),Z7308,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z620,(R Z4548 u102 102),Z620,Z620⟩,⟨Z1569,(R Z5437 u91 91),Z1569,Z1569⟩,⟨Z2348,(R Z6844 u28 28),Z2348,Z2348⟩,⟨Z3503,(R Z7590 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u48 Z762 48),(R (R Z4962 u91 91) u117 117),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1752,(R Z5582 u117 117),Z1752,Z1752⟩,⟨Z2634,(R Z6972 u28 28),Z2634,Z2634⟩,⟨Z3689,(R Z7825 u116 116),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z827 1),(R Z4998 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1803,(R Z5613 u117 117),Z1803,Z1803⟩,⟨(R Z2690 u20 20),(R Z7025 u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z267,Z4099,Z267,Z267⟩,⟨Z1103,(R (R (R Z5116 u20 20) u84 84) u102 102),Z1103,Z1103⟩,⟨(R u7 Z1986 7),Z5781,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),(R Z7192 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4364 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5243 u117 117),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2212,Z6715,Z2212,Z2212⟩,⟨Z3321,(R Z7444 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z675 u30 30),(R Z4619 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5467 u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2452 u107 107) u112 112),Z6889,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3564,(R Z7676 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3821,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,(R Z5023 u107 107),Z897,Z897⟩,⟨Z1828,(R (R Z5654 u102 102) u107 107),Z1828,Z1828⟩,⟨(R u62 Z2789 62),Z7059,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4142 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1126,(R (R (R Z5138 u20 20) u84 84) u102 102),Z1126,Z1126⟩,⟨(R u71 Z2022 71),(R Z5864 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),Z7244,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4407 u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1470 u30 30),Z5271,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u48 (R u12 Z2255 12) 48),Z6757,(R u48 (R u12 Z2255 12) 48),(R u48 (R u12 Z2255 12) 48)⟩,⟨Z3376,Z7470,Z3376,Z3376⟩⟩,⟨⟨Z699,(R (R Z4908 u20 20) u84 84),Z699,Z699⟩,⟨(R Z1658 u128 128),(R (R Z5504 u91 91) u117 117),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u57 Z2518 57),Z6913,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3610,(R (R Z7746 u28 28) u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R (R Z5060 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1851,Z5696,Z1851,Z1851⟩,⟨(R u120 Z2858 120),Z7081,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4195 u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),(R Z6130 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7276 u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u12 Z548 12),Z4474,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1536 126),Z5312,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u109 Z2325 109),Z6799,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3443,(R Z7525 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z725 7),Z4932,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R Z5536 u102 102),Z1712,Z1712⟩,⟨(R Z2607 u116 116),Z6939,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3649,Z7778,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z3931 u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1073 u117 117),(R (R (R Z5096 u20 20) u84 84) u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1925,(R (R Z5739 u102 102) u117 117),Z1925,Z1925⟩,⟨(R u57 Z2939 57),(R (R Z7135 u28 28) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4316 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u120 Z1212 120),(R (R Z5213 u91 91) u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2173,(R Z6542 u28 28),Z2173,Z2173⟩,⟨(R Z3232 u64 64),Z7335,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z628,(R Z4556 u107 107),Z628,Z628⟩,⟨Z1579,(R Z5442 u91 91),Z1579,Z1579⟩,⟨(R u62 Z2365 62),Z6858,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3519,(R Z7594 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u48 Z774 48),Z4967,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R Z1759 u102 102),Z5588,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2656,Z6979,Z2656,Z2656⟩,⟨Z3707,Z7831,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z805 u76 76),(R Z4982 u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1764 u102 102),Z5596,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2661 u116 116),(R Z6993 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4063 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R (R Z5102 u20 20) u84 84),Z1079,Z1079⟩,⟨Z1937,(R (R Z5748 u102 102) u117 117),Z1937,Z1937⟩,⟨(R u57 Z2944 57),Z7153,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4328 u91 91) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 Z1228 120),Z5223,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2186,(R Z6566 u28 28),Z2186,Z2186⟩,⟨Z3255,(R (R Z7360 u28 28) u116 116),Z3255,Z3255⟩⟩,⟨⟨Z637,(R Z4576 u117 117),Z637,Z637⟩,⟨Z1589,(R Z5449 u91 91),Z1589,Z1589⟩,⟨(R u126 Z2393 126),Z6866,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3528,(R Z7633 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3783,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z5006 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),(R Z5623 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2732,Z7038,Z2732,Z2732⟩⟩,⟨⟨Z287,Z4115,Z287,Z287⟩,⟨Z1108,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1108,Z1108⟩,⟨(R u7 Z1995 7),(R (R Z5803 u107 107) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7203,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z436,Z4374,Z436,Z436⟩,⟨(R Z1364 u28 28),Z5253,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2244,Z6727,Z2244,Z2244⟩,⟨Z3337,(R Z7449 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z680,Z4691,Z680,Z680⟩,⟨Z1637,(R (R Z5475 u91 91) u107 107),Z1637,Z1637⟩,⟨(R u48 Z2463 48),Z6894,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3572,Z7701,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5042,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1833,Z5666,Z1833,Z1833⟩,⟨(R u126 Z2816 126),Z7067,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4170 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5146 u20 20) u84 84) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2062 120),Z6010,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3055 121),(R Z7253 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z493,Z4423,Z493,Z493⟩,⟨Z1484,(R Z5279 u107 107),Z1484,Z1484⟩,⟨(R u48 (R u12 Z2261 12) 48),Z6764,(R u48 (R u12 Z2261 12) 48),(R u48 (R u12 Z2261 12) 48)⟩,⟨Z3385,(R Z7484 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z704,(R (R Z4915 u20 20) u84 84),Z704,Z704⟩,⟨(R u1 Z1672 1),(R Z5512 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z6924,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,(R Z7753 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3876,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1030,(R (R Z5067 u20 20) u84 84),Z1030,Z1030⟩,⟨Z1862,Z5707,Z1862,Z1862⟩,⟨(R Z2877 u117 117),Z7091,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4212 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R (R Z5182 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2145,Z6199,Z2145,Z2145⟩,⟨(R u62 Z3191 62),Z7287,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4518 u102 102) u107 107),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1553,(R Z5425 u91 91),Z1553,Z1553⟩,⟨(R u109 Z2336 109),Z6818,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3454,(R Z7544 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z742 71),(R Z4953 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1729,Z5550,Z1729,Z1729⟩,⟨Z2613,(R Z6949 u28 28),Z2613,Z2613⟩,⟨Z3670,(R Z7792 u116 116),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z809 u76 76) u112 112),Z4989,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1787,(R Z5602 u102 102),Z1787,Z1787⟩,⟨Z2665,Z7002,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4079 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1089,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1089,Z1089⟩,⟨Z1946,(R (R Z5757 u107 107) u117 117),Z1946,Z1946⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7161 u116 116),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4334 u91 91) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5234,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2196,(R Z6622 u116 116),Z2196,Z2196⟩,⟨(R (R Z3259 u125 125) u128 128),Z7407,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z646,Z4586,Z646,Z646⟩,⟨(R Z1601 u91 91),(R (R Z5454 u91 91) u102 102),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u48 Z2408 48),Z6878,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3534,(R Z7648 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3800,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R Z5011 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,(R Z5643 u117 117),Z1821,Z1821⟩,⟨Z2743,Z7046,Z2743,Z2743⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4123 u20 20) u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1116,(R (R Z5128 u20 20) u84 84),Z1116,Z1116⟩,⟨(R u71 Z2010 71),(R (R Z5813 u107 107) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3019 57),Z7211,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u12 Z453 12),Z4382,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R Z5258 u102 102),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u48 Z2248 48),(R Z6738 u28 28),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3352,Z7456,Z3352,Z3352⟩⟩,⟨⟨Z687,(R Z4716 u117 117),Z687,Z687⟩,⟨Z1644,(R (R Z5480 u91 91) u107 107),Z1644,Z1644⟩,⟨(R (R u48 Z2477 48) u64 64),Z6898,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3589,(R Z7736 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z935,(R Z5047 u117 117),Z935,Z935⟩,⟨Z1837,(R Z5674 u107 107),Z1837,Z1837⟩,⟨Z2840,Z7073,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4181 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R (R Z5152 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),Z6031,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7261,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z509,(R Z4434 u107 107),Z509,Z509⟩,⟨(R Z1495 u125 125),(R Z5299 u117 117),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6788,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3425,Z7509,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4920 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),Z5520,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,Z6931,Z2576,Z2576⟩,⟨Z3632,(R Z7759 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3880,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,(R (R Z5072 u20 20) u84 84),Z1049,Z1049⟩,⟨(R Z1869 u116 116),(R (R Z5713 u102 102) u117 117),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u120 Z2920 120),Z7114,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4237 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1182,Z1182⟩,⟨Z2154,(R Z6310 u28 28),Z2154,Z2154⟩,⟨(R u126 Z3206 126),Z7298,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z4538 u102 102) u117 117),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1562,(R (R Z5432 u91 91) u102 102),Z1562,Z1562⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6840 u28 28),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3498,Z7584,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4957 u91 91) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1740,(R Z5573 u117 117),Z1740,Z1740⟩,⟨Z2623,(R Z6961 u28 28),Z2623,Z2623⟩,⟨Z3675,(R Z7810 u116 116),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z4993 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,(R Z5608 u107 107),Z1791,Z1791⟩,⟨Z2680,Z7021,Z2680,Z2680⟩⟩,⟨⟨Z247,Z4084,Z247,Z247⟩,⟨(R Z1100 u30 30),(R (R Z5113 u20 20) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1977,Z5777,Z1977,Z1977⟩,⟨(R u121 Z2953 121),Z7188,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4350 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5238 u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2206,(R Z6682 u116 116),Z2206,Z2206⟩,⟨Z3318,Z7428,Z3318,Z3318⟩⟩,⟨⟨Z657,(R Z4614 u107 107),Z657,Z657⟩,⟨(R Z1605 u91 91),(R (R Z5462 u91 91) u102 102),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2427 u45 45),Z6886,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3550,Z7654,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3806,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z882 26),(R Z5017 u117 117),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1825,(R Z5649 u117 117),Z1825,Z1825⟩,⟨(R u62 Z2777 62),(R Z7051 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4132 u20 20) u84 84) u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1123,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1123,Z1123⟩,⟨(R u71 Z2018 71),(R Z5858 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),(R Z7225 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4388 u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1447,(R Z5266 u102 102),Z1447,Z1447⟩,⟨(R u12 Z2252 12),(R Z6746 u116 116),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3372,Z7463,Z3372,Z3372⟩⟩,⟨⟨Z692,(R (R Z4904 u20 20) u84 84),Z692,Z692⟩,⟨(R Z1655 u128 128),(R Z5498 u91 91),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2507,Z6903,Z2507,Z2507⟩,⟨Z3595,(R Z7742 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z942 u20 20),Z5056,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1846,(R Z5679 u107 107),Z1846,Z1846⟩,⟨Z2851,Z7077,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4186 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2099 57),(R Z6063 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7270 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4464,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1499 u125 125),Z5306,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6795,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3434,(R Z7522 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z720 7),Z4927,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),(R Z5528 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2585 u58 58),(R Z6936 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3644,(R Z7765 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3885,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1060,(R (R (R (R Z5091 u20 20) u84 84) u91 91) u102 102),Z1060,Z1060⟩,⟨Z1894,(R (R (R Z5721 u102 102) u107 107) u117 117),Z1894,Z1894⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7130 u28 28),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4251,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5210 u91 91),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2161 u58 58),(R Z6410 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7310 u28 28),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4550 u102 102),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1574,(R Z5438 u91 91),Z1574,Z1574⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z6845 u28 28),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3505,(R Z7591 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u12 Z770 12),(R Z4964 u91 91),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1753,(R Z5583 u117 117),Z1753,Z1753⟩,⟨Z2651,Z6973,Z2651,Z2651⟩,⟨Z3690,Z7827,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z5000,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1813 u107 107),Z5615,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2691 u20 20) u56 56),Z7027,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z268,Z4100,Z268,Z268⟩,⟨Z1104,(R (R Z5117 u20 20) u84 84),Z1104,Z1104⟩,⟨(R u7 Z1987 7),(R Z5784 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),Z7195,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4366 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5245,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2213,Z6716,Z2213,Z2213⟩,⟨Z3322,(R Z7445 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z676 u30 30),(R Z4679 u117 117),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5468 u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u48 Z2456 48),Z6890,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3566,(R Z7688 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z909,(R Z5024 u107 107),Z909,Z909⟩,⟨Z1829,(R Z5657 u102 102),Z1829,Z1829⟩,⟨(R u62 Z2790 62),Z7060,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4148 u20 20) u84 84) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1127,(R (R (R (R Z5139 u20 20) u84 84) u102 102) u107 107),Z1127,Z1127⟩,⟨(R u71 Z2023 71),(R Z5871 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R Z7248 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4415,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1471 u30 30),Z5272,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2256,Z6759,Z2256,Z2256⟩,⟨Z3378,(R Z7472 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z700,(R (R Z4909 u20 20) u84 84),Z700,Z700⟩,⟨Z1659,(R (R Z5505 u91 91) u117 117),Z1659,Z1659⟩,⟨(R u121 Z2535 121),Z6916,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,(R Z7749 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5061 u20 20) u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1853,Z5697,Z1853,Z1853⟩,⟨(R u120 Z2859 120),Z7083,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z334,Z4199,Z334,Z334⟩,⟨(R u71 Z1165 71),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6155,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7277,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4478 u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u126 Z1541 126),(R Z5418 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u109 Z2326 109),Z6802,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3445,(R Z7526 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z733 71),(R Z4933 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1718,(R Z5537 u102 102),Z1718,Z1718⟩,⟨(R Z2608 u116 116),Z6940,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3651,Z7784,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4051 u20 20) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1074 u117 117),(R (R (R Z5097 u20 20) u84 84) u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1927,(R Z5741 u102 102),Z1927,Z1927⟩,⟨(R u57 Z2940 57),Z7146,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4318 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 Z1217 120),(R Z5216 u91 91),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2175,(R Z6550 u28 28),Z2175,Z2175⟩,⟨(R Z3233 u64 64),Z7337,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u109 Z629 109),Z4567,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1581,(R (R Z5443 u91 91) u102 102),Z1581,Z1581⟩,⟨(R u62 Z2367 62),Z6859,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3521,(R (R Z7595 u28 28) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u48 (R u12 Z777 12) 48),Z4977,(R u48 (R u12 Z777 12) 48),(R u48 (R u12 Z777 12) 48)⟩,⟨(R Z1760 u102 102),(R Z5589 u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2657,(R Z6980 u116 116),Z2657,Z2657⟩,⟨Z3708,(R Z7844 u116 116),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3718,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z806 u76 76) u112 112),Z4985,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1765,Z5597,Z1765,Z1765⟩,⟨(R Z2662 u116 116),(R Z6995 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4064 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R (R Z5103 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1940,(R (R Z5749 u102 102) u117 117),Z1940,Z1940⟩,⟨(R u57 Z2945 57),Z7154,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z386,(R Z4330 u91 91),Z386,Z386⟩,⟨(R Z1229 u84 84),(R Z5224 u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2187,Z6602,Z2187,Z2187⟩,⟨Z3256,Z7364,Z3256,Z3256⟩⟩,⟨⟨(R u109 Z638 109),Z4582,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1594,(R (R Z5450 u91 91) u117 117),Z1594,Z1594⟩,⟨Z2401,(R Z6867 u116 116),Z2401,Z2401⟩,⟨Z3530,Z7639,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3787,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R Z5007 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R Z5624 u107 107),Z1818,Z1818⟩,⟨Z2735,Z7040,Z2735,Z2735⟩⟩,⟨⟨(R Z295 u102 102),Z4116,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1112,(R (R Z5125 u20 20) u84 84),Z1112,Z1112⟩,⟨(R u7 Z1996 7),(R Z5805 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7204,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z440,(R Z4378 u102 102),Z440,Z440⟩,⟨(R Z1365 u28 28),(R Z5254 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2245,Z6731,Z2245,Z2245⟩,⟨Z3339,(R Z7450 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z683,Z4706,Z683,Z683⟩,⟨Z1638,(R (R Z5476 u91 91) u107 107),Z1638,Z1638⟩,⟨(R u48 Z2469 48),Z6895,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3574,(R Z7733 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3835,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z915 u90 90),(R Z5043 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1834,(R Z5668 u117 117),Z1834,Z1834⟩,⟨Z2825,Z7069,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4171 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5147 u20 20) u84 84) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 Z2075 120),Z6015,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7254 u28 28),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u12 Z497 12),Z4424,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1485,(R (R Z5281 u107 107) u117 117),Z1485,Z1485⟩,⟨(R u12 Z2262 12),(R Z6783 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3386,(R Z7491 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z705,(R (R Z4916 u20 20) u84 84),Z705,Z705⟩,⟨(R u1 Z1675 1),Z5516,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2556 u117 117),Z6925,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3618,(R Z7754 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3877,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,(R (R Z5068 u20 20) u84 84),Z1032,Z1032⟩,⟨(R Z1865 u116 116),(R (R Z5708 u102 102) u107 107),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u120 Z2907 120),(R Z7097 u28 28),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4219 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2147,Z6231,Z2147,Z2147⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7288 u116 116),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z4520 u102 102) u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1554,(R (R Z5427 u91 91) u117 117),Z1554,Z1554⟩,⟨(R u109 Z2339 109),Z6825,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3456,(R Z7550 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z745 71),(R Z4954 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1735,(R Z5553 u107 107),Z1735,Z1735⟩,⟨Z2616,Z6956,Z2616,Z2616⟩,⟨Z3671,Z7798,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3757,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z810 u76 76) u112 112),Z4990,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1788,(R (R Z5604 u102 102) u117 117),Z1788,Z1788⟩,⟨Z2668,Z7003,Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4080 u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1092,(R (R Z5109 u20 20) u84 84),Z1092,Z1092⟩,⟨Z1948,(R Z5759 u107 107),Z1948,Z1948⟩,⟨(R u121 Z2949 121),(R Z7165 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4335 u91 91) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),Z5235,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z6634,Z2198,Z2198⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7409 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z652,(R Z4598 u107 107),Z652,Z652⟩,⟨(R Z1602 u91 91),(R (R Z5458 u91 91) u102 102),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u48 Z2409 48),(R Z6879 u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3545,(R Z7649 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,(R Z5012 u107 107),Z859,Z859⟩,⟨Z1822,Z5645,Z1822,Z1822⟩,⟨Z2744,Z7048,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4124 u20 20) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1118,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1118,Z1118⟩,⟨(R u71 Z2012 71),(R Z5816 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),(R Z7213 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),Z4384,(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5262 u102 102),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u48 (R u12 Z2249 12) 48),Z6741,(R u48 (R u12 Z2249 12) 48),(R u48 (R u12 Z2249 12) 48)⟩,⟨Z3353,Z7457,Z3353,Z3353⟩⟩,⟨⟨Z689,(R Z4719 u117 117),Z689,Z689⟩,⟨Z1646,(R Z5494 u91 91),Z1646,Z1646⟩,⟨(R (R u48 Z2478 48) u64 64),(R Z6899 u116 116),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3591,(R Z7737 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z938 u20 20),Z5049,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1838,(R Z5675 u107 107),Z1838,Z1838⟩,⟨(R Z2848 u56 56),Z7074,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4182 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2091 57),Z6038,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7265,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z519,(R Z4435 u107 107),Z519,Z519⟩,⟨(R Z1496 u125 125),Z5301,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6789,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3427,(R Z7510 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z714 7),Z4924,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1695 65),Z5522,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2579,Z6932,Z2579,Z2579⟩,⟨Z3633,(R (R Z7761 u28 28) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨Z1050,(R (R (R Z5088 u20 20) u84 84) u91 91),Z1050,Z1050⟩,⟨(R Z1870 u116 116),(R Z5715 u102 102),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z7124,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4239 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1203 u20 20),(R (R (R Z5189 u20 20) u84 84) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2157 u58 58),(R Z6311 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3207 126),Z7299,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z4539 u102 102) u117 117),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1563,(R Z5433 u91 91),Z1563,Z1563⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6841 u28 28),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3500,(R Z7588 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z751 71),(R Z4960 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1741,(R Z5577 u117 117),Z1741,Z1741⟩,⟨Z2629,Z6962,Z2629,Z2629⟩,⟨Z3677,(R Z7813 u116 116),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z4996,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1794,Z5611,Z1794,Z1794⟩,⟨(R Z2687 u56 56),Z7023,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨Z262,(R Z4086 u107 107),Z262,Z262⟩,⟨(R Z1101 u30 30),(R (R Z5114 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1981 7),Z5778,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z7189,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4354 u91 91) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u26 Z1296 26),Z5241,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2207,(R Z6695 u116 116),Z2207,Z2207⟩,⟨Z3319,Z7431,Z3319,Z3319⟩⟩,⟨⟨Z663,(R Z4615 u107 107),Z663,Z663⟩,⟨Z1606,(R (R Z5463 u91 91) u102 102),Z1606,Z1606⟩,⟨(R u109 Z2441 109),Z6887,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3551,(R Z7658 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z35,Z3809,Z35,Z35⟩,⟨(R u26 Z884 26),Z5019,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1826,Z5652,Z1826,Z1826⟩,⟨(R u62 Z2780 62),Z7055,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4135 u20 20) u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1124,(R (R Z5136 u20 20) u84 84),Z1124,Z1124⟩,⟨(R u71 Z2019 71),(R Z5859 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),Z7227,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z473,Z4399,Z473,Z473⟩,⟨Z1461,(R Z5267 u102 102),Z1461,Z1461⟩,⟨(R u48 Z2253 48),Z6749,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3373,(R Z7466 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z693,(R (R (R Z4906 u20 20) u84 84) u91 91),Z693,Z693⟩,⟨(R Z1656 u128 128),(R Z5501 u91 91),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u57 Z2509 57),Z6905,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,(R Z7743 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,(R (R (R Z5058 u20 20) u84 84) u91 91),Z943,Z943⟩,⟨Z1848,Z5693,Z1848,Z1848⟩,⟨(R u120 Z2856 120),Z7078,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4187 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6103,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7273,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4466,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u126 Z1530 126),(R Z5308 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u109 Z2322 109),(R Z6796 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3437,(R Z7523 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z722 7),(R Z4928 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),Z5530,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,Z6937,Z2596,Z2596⟩,⟨Z3645,(R (R Z7768 u28 28) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3886,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1070,(R (R (R Z5092 u20 20) u84 84) u91 91),Z1070,Z1070⟩,⟨(R Z1897 u45 45),(R (R Z5723 u102 102) u107 107),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),(R Z7132 u28 28),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4314 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5211 u91 91) u102 102),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R Z2162 u58 58),(R Z6534 u28 28),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3211,(R Z7322 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z625 u45 45),(R Z4551 u102 102),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1576,(R (R Z5439 u91 91) u117 117),Z1576,Z1576⟩,⟨(R u62 (R u48 Z2362 48) 62),(R (R Z6846 u28 28) u116 116),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3506,(R Z7592 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u48 (R u12 Z771 12) 48),(R Z4965 u91 91),(R u48 (R u12 Z771 12) 48),(R u48 (R u12 Z771 12) 48)⟩,⟨Z1754,Z5586,Z1754,Z1754⟩,⟨Z2652,Z6975,Z2652,Z2652⟩,⟨Z3691,(R Z7828 u116 116),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z5001,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,Z5616,Z1814,Z1814⟩,⟨(R (R Z2692 u20 20) u56 56),Z7031,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z269,(R Z4106 u117 117),Z269,Z269⟩,⟨Z1105,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R Z5785 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),Z7197,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4367 u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5247 u102 102),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2214,Z6717,Z2214,Z2214⟩,⟨Z3325,(R Z7446 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z677 u30 30),Z4687,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5469 u91 91) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u48 Z2458 48),(R Z6891 u28 28),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3568,(R Z7692 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5025 u107 107) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1830,(R (R Z5659 u102 102) u117 117),Z1830,Z1830⟩,⟨(R u62 Z2792 62),Z7061,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4150 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1128,(R (R (R Z5142 u20 20) u84 84) u102 102),Z1128,Z1128⟩,⟨Z2030,Z5963,Z2030,Z2030⟩,⟨(R u57 Z3034 57),(R Z7249 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4418,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1472 u30 30),(R Z5273 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u12 Z2258 12),Z6760,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3380,(R Z7477 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z701,(R (R (R Z4910 u20 20) u84 84) u102 102),Z701,Z701⟩,⟨(R u1 Z1663 1),(R Z5508 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z6919,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,(R Z7750 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3873,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5062 u20 20) u84 84) u102 102),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1855,Z5701,Z1855,Z1855⟩,⟨(R u120 Z2860 120),Z7084,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4203,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R (R Z5178 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6175,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7283,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4499 u117 117),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u126 Z1542 126),(R Z5419 u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u109 Z2330 109),(R Z6804 u116 116),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3446,(R Z7527 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z736 71),Z4935,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1723,(R (R Z5538 u102 102) u117 117),Z1723,Z1723⟩,⟨(R Z2610 u116 116),Z6942,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3656,Z7787,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4052 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1075 u117 117),(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1928,(R Z5742 u102 102),Z1928,Z1928⟩,⟨(R u57 Z2941 57),Z7147,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4319 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1222,(R (R Z5218 u91 91) u117 117),Z1222,Z1222⟩,⟨Z2177,(R Z6554 u28 28),Z2177,Z2177⟩,⟨(R Z3234 u64 64),Z7338,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z631,Z4568,Z631,Z631⟩,⟨Z1582,(R Z5444 u91 91),Z1582,Z1582⟩,⟨(R u62 Z2368 62),(R Z6861 u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3524,(R Z7596 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u48 Z778 48),Z4978,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R Z1761 u102 102),Z5592,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2658,(R Z6982 u28 28),Z2658,Z2658⟩,⟨Z3710,(R Z7849 u116 116),Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35901 ok35901)
