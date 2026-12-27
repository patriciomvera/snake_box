import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s38581 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391869) (lf 7453367388276404027404) (lf 90117)) (node (lf 125355399856260) (lf 102260621656104) (lf 891817192172601406) (lf 125355399856260)) (node (lf 1026937276696404100) (lf 1144019866924793920) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1007735) (lf 138001863180320) (lf 1007735) (lf 1007735))) (node (node (lf 352267) (lf 94567328825388) (lf 90170020102166) (lf 352267)) (node (lf 130304007577741) (lf 954857684774584364) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 8486529211176512684116) (lf 16040714439) (lf 16040714439)) (node (lf 1007725) (lf 1130507971886301232) (lf 1007725) (lf 1007725))) (node (node (lf 14161191059) (lf 109960223211592) (lf 792724797103849504) (lf 14161191059)) (node (lf 11437260579116744491030) (lf 136352864600136) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12765696389844703002698) (lf 1130480481410842632) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211543) (lf 6051198663690790535176) (lf 3211543) (lf 3211543))) (node (node (lf 1279038238836817932) (lf 9150359765465805717532) (lf 111061680865316) (lf 1279038238836817932)) (node (lf 140200686117047) (lf 100062672404534) (lf 140200686117047) (lf 140200686117047)) (node (lf 13208400242012121219142) (lf 1130500273425743892) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408201) (lf 7969885227341442498568) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1597575) (lf 1105931) (lf 828747003763834900) (lf 1597575)) (node (lf 1035927981061849222) (lf 6040502312) (lf 999910180299456586) (lf 1035927981061849222)) (node (lf 1035937878814244998) (lf 1144019866924957760) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2023651) (lf 101166076616740) (lf 2023651) (lf 2023651))) (node (node (lf 702640716170477700) (lf 1138774) (lf 111060741341206) (lf 702640716170477700)) (node (lf 7449468971) (lf 8412724198492798189612) (lf 7449468971) (lf 7449468971)) (node (lf 12544308436063486623764) (lf 125351439925334) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 69826438225983) (lf 1507445) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1237015) (lf 1117009264881107028) (lf 909831583300042784) (lf 1237015)) (node (lf 9076626847213796245654) (lf 17046683734) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451415) (lf 1130507969201946632) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309861) (lf 84671522357256) (lf 3309861) (lf 3309861))) (node (node (lf 2214846487) (lf 9371783744745506291740) (lf 855785095410728998) (lf 2214846487)) (node (lf 1581121) (lf 864793390150582330) (lf 1581121) (lf 1581121)) (node (lf 1876169) (lf 137998775877654) (lf 1876169) (lf 1876169)) (node (lf 3391835) (lf 81373255860236) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630683653) (lf 1008892087498440732) (lf 972858889278324756) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 100067101294636) (lf 8191327250706466537534) (lf 90067113590792198824411146)) (node (lf 13490495625) (lf 1144024264971305032) (lf 13490495625) (lf 13490495625)) (node (lf 2023543) (lf 1130500274633703462) (lf 2023543) (lf 2023543))) (node (node (lf 1695889) (lf 16643981323) (lf 6272631660065350516762) (lf 1695889)) (node (lf 35737416605737) (lf 125356540198966) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775721031) (lf 126450951569498) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195139) (lf 13154345028) (lf 3195139) (lf 3195139))) (node (node (lf 14564139159) (lf 126453166162010) (lf 7453232293481722200100) (lf 14564139159)) (node (lf 105015911276715) (lf 15435907174) (lf 105015911276715) (lf 105015911276715)) (node (lf 193520556769312) (lf 1103466580496564236) (lf 193520556769312) (lf 193520556769312)) (node (lf 3457325) (lf 828753600028393480) (lf 3457325) (lf 3457325))) (node (node (lf 35736342732817) (lf 9150593952646429409308) (lf 8191327237512327004198) (lf 35736342732817)) (node (lf 5033730115) (lf 102261695627322) (lf 5033730115) (lf 5033730115)) (node (lf 7315742821) (lf 1130525562327777302) (lf 7315742821) (lf 7315742821)) (node (lf 3539301) (lf 738667307118886924) (lf 3539301) (lf 3539301)))) (node (node (node (lf 581639) (lf 116557292929064) (lf 107762072190996) (lf 581639)) (node (lf 59926403964941) (lf 7379535393577343860780) (lf 8781623065464292442182) (lf 59926403964941)) (node (lf 7315480589) (lf 1117002666804592712) (lf 7315480589) (lf 7315480589)) (node (lf 16577781943) (lf 134702523826218) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473609) (lf 102263910252602) (lf 828759098794573850) (lf 3288473609)) (node (lf 3691405347) (lf 116561118134336) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769429) (lf 1144039658134257764) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 16846094424) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 126453166194790) (lf 7969786163542802956324) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 864791191127326774) (lf 35738356244535) (lf 35738356244535)) (node (lf 1035953273856082082) (lf 16442818572) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211583) (lf 7453277314084833198088) (lf 3211583) (lf 3211583))) (node (node (lf 15235063971) (lf 12885426216) (lf 855785096081817648) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 1144016568390074426) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13503516619794991923246) (lf 1130514567479771162) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3359091) (lf 7969732107153134878732) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286731) (lf 3506557) (lf 7969885229540465754124) (lf 286731)) (node (lf 56627600613411) (lf 954873077803057192) (lf 999903583229689918) (lf 56627600613411)) (node (lf 47834058006599) (lf 105560230543424) (lf 47834058006599) (lf 47834058006599)) (node (lf 1007715) (lf 2007072) (lf 1007715) (lf 1007715))) (node (node (lf 1400971) (lf 94567328989228) (lf 8191102048734865047574) (lf 1400971)) (node (lf 8707709976289488486564) (lf 9150539918246993887276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839167571) (lf 1117009263874359380) (lf 5839167571) (lf 5839167571)) (node (lf 2056381) (lf 16845766704) (lf 2056381) (lf 2056381))) (node (node (lf 14161240211) (lf 1035937874518523976) (lf 972868784883023904) (lf 14161240211)) (node (lf 105015777091763) (lf 123159530176596) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101305045) (lf 134699301470216) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 7453151213295266594824) (lf 3162395) (lf 3162395))) (node (node (lf 103914386186381) (lf 125354795368476) (lf 8191327236412815376420) (lf 103914386186381)) (node (lf 105015911309471) (lf 8486529194683838267446) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007335) (lf 1130507970007253012) (lf 15504007335) (lf 15504007335)) (node (lf 3457357) (lf 8781559980984648679432) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335443) (lf 85770966990876) (lf 7453178241490100633620) (lf 1335443)) (node (lf 22542605918217) (lf 136347495612456) (lf 15973417070) (lf 22542605918217)) (node (lf 48933166964805) (lf 8265096218100487585864) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056403) (lf 1130511269615927332) (lf 2056403) (lf 2056403))) (node (node (lf 253969) (lf 15033524320) (lf 8191327228716233981974) (lf 253969)) (node (lf 11879702699) (lf 9150611975841031946284) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530389) (lf 1144040757645852758) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093884496544365527102) (lf 138003608961118) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10256777044238822162438) (lf 123154631229526) (lf 909835981346619424) (lf 10256777044238822162438)) (node (lf 136902151184567) (lf 868442) (lf 136902151184567) (lf 136902151184567)) (node (lf 140202833862815) (lf 1130512367248523272) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260711) (lf 792708304429383688) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 9150485866255372320796) (lf 1071957877524906022) (lf 4228112411)) (node (lf 175926222913568) (lf 900822185827434554) (lf 175926222913568) (lf 175926222913568)) (node (lf 61030211084363) (lf 1130500273559961622) (lf 61030211084363) (lf 61030211084363)) (node (lf 3277151) (lf 82472767504396) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221568645) (lf 1116978478555529244) (lf 90169885884436) (lf 13221568645)) (node (lf 102816082665643) (lf 11543429164) (lf 118760409858116) (lf 102816082665643)) (node (lf 6107553867) (lf 1117002666804461640) (lf 6107553867) (lf 6107553867)) (node (lf 8121147447) (lf 1130511269750145062) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302663) (lf 864791188308672523) (lf 7453223280784909303834) (lf 1302663)) (node (lf 11215841098488869093392) (lf 139650191573046) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641372183) (lf 139646433312858) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260675) (lf 16443293766) (lf 3260675) (lf 3260675))) (node (node (lf 14564139145) (lf 139647037456474) (lf 828755800930730020) (lf 14564139145)) (node (lf 9224227824150620029082) (lf 17046683754) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101313244) (lf 1103472078054785036) (lf 15101313244) (lf 15101313244)) (node (lf 3244337) (lf 91268592222216) (lf 3244337) (lf 3244337))) (node (node (lf 87046201075363972919820304) (lf 9150611967044938924060) (lf 7969786166841337839658) (lf 87046201075363972919820304)) (node (lf 5570650179) (lf 1035930175722438714) (lf 5570650179) (lf 5570650179)) (node (lf 7315693613) (lf 1130493676758532122) (lf 7315693613) (lf 7315693613)) (node (lf 3457383) (lf 855760899175350284) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1630343) (lf 125353386082344) (lf 118757188632596) (lf 1630343)) (node (lf 11068532859376786292772) (lf 837764095804915756) (lf 8191327257303536304202) (lf 11068532859376786292772)) (node (lf 1695823) (lf 1008922871206690900) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583256) (lf 1130512369530224682) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11879456905) (lf 102263910383674) (lf 999900282681540634) (lf 11879456905)) (node (lf 12282388627) (lf 125357211287616) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930389) (lf 9372063008604333998182) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293453) (lf 16846274670) (lf 3293453) (lf 3293453))) (node (node (lf 102814874558611) (lf 136348770959466) (lf 909828290805055524) (lf 102814874558611)) (node (lf 69823350956087) (lf 9150485880549023481910) (lf 69823350956087) (lf 69823350956087)) (node (lf 13134604253569890156580) (lf 1130534357749841932) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3350935) (lf 891813890416492552) (lf 3350935) (lf 3350935))) (node (node (lf 12013887651) (lf 737320) (lf 972878686393663536) (lf 12013887651)) (node (lf 5704851525) (lf 900825484630753344) (lf 5704851525) (lf 5704851525)) (node (lf 16040911055) (lf 1130522264061280282) (lf 16040911055) (lf 16040911055)) (node (lf 3506547) (lf 7305676342096147333132) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 130851279847436) (lf 77978150488493595035746308)) (node (lf 30239724199971) (lf 116554004594728) (lf 1071964475802632260) (lf 30239724199971)) (node (lf 56630687883331) (lf 8486511185782886891584) (lf 56630687883331) (lf 56630687883331)) (node (lf 679987) (lf 138003608223776) (lf 679987) (lf 679987))) (node (node (lf 3020038157) (lf 12214951990) (lf 96767089967126) (lf 3020038157)) (node (lf 8707709976289488437388) (lf 1116987273641639980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839151123) (lf 7114276950) (lf 5839151123) (lf 5839151123)) (node (lf 1941725) (lf 1130534360165761072) (lf 1941725) (lf 1941725))) (node (node (lf 10182981046450943836164) (lf 1144024265575612488) (lf 891809487940616224) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 136353669906516) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 1103473177297993736) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 7305586267904576503816) (lf 3293467) (lf 3293467))) (node (node (lf 846763051944411276) (lf 819740900128636956) (lf 7453250308979743342630) (lf 846763051944411276)) (node (lf 140200551833775) (lf 9371981917422762115126) (lf 140200551833775) (lf 140200551833775)) (node (lf 131407143297191) (lf 1130514567077117972) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391829) (lf 8191327221019652587528) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1089541) (lf 10470088732) (lf 747678904554356756) (lf 1089541)) (node (lf 1333091880732508168) (lf 136347495645224) (lf 107764890763326) (lf 1333091880732508168)) (node (lf 1477229061188665412) (lf 9150539933640156676168) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1728691) (lf 16443015204) (lf 1728691) (lf 1728691))) (node (node (lf 385055) (lf 15435874311) (lf 101165404782618) (lf 385055)) (node (lf 11745452199) (lf 9372062976718496792620) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237781) (lf 1035951066443415642) (lf 121510599237781) (lf 121510599237781)) (node (lf 140203773386943) (lf 909831586588475454) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12282159251) (lf 126453166162006) (lf 13556596768) (lf 12282159251)) (node (lf 1531963) (lf 126458870415456) (lf 1531963) (lf 1531963)) (node (lf 1144037465621381278) (lf 16442785800) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3457321) (lf 9127067656) (lf 3457321) (lf 3457321))) (node (node (lf 6375858207) (lf 1116978477548617756) (lf 107763280150566) (lf 6375858207)) (node (lf 106115557171377) (lf 9150485882748046737466) (lf 106115557171377) (lf 106115557171377)) (node (lf 61030076801067) (lf 1103489670912180246) (lf 61030076801067) (lf 61030076801067)) (node (lf 3440993) (lf 6493947545257412608012) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074183301) (lf 1105960) (lf 91269397528596) (lf 11074183301)) (node (lf 837765199746654346) (lf 126455380754476) (lf 8781623064364780814404) (lf 837765199746654346)) (node (lf 7181393995) (lf 9150593976835685220424) (lf 7181393995) (lf 7181393995)) (node (lf 7986798679) (lf 1130514568285077542) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695903) (lf 100064886997046) (lf 828753601236353050) (lf 1695903)) (node (lf 12953460911) (lf 12482953274) (lf 12953460911) (lf 12953460911)) (node (lf 1777753) (lf 9150612004428334268512) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 13556949066) (lf 3514795) (lf 3514795))) (node (node (lf 118759605059720) (lf 1117015861950873696) (lf 7453250307880231714852) (lf 118759605059720)) (node (lf 12953559227) (lf 837769592289312822) (lf 12953559227) (lf 12953559227)) (node (lf 7181475939) (lf 1130500272888872972) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 6494019600652427411464) (lf 3408183) (lf 3408183))) (node (node (lf 2885984291) (lf 1144000075715657756) (lf 909828291207708714) (lf 2885984291)) (node (lf 13624713411) (lf 8486511182484352008250) (lf 13624713411) (lf 13624713411)) (node (lf 15906676909) (lf 134702523695130) (lf 15906676909) (lf 15906676909)) (node (lf 3441003) (lf 9395503116) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9740205138888510980100) (lf 9329000488) (lf 7453178242589612261398) (lf 9740205138888510980100)) (node (lf 103915728511147) (lf 8412580083304722071596) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989319) (lf 1144030862041071700) (lf 6375989319) (lf 6375989319)) (node (lf 1121531563521802424) (lf 16443064362) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1812111379) (lf 1035933476472012864) (lf 111061009776666) (lf 1812111379)) (node (lf 1499191) (lf 139650862661696) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 137999045009434) (lf 15101272265) (lf 15101272265)) (node (lf 3260687) (lf 630578716770140168) (lf 3260687) (lf 3260687))) (node (node (lf 837756402579759242) (lf 1008892084880736284) (lf 7453340379872779288612) (lf 837756402579759242)) (node (lf 96111964126363120197550110) (lf 9150539923744552026166) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789605) (lf 134700106776596) (lf 15369789605) (lf 15369789605)) (node (lf 3506497) (lf 999900281473581064) (lf 3506497) (lf 3506497))) (node (node (lf 55528088969251) (lf 868392) (lf 7969876242132420296752) (lf 55528088969251)) (node (lf 125908377182403) (lf 954868680159297600) (lf 125908377182403) (lf 125908377182403)) (node (lf 1144045712428351662) (lf 137999715434528) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3424633) (lf 96766418878476) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 82473304375316) (lf 1335429)) (node (lf 88859811120685952419553286) (lf 1035944469373550632) (lf 999907981276201030) (lf 88859811120685952419553286)) (node (lf 98531217821735768159698950) (lf 1026926275271098432) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007267) (lf 1130496975964553252) (lf 2007267) (lf 2007267))) (node (node (lf 95117487743109) (lf 13422878792) (lf 7453340372176197894166) (lf 95117487743109)) (node (lf 4228259887) (lf 1035922479141044268) (lf 4228259887) (lf 4228259887)) (node (lf 116562394103954) (lf 123152416637014) (lf 116562394103954) (lf 116562394103954)) (node (lf 2089087) (lf 134703463465030) (lf 2089087) (lf 2089087))) (node (node (lf 10537312389) (lf 1008922873824018516) (lf 108863999754272) (lf 10537312389)) (node (lf 105015642742935) (lf 15301640278) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690001999) (lf 1103478674856214536) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244321) (lf 693629111553441800) (lf 3244321) (lf 3244321))) (node (node (lf 8117414155484147122316) (lf 9150404801462079504412) (lf 7305703377987562766374) (lf 8117414155484147122316)) (node (lf 9371810785588751548574) (lf 7379562422871689527354) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 2040039) (lf 1130525562193559572) (lf 2040039) (lf 2040039)) (node (lf 3359063) (lf 828743704692031500) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630585349) (lf 900805696709787676) (lf 882786895388737556) (lf 4630585349)) (node (lf 58827026571307) (lf 1144040757645852712) (lf 111063425695806) (lf 58827026571307)) (node (lf 14564270279) (lf 1026930672914841672) (lf 14564270279) (lf 14564270279)) (node (lf 958549) (lf 1130525563267301412) (lf 958549) (lf 958549))) (node (node (lf 1187979) (lf 1106026) (lf 909811792090497050) (lf 1187979)) (node (lf 16040452263) (lf 116560447045686) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406036) (lf 1035953265466703962) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1148555359906676926) (lf 1130525565012131902) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12416376981) (lf 139647037456470) (lf 999917870841004064) (lf 12416376981)) (node (lf 32439015923739) (lf 126459138850916) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690018337) (lf 1130525561388253192) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244331) (lf 828752500516749320) (lf 3244331) (lf 3244331))) (node (node (lf 12819095703) (lf 85769021243420) (lf 111061815083046) (lf 12819095703)) (node (lf 106115624272048) (lf 9150539925943575281722) (lf 106115624272048) (lf 106115624272048)) (node (lf 109412288176133265261609002) (lf 16442900502) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391845) (lf 7305604284502109274124) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1105927) (lf 102263909990440) (lf 7453277320681902964756) (lf 1105927)) (node (lf 26941055131685) (lf 7822239236948668891180) (lf 118760544075846) (lf 26941055131685)) (node (lf 13826089098) (lf 9150611991234194735176) (lf 13826089098) (lf 13826089098)) (node (lf 16712130791) (lf 1130522264866586662) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 1144014369970962486) (lf 828755800259641370) (lf 1140957193)) (node (lf 12953460881) (lf 126456320278586) (lf 12953460881) (lf 12953460881)) (node (lf 53332287348809) (lf 1144037459111002208) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211529) (lf 999910175803162698) (lf 3211529) (lf 3211529))) (node (node (lf 50029725442067) (lf 1035953267949748324) (lf 828759099465662500) (lf 50029725442067)) (node (lf 12953559197) (lf 9371783759039157452854) (lf 12953559197) (lf 12953559197)) (node (lf 15504023779) (lf 1130512367516958732) (lf 15504023779) (lf 15504023779)) (node (lf 3391803) (lf 93467615510536) (lf 3391803) (lf 3391803))) (node (node (lf 6644129827) (lf 94564040146984) (lf 107763548586026) (lf 6644129827)) (node (lf 14161600707) (lf 1026922976736215098) (lf 14161600707) (lf 14161600707)) (node (lf 69826438324303) (lf 1130511268944838682) (lf 69826438324303) (lf 69826438324303)) (node (lf 3285391) (lf 7231862344203410636812) (lf 3285391) (lf 3285391)))) (node (node (node (lf 900799099506311300) (lf 11543830572) (lf 10066591766) (lf 900799099506311300)) (node (lf 103915460059277) (lf 900814489514475564) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198023) (lf 1117009263874228308) (lf 13893198023) (lf 13893198023)) (node (lf 1007707) (lf 1130525563669954602) (lf 1007707) (lf 1007707))) (node (node (lf 5570256915) (lf 1144019867529101376) (lf 792723697592205344) (lf 5570256915)) (node (lf 34638307581975) (lf 123158724870216) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905995) (lf 138002266234954) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195157) (lf 7453115184498247565320) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236565) (lf 7822194192156302082076) (lf 7453376408669798318116) (lf 18143888236565)) (node (lf 106115691405495) (lf 1035927976699150390) (lf 106115691405495) (lf 106115691405495)) (node (lf 9003074083391570215076) (lf 1130494775867523092) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3162439) (lf 7969849198544423469064) (lf 3162439) (lf 3162439))) (node (node (lf 125905692565637) (lf 100061598367784) (lf 111062486171696) (lf 125905692565637)) (node (lf 954873085387358340) (lf 105559156768832) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1941681) (lf 16443179040) (lf 1941681) (lf 1941681)) (node (lf 3539321) (lf 12349177868) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 107761535320076) (lf 155653)) (node (lf 125355869642884) (lf 102261695397928) (lf 909831590682116158) (lf 125355869642884)) (node (lf 1630279) (lf 1008911876090445888) (lf 1630279) (lf 1630279)) (node (lf 974947) (lf 108859503460384) (lf 974947) (lf 974947))) (node (node (lf 614411) (lf 94567328858156) (lf 7453232285785140805654) (lf 614411)) (node (lf 103915460010125) (lf 954857685043019820) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 1026937270387376212) (lf 16040845519) (lf 16040845519)) (node (lf 208915397509228) (lf 1103490772168654896) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10403111059) (lf 1008916276754251848) (lf 882796790993436704) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 139651399532616) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765696389844703002650) (lf 1130484879457419272) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227927) (lf 6124985639985762959368) (lf 3227927) (lf 3227927))) (node (node (lf 86322065875085) (lf 109961632350236) (lf 7969903257133114802212) (lf 86322065875085)) (node (lf 140200686117039) (lf 1116992771199811638) (lf 140200686117039) (lf 140200686117039)) (node (lf 13208400242012121219110) (lf 134702523645972) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457353) (lf 8191246156226359771144) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1204363) (lf 102263909990407) (lf 7010456383720266088468) (lf 1204363)) (node (lf 1035927981531652230) (lf 123151745466408) (lf 1071967774337515594) (lf 1035927981531652230)) (node (lf 1035941177416278150) (lf 9372062987713613070400) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023635) (lf 138001058660388) (lf 2023635) (lf 2023635))) (node (node (lf 774698310208405636) (lf 1106010) (lf 7969903249436533407766) (lf 774698310208405636)) (node (lf 4228243495) (lf 1008900881645305900) (lf 4228243495) (lf 4228243495)) (node (lf 12544308434414017740820) (lf 1117018059967332438) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14093884496544902529118) (lf 2007224) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 47832446984211) (lf 9060434006) (lf 12751192096) (lf 47832446984211)) (node (lf 9076653869361651826838) (lf 15033172058) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451359) (lf 1103489669972656136) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162407) (lf 738665108095631368) (lf 3162407) (lf 3162407))) (node (node (lf 4228128799) (lf 864776896402423836) (lf 909828290939273254) (lf 4228128799)) (node (lf 35738356162593) (lf 9150449853951027707962) (lf 35738356162593) (lf 35738356162593)) (node (lf 16711983305) (lf 1130493676490096662) (lf 16711983305) (lf 16711983305)) (node (lf 3440987) (lf 7969660049559096819724) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9463472261) (lf 1026906486276390940) (lf 6125057704176870785044) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 105564659515436) (lf 8781623061066245931070) (lf 90068884478223274941366282)) (node (lf 14564270217) (lf 1008916274136957000) (lf 14564270217) (lf 14564270217)) (node (lf 8523817079) (lf 134702523793446) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302667) (lf 16644137080) (lf 6493992588950267789338) (lf 1302667)) (node (lf 26941055115281) (lf 126456051843126) (lf 26941055115281) (lf 26941055115281)) (node (lf 52232775720983) (lf 1117019159478976602) (lf 52232775720983) (lf 52232775720983)) (node (lf 3219847) (lf 1103500669115629636) (lf 3219847) (lf 3219847))) (node (node (lf 12416360585) (lf 9329000538) (lf 91270471270436) (lf 12416360585)) (node (lf 105015911276699) (lf 136354877866086) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025212121) (lf 1130488178260787212) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522861) (lf 7010510420318724866056) (lf 3522861) (lf 3522861))) (node (node (lf 53330676293661) (lf 9371954881531346681884) (lf 828759099868315690) (lf 53330676293661)) (node (lf 5033746499) (lf 1116994970223034426) (lf 5033746499) (lf 5033746499)) (node (lf 893035) (lf 1130534358420930582) (lf 893035) (lf 893035)) (node (lf 3359079) (lf 747674506507845644) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1122439) (lf 9060401192) (lf 8191237155624174780436) (lf 1122439)) (node (lf 26941055082509) (lf 837764094731173932) (lf 118760812511306) (lf 26941055082509)) (node (lf 182526178574404) (lf 1144024264971468872) (lf 182526178574404) (lf 182526178574404)) (node (lf 2039929) (lf 138001058709546) (lf 2039929) (lf 2039929))) (node (node (lf 3288604689) (lf 1026922978950807610) (lf 7453277323980437848090) (lf 3288604689)) (node (lf 3691405331) (lf 12885606464) (lf 3691405331) (lf 3691405331)) (node (lf 66526426865737) (lf 9372063007504822370404) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195149) (lf 16443490398) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897477251082) (lf 1117019160485757030) (lf 855785095276511268) (lf 85232590957989897477251082)) (node (lf 35738356244527) (lf 9150449851752004452406) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876069) (lf 16845471756) (lf 1876069) (lf 1876069)) (node (lf 3244351) (lf 96766150443016) (lf 3244351) (lf 3244351))) (node (node (lf 11476983971) (lf 13422362664) (lf 891813893100847152) (lf 11476983971)) (node (lf 1613893) (lf 9372062984415078187066) (lf 1613893) (lf 1613893)) (node (lf 13503584176538449985582) (lf 16442933274) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3391859) (lf 7453232280287582666764) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286739) (lf 3539325) (lf 111060070252556) (lf 286739)) (node (lf 30239724216359) (lf 1008916274136809512) (lf 1071961177267748926) (lf 30239724216359)) (node (lf 56630151028807) (lf 1116998268757950528) (lf 56630151028807) (lf 56630151028807)) (node (lf 1007699) (lf 2056224) (lf 1007699) (lf 1007699))) (node (node (lf 1663115) (lf 1116987274916986924) (lf 828755799991205910) (lf 1663115)) (node (lf 8707655931444491223180) (lf 94564040491052) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107603027) (lf 9372062998708729348180) (lf 6107603027) (lf 6107603027)) (node (lf 2007277) (lf 1103500667773452336) (lf 2007277) (lf 2007277))) (node (node (lf 7748434236364146507923) (lf 109960223342664) (lf 909820588183601184) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 125358553464916) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101304989) (lf 137997836353544) (lf 15101304989) (lf 15101304989)) (node (lf 3195163) (lf 81372987424776) (lf 3195163) (lf 3195163))) (node (node (lf 121506572230797) (lf 10469851164) (lf 8781623046772594769956) (lf 121506572230797)) (node (lf 140200551866551) (lf 1026920777712959542) (lf 140200551866551) (lf 140200551866551)) (node (lf 16040911047) (lf 1103489670777962516) (lf 16040911047) (lf 16040911047)) (node (lf 3490125) (lf 118756383326216) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597587) (lf 85771235426332) (lf 84672327663636) (lf 1597587)) (node (lf 26940786663433) (lf 139646433148968) (lf 999917876880851032) (lf 26940786663433)) (node (lf 40136939708425) (lf 8412670170690432434248) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056371) (lf 1103490771363348516) (lf 2056371) (lf 2056371))) (node (node (lf 385041) (lf 15301927012) (lf 738675003700281370) (lf 385041)) (node (lf 11879702695) (lf 9371972904725949218860) (lf 11879702695) (lf 11879702695)) (node (lf 121510330785989) (lf 136347495776342) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204310388959) (lf 1130511271360757822) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10256777044239291965446) (lf 125353386082390) (lf 13288128544) (lf 10256777044239291965446)) (node (lf 16711622839) (lf 16643981402) (lf 16711622839) (lf 16711622839)) (node (lf 139653010940110) (lf 909801899371872264) (lf 139653010940110) (lf 139653010940110)) (node (lf 3309863) (lf 101164196823048) (lf 3309863) (lf 3309863))) (node (node (lf 6375596059) (lf 954848888949997596) (lf 7305766428382346068006) (lf 6375596059)) (node (lf 106115691421881) (lf 900822186095870010) (lf 106115691421881) (lf 106115691421881)) (node (lf 61030211084331) (lf 134702523662358) (lf 61030211084331) (lf 61030211084331)) (node (lf 3318163) (lf 6051225687487578062860) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 1116978478823964700) (lf 7969732111551181389844) (lf 10000375941)) (node (lf 102815948431523) (lf 11543461932) (lf 122058944790596) (lf 102815948431523)) (node (lf 7181295691) (lf 8412724213885960978504) (lf 7181295691) (lf 7181295691)) (node (lf 8523800679) (lf 1130512369261789222) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433735) (lf 900819990092513334) (lf 90170288537626) (lf 1433735)) (node (lf 11215908654132681342992) (lf 105565599039546) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151174) (lf 1144050653250650202) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3285391) (lf 16845946950) (lf 3285391) (lf 3285391))) (node (node (lf 101165137297544) (lf 139647305891930) (lf 7010528450110397169700) (lf 101165137297544)) (node (lf 9224227824150619963546) (lf 139654620758136) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101313240) (lf 1130493675819008012) (lf 15101313240) (lf 15101313240)) (node (lf 3260721) (lf 7969741112153366380552) (lf 3260721) (lf 3260721))) (node (node (lf 10625756967207516225552) (lf 9371972895929856196636) (lf 855785095679164458) (lf 10625756967207516225552)) (node (lf 6644392003) (lf 102261695660090) (lf 6644392003) (lf 6644392003)) (node (lf 892973) (lf 1130494776270176282) (lf 892973) (lf 892973)) (node (lf 3539303) (lf 882782497342226444) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1122313) (lf 125353654517800) (lf 8191327227616722354196) (lf 1122313)) (node (lf 11068532857727317475340) (lf 864785692227010604) (lf 122060286967896) (lf 11068532857727317475340)) (node (lf 5302214727) (lf 1026937269984608340) (lf 5302214727) (lf 5302214727)) (node (lf 206716307144792) (lf 909820591069544490) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 96766755176584) (lf 1116994971498381370) (lf 7453340374375221149722) (lf 96766755176584)) (node (lf 12550824099) (lf 126456722931776) (lf 12550824099) (lf 12550824099)) (node (lf 15101272277) (lf 1144050653250650218) (lf 15101272277) (lf 15101272277)) (node (lf 3162383) (lf 1130534363252768862) (lf 3162383) (lf 3162383))) (node (node (lf 102815008776339) (lf 139647305891946) (lf 12349374500) (lf 102815008776339)) (node (lf 34638576148527) (lf 954863182601158710) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076771388835266596) (lf 1130485979774369812) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375425) (lf 909828288926007304) (lf 3375425) (lf 3375425))) (node (node (lf 15235113123) (lf 15033172008) (lf 7305766433879904206896) (lf 15235113123)) (node (lf 6778593349) (lf 8265042170506912530496) (lf 6778593349) (lf 6778593349)) (node (lf 17114718415) (lf 1130525562596212762) (lf 17114718415) (lf 17114718415)) (node (lf 3252619) (lf 7453250294686092181516) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 8191327223218675843084) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 116554273030184) (lf 909835988728627270) (lf 88858040197222780681601030)) (node (lf 56630687948871) (lf 1008911876761583680) (lf 56630687948871) (lf 56630687948871)) (node (lf 111830139851395718072385586) (lf 138004682096672) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3020005381) (lf 12483354682) (lf 909828289865531414) (lf 3020005381)) (node (lf 1433647) (lf 1144008871808516140) (lf 1433647) (lf 1433647)) (node (lf 6107586627) (lf 136347495645270) (lf 6107586627) (lf 6107586627)) (node (lf 1941693) (lf 134702926594110) (lf 1941693) (lf 1941693))) (node (node (lf 10537312403) (lf 116557292945492) (lf 909823886718533664) (lf 10537312403)) (node (lf 135802102669479) (lf 139652204838996) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690034775) (lf 747672313188892680) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522845) (lf 7453160220494521352200) (lf 3522845) (lf 3522845))) (node (node (lf 990878240020267148) (lf 8264961085922410414108) (lf 93469628776486) (lf 990878240020267148)) (node (lf 140200551833759) (lf 1116992771199942710) (lf 140200551833759) (lf 140200551833759)) (node (lf 9076870067985174806694) (lf 16442884116) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424597) (lf 6051198665889813790732) (lf 3424597) (lf 3424597)))) (node (node (node (lf 872488965) (lf 10470121500) (lf 765693303332274196) (lf 872488965)) (node (lf 1333091880732491784) (lf 139646433181736) (lf 7453376422963449479230) (lf 1333091880732491784)) (node (lf 12101460469257547055112) (lf 9371900862525073948744) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9224480056518695862450) (lf 16845668388) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647199) (lf 15436144742) (lf 855768595756744730) (lf 647199)) (node (lf 12819226795) (lf 102266795671606) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 123152416637018) (lf 119311307415701) (lf 119311307415701)) (node (lf 1148555360443678942) (lf 1130514569895690302) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12282224791) (lf 9329000534) (lf 999910174259494944) (lf 12282224791)) (node (lf 34638576115755) (lf 15033253984) (lf 34638576115755) (lf 34638576115755)) (node (lf 1144037465621381278) (lf 16845438984) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3522857) (lf 972852292208558088) (lf 3522857) (lf 3522857))) (node (node (lf 10671579287) (lf 1008892084881145884) (lf 108862791794726) (lf 10671579287)) (node (lf 869299194305118384) (lf 9371846811632964010042) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61030076604459) (lf 1130511268676403222) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490145) (lf 828747003226963980) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221666949) (lf 1138728) (lf 7453250299084138692628) (lf 13221666949)) (node (lf 837764100167843978) (lf 11543593004) (lf 8781650085962545086532) (lf 837764100167843978)) (node (lf 58829979639883) (lf 9371954905720602493000) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798647) (lf 16443031590) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695919) (lf 1008906381149601846) (lf 7231871359099246788634) (lf 1695919)) (node (lf 106114751766673) (lf 12482986042) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348821) (lf 9150621011627589025888) (lf 53332287348821) (lf 53332287348821)) (node (lf 3547567) (lf 16443326538) (lf 3547567) (lf 3547567))) (node (node (lf 118759605043336) (lf 1144037459715145824) (lf 93469494558756) (lf 118759605043336)) (node (lf 12685107373) (lf 8486340043499488362550) (lf 12685107373) (lf 12685107373)) (node (lf 7181492323) (lf 138001058463756) (lf 7181492323) (lf 7181492323)) (node (lf 3424567) (lf 828755799051681800) (lf 3424567) (lf 3424567))) (node (node (lf 3422855203) (lf 9372062967922403770396) (lf 12349423658) (lf 3422855203)) (node (lf 14161584323) (lf 1008908578226700346) (lf 14161584323) (lf 14161584323)) (node (lf 1957999) (lf 138001058578458) (lf 1957999) (lf 1957999)) (node (lf 3457387) (lf 972854491231813644) (lf 3457387) (lf 3457387)))) (node (node (node (lf 79791760605864921497911300) (lf 136348502523944) (lf 84672461881366) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 8486367059599694495788) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 1008922871206723668) (lf 7449731143) (lf 7449731143)) (node (lf 2056315) (lf 16845717546) (lf 2056315) (lf 2056315))) (node (node (lf 1812127763) (lf 105560230330375) (lf 8191327230915257237530) (lf 1812127763)) (node (lf 34638307680295) (lf 116561655005256) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711950553) (lf 137999716098084) (lf 16711950553) (lf 16711950553)) (node (lf 3293455) (lf 6051162634893771505672) (lf 3293455) (lf 3293455))) (node (node (lf 837755303000948874) (lf 1026906483658653724) (lf 7969849213937586257956) (lf 837755303000948874)) (node (lf 96114251527134608856825886) (lf 100061598629942) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15906676933) (lf 137998641659924) (lf 15906676933) (lf 15906676933)) (node (lf 3522881) (lf 1071957875511640072) (lf 3522881) (lf 3522881))) (node (node (lf 55528357437477) (lf 16643981352) (lf 7453376415266868084784) (lf 55528357437477)) (node (lf 125908377215173) (lf 8265096213702441074752) (lf 125908377215173) (lf 125908377215173)) (node (lf 1958125) (lf 137999849668640) (lf 1958125) (lf 1958125)) (node (lf 3449251) (lf 7969786150348663422988) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597573) (lf 85771235328007) (lf 6051225691885624573972) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 116555346772008) (lf 1071965575314260038) (lf 88859811120685952352403462)) (node (lf 113812943986883) (lf 9371972915721065496640) (lf 113812943986883) (lf 113812943986883)) (node (lf 2007251) (lf 1103478676735262756) (lf 2007251) (lf 2007251))) (node (node (lf 95118293082253) (lf 14228185172) (lf 107762206408726) (lf 95118293082253)) (node (lf 7449485359) (lf 94565114265644) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 1117015860944044118) (lf 1744981) (lf 1744981)) (node (lf 69826975227999) (lf 138001998348358) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14295474325) (lf 1008922874092453972) (lf 111063023042592) (lf 14295474325)) (node (lf 7010591510958326464662) (lf 15435874390) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701911) (lf 1130500272620437512) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277089) (lf 6272586614173472079880) (lf 3277089) (lf 3277089))) (node (node (lf 990895282651824268) (lf 9371765730346996776988) (lf 7453277330577507614758) (lf 990895282651824268)) (node (lf 9371810785588751483038) (lf 864793388808405050) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1892553) (lf 1130534358286712852) (lf 1892553) (lf 1892553)) (node (lf 3424599) (lf 7010429357724455305228) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409392645) (lf 954848892238331932) (lf 891794094777696276) (lf 1409392645)) (node (lf 32438613270563) (lf 136347495776296) (lf 7969903271426765963326) (lf 32438613270563)) (node (lf 119310502125705) (lf 1035937872303800392) (lf 119310502125705) (lf 119310502125705)) (node (lf 2040053) (lf 1130534359360454692) (lf 2040053) (lf 2040053))) (node (node (lf 1187975) (lf 868363) (lf 10335027226) (lf 1187975)) (node (lf 16040583343) (lf 12214517814) (lf 16040583343) (lf 16040583343)) (node (lf 9002984002601856041108) (lf 125351439925338) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9408965512754617893054) (lf 1130534361105285182) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14563860629) (lf 139647305891926) (lf 6272640672762163413028) (lf 14563860629)) (node (lf 11585104751532957909034) (lf 15301689444) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 193520556818520) (lf 1130534357481406472) (lf 193520556818520) (lf 193520556818520)) (node (lf 3260715) (lf 7305649318299359805448) (lf 3260715) (lf 3260715))) (node (node (lf 14966579351) (lf 1116978477548650524) (lf 8191264187117543702566) (lf 14966579351)) (node (lf 106115490054320) (lf 9371900854828492554298) (lf 106115490054320) (lf 106115490054320)) (node (lf 109412288167125515646877738) (lf 16845553686) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3424613) (lf 7453178237092054122508) (lf 3424613) (lf 3424613)))) (node (node (node (lf 73735) (lf 105562176487464) (lf 909828289731313684) (lf 73735)) (node (lf 26941055131661) (lf 9150404810258172526636) (lf 122059079008326) (lf 26941055131661)) (node (lf 13624688778) (lf 1035937872572366920) (lf 13624688778) (lf 13624688778)) (node (lf 16712130743) (lf 1130525563401519142) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731789) (lf 864793387331960843) (lf 7453250302382673575962) (lf 2214731789)) (node (lf 864788446912544912) (lf 12483117114) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769431) (lf 9372063005305799114848) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227913) (lf 1130525565817438282) (lf 3227913) (lf 3227913))) (node (node (lf 50031738724379) (lf 125353654567012) (lf 7231916400593078714404) (lf 50031738724379)) (node (lf 12684992669) (lf 864791189785149494) (lf 12684992669) (lf 12684992669)) (node (lf 15369789635) (lf 909804098395127820) (lf 15369789635) (lf 15369789635)) (node (lf 3440955) (lf 7969759126551875895304) (lf 3440955) (lf 3440955))) (node (node (lf 11208532131) (lf 1144008871808172072) (lf 108863060230186) (lf 11208532131)) (node (lf 15235342531) (lf 1035930175990972474) (lf 15235342531) (lf 15235342531)) (node (lf 69826438324271) (lf 1130512368456482842) (lf 69826438324271) (lf 69826438324271)) (node (lf 3309935) (lf 7305649320498383061004) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1138699) (lf 11543863340) (lf 999881586956828694) (lf 1138699)) (node (lf 103915728511141) (lf 8412616112101741101100) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972619) (lf 8412724220483030745172) (lf 14966972619) (lf 14966972619)) (node (lf 1007675) (lf 1103512761998884906) (lf 1007675) (lf 1007675))) (node (node (lf 10134659219) (lf 1144019866924613643) (lf 882795691481792544) (lf 10134659219)) (node (lf 65425170161703) (lf 125357748158536) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909905947) (lf 2056309) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227925) (lf 76974940848136) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236557) (lf 774704903854850076) (lf 108862657576996) (lf 18143888236557)) (node (lf 106115691405471) (lf 1116992771199778870) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892455) (lf 1103475377126588436) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 107761266884616) (lf 3211591) (lf 3211591))) (node (node (lf 94569074278532) (lf 1144014369366392872) (lf 7969903263730184568880) (lf 94569074278532)) (node (lf 1026930679425286276) (lf 1008911876090413120) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15973843120) (lf 16845832224) (lf 15973843120) (lf 15973843120)) (node (lf 3187075) (lf 972878683977744396) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 7453376395475658784780) (lf 286725)) (node (lf 1368103) (lf 1144016568389681192) (lf 12752191550) (lf 1368103)) (node (lf 47833655337027) (lf 1026926274868363328) (lf 47833655337027) (lf 47833655337027)) (node (lf 974931) (lf 138001997414432) (lf 974931) (lf 974931))) (node (node (lf 1155211) (lf 1008900883859898412) (lf 91269531746326) (lf 1155211)) (node (lf 130303739076749) (lf 8412670155297269645356) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978770998051014) (lf 9150611997831264501844) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056429) (lf 1130512369932877872) (lf 2056429) (lf 2056429))) (node (node (lf 12013723795) (lf 1026930675263766600) (lf 909818389160312864) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 14227783764) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765696389844702937114) (lf 1130485978969063432) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3277079) (lf 6493920521460625080328) (lf 3277079) (lf 3277079))) (node (node (lf 103914386186389) (lf 10469687324) (lf 118758262374436) (lf 103914386186389)) (node (lf 140200686117023) (lf 1144014369366687798) (lf 140200686117023) (lf 140200686117023)) (node (lf 13208400238163494748198) (lf 138001058529300) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490121) (lf 111059801817096) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1335435) (lf 105562176487435) (lf 7231817312605183361044) (lf 1335435)) (node (lf 8486322024707295297670) (lf 125351037157416) (lf 14497022040) (lf 8486322024707295297670)) (node (lf 1035941177349128326) (lf 954873077937373256) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023603) (lf 1130507971080994852) (lf 2023603) (lf 2023603))) (node (node (lf 774704907479523466) (lf 1138778) (lf 8781559988681230073878) (lf 774704907479523466)) (node (lf 7449468967) (lf 9150593961442522431532) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486509076) (lf 1144039658134208598) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 14093884496544902529086) (lf 1507451) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10256632915856606773254) (lf 9328869462) (lf 13153894432) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 15301640282) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658228184424664121374) (lf 1130511267736879112) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211559) (lf 747672307484590088) (lf 3211559) (lf 3211559))) (node (node (lf 6375612447) (lf 864776897476165660) (lf 12349390886) (lf 6375612447)) (node (lf 175926223028272) (lf 9371810782835944980538) (lf 175926223028272) (lf 175926223028272)) (node (lf 2040009) (lf 1130494776001740822) (lf 2040009) (lf 2040009)) (node (lf 3473755) (lf 5682272791614206427148) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10000343173) (lf 1035913685531148316) (lf 6493992585651732906004) (lf 10000343173)) (node (lf 90068884532267570048622602) (lf 109962706092076) (lf 108864805060676) (lf 90068884532267570048622602)) (node (lf 972888033719779464) (lf 1026930672914874440) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121147495) (lf 138001058676774) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433739) (lf 17046757502) (lf 828752501724708890) (lf 1433739)) (node (lf 35737416572945) (lf 12214681654) (lf 35737416572945) (lf 35737416572945)) (node (lf 48934106488855) (lf 1144040757645852762) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 1130525565414785092) (lf 3227907) (lf 3227907))) (node (node (lf 14563844233) (lf 136348502523994) (lf 7969741127546529169444) (lf 14563844233)) (node (lf 105015911211163) (lf 139653412798566) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709958095064) (lf 134699569905676) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178801) (lf 7305658325498614562824) (lf 3178801) (lf 3178801))) (node (node (lf 10625612834976808796176) (lf 8486529180390187106332) (lf 7305703380186586021930) (lf 10625612834976808796176)) (node (lf 5570617411) (lf 1144016568389910586) (lf 5570617411) (lf 5570617411)) (node (lf 7315742765) (lf 134700509429786) (lf 7315742765) (lf 7315742765)) (node (lf 3408231) (lf 765688905285763084) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1237127) (lf 9328869416) (lf 108861583835156) (lf 1237127)) (node (lf 59926672416781) (lf 8264979109117012951084) (lf 122059347443786) (lf 59926672416781)) (node (lf 1495254454881517580) (lf 9372062992111659581512) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1693419988264583256) (lf 1130507971483648042) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 9731940489) (lf 1035930178205564986) (lf 909828290133966874) (lf 9731940489)) (node (lf 12550856883) (lf 12885639232) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769417) (lf 1117019159479009382) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244301) (lf 16846143582) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897410068490) (lf 1144040758250029158) (lf 882806693040783396) (lf 85232590957989897410068490)) (node (lf 69823350956091) (lf 9371810780636921724982) (lf 69823350956091) (lf 69823350956091)) (node (lf 13134604257418382426180) (lf 1103500665357533196) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3277119) (lf 7969786148149640167432) (lf 3277119) (lf 3277119))) (node (node (lf 12013854883) (lf 14227767336) (lf 909828291610361904) (lf 12013854883)) (node (lf 4899512387) (lf 7822320312737077985344) (lf 4899512387) (lf 4899512387)) (node (lf 13503584176538181550126) (lf 16845586458) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3424627) (lf 91268860657676) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548883) (lf 3359103) (lf 8191264172823892541452) (lf 548883)) (node (lf 56628003282983) (lf 1026930672914726952) (lf 891820490707484740) (lf 56628003282983)) (node (lf 56630687899719) (lf 1144019866924826688) (lf 56630687899719) (lf 56630687899719)) (node (lf 811091) (lf 134704670638112) (lf 811091) (lf 811091))) (node (node (lf 1155085) (lf 1144008872681259052) (lf 7453250300183650320406) (lf 1155085)) (node (lf 8707709976289488486540) (lf 1008900880974135340) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704933443) (lf 125351037190230) (lf 5704933443) (lf 5704933443)) (node (lf 2007261) (lf 1130522265537675312) (lf 2007261) (lf 2007261))) (node (node (lf 1220629) (lf 1117002667811340360) (lf 972870983906312224) (lf 1220629)) (node (lf 105015777091735) (lf 126458065109076) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832803997) (lf 1103472077786349576) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 675614713043927048) (lf 3244315) (lf 3244315))) (node (node (lf 103914386137229) (lf 136349911810076) (lf 7231889380094826070054) (lf 103914386137229)) (node (lf 140200551866543) (lf 1035927976967716918) (lf 140200551866543) (lf 140200551866543)) (node (lf 16040911015) (lf 1130511268542185492) (lf 16040911015) (lf 16040911015)) (node (lf 3457359) (lf 122054918258696) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597603) (lf 774704906874748956) (lf 7969687075554907602964) (lf 1597603)) (node (lf 26940786647049) (lf 123151745499176) (lf 1071975470918910040) (lf 26940786647049)) (node (lf 48933166964745) (lf 8486457146985404858440) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859795) (lf 1130512369127571492) (lf 1859795) (lf 1859795))) (node (node (lf 647185) (lf 15301640203) (lf 747682203089240090) (lf 647185)) (node (lf 12819243183) (lf 1116987273641803820) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 139646433312854) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310388927) (lf 1130512370872401982) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 84023517546408279781031942) (lf 126452897726550) (lf 972886377069330464) (lf 84023517546408279781031942)) (node (lf 16711688377) (lf 17046683738) (lf 16711688377) (lf 16711688377)) (node (lf 123160269275294) (lf 909801899774525448) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326247) (lf 891787497707929608) (lf 3326247) (lf 3326247))) (node (node (lf 4228112407) (lf 9150539909450900865052) (lf 7453340380972290916390) (lf 4228112407)) (node (lf 106115691421873) (lf 8412616119798322495546) (lf 106115691421873) (lf 106115691421873)) (node (lf 59930564976683) (lf 138001058545686) (lf 59930564976683) (lf 59930564976683)) (node (lf 3375457) (lf 6125012663782550487052) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074117765) (lf 1144000076588236828) (lf 6494001592850987663380) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 123156845821996) (lf 130855037943876) (lf 6862972516324592599178)) (node (lf 6107521091) (lf 8486511190180933402696) (lf 6107521091) (lf 6107521091)) (node (lf 8523800663) (lf 909818392046288934) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695879) (lf 100064618528822) (lf 7969732114849716273178) (lf 1695879)) (node (lf 11215908654132681310224) (lf 109963645616186) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 103367511432038939215151126) (lf 8486529217773582450784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 1130525565549002822) (lf 3318163) (lf 3318163))) (node (node (lf 118757323341960) (lf 1035951068658057312) (lf 7231889378995314442276) (lf 118757323341960)) (node (lf 9224218816401005428890) (lf 7379535399074901999670) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101296856) (lf 1130494775330652172) (lf 15101296856) (lf 15101296856)) (node (lf 3309873) (lf 8191102041038283653128) (lf 3309873) (lf 3309873))) (node (node (lf 1335331) (lf 1035913683316555804) (lf 882806693443436586) (lf 1335331)) (node (lf 97322144410151951708749891) (lf 1116994970223067194) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1941733) (lf 1130496975293464602) (lf 1941733) (lf 1941733)) (node (lf 3359083) (lf 891789696731185164) (lf 3359083) (lf 3359083)))) (node (node (node (lf 40134926016521) (lf 126452897726504) (lf 693636808134836246) (lf 40134926016521)) (node (lf 11068532859376786243596) (lf 864785692495446060) (lf 130856380121176) (lf 11068532859376786243596)) (node (lf 6375989323) (lf 116555346788436) (lf 6375989323) (lf 6375989323)) (node (lf 16712130745) (lf 909820591472197674) (lf 16712130745) (lf 16712130745))) (node (node (lf 1204243) (lf 900825487650652224) (lf 107762474844186) (lf 1204243)) (node (lf 12550824083) (lf 12885770304) (lf 12550824083) (lf 12550824083)) (node (lf 14564368585) (lf 137997837049864) (lf 14564368585) (lf 14564368585)) (node (lf 3211535) (lf 5460866824533992112136) (lf 3211535) (lf 3211535))) (node (node (lf 6862900449933387776138) (lf 1144050653854679160) (lf 972878685588357156) (lf 6862900449933387776138)) (node (lf 34638576148511) (lf 8412670160794827784246) (lf 34638576148511) (lf 34638576148511)) (node (lf 13134604257418382180388) (lf 1103466581033435156) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3408193) (lf 12349145096) (lf 3408193) (lf 3408193))) (node (node (lf 8338730055520019054755) (lf 15301640232) (lf 7453340386469849055280) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 8412616123096857378880) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114718383) (lf 1130534358689366042) (lf 17114718383) (lf 17114718383)) (node (lf 3375481) (lf 7969759128750899150860) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 5682272796012252938260) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 1008922871206674472) (lf 13289062470) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 9150593972437638709312) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023669) (lf 1103473179177041956) (lf 2023669) (lf 2023669))) (node (node (lf 3020136461) (lf 12483387450) (lf 12349259798) (lf 3020136461)) (node (lf 3288719403) (lf 1008900880974168108) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 139646433181782) (lf 14295916739) (lf 14295916739)) (node (lf 1810621) (lf 138001461477438) (lf 1810621) (lf 1810621))) (node (node (lf 14295408787) (lf 116557561380948) (lf 11811553312) (lf 14295408787)) (node (lf 135802102669463) (lf 737366) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332690034767) (lf 1130494775062216712) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178785) (lf 82472499068936) (lf 3178785) (lf 3178785))) (node (node (lf 990895282651873428) (lf 8412535038512355262492) (lf 7969759143044550311974) (lf 990895282651873428)) (node (lf 7084410014100092207262) (lf 1144014369366818870) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1892581) (lf 16845537300) (lf 1892581) (lf 1892581)) (node (lf 3473749) (lf 6124985642184786214924) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1409359877) (lf 819740903416971292) (lf 101165002129428) (lf 1409359877)) (node (lf 1400875) (lf 1117015860944044072) (lf 108864402407486) (lf 1400875)) (node (lf 1477229061188648968) (lf 109957203279944) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 991349) (lf 1103500666968145956) (lf 991349) (lf 991349))) (node (node (lf 647215) (lf 15435874315) (lf 882790193923620890) (lf 647215)) (node (lf 16040452267) (lf 105565330604086) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 1117015860944044122) (lf 121510330671253) (lf 121510330671253)) (node (lf 1148555360443678910) (lf 16443228222) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 819742003734659206) (lf 136348502523990) (lf 1071967769371164704) (lf 819742003734659206)) (node (lf 34638576115739) (lf 136354475212896) (lf 34638576115739) (lf 34638576115739)) (node (lf 139652943691934) (lf 1103500665089097736) (lf 139652943691934) (lf 139652943691934)) (node (lf 3162411) (lf 6272631650169745866760) (lf 3162411) (lf 3162411))) (node (node (lf 12819095707) (lf 1026906483659063324) (lf 7969885243834116915238) (lf 12819095707)) (node (lf 106115624304824) (lf 8412670162993851039802) (lf 106115624304824) (lf 106115624304824)) (node (lf 58830516477995) (lf 1130512368188047382) (lf 58830516477995) (lf 58830516477995)) (node (lf 3514795) (lf 7010456379322219577356) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 100064618266664) (lf 93468420816916) (lf 13221798021)) (node (lf 837765199679471754) (lf 136350985551916) (lf 111063962566726) (lf 837765199679471754)) (node (lf 58829979607107) (lf 8486529204579442917448) (lf 58829979607107) (lf 58829979607107)) (node (lf 7986667575) (lf 16845684774) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842271574581133446) (lf 1026920779927552054) (lf 7453232287984164061210) (lf 7600842271574581133446)) (node (lf 12953460909) (lf 123157785346106) (lf 12953460909) (lf 12953460909)) (node (lf 48934106603593) (lf 9371981940512506298464) (lf 48934106603593) (lf 48934106603593)) (node (lf 3383707) (lf 16845979722) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 1144037459983581280) (lf 7969759141945038684196) (lf 1269787)) (node (lf 12685107357) (lf 837769593363054646) (lf 12685107357) (lf 12685107357)) (node (lf 6913024067) (lf 1130507969470382092) (lf 6913024067) (lf 6913024067)) (node (lf 3522871) (lf 7010528434717234380808) (lf 3522871) (lf 3522871))) (node (node (lf 2886000675) (lf 954857684640038952) (lf 999900283755282474) (lf 2886000675)) (node (lf 15235326147) (lf 9150593969139103825978) (lf 15235326147) (lf 15235326147)) (node (lf 69826438324327) (lf 1130507970409906202) (lf 69826438324327) (lf 69826438324327)) (node (lf 3211631) (lf 6272631652368769122316) (lf 3211631) (lf 3211631)))) (node (node (node (lf 9740205152083120300038) (lf 136348770959400) (lf 891795194289324054) (lf 9740205152083120300038)) (node (lf 103915460059301) (lf 864785693569187884) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 1026937269984641108) (lf 7449862223) (lf 7449862223)) (node (lf 1040507) (lf 1103500667370799146) (lf 1040507) (lf 1040507))) (node (node (lf 3422740499) (lf 105562176831552) (lf 747687700647411744) (lf 3422740499)) (node (lf 34638307680279) (lf 13422477384) (lf 34638307680279) (lf 34638307680279)) (node (lf 16711885001) (lf 138000118751274) (lf 16711885001) (lf 16711885001)) (node (lf 3326223) (lf 6272523563778688778248) (lf 3326223) (lf 3326223))) (node (node (lf 837756402512576650) (lf 1116978477548240924) (lf 7453367401470543560740) (lf 837756402512576650)) (node (lf 96114251527134608588390430) (lf 1008906378532274230) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15906676901) (lf 1103472078591655956) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 7453340364479616499720) (lf 3547567) (lf 3547567))) (node (node (lf 88255274378863047984037892) (lf 17046683688) (lf 108863462883376) (lf 88255274378863047984037892)) (node (lf 125908377182341) (lf 954868681233039424) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040960177) (lf 138000118136864) (lf 16040960177) (lf 16040960177)) (node (lf 3473785) (lf 891813890684928012) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1204359) (lf 85770966892555) (lf 6125012668180596998164) (lf 1204359)) (node (lf 819750800901554310) (lf 1117009263874179112) (lf 13557497930) (lf 819750800901554310)) (node (lf 927851487757353094) (lf 1035933474525855808) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2007219) (lf 1130500274499485732) (lf 2007219) (lf 2007219))) (node (node (lf 95118293049477) (lf 14228217940) (lf 108861718052886) (lf 95118293049477)) (node (lf 3154468903) (lf 1116987273641672748) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 1144037459110920278) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826975227967) (lf 111063023394890) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 14295408773) (lf 1026937272333533268) (lf 1507360) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 868438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690001951) (lf 134702523547656) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293473) (lf 7231817306008113594376) (lf 3293473) (lf 3293473))) (node (node (lf 1302559) (lf 837755298638151708) (lf 96768163708966) (lf 1302559)) (node (lf 9371810785588483047582) (lf 864793389076840506) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16711999689) (lf 1130488178931875862) (lf 16711999689) (lf 16711999689)) (node (lf 3490135) (lf 7305577262904345001996) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483134469) (lf 85771235803164) (lf 909808493555613716) (lf 2483134469)) (node (lf 58827831877675) (lf 139646433312808) (lf 118760007204926) (lf 58827831877675)) (node (lf 13490512009) (lf 109958277021768) (lf 13490512009) (lf 13490512009)) (node (lf 2007269) (lf 1130496976098770982) (lf 2007269) (lf 2007269))) (node (node (lf 1302673) (lf 1138794) (lf 972862187813208090) (lf 1302673)) (node (lf 1450033) (lf 12214550582) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 1117018059967332442) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162371) (lf 13154295876) (lf 3162371) (lf 3162371))) (node (node (lf 12416376969) (lf 123154631229530) (lf 828753601907441700) (lf 12416376969)) (node (lf 11585104751532957909018) (lf 136354743648356) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401457315872) (lf 1130484879725854732) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309867) (lf 90169080578056) (lf 3309867) (lf 3309867))) (node (node (lf 14966841503) (lf 1144000075715526684) (lf 118758396592166) (lf 14966841503)) (node (lf 1597507) (lf 102260621885498) (lf 1597507) (lf 1597507)) (node (lf 109412288176132714901618730) (lf 1103500666028621846) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3457381) (lf 84671790792716) (lf 3457381) (lf 3457381)))) (node (node (node (lf 188423) (lf 109960223064104) (lf 12349243412) (lf 188423)) (node (lf 59926672416811) (lf 9371765739143089799212) (lf 130855172161606) (lf 59926672416811)) (node (lf 113263322349706) (lf 9150620998433449492552) (lf 113263322349706) (lf 113263322349706)) (node (lf 17114783975) (lf 1130534359494672422) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288473613) (lf 900822189115768890) (lf 93468823470106) (lf 3288473613)) (node (lf 1466419) (lf 136351925076026) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 9371981942711529554020) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260681) (lf 1130534361910591562) (lf 3260681) (lf 3260681))) (node (node (lf 50031738707987) (lf 1117018060974129252) (lf 7305703376888051138596) (lf 50031738707987)) (node (lf 864795044787617948) (lf 864791190053584950) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15369789603) (lf 909804098797781004) (lf 15369789603) (lf 15369789603)) (node (lf 3473723) (lf 828759097586614280) (lf 3473723) (lf 3473723))) (node (node (lf 11476967587) (lf 12214255656) (lf 8781541985277836836906) (lf 11476967587)) (node (lf 14161633475) (lf 9371981919621785370682) (lf 14161633475) (lf 14161633475)) (node (lf 69826438291535) (lf 909811794976522266) (lf 69826438291535) (lf 69826438291535)) (node (lf 3342703) (lf 7453223273088327909388) (lf 3342703) (lf 3342703)))) (node (node (node (lf 106507) (lf 819749699509993516) (lf 6272631657866327261206) (lf 106507)) (node (lf 97318390243469) (lf 900814490588217388) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 9150593983432754987092) (lf 16040714443) (lf 16040714443)) (node (lf 2089211) (lf 1130534359763107882) (lf 2089211) (lf 2089211))) (node (node (lf 10403094675) (lf 954873081225707592) (lf 909817289648668704) (lf 10403094675)) (node (lf 65425170161687) (lf 126457259802696) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232909840411) (lf 134704670924888) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293461) (lf 5682263782215928414216) (lf 3293461) (lf 3293461))) (node (node (lf 15944730714125) (lf 8412490002516081475612) (lf 7969885242734605287460) (lf 15944730714125)) (node (lf 140200686117051) (lf 1144014369366655030) (lf 140200686117051) (lf 140200686117051)) (node (lf 61029808365639) (lf 1130496974890811412) (lf 61029808365639) (lf 61029808365639)) (node (lf 3227975) (lf 7453376393276635529224) (lf 3227975) (lf 3227975))) (node (node (lf 125355869642914) (lf 900822184887795752) (lf 118759067680816) (lf 125355869642914)) (node (lf 8412670170696942895236) (lf 105560230510656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 974965) (lf 134702925594656) (lf 974965) (lf 974965)) (node (lf 3219847) (lf 7453340366678639755276) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 108861046964236) (lf 548869)) (node (lf 30239321546787) (lf 1116998268757737512) (lf 972881985465417790) (lf 30239321546787)) (node (lf 56629748359235) (lf 1035933474257322048) (lf 56629748359235) (lf 56629748359235)) (node (lf 974899) (lf 138002265882656) (lf 974899) (lf 974899))) (node (node (lf 1269899) (lf 1035922481624170540) (lf 7969741119849947774998) (lf 1269899)) (node (lf 6936768500368374268044) (lf 954857686116761644) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 9150621005030519259220) (lf 1728595) (lf 1728595)) (node (lf 2056413) (lf 1130514568956166192) (lf 2056413) (lf 2056413))) (node (node (lf 12013756563) (lf 1026930675532202056) (lf 11140382752) (lf 12013756563)) (node (lf 11437512784544503480342) (lf 14227816532) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12765696388194831515674) (lf 1130488177992351752) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293463) (lf 7305577260705321746440) (lf 3293463) (lf 3293463))) (node (node (lf 121506572230805) (lf 10469720092) (lf 122056797306916) (lf 121506572230805)) (node (lf 105015911309487) (lf 9150593966940080570422) (lf 105015911309487) (lf 105015911309487)) (node (lf 13208400242012120989734) (lf 1103486372243030036) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3195211) (lf 8191264170624869285896) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597579) (lf 126452897726475) (lf 7305604288900155785236) (lf 1597579)) (node (lf 26940786663461) (lf 7114244136) (lf 14899675230) (lf 26940786663461)) (node (lf 1646665) (lf 954873078205808712) (lf 1646665) (lf 1646665)) (node (lf 2056419) (lf 1103489671851704356) (lf 2056419) (lf 2056419))) (node (node (lf 774704907278172292) (lf 15033491552) (lf 118757322850326) (lf 774704907278172292)) (node (lf 7449600047) (lf 1026915280154820652) (lf 7449600047) (lf 7449600047)) (node (lf 119311307530437) (lf 1117019159478976598) (lf 119311307530437) (lf 119311307530437)) (node (lf 14093884496544902398014) (lf 2056376) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10256777031044682629126) (lf 123154362794070) (lf 972885277557686304) (lf 10256777031044682629126)) (node (lf 12953526455) (lf 15435874394) (lf 12953526455) (lf 12953526455)) (node (lf 140202833862863) (lf 1103490769484300296) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227943) (lf 765686706262507528) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 9150449837458353291292) (lf 972878685722574886) (lf 2080595991)) (node (lf 175926223028256) (lf 7822320309438543102010) (lf 175926223028256) (lf 175926223028256)) (node (lf 136354878750920) (lf 1130496975025029142) (lf 136354878750920) (lf 136354878750920)) (node (lf 3490139) (lf 7453160222693544607756) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074084997) (lf 85771235967004) (lf 7453223277486374420500) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 116559775957036) (lf 111063828348996) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 109958277054536) (lf 1663051) (lf 1663051)) (node (lf 8121147479) (lf 1130507971215212582) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695883) (lf 837769595577647158) (lf 7231862351899992031258) (lf 1695883)) (node (lf 91880723694654925561987088) (lf 136351656640566) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 47834326425623) (lf 136347495776346) (lf 47834326425623) (lf 47834326425623)) (node (lf 3252619) (lf 1130514570432561222) (lf 3252619) (lf 3252619))) (node (node (lf 14564139157) (lf 136348770959450) (lf 6494019616045590200356) (lf 14564139157)) (node (lf 9224227824150620029098) (lf 16643981418) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709958095064) (lf 137998104789004) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211569) (lf 7453232278088559411208) (lf 3211569) (lf 3211569))) (node (node (lf 10625756950164884652048) (lf 1026906484061798428) (lf 7453277332776530870314) (lf 10625756950164884652048)) (node (lf 6644359235) (lf 1008908577555562554) (lf 6644359235) (lf 6644359235)) (node (lf 893029) (lf 137999044313114) (lf 893029) (lf 893029)) (node (lf 3424615) (lf 101164465258508) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1368199) (lf 123154362794024) (lf 111060607123476) (lf 1368199)) (node (lf 59926403915789) (lf 8486340038001930223660) (lf 130855440597066) (lf 59926403915789)) (node (lf 182526178525196) (lf 116554273046612) (lf 182526178525196) (lf 182526178525196)) (node (lf 206716307161204) (lf 1130511270018580522) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 11879456909) (lf 102261695397895) (lf 12349292570) (lf 11879456909)) (node (lf 12282388643) (lf 123158187999296) (lf 12282388643) (lf 12282388643)) (node (lf 123709622493385) (lf 1144040757645885542) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260685) (lf 16443621486) (lf 3260685) (lf 3260685))) (node (node (lf 102815008792731) (lf 1144040757645852683) (lf 891813892295540772) (lf 102815008792731)) (node (lf 35738356211759) (lf 8412616117599299239990) (lf 35738356211759) (lf 35738356211759)) (node (lf 13134604257418382426148) (lf 1130525561656688652) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3309887) (lf 882806691161735176) (lf 3309887) (lf 3309887))) (node (node (lf 15235080355) (lf 704552) (lf 12349472816) (lf 15235080355)) (node (lf 5704818755) (lf 900825484362317888) (lf 5704818755) (lf 5704818755)) (node (lf 17114718439) (lf 1103500666297057306) (lf 17114718439) (lf 17114718439)) (node (lf 3473779) (lf 828755799320117260) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 548899) (lf 3383707) (lf 122055186694156) (lf 548899)) (node (lf 56628540153895) (lf 1117002666804314152) (lf 13154844740) (lf 56628540153895)) (node (lf 56630151012419) (lf 8412724209487914467392) (lf 56630151012419) (lf 56630151012419)) (node (lf 811059) (lf 138003205521440) (lf 811059) (lf 811059))) (node (node (lf 24740957921293) (lf 12214919222) (lf 7453277321781414592534) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 1026915279752052780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107619411) (lf 126450683035734) (lf 6107619411) (lf 6107619411)) (node (lf 2007229) (lf 1130525564072607792) (lf 2007229) (lf 2007229))) (node (node (lf 1243008891726479364) (lf 1117002668079775816) (lf 101166881308704) (lf 1243008891726479364)) (node (lf 135802505339063) (lf 14227947604) (lf 135802505339063) (lf 135802505339063)) (node (lf 123160135106716) (lf 1130493675550572552) (lf 123160135106716) (lf 123160135106716)) (node (lf 3277083) (lf 6272568599774962565128) (lf 3277083) (lf 3277083))) (node (node (lf 121506572181645) (lf 139648446742556) (lf 7305676356389798494246) (lf 121506572181645)) (node (lf 140200551866527) (lf 9150620988537844842550) (lf 140200551866527) (lf 140200551866527)) (node (lf 15503777959) (lf 1130512368053829652) (lf 15503777959) (lf 15503777959)) (node (lf 3375445) (lf 130851011411976) (lf 3375445) (lf 3375445)))) (node (node (node (lf 7158066364012550996100) (lf 774704907143184412) (lf 738671705165398036) (lf 7158066364012550996100)) (node (lf 1333091880732508196) (lf 7114276904) (lf 1071978769453793374) (lf 1333091880732508196)) (node (lf 48933166948361) (lf 954873079279550536) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859763) (lf 1130514568150859812) (lf 1859763) (lf 1859763))) (node (node (lf 385035) (lf 15301959780) (lf 765696601867157530) (lf 385035)) (node (lf 16040468655) (lf 1144008871808679980) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237829) (lf 1144050653250650198) (lf 121510599237829) (lf 121510599237829)) (node (lf 140204310257855) (lf 909831586185822270) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10671546515) (lf 126450683002891) (lf 999907975236206624) (lf 10671546515)) (node (lf 136352328261814) (lf 125359358771296) (lf 136352328261814) (lf 136352328261814)) (node (lf 139653010940062) (lf 1130514566271811592) (lf 139653010940062) (lf 139653010940062)) (node (lf 3424553) (lf 909801896485847048) (lf 3424553) (lf 3424553))) (node (node (lf 6375596055) (lf 85767947468828) (lf 7969849215037097885734) (lf 6375596055)) (node (lf 106115691389105) (lf 8486403096093294919738) (lf 106115691389105) (lf 106115691389105)) (node (lf 61030076801099) (lf 1130507970141470742) (lf 61030076801099) (lf 61030076801099)) (node (lf 3408225) (lf 6272586616372495335436) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221601413) (lf 94567328481320) (lf 7453232284685629177876) (lf 13221601413)) (node (lf 783720904639398026) (lf 125355869110316) (lf 8191327254005001420868) (lf 783720904639398026)) (node (lf 7181262915) (lf 1008916274808094792) (lf 7181262915) (lf 7181262915)) (node (lf 8523800631) (lf 909818392448942118) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433759) (lf 100064886964278) (lf 6272640667264605274138) (lf 1433759)) (node (lf 11879702701) (lf 116560715481146) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215052822) (lf 1026943867457142880) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3449251) (lf 1130534361642156102) (lf 3449251) (lf 3449251))) (node (node (lf 118759605059732) (lf 123154631311456) (lf 7305676355290286866468) (lf 118759605059732)) (node (lf 9224227823600260169882) (lf 837769592020877366) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6913040483) (lf 1130496974353940492) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 8781397851398063046664) (lf 3359031) (lf 3359031))) (node (node (lf 2617548835) (lf 1116978477548781596) (lf 891813892698193962) (lf 2617548835)) (node (lf 13356277955) (lf 1144016568389943354) (lf 13356277955) (lf 13356277955)) (node (lf 1941677) (lf 1130500273828397082) (lf 1941677) (lf 1941677)) (node (lf 3391851) (lf 909804095509102604) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9740061023700435124228) (lf 126450682626059) (lf 828747003898052630) (lf 9740061023700435124228)) (node (lf 97318390292645) (lf 8265006130714777223212) (lf 130856782774366) (lf 97318390292645)) (node (lf 7449731147) (lf 1117009263874195540) (lf 7449731147) (lf 7449731147)) (node (lf 16711884985) (lf 1130514568553513002) (lf 16711884985) (lf 16711884985))) (node (node (lf 1543675923) (lf 105562176667712) (lf 108861986488346) (lf 1543675923)) (node (lf 837769598262853778) (lf 136352327729216) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711885013) (lf 137998105485324) (lf 16711885013) (lf 16711885013)) (node (lf 3244303) (lf 5682227753418909384712) (lf 3244303) (lf 3244303))) (node (node (lf 711654513434574986) (lf 10469310492) (lf 1071957877390688292) (lf 711654513434574986)) (node (lf 69823216705591) (lf 8486457137089800208438) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789637) (lf 1130488178797658132) (lf 15369789637) (lf 15369789637)) (node (lf 3440961) (lf 972878683709308936) (lf 3440961) (lf 3440961))) (node (node (lf 1351717) (lf 15435874344) (lf 107763951239216) (lf 1351717)) (node (lf 6778691653) (lf 9150485886046581620800) (lf 6778691653) (lf 6778691653)) (node (lf 140203773452495) (lf 134701180551200) (lf 140203773452495) (lf 140203773452495)) (node (lf 3408249) (lf 7453277316283856453644) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 7453160227091591118868) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 1026937269984591912) (lf 972886383511928902) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 8486529200181396406336) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056437) (lf 1130494776941264932) (lf 2056437) (lf 2056437))) (node (node (lf 80999653353768227677749252) (lf 12886007872) (lf 999900282413105174) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 1026915279752085548) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 1026943867054456918) (lf 14295916691) (lf 14295916691)) (node (lf 1126034063100707004) (lf 134703329247300) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 117108525670547) (lf 116557561413716) (lf 104465953177632) (lf 117108525670547)) (node (lf 105015642841239) (lf 15033172054) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701915) (lf 1130496974085505032) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211553) (lf 8191029983444245594120) (lf 3211553) (lf 3211553))) (node (node (lf 990895282651873420) (lf 819740901202378780) (lf 828759099599880230) (lf 990895282651873420)) (node (lf 9371810785588751548590) (lf 9372062982216054931510) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 16711999717) (lf 1103500665894404116) (lf 16711999717) (lf 16711999717)) (node (lf 3490133) (lf 6272559594774731063308) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483101701) (lf 837755301926486044) (lf 855765297221861396) (lf 2483101701)) (node (lf 32438747504683) (lf 1117019159478976552) (lf 7969885257028256448574) (lf 32438747504683)) (node (lf 13490512069) (lf 1008916274136924232) (lf 13490512069) (lf 13490512069)) (node (lf 958565) (lf 1103503965503078436) (lf 958565) (lf 958565))) (node (node (lf 81605370723245044590002182) (lf 868359) (lf 891797393312579610) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 109963377180726) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406084) (lf 1144037459110920282) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1148555360443547838) (lf 16845881406) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10134659209) (lf 136348770959446) (lf 14496235552) (lf 10134659209)) (node (lf 34638576050203) (lf 139653010145376) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 1130522262853320712) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 6493992579054663139336) (lf 3195179) (lf 3195179))) (node (node (lf 14966579355) (lf 1035913683048022044) (lf 8191246172719034187814) (lf 14966579355)) (node (lf 106115624304816) (lf 8486457139288823463994) (lf 106115624304816) (lf 106115624304816)) (node (lf 109412288176133265261609034) (lf 1130514567211335702) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375461) (lf 7231817308207136849932) (lf 3375461) (lf 3375461)))) (node (node (node (lf 7231862348606289805445) (lf 100064886702120) (lf 7969759133148945661972) (lf 7231862348606289805445)) (node (lf 1417261) (lf 139649520484396) (lf 8781560015069509140550) (lf 1417261)) (node (lf 99740291233317385788735498) (lf 1026930673317609544) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114800375) (lf 1103500667102363686) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187857) (lf 100064887128118) (lf 6494019610548032061466) (lf 1187857)) (node (lf 11879686289) (lf 125356808634426) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882133) (lf 1117015860944126048) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178761) (lf 1130522267282505802) (lf 3178761) (lf 3178761))) (node (node (lf 32437539397651) (lf 1035953267681312868) (lf 8781415881189735350308) (lf 32437539397651)) (node (lf 12953559213) (lf 9150422830154240180278) (lf 12953559213) (lf 12953559213)) (node (lf 6913024035) (lf 1130511268005314572) (lf 6913024035) (lf 6913024035)) (node (lf 3359035) (lf 7453250292487068925960) (lf 3359035) (lf 3359035))) (node (node (lf 3422904355) (lf 94563771711528) (lf 7453340383171314171946) (lf 3422904355)) (node (lf 13624729795) (lf 9371954898024021098554) (lf 13624729795) (lf 13624729795)) (node (lf 61030076833871) (lf 1103489671180615706) (lf 61030076833871) (lf 61030076833871)) (node (lf 3244399) (lf 828752500785184780) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13490069641) (lf 139647037456424) (lf 909809593067241494) (lf 13490069641)) (node (lf 95119232770189) (lf 9371810775139363586092) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322920488879339946054) (lf 116555346821204) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1007723) (lf 1130522265135022122) (lf 1007723) (lf 1007723))) (node (node (lf 3422773267) (lf 1116998269764829248) (lf 765702099425329184) (lf 3422773267)) (node (lf 30239992635415) (lf 13422510152) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454554312) (lf 138001460928574) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178773) (lf 6493884492663606050824) (lf 3178773) (lf 3178773))) (node (node (lf 1286173) (lf 94568469331996) (lf 107763145932836) (lf 1286173)) (node (lf 96114251522628260181950494) (lf 1026920777310191670) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369543845) (lf 1103473178103300116) (lf 15369543845) (lf 15369543845)) (node (lf 3457347) (lf 104462731952136) (lf 3457347) (lf 3457347))) (node (node (lf 125905692565667) (lf 100061329932328) (lf 7969885249331675054128) (lf 125905692565667)) (node (lf 1026937276696404162) (lf 9150539929242110165056) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1958065) (lf 138000520839200) (lf 1958065) (lf 1958065)) (node (lf 3506553) (lf 909828289194442764) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335431) (lf 9060024331) (lf 6272586620770541846548) (lf 1335431)) (node (lf 1035923583015338118) (lf 1144030862041055272) (lf 972888582535184458) (lf 1035923583015338118)) (node (lf 8486430125394151096454) (lf 1116998268758081600) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056439) (lf 134702523777060) (lf 2056439) (lf 2056439))) (node (node (lf 6346382602072256233604) (lf 1106006) (lf 8191246163922941165590) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 1144008871808548908) (lf 4228243499) (lf 4228243499)) (node (lf 12544308436063486623812) (lf 1035953265466703958) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 69826975096895) (lf 138002266783818) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 954848892909928580) (lf 1035944471588290644) (lf 891817184522125344) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 16643981398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909938767) (lf 138001058430984) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195173) (lf 7453178234893030866952) (lf 3195173) (lf 3195173))) (node (node (lf 2214846491) (lf 9150422815860589019164) (lf 7969786164642314584102) (lf 2214846491)) (node (lf 9371806279240076607646) (lf 8486367067296275890234) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 2040037) (lf 134700240994326) (lf 2040037) (lf 2040037)) (node (lf 3359067) (lf 7453151215494289850380) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483200005) (lf 85771235835932) (lf 9932374036) (lf 2483200005)) (node (lf 58827831894059) (lf 1144050653250650152) (lf 122058542137406) (lf 58827831894059)) (node (lf 119310502109321) (lf 1117002666804428872) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007253) (lf 1103478676869480486) (lf 2007253) (lf 2007253))) (node (node (lf 1433745) (lf 16644104312) (lf 999883785980084250) (lf 1433745)) (node (lf 35737416622121) (lf 123157516910646) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002018649834291348) (lf 1144039658134208602) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3187075) (lf 16443277380) (lf 3187075) (lf 3187075))) (node (node (lf 14563860617) (lf 126452897726554) (lf 7305658340891777351716) (lf 14563860617)) (node (lf 103916399583387) (lf 139653278580836) (lf 103916399583387) (lf 103916399583387)) (node (lf 193520556818464) (lf 1130485979237498892) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326251) (lf 7969732104954111623176) (lf 3326251) (lf 3326251))) (node (node (lf 999903581552459926) (lf 8486511165991677591580) (lf 122056931524646) (lf 999903581552459926)) (node (lf 4765294659) (lf 1008908577555529786) (lf 4765294659) (lf 4765294659)) (node (lf 1941613) (lf 1130522263792844822) (lf 1941613) (lf 1941613)) (node (lf 3506533) (lf 7969687071156861091852) (lf 3506533) (lf 3506533)))) (node (node (node (lf 319495) (lf 109960491499560) (lf 7453340371076686266388) (lf 319495)) (node (lf 24741897609229) (lf 7084387488397454164012) (lf 8191327255104513048646) (lf 24741897609229)) (node (lf 5033730061) (lf 9371981927318366765128) (lf 5033730061) (lf 5033730061)) (node (lf 17114783927) (lf 1130500274902138922) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214731785) (lf 102263641817146) (lf 7969759136447480545306) (lf 2214731785)) (node (lf 3959873587) (lf 109964048269376) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332425) (lf 1117018059967381604) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293449) (lf 16443441240) (lf 3293449) (lf 3293449))) (node (node (lf 85231410240267290920763402) (lf 1144039659006836836) (lf 96768029491236) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 8486367065097252634678) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 1130514566540247052) (lf 15504007363) (lf 15504007363)) (node (lf 3522875) (lf 7305703361494888349704) (lf 3522875) (lf 3522875))) (node (node (lf 12013838499) (lf 12482723880) (lf 111062083518506) (lf 12013838499)) (node (lf 15235375299) (lf 1116994970223198266) (lf 15235375299) (lf 15235375299)) (node (lf 13503584176538450182190) (lf 909811795379175450) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3482023) (lf 90169349013516) (lf 3482023) (lf 3482023)))) (node (node (node (lf 221195) (lf 837764098019508268) (lf 828752501456273430) (lf 221195)) (node (lf 103915728511117) (lf 9150485875051465343020) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972615) (lf 9371954912317672259668) (lf 14966972615) (lf 14966972615)) (node (lf 2056379) (lf 134702523875376) (lf 2056379) (lf 2056379))) (node (node (lf 12013707411) (lf 109960223178824) (lf 11006148640) (lf 12013707411)) (node (lf 65424633159703) (lf 13422641224) (lf 65424633159703) (lf 65424633159703)) (node (lf 50033349713947) (lf 138004682154094) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162391) (lf 666607513789169672) (lf 3162391) (lf 3162391))) (node (node (lf 18143888187405) (lf 774704904928591900) (lf 8191246171619522560036) (lf 18143888187405)) (node (lf 106115691372703) (lf 1035927976699183158) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029808136231) (lf 1103478675661520916) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 108860778528776) (lf 3260743) (lf 3260743))) (node (node (lf 1026915284114751620) (lf 954865381221548072) (lf 8191327243009885143088) (lf 1026915284114751620)) (node (lf 1026937276495052932) (lf 1116998268757917760) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 958515) (lf 138001460477984) (lf 958515) (lf 958515)) (node (lf 3375485) (lf 104463000387596) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p38581 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38c70553ff848602dc9aa8736a7e71fec39a46c79cde4ae473446bf80be0a6c05b86ef0d8e1c9c37586bf0e8a4fca9b6c089056619fc128825504ae07349b653f38cfe19f49f99330a7fb1fac39353fb824a369a9fcc2270456343a9fbc71927eb1fac36d53df80be08ac9ef53f385e20e5c1d082cca7e311bc23993ef9ca24ae4725412d80ba02dc9c9812ca7db19f426485351cb54fae4078756a7d303441cf53e7811611629f2c0e301c2342a9f1c08501454f860d081a71b8d4e6639b939905914f7e01a806ea7bb39442bf8ec6a7b71ff43715329a6520b229ecc2f126614f5e6e58de10afe4ae46ed528f8c261a0c94787e08dab1b5435353d58c6a1b5497e53d39d964f2477253d1809a027a9e7d3c327891c961218725279b1ff439b53cb80be4eca9e4c47f27594f1e7288d2f2766038495b53c5810a010c04f53c38d121a1c9e0c13703294efe23784731d8d4ef636393bb8dde02da9c7c0b70dd61bbc35f86c70dae1df49c78072a7731fac3be53b780be018472553b5839a09529d9c1d504294ec6344867f0cfa18ac30f832107760e5a9d7c3c3099210629d6c67d0a694eae0148254a7530acc12a53a788de11cc9d2ce8725723a129d1c5b3078613f422b532d810e4cb29d0d2b91d994e7e07680f3268e37329cecddb257237829cdc06f000604929ccc7fd0e8d4e5e9c980b68d971b2c05b53958fd61c0a9c9c7030fd61bba365c6cb0de11d3605b86f305961b36366874ca7234e446f581af1b394e460d381ab1b814e3e0038416a71b16cc6db538b80fe02046e65389809a07ea9c3c5d514a14e163fd86fea707010c9c0c59b00f11b0e02e86c2a64f01bc05b93270dad4dfe264812ca6fb0adc033830b04394dee3ec870ea6f31a2433f867d017a4c629bbc6850bf538a67148d0f085638b29bac3a103894dce33f867d075e0c2c1cb537185e20e849b2536f8e521b2e365870502494db614b805f0cfe19f405b932b0dde0e8436383970e4e0bc4109536b87420bc41cb5369810a028299fd33f0e454d9e0d38124a6cb0b1c95a8212a6c71fec3915361864e0eea9afc7fd0e154d7634486850cfe0a34148808905664d629adc29126b3077412a535788f614d23bcc7fb0ef14d563fe86eca6a71c540e348378d121a1c33f8085010e065c423823d106d4d4633f867d073603549a7c3a108d24d360e280b7264e1c529a5c67f264b021c0b84d69a64a05ec0428d6893b318ac30f806500ce0c844ec5349817a0b6a9a2c1d526891b0e07980b70dd61bb437786bf0d861b1c38a870b0e06071c0b08513024d4d1e0da930ca68b017c115812504261c143ec8728a687049403793418dfe4cfe3fd86d6a67b1ff437c533b8cfe080e0448202a543022c95053398d9a1caa99ac4fd26694cde40887cf90061f3a99ac4591db94cce39580b70d9a1bca996c67f2659080e159825083fb07f400c8202a6630754109532f8a6a3baa996c10302e94cae1639329816e1d14993c7fb0dd54c960bb817902f6366c6b493238096027a990c47108da276e76792b91db9276633f867d0192032c1cf49d793b6276429089d6a63f19fc33e931d817a02fc1cf531b80ce0adc0ed821ca6330eec1cd53178c861a94941d2830cc94c5603483cf08414c4e00d802d03f54c46325930f8d4a1b5640686d50fff1ffc341530d8cfe4c2e0438174a50b11fc29a43998c864a121cbc399019e0e5a984c67f0cfa0aec2f8930781a20e6a3aac5e70d691b4e369875483cb07940f38632a10f083c84353058cae4c0e27793018c760cb433846d18da21fda97fc6450cc94bf632192e88d9f1b3c3f88664a5f71fc4367876f07494be6328840d09954bde31d832b0ce14bd632d863b065219c2979c1e1005d4bc636a876aa5df193c353474f901e1d3a976c53b0f22200c3d752eb82360652974c6750d4d4b9e367876ea5cb083c18147e58fca184a3c9c7f30f254b8e33e86570d694b861d785fb0d2219bc2a652df8f1e1e7e407879ea5bb1e7c40787eca5b7132c3c78799901e1e6296cc67f06920d2c175824ea5af4b4431952d585b20b4406a52d38be61a5a968c02900561582967c1eb056a093a966c3590d2d4b2e158824ea5931994963c53b0fe21fcc3d852c58c9e0da418152c38c721354244849ea583005c01583f8a57f077c0ee92b2a57b0d24959808903ba0acc12752bb86fa0d2295cc08b08f20f5c22e52b785924ad639187fb0e890d3633f835306994ace33f834ca56302f4060852ca55f11fc0dd852ca55b19f41ab8696a55701a420e52a98efe4a9e3ec87048adb18dc2b692a58d061eec3f9880483c3077c0f08632a54701a423c841ca54311ec22e529f89060352080c10109314a7631d86570ce14a6e33e867f17c14a6603180e900f14a5e031844100f114be69784fd1a7114ae29780d10a554a5634183a51002200c3b652938cf211442e1850125231a0c3cf928f901e1ffa946c2b504a14a2e31a86670ace4a263f787b990061ee2943c67908a2141a942c6670d4a4a0e3f69281901e2032084c10902dd49fe31a84e50cd549f631a86490cd149ee24a8497005d49e633d82df06c20cea112c1e30562089293bc6790a26123c280527189b249c25f3cbe709b613745f54be797ce13945fd527597fe305426c8beea4e7083c11746658c6a1992938c40d0861) (ReplayFast.packedGroup 6 0xe8412b82daa9734cb406880c3005603b422e8011089e36daa1bd32d036e3704a5a81b51b5e0a8c6d080df033a016c06794b7016e1bac3fd87150dae50246b5803500de08a46d1943727a152de040807d1b4e525469f54b588da11c46db92b91b6902be0da80cf0186016c33f82f9281e37fc06f806f0dae1b643fd87fd0dd61bfc37194af015e0a5c14e8e811cca506ca4a825504ae35540148097296705dc0b954af836a37fc06f81b71d72067402d94af1b1203bc09384c91d5a4ae47598083296311b405b54af836a37fc06f81b71d72067406880c300b650246aa807d016e11b4a56c4591d6552ae74082f91b5150de0bb932d033a368c6d09375286d52a60ce80bd019e1a24342828f1be24dd416d54a7853a0754040867d0de21ca405b821b0af6175c2f893211dd5529633e867f055a5072a51c0f3034e020419b82f902be50e4a50d3950e194d5600880b726aa1b02a4fc7ab0e79387633f8e1d1cbe4d660449358a93b0c34a1e548183ba5202a4dc6a10bee38eaa4cc45d1d0d525e0ee828ca9230a4ca4a8e3d05425242a4ac0850cfe09cc1285493a7e252462fb8e5ca91f013413b81dd03f5523637680b68df31be4087548b81be37caa44c0f101de372c9968da4a80b19fca028125010e03b40b954879cbe0cdc740548581125152a41c0e705b5520633f808904de094aa3fc177038951e69fb81c4a6fb076c9be5477866e057aa37c05b01b2025c038944ba7ea1b92a1cc0f3024950ce19b8240901b123c28985028fe319f433f81b5055a0e6a398c081048119a6a25943a82e3379433492e7276251dc100932d0c56187c0b880c9019e06d41928595043d05c66f28669276201aca36932d0c56187ca1c8171064a502c15d937682e351e433489f1276237943f894330d12021c33f81710d0e4c3407e819b04ee03b4035946d064e51bca1d8aed0fea1f7c3988257265a0bc402d8205061608bc07082bf101a36846fa8dff010206b41b2812528620912406d43b0fda203c40686350ce60e8ca158e6507324bf40d08125010211d49cb543b8c6a50ea334c7f119e6379499694792866021c9d889f100d61a24315861f0d0a51bca36864328fe0c941029455051e0a24a0482bd029a1344334944ba8961fd2a3fc6890d0a06d4a0582b3055a0a22a3cc7f11bca4ec44f8806b28f251b4193947f061606d4a058e17055a08ac70e547fa65a18ac30f83251c4a5094a3e8e1d05822bb2a3ec0870d121a1c33f82ab05b602f4073817128f74c3407e819aa8f337949d892e703f651de996862b0c3e00a40ed9347064950fe16083a8a5cf021c34486870cfe005c028804d287d1cbe973872e8fe350cca37863513e208b46f293b100d619fca1d87f10fe61dbca36832715b62bb4a3ac365074951ce34486850cfe0a44147947185520952a37cde5276201aca36832b168d515633f9454a8db4cb4315861f0296504c18f475990061d62a35c05b01be06840e2812528d34e5438c54678fb21ceaa2ec6870cfa5172a32c2d503f5518e39e87ab0dd151866e4945f81ce09f416d545d8a9a14aaa2dc25705954f4604293d0a8b31a24343819512d2273c69e93d181ce09f49e85457a85e1dbaa2ac1e305620952a29c5370a555146155821ca89f199ca26c6830fde200c400544b8fbe1cc411754498fbe1cc2a23c017008650fe0cd8172a7632b14a1f93b10cfa0dbc5a454458d12050c1da54438d1204e41da5441865a0ed2368c6d10f2d50fe33f8adaa76319fc9d88adaa86f1a2434380cf017a50dc16d543d8cfa19fc1d78396a7634ec4562543b8c86199aa1cc0870cfe05d40b886890d0e00a400b80fd03f650de13e819aa86b163c11147a190061e829d8d4330ce650d497793b1102150d6594852116394ec64018759276150ce33e8b48a8634e5439c542f8fe61fc2a16c6f3016d50ae6ea932d1b5d50a619383b4a84f4cb46e9479d8f3a1ed440b479190061e42a11c45d1d654a6e12a8e64972b0e8433f8b9528464a6aa12c67d0cfe29a4557836514e91c960ea872526614bc61d78dd2972b19f45ca836106de30825cac67d172a0d945b04757874a4bc43ab542386d22d52a10d33106d20b32353c64d0a361a9aa0fceb308de3aeaa0dc0870cfe506aa0ec1b5073d506e12982510052033c986532d83664cb2a04c0870cfe5022a07c0870cfe00cc01a8d551b12502607e818302e54ec616f836f06794c66407880d25f91be637c87fd0db129ae6e685b31bc1275ea04940f057a1a2433e867f0576275c98c452f8a5e341a4ebc2bb281e4cec15e86890cfa19fc068819d036a06e40de85f127160eec9d88591072e0bc45358e9b1d52275c23882bf058a36b46e984c901e604b2535c67d14ee29b453585211d514e7e14a82971c794dfe02e8e791cd24e7c0d7937ea7df11c423693eea83319f433f81b9061a0e7aa0bc22d1c2d505607293c4a82703f49a354118b1a17c2991c0bd01864c8a69ed411282634f40bc8d42a82705fc0bd8d6ea82335cc6e3817d1a8d503ea04940d281d502e33e867f2815503e2e9835f14aa18d4339867d0732295aa06c67d0cfe0cb41958396a8170e7c193839aa8130af49bb53e19c0e06846db4d9da7c236740cf8da0a80f06746fa819f034237349968da6a80b049407980ef1add500e02f86f10e5202dc2ee821aa803)) (q (ReplayFast.packedGroup 6 0xd9c46481b5033a016c11c8003281e049414f93968473531ca5c8367119206d40ce80d1019e0324061805b0cfe08e40b98029005603b422e81250e0a1f64378877f016e0a7c150821f1d663aec2bd8591275e3ab211cc06b04724d0c0da8239295205dca5c8367119205540b8819d00b602dc37586ef0de24b9c3fd87eb0fb21b8c38a87030eca096c11e812b1bee3a040e3851b06ed52a614f82951d0108e60bb94b9036a067402d8239298e4b9c05b829f1d6d4b9e1b388c9033a016c33e86eb0dde1bc43fd87eb0fb21c543818125025603bc97394c5038e146c59652e79a8e50246b9423982ee52140aa8171033a016c04680d90dc6095c11c825f016e1bac3fd87152952076c97381fa8dc70364a5c8367119206d40ce80d10192016c04b946f0dca1b8c21387eb0ffa1c0c376812b016e132414f82a11d5a3aec2c88422a97306dc77254b781a2033c33e846b08de3b3477594b38b2217c21b3c367036e0bc40578e5b290a39e40aa817101a2033c06480c3043a00b4102845d1dd64dbe2d98eda86cf02bc0da819d01a2033c061805b0cfe4dbca458e471be64fbca578e491c7a506c12a8257005200b40ee817308ba385c0bb8e5101060d9c3fe86e3012e3534a4a8e4107460a64116932a86cf1bb438b80b706ce0712724c0af27de23240da8e47291605540b8819d01a2033c02d867d01020a7c05b86ef0fd61df47248e510b6639742f8857b275e162c72554af806600d46a694091af1392605793ef11920344061805b2572117472583bd07a2132420a842b1c914dbe06880cf018619f49b793b588da11d423893210be2164422c8ec6a6df521446481b526de1df43bf87eb0fb21bbc38293b51cca52bc15082051d754ed69b7877d0fd61bbca42819d00b652cc6fa80df276a020c10280b7296b0a9c73e54b3a6de1df43f586ef033a016c040829f295b531c05b549b81c250de1d182cc9c530344061805b00d638bc95c845d1c5a0ef41e884c91c5210529b7d36f276b521417888c9036a067406880cf0192030c02d867d0cfe08741118029005a05cc22e81771c0e3acc73780df01020a7c05b86eb0ff61c542c781c51d8e0da41b084c917894dbea4282f1119205540b880cf0192016c9b785b3044615ec2c793af1cd14dbe17888c9019e032402d82230af64ebc102858f1d9d27e6215841691b715ec10f48c9a65a02bc6d294851b4e05540b880d1018608146e185b308b236da102c0d1019e19f4a0840af82aa05c40db81b5265a067406880cf0186016c315861f0cfa19fc1028325015e236c6d08daf1b82037c15194b5119252dca1b80b71a7e1bac37686ef00661fec3fe87eb0dc21b0439389f90452368ca408da703aa52e410d81730af605dc2f880971b8608f43508b5893f3033c061867f2662084c9da8da691934cb40da88db1b5e0a8c6d080df015e18ac30f8205064a016c34483b71b5208ac1d188c92985236e03589f911b64d0e06f93e51bed236e4fc80af265a06d4315861f040a0c940aa8171036e067406880cf00b64d0c11582291d023a3c6fb8e1d294e1f64382871b298a533c46d5343815e0674a4d82a316cb016c9cd87ab0e56084c0058005268527e605781b7033a033c061805b0cfe2d94a4d82a326de27e49cd87ab0e564cc410993b51cf14e6e02d86df0e0e4e6a9b7cb6529360a8c057819d019e016c06f80d91a8e5024a4a8d731bea03bc9b7933093f711d499049f996ca02bc99681b50c56187c10283250cfa27e44fd80af265a06d4315861f040a0c940db86870a42145c2a48b7493f32d94057932d036a18ac30f8205064a27e2a4dc0af265a06d4315861f040a0c940db819d0186016c33e867f281e37fc75c80df00de1b5c36d86dd0ff61fac3ec86ff0e325314092812b170a03b428d94b296cb05540b881b5045252b45b280cf0452531c057932d036a18ac30f8205064a05540b881b7033a034402d949b294e1f64a6794cd036e52f4a6285f71dd5533e33e867f170a0d945a854cd80b608a4a63815502e2033c068819d036e02bca4d94a70fb2075404080c30b66533422c8edaa99b0a8c057932d036a18ac30f8205064a067402d867d08ea1a8405b8b850dde1fac393821b0afe5314a65ce0725723812a62c71b0e0a0674061805b0cfe049409580ed0a2652ce0b98177038d526ea658e3296cb533411494c7015e4cb40da862b0c3e081419281b70cfa2d94a5994c52996526c71c54cd8452531c1d094b3298a532c70c82d52835532ea408e72a99337d4a408df0a98f037c70554c5854602bc0aa8171036e067406880cf00b6529c3ec87050e361d941ba88db1c221a84a5ec5f71c25236e0ce80c300b619fc46d54b3815e05540b881b7036a067406880cf0186016c33f8dff1c4a037ca408e65294e1f64382871b11b704940e280ed296502be0aa8171036a236c17c80af045608a474094ad9c4a520473280d1018617dc75d85b32959236e0da932d00b61a2433e867f1b4236bc06f82a3297a0edca55822b0746530c46d836f11f5530e9968da1036a36bc1d181b71b8252d40ce94c1816e52fe37587fb0e8a0b32a5ed32d286e34fc01981b71b8252d40da8daf0546368406f819d00b6033ca5b80b70dda1ff436086eb0ff61c5436b86e102aa05c405e80c30cfe01bc10394b902e605dc0e280972977) (q (ReplayFast.packedGroup 6 0xeec0de80af017a030c02d8a3301e605ec09383671ace38e402680a0946737ac29c83671bd2049c07781471add0b1e33f836301be02bc0ce80cf0186016c1148e190dae1b6c3fd87eb0dfe1c643a481cb038a28cc6e78297058e095c12c82511b9928ce0bb81bd033a03cc0bc817b024e0d9c7478d671b320a5c163825726450d9e33e85130a3628ca1b1c21705e250f47534217837a037c057819d01a2033c02d8e4906c605c410b8dcf1b9252046e694a70fb21c6c6e981c5075e05dc1b34363833a392406f805b00fe03cca1c946b0dfe1c140bb817b0ff61f641b386d70de21ca470c8363075e354a70cc05b045200dc0374d539aa64f447114d799d6e06747228d790472037c06780c300b61a2433f82a316ca08a49f78251280603cca1c946b0e0605dc0bd87eb06ce1d8c1db8371066e353c9e88e18a80702bc6f253ef9af2067472280df05462d941148e49047202bc344868727de373c6e4827d032e0b541b353ef8d1203cca35817706ce4e9e16a83b69af3391409080af037e08e406f819d019e016c6e58e4701e650e49f7946b0e0635340bb81790fd635e43b19323281e38f414f8e59866e0dc2722c121015e06fc315861f064a08e406f819d019e016c9d38dcb1c8e01fc0798e4527de3534a01817702f235e49918257281e38f414f833728a64f4470b8147006e074472c82410e721cdc3f587fd0db61c0c38b8071024e13640e55453815e372c7238e3d053e095c722807f033a016c3448e41076e0cbca298e5d27e21d32a29c0d1019e19f42cc85f0a81f095c02d949504ee390470b8299045a00dc163806f27ea1d22a01d3ef1a9a02bc6e5823901be067406780c30cfe07144d0871b06d60cdc3ec8e3d0e960954128949503ba095c7208e17045a0b1a9f7c0af1b9601fc11c80df033a033c061867f02f607144d0871b066e1f6471e86e704a2095c0198096934303cc03f934302bd08e633e867f074208e41788397274e268294dc0cf018619fc0e681d525354ed60bc817b1b120afc6aa53a785f23ada9a1c67d0e161ff438b8bbba8a6071a4d0c3a10cfe19f411c82f1072e037c057819d00b61a243438dcb1c8e01fc079836106d239144d08177032a057c08d81470e1a1c2c5dd8e590fd61ff43818717024e134c0e349a1815e372c05e80c30cfa19fc4d0817902f635e46a682bf8096028211cc3a101be02bc0ce80bd019e016c11c83671b9601fca1c86ff0e0a1fec3ec86e10dae1bc446480b7057e385c01b806f045a390416d949104ae4d0c6a642bf81be02f4061805b057e01bc01880331a9a4f4404f8e4104ee4e7a15fc0af1b9601fc1d080df017a033c15f8e4127a20b6c6a6825725cf00cc9a148c9a7de396c0de8e470746524c7204367815e067406880c31c920d9c6e78171042e3724a4085f71bda1164535421781be02bc0ce80d1019e016c33e8229039e2d949cd82a50f5637b4395821686cf0674724836701be016c03f94390dfe1c143fd87d90dae1bc439488c91aa20d8c019822900dd392606f822b052e2d92464c05b033a50e438287d90e521bfc3fd86d70dc20d9c06f80d1019e19f446492e716ca01bc1528005006e392410bc2170af617c2973c0df017a033c02d822905b6095c9d392e7054a17dc72453a780fe033c061867f039a001412a8d4f268705ec04b52e78de201fc0ce80b70e520344067867d0cfe086c2bd85f11c92175ca018cc917c2056c4e84e499cfa520471d48c980b60674a1c87050fb21cec39486f100fe037c06880bd019e19f40ea829d016e086c2bd82db0be2095c1218241294e175c19b81bd1d750d9e06f819d017a033c02d836700fe50e437f87050ff61f6436b86f10e521cec464822b04520d8ca4a82db28be095c70c81d5053a17dc12180b70436175c71d4363833a0344067867d1c3a075414e80b704364e9c2bd85f11d2108e61d080af0d121a1c0cb823906ce01fc3448687015e065c02d819d06ce50e437f87fb0dae1c143ec8729119208a411587030fd61c340798177019e0d8c0b0815f09fa392470e8e8f046a06f4a434e49819e5254a2f8e391c3206f4a518e249193037c0ce80d1019e016c33e8b6500de0a5c14e82a5000a00dc70e8217292a15ec2f88e7c86cf037c057819d019e0d9c5b28297053a373ca4a8dcc86cf02bc067822b045223221b1c17701be02bc0ce805b0cfa0d8c3ec87050e3650e409581c71bc214dc95c852b1bb613246f5436381be1b741b38362919351846e743678e521a2434380af032e03440618459006e00140678e2f119208ac1b348c981be067406880cf00b619f45b28217054a15ec2f88ee886c71a2434380af032e033c02d806f045608a41b18e2f06cf517c743436381a2030c22c4239815e05dc06f8121033a0344061805b1b9601fc07994390e0a1c0c3ec87eb0de21c340af816104721164728423980fe0674315861f09fa396c0de83251c8e2e541b18453016d02be0ce80d1019e030c315861f0cfe4cb40da81b7015e23241b38239064a522c7238e5b1be652bc7248e3d2836095412b8029005a05cc22e81771ca2020c97383a3299e3904a6294950fb235343738096a5cf52bca4581c528d61c6ca4487d91af21b9ca0480971a9908e606880cf018619f4a4294b925ce4ed411c52e7810239ca11cc2390dc752147394239a98e) (ReplayFast.packedGroup 6 0x1ff439b842b077e105c2bd821f04460734178824129760dc2a29c3a105b5508e0009485015e29ae0b88a6b1bd9115e2d98456a81f02f406180a0a80702bc00094851b9a067402d81bb1b4e50e44d0836103894fbe14f94b491b71bbc3f5877d077a00b402d842b11b6105a9dfc2f104394e8610284731dd14e765198e10a71f4dcc6d644558cfa52ca007c29f066e0034007816508aa091a99ad3e71d8d4cce02d938ea64300dc116806ea5cf0bf417a928e9d8b4ae476d425d84ba4a3a70ec4c9025937a600094851cca02bc9c580d10186016c01b81d10022090c1de85b3284535be9df8ecf08d63b726a1ceb9037636ba47dc6eb016d1a6e1d1833714bd0f2e9bb8205840a000217dd4a905323992000ce55019e0bec6f480c300b619fc00083cb1c22037c47d85f71d1e0e8c6a981cd03aa095473c43cb8d360344067867d05f617c42bd80af033a030c02d867f11f60f2c6e380df13f233dc12a802d039a117471180831bc133de9c58dcd03aa388a4fcc46d08e24e721e5ce0b01be01fc47d80010d360bec0ce805b0bee27e41e580b7074652fa4fcc0d1019e19f42f880c30cfe11b423889bd0746354c0e681d504aa1b1a4dec58b1d0923ee11583cb85f617dc74440018d360344067867d05f617c42bd83cb037237a4000819d00b650ac6ff929b1d7201fc06f89bd1c4608ac47d49bd88da11c475992b91d591a6e17d83cb03721a6c151829711f717dc740469b85f60f2c0dc8e47053217dc72042fb879606e417d83c987920a941538e46879339741518eba85f7531c1e581b91bd202bc0ce80cf0186016c33f82fb1cba37b47098ebb1dd64c8403f80b70dd61fec36b83c91cfa09540ee8e191c750f260578ded00fe067402d9321016e1bb43fe87370e16034405e80c3066e075412082571ad24cd40b142fba98e0f2c0dc8de9015e0bec72d8eb91bd60f2473c83370d3611bc23987e3a7423b6a34dc3c91cf207540578deb00fe067406880c300b602dc37686ef0ffa1fac39b877d048e16cc76d92b908ba3b341de83d10afe27e476243c9815e37ac03f819d01a2033c06480c300b619fc12a802d039a077422e8e391db608a401b846f1c4602dc2bd857f0dd63b343fd87e285f7531c1e581b9033a016c344867d08ea1a6c1db82fb11f601fc05b86ef0fd61df41e489bd1be6391c7288e410d4233da4dec0cf1a8626f411582291c39350e34481b9076e033c061867d0cfe07340e7929b04aa38743508df51cde33de1d184fd181926f623a819d00b601fc05b86ef0fd61c9c34481b9076e388c109857f05e2350c35089bd19ee381c27e82c69a8715ec06880cf0192030c33f8ead1cca09540168424937b1a8467b83a3137a0b1a67bc07f08ea19f46068d6f137b13f474348fb8d120f2c0dc83b708ea02bc0ce867d1b9637546e38dcf0d4208ac1d188fb1add0bee1e581b90d3611d4057819d01020bec6e58dd51b8e373c11583a31add1a6e23a94c7015e067406880c300b61a6c0b88dcb137a4e2c6e68a6b016e16cc95c845d0dde4f5c6ed83bd07a21fac6ec877d13f126f6057819d01a2033c06480c300b619fc12a9495290200b40e68d431b9201f40198229016e388c375857b0afe1fec6ed87e38dae1f8a34dc475298e067402d807f016e1bac3fd86d705f61a6c6f98e1929911a6e23a94c7033a016c03f80b70dde1fac3be82fb07921bac3fd86d70dc20f2c0dc80af019e030c33f869b19ee1a844de84fd1cde0944a4a825725ce357a67bc07f019e030c33f8e6504a2525412b92e71aa926f6a638e73015e033c34486870cfa5254a408197137a05ec70c8d4a8d371a24343867d1c8e394471e86a109fa52540cb8d4d02f626f21e4c0d1019e030c02d867f088e117401683bd07a209547338e3d07921b1a17dc475298e067402d807f016e1bc43ec87650dda1ff43c38737079606e406880c308b20bea1e4c57f13f10bee03f8475033a19cc33e867f05f6391c94d8cf71d6613f42d98bcb0486332422b83390d360f2217dc6730cfa19fc3508337179e0ddc5f084fd09f616c42d58e5119f20bec179928e9c8b19fc7228dfea56b16cc5e54e459c0e0cdc2d984fd1795388e9998214879700046dd43c98b960f241e5928e9bd300040dd8dba9af311bc23994ca84330b3410c4d6f854a016c07094c09aa70a5c06880cf0cfa17c42bd8215059b4ad41664b5d85aa4cea519c1bd1bfd1f8e20f842700e51d2e40187e30c2500060008e0a86cf095c12043638fd61c0ca1c42c78cfa19fca67836106d22f3a11cc67d0cfe2d74606836f1739085e2908b9a800335e411c8e55037a037c057819d01a2030c02d821706c60b1c1b387190e361fac3ec86c50db61c0c39386f10e960004037822b0416081c6e78e8f00fe03cc05b801108da0ef4a4c400181be0674068805b0002000c0938a330456082c74780b708da4f9c7434a3381be034406780c900b601d42138a331c3a3a3c14e93b3099215ec2118e849467037c6b7436786c6037c0ce805b038a05dc1b386ff0ff61b5c3a28a3300de00c40198d531adf0a5c1664d53817a030c0508d50946708ac7444367833a037c0e281cb0cfe19f410b82f1072e1a241b183bb037a02bc1b3822b1b9e3a3c0bc85391b02051c7464367833a037c0e2817703960b1c33f867d042e0bc41cb868906c6)))) (q (q (ReplayFast.packedGroup 6 0x4b9a64acd6b1a7e4f446d1436782ee38140bc817b1b1e35649e8932306ce38b220ac0af000252149c5819d00b602dc37787eb0e06055c06780c91cd2369ca1c82f1286904ee0ab80af000252149c5819d00b619f433f815d146604ec0df8c951dd20a8405b86eb0dde1fec3f587150e0610546c28dc11b6638426c2c415000252140ab815d015e04ec64a8ee9054228cc9c5819d09fa361495c8e070d8636da6c2c157015e0004a42938b033a38143618db4882b02bc00094852716055c519819d00b6057409d8c951dd20a8405b86ed0ffa1cdc0bb815b1b0a10547664d8582b605dc0578001290a4e2c1e581571466067402d815d0276325477482a1016e1bbc3f5877d0dda1ff439b84fd1b0a4ae47038db702f205ec6c88d5f27a24c8c12b8df09b0b13f40689334992b0f2c00080af037e4dcc0ab80d1019e115474d413b8002055c519948502ba02bc9c5819d00b606e415f8337053e02dc09d86ed0ffa1c2c39b820502be002c120824704ae32547668eeb25724dba64ac0af000252149c5819d00b602dc37887d90eca055c1e580bd019e13f44ed86a128a60dca519c0d1019e236c4fd8ecd296e3b1246dc4551d9504ee0bb8001290a055c0ae81b9057e0a7c19b80af2716067402d80b70dda1bc43fe87d90e6e1d94102813b1d9a3bac20ace11257205e40bd8edb1b32359c2d9932304ae091209dc2bf053e0cdc27e89db0d420dcc09d8e052572391209dc6870cfa19fc0bc81c317ae151c0a0813b1b090afe7568eb9257213f4759415d8d8e13f473c4157815e0004a42938b033a016c10293a102ae37b46e68d8d054202da0abc2bf040a0004a42867f02ae05745e58415037a399475d8e290b663aca20ac15d1dc24e8410280af000252149c5819d00b6325405b936b1c0203cc6dd415d82ae3b8415f819d02ba10540de8a33134236ba20acee1274208140578001290a4e2c0ce805b1dd2236c05b82a1082a03cc6d348db91b6057677093a1040a05646f481bd082a36b20abc1571dc20afc9d08205015e0004a42938b033a016c0ae936b016e399c64ac67d192a3ba29b5cee1057e0f2c0578001290a4e2c0ce86ed0ffa1c2c0b080f3271e36ba0aec1571dc20afc9d08205015e0004a42938b033a016c0ae936b016e1054733c1bd0eff39941508eba882b0004a42819d01a2030c02d8ee90542369c73c84c909fa524c737870508ba1f641de83d10efe10542158e66a6d70afc0ce867d0dd61fec38a88db177628ca46dc6ef0fd61c0c37587fb0e2a3b841e58001015e067402d867d0cfe06fc9b98dfb11b636ce0e2936b2871236e77093a10002034406780c90186370427e8db708ba236c1e88db29dc30afc9d08205015e0004a42938b033a016c09081b91a86399475d82a1016e1bb43fe87871c524e8c7594e29815e0004a42938b2742067402d82bf040a3aec73282a1016e034406780c90186117446d83d11d55055e0ad81571c0337a40de82051bd23ba40dc8001290a19f46d68c958542369c73c84c91922176c64a4dad9bd206e41e5800126e64e8405794852716067402d80b70dde1fac3818dad292613247544de982ee0afc9d08205079602bc00094852716067402d8e651d7637fc150817902f602dc6c48d550dda4f4499187fd1c4a095c36087371bd10afe9d08205015e0004a42938b033a016c9f780b7057e36326f8c0af000252149c58241048a074471d8e390b6638a26c6d3a1040a000405780d1019e0324061942308ba236c1e88dd8857f0004a428e73057e02bc000948527164e840ce805b040a4fbc05b86ed0ffa1cdc385833702be003400580f30482095ca44842d1dc236ec09d80f11b290afe0578001290a4e2c9d0819d00b608149f780b70dda1ff439b870b079602f406780c9018605dc70082bf1a7a355c19b946102ca002c07882411b1a095c027809e9aaf37d40bc8d7c857f38040bb80af000252149c593a1033a016c10293ef016e1bb43fe87370e160f2c05e80c3057e0cdca4581651be2002c6ab824104ae027c6b142bf82ee0004a4280bd018637d40bd82bf1a9d38063438e010a6e15240dd94991c1605640578001290a4e2c9d0819d00b608149f780b70dde1fac3818179296635ac24794b4a9331a1c7008549037614dc0009485015e4e2c10293ef2742067402d80b70dda1ff439b815b07961bbc3f5948b1be205640bb8703017a030c6ab8da32932131ca5a80a11a8d52d60578001290a4e2c9d0819d00b608149f780b70dde1fac38186eb0ff61c54339943903960bc45ca8ee91ce633ec2d585b125cd380633e852b1c0152ce0bc94931ad552660578001290a4e2c0ce94931b47369c69f8da326460d9e0e88366a927016c0934df182f637d46f881d104be0902700c15b02ee38040bc817b1b2a355ca48c0d1017a030c22c80a11abe13f46b34d578002521410293ef27420f2c057938b033a02f406780c900a6012c6a794611aad38060009485040a4fbc1af93a1079602bc9c5819d01a202f406780c90186384c6fa8e1128c2391470083d108b9522e0bb8001015e033c06481db27a2087c69e80510b2a0802a44c0af000252149c593a1033a016c10293ef016e1bc43ec87650dde1fac3be83cb017a033c06484170af6521e11182db05e20e841b8546180b602dc37887d90eca1bbc3f5877d0dda) (q (ReplayFast.packedGroup 6 0x95474481cd0b550566044807f00b602dc05780010cfe0aa4a40837704a2095412b81cd02b24f2476386ed0ffa1b0437587fb0dc201fc02d8e2d1ab200dc102415980fe016c05b86ed0ffa1b0437587fb0dc234fc01b8d4b1ca235341e181589a97016c2bf82291c4534fe37687fd0d821bac3fd86e100fe016c7178d4b078600cc0acc159012d32560578a331dd12f769e48d6e97830be45b24bbb9d9611ac76a4bb385320a8c7204b958cfa0ad42c585f0946719f400086f5890614d2057c0af1dc91bce72d8eeb0c4e187c33f8ecd08b3164c226c57f17b50dde1549494857f091c005815e840b025c226815982b20042057c0af26ee02bc15f820508b20ddc75b85dba6e63a9a1bbc1ab00fe0cdc1bb82ab26ed0dde1bb8ee90d4228cc33e867f17ba2814036859b17650dde14f89fb00b602dc37987ab0fb61bc43ec876500ce3ba4350837705e217942bd822288b3081422c94c7015e27ec03f81ab057e176c77482a100b602dc37787eb0e4e081495c8ecb0542000402d867d0cfe395475b81d50afe0e7c178821a8bb702bc30f82052572189c2c982bf0cfa19fc19b8ee90d4235a45ee42bf815e27ec0d5807f000219f433f8bbb1dd20afca42815d1cca0adc1cf839b192a0bc418c83a11b4e37d407984c928d604b40ad8bc10bb62f1215fc0af17763ba4102808b13f606ac03f8d3f172a034c14982b30552117415f8e471d020f442bf80e104561bd47554b959a7e0814045867f172935a672a857f1d9534fe5dd8205257202bc4fd81ab00fe016c73e8e3d1cca0a946b48c95277a34fa6b4c20508b3022c22c4d3f8e06000433e867f073e0bc49bf8da72832398a5ddc20501162eec22cc0d308b133e60708e88977708140578c95177652144fd807f0356016c9f780b70de61eac3ed8e7d0d421794519c57b00ce022c519821e992b038406c8e731d1252546b14bbb815e0814045867f17762e5435080af13f601fc0d5835f0792016c05b86f30f561f6c0ae8e3d0afe17925ddc08b0cfe39f45cac255146700b422d49db816e1bcc3d587db0bc9275e76e86270c3e19f433f89d68d7f08ac35f49d78b264f745ee49a1a7ea1ce23bfc19f1c210b3611582cd26611bd621593328d3707542d5c22b1c451056000867d0cfe0e7c1788e870b1a0a549a28e508797357c146836784b61a6a102c4fd1da9055e12c89d6815f02bc77240b58cfe022415a8255005a11f422e40af89fa3b54003c08b08fa1162000d4c7000202bc06880cf02ae001c6ed92b908aa508a003c0b502ae02bc00094852716067406880cf00b619f433f8007037a06ec64a820506ce16ac95c83cb082a1c2c3fe86ed016e33fca0f8337179e2f2c4d085d91c2510560b0816301e60cdc6d743cb819e03440008157037a325405794852716067402d877f172a02da1b3c205000e06f405a815701a219f433f841506ce0f2c95c941f066e2f3c5e585d90896276a1e5d3e71add0d9e20a8205019e03440008157000e06f464a81bb016a0f2c05794852716067405e805b016e1bb43fe870b0e6e1e1c5dd836725721bd40798165066e3ada37acdaf1b6e003c22b43679d5a0cdc1b34415840a033c068800102ae001c0de8c95037652143bf8414800f0004a428007040a033c0688157192a3ba415083cb26e6398a003c20500020f2c0ab8a33016a02bca42938b033a016c05b86f526e63ba469f8cf9257202bc00094852716067402d80b70dda1ff43c386eb0ff61b5c05a800708ae3a7a003c0d10192016c1de8007083a109c0384d3f82ae3a6a67cc001290a398a37ac6f10fb21ea437687fd0f0e1cdc385938b033a06fc37a816302c2003473983371d5a3aec95c84571d651bd60ce80bd018605dc37a8bbb19f24ed46ff4cf98cfa19fc19b8367179e2f2c95c86a126dd2eee7098ebb1ad20cdc12b81650016090237ac67d1cca37d46ab8e791cfa1a8429281c328863032224c6f5016d04ee6e084fd1b6d02d60ab8001033a0344067813b037a06ec05a8c95177633e42d592b908aa507c19b8cff1342112267fcdc308de36da2d5c1bb037a055c0578001290a4e2c0ce8e05268616aa67cd4851cd211543bf4c95992a0a7c1508ead08aa3aea64ad4851cca39a422a93ee977702d409d81bb037a055c0578001290a4e2c0ce80d1019e016c05b86ed0ffa1c2c39b85ab257211545ca8bbb02be002c0798247271a370a5ddc13b016a2e5437587fb0e2a06f40ce867d066e2eec6ff4b958dde1fac38186eb0ff61c540de8001290a3994a018df48b5736d47348ead01e651da05ac5ab040a02d4224cd791c2502d6000948502ae1dfc05a815902b605dc1e580af27160344064805b02f205ec224846f27ce36446af8ec727a24c8c7178257006e074412087390fd61b1436d801100e20ef4213841c889311244ed477f8d8e11bc73e45ab827606f40009485040a16ac2d8d3ef0efd16ae09d81bb040a056c0bb8157079602bc00094852716067405e80c300b602dc37586ed0dde1fec3fe87eb0e2a1cdc381841506ce4ae42d58e131c0e16cc122809504ae02946a345ab82b2056c0bb81bb037a055c1e580af000252149c5819d00b619cc33e817902f63254a499439091e0bc42958537039633fc5ca85ab0b6216cc7598cf925cd2e565ca8eb699ff0bc43398cff1d76276c5ca85b50b5a) (ReplayFast.packedGroup 6 0x9547394e2d8c3e17dc31384030b2602bc33e8ee91bca3954772857f265a1a846dd8e29899232a2679c61f0c4e100c2c98e791a7e33ca70ec469015e05c402d8a01010202dc37787eb0e0638742d98e511b3236da70ec05b1b86366472e4a0188d2034c063805b140238f46d3808305f202dc9c993fa9c2f06b46e18db71bf716cc6d34d9985f2049269fce7d0afe38f2679c67d1cfa38f46d386a105f22e425ddc087269605d400e80fd1776035246fc0af090603dc23e8469018e000433f88df1bc23b6c728932d02ea36dc07682f91c392eee073819a8ef31de436b4a01815e000433f8de11cde4eac0ba48df815e11440b840f7835a06c46e0932d1bd502be07b80df01c237dc05780f701be34fa3c3ce471dd2189c30f85931d5a15fc66040af815e03dc07080d911be19fc7448eb71dd233cc19b878717963b942d98ed508f6366246fc0f701b2038406b80af000219fc7448eb71ac633cc1578337010a237c06a84831c2e280407b80af0d0e19fc0368bab177a13c42a248db9d0e11b4747445787462e72163c5351d7103de07b8001058e3b2c95c8ed508da4f4a163cdfb01ed08e61638238816b11a405a8b95177503de07b937711b638b4000867d0cfe0aec1cf8e29052a38cc178807f1caa0c645ee8dbb08ae385c07981a71c3938ce7168e29052a000433e88db0cfe0b3615d839f05e20e6c1d0805b059938a646d82bb1c5a000433e867f073e0bc41cd83a100b639cc04494552676095472a8257039a08ac14b936491b7236c73348e1858e0edc11c48db9c5201fc02d8e2d01ee236ca4282fb016e1bb43fe87370e161b8c75b80af00fe19fc19b88e102ca058c00580f102ee090412b825b04b236546b18e3317ba0144060809e91b7236c733c0f726ed391602d80b70dde1fac39386eb0ff61d1411594209c5306a40cf8dfe91b738a471680af0cfe395446d8eb69c5338b433f8e551ce63adc1518089056a095412881a9039a095c7144e2d81ee3a2246dc22b11b538a603f805b016e1bbc3f58727015e08ac995821305e20b1a662c6a10afe3312702ce8f099236a2700c177014135e66bc8ee8980f4e7c14e8e4091b70cdc50040f7980e0aac07b84691bf6236c774846f1b3137ee234846b1b334f9c76a40f7980e0aac0008d99180e0aaca42807f0002016c33e867f01ee37ec1cf82f10632381446d8ee91c0239ca702c07f00b639cc2ed8e01854202dc37787eb0e06016ca1c8dba9bf703dc60382ab290a02bc6a588db1d6e38047398df18f0e3ba26a5cd4b08ae39cc2ed8eb71bf61e1e33e867f066e1a845e745db9dd2115e2408eca81ef301c2ed80f71d6e37c42fb8e0481ef301ca42807f00b603dc70b85b1016e1bb43fe8787180e02bc03f86e31dca11ec51984571da9385e2418ee481ef301ca4280af00b603dc75b8e05815e19f433f8e05066e2f3c3508ee89c0b1b8c6034cfb8b5e16a494740f780fe19cc33e867f08fa3b5475b8cfb01ee39ca6ccc1a91b313806a4280af000219f429a8dfb8cfe3b3473c8eeb25720cdc95a8eda9be3000433e85351dc9115e1e184569bd332cc28d8c90977b19f433f8bcf178e146c5de4d8585aa028a07bc337053e2f2c5e780b70b5a16d434f86ed0ffa1c2c07b8164980f301c33f82ad000219f46c24d3f800219f4156867f07360ebc6fd477f83561dfa5e4c29d266124fe7748e470c4e187c33f84030afe164c49f894119822f2406a82a91cca0b3c11e8a98980f3adc05780010cfa301c234853508d217dc4fd8eeb08e611bc7628de8980f37c469f80af0c4e187c33e867f018e034c23f848308f628cc6a58e551daa164c2bf8cc1179233142d983651ce6301c16a82509be306a4057807f00b619f433f85f7079202dc37587fb0dae3b9472a8ee90d422f3c19b8e732902386471940f781f203dc9474de98cfa19fc7668ecf0d422f3c4a483371cd236ce154867f011209446d6c2d701a935566aa83771cc9368e774867d0576000433f839b0d12502c1dd4219816e4e4c09341598002016c33e867f05760e6c1cf85f107420bc42bd858b137a392c1158218815f02bc33e800102b214d26ccc1550cfa19fc0cf8d9d1bfe0c641cf4d8d811611720acc0af09061a142fd80010cfa034c33f81591d6e36161cd83af1d4d35e614d82a51c81352e23f8eca88b33b5477485b308b133ce6b183771ce50566a63815883af1c2c39b81d688b3100c313861f0cfe116472a4159815e19f40009357015e000433e815908d214d222ac2b908a9325664a853497bb19f45ee4cef80b615ec711822b1379325623f84831d9d05660ac829f00fe06a402d80b70dda1ff43858737192a3b540ebc337053e06a403f86730cfa19fc27f85b3048e23a41228be10b96002c0e881d903ae095c34e815f02ee02549478cef19e601340534bdd85725042519c4831dd1056605781590cfa00049ab4159815e00045198bdd0dc6056269fc0012759056664a82a7035202bc73981591a7e02bc0d4807f1a96000433e92851c95352e153805b016e000433e8d4b0112000433e867f04a2095c94286eb0ff61d141538e8504560b2269fc2a7035234fa6acc00500dd34fe03f805b016e000433e82051c8234fc6a5c0d30a6934fe04486eb0ff61b5c02d867f04aa07749908e16840b022402d80010cfa19fc2bf853501a6))) (q (ReplayFast.packedGroup 6 0x2dc234846d058d03de2ed80f705e7001c9bb4205815e000423e8d8d00564c346f240f7815e05c417980f7290a29ac9968e1705e603dca428a6b0cfe021c000817501fa03b401580290bb633e499693ef040a016c33e87e31d8e36dc6c88e6f006a020420e80b708d227ec46dc5351db51076033805b0dd61bbc3fd87eb0dae1c0c0388125084e0bc420e47e385e603dca428a6b0cfe021c000817501fa03b401580290bb633e499693ef040a016c33e80830fc602dc234846d08de4cba3f1c0af02e25214033805b0dd61bbc3fd87eb0dae1c0c3f185b31cd235f49fd803505e201c4213841d843a034c20e47e38dd61fec36b806700b6366c767803500e2109c2c7842081ef081417985db015e000433e83c911b64cb43f181ad01ee4a146da47e38bb60bcc10283c911b633e499687e31ad64e923f1c2f30792176c10288db125e1f8c4b3c46f1dd11f8ea0d8257010619fc043800102ea03b49a5817719f24cb402d80b70dd61bbc3fd87eb0dc21b5c38189670fc652bc04b8d4d00de09dca0b47e381061f8a4b3c05b1b523664720492f9c5a3ba246dc0af000237b45358dcf1bc2376c6e5808308de236c9e480f691b7038402d80b70dd61fec36b874504560384044867f11b600a412982570591236e0348089015e016c70c806f1b9200c401c81dd005e0f3c6ec420585e6176c0578171040a5214535932d19f216ac70b8a6b080635bc76a93ef00b6020c05b86eb0ff61c54057817100024d2c0bb8e730b66384c395c3a303891a6e6fd8dc28b573a1c72f85b31d210816057820501ee38cc50042058bb60bcc1e482050cfe021c000817501da00a49968cf90cfa1a6c29a82f30792176c1028087265a33e433f800102ea00a4076869b080635bc02d88db016e1bbc3f5870313ee0bcc2ed83c9040a4cb446d867f010e00040ba80ed0c56187c1928cf9080635bc2d5872b28361f8e12b87e291b7187c20186270b26020c76e8db71db64f74264892e8fc708ac02d93288e573a1ca558da91c0a020c09645ab840a021c9968cf90cfe00040ba802901da1a6c2018d6f00b6259c6798ee91d0e02040ea93dd0b551a6e33f80d304aa3872102c4030c3e189c2c98d6f015e37b45358de11b9608140d18dc6840b15fc04180af1b9e08ac070867d040a37ac3508a3885e71f8c5ee87e314021f8c000867d0a6a176c3f1869b05e6021c000867f02ea0074015872b1c96162c212472b8bb61f8c34d82f3010e4cb40008cf90cfe05d400e89bd056a00ac5d988db045627e452e84250e562f046db4a5d978236d2395c1d50102016c2bd8cef276611b43958dc10f560be49cd48db8bb63a1c742808311b610924decbb30cfa17c42c589bd1c96280452e8db493f32f046d348db9cbe236c0ea8cee85e72ecc05780010cfa37846e58535015e376c5ca8dcd03aa05c42d685b50106373c11580e119e2016c339867d0cfe03dc6f589f91c4602dc72286ef0fd61c9c9949331047a194c1798bcf09f313e4947469b8fc62f743f18e67265a28042ed8cf90c56187c5d983250d360ad44b38e871ad739446db8a5d84562f02500c0af000219f429a80f692cf0f0c2358083176619fc043800102ea03b4996805b016e1bac37686ef0ff61ff43f586d70d821c0c39388e112ce27de6d293ed024d259e33f8087000205d407e80ed265a016c0ea8011006a36046b5822b05f24cc2470c67f010e00040ba80fd1cbe35f49ef8e3c8d3719fc043800102ea0074014932d0cfa17c406a82550af6035c29a8bb3015e03dc34d8e871ca236dc76d822b09920be44fb469b80b6020c2358e731caa1a6c74447e38bb602bc000805b0cfe031c06680d308d2120c24094c701ee399c9968175005203b407e825505f61f8c7428ec71b6a363c04180b70dd61bbc3fd87eb0dae1c0c9ef8125277e392a3f1c67f01a6031c0008e6702ea00a406687e311bf163410f42fba9520bec72f47e38bb62ecc057848301ee531c33f80d3018e000473381750052095499680ed14020204315861f064a1a2446f88e08bb73adc2fb80010bb61f8ca4282ab17764f9c53547e38bb602bc000867f12ce1f8c04592b908ba376c01581748fc7259c2fb83c90bb60004315861f0cfa36cc9968bbb064a14d4154867f265a02bc0b8867d01ee3ba471686c70fc639446db86a105f22d6411e82cf14b938b633f8087000205d4076932d015e05c402d808308de16cc71e8da705f2049438287d90de202dc06f8df49b6702bc0008ddb14d601a46d949678bb6000433e853512cd38a62d98e7292cf187c2fb86270806164c1e485db015e000402d867d01ee38a4223808b08ba00ac1de83d1261a37646f68deb27ae10ac23986a1082e259c3be87eb0dde52b2714c61f0bee189c20185930bb602bc0b880010c5619f4733932d17760c941548cf31dd216cc9ee8edb1b6e1a847144bbb8d121a1c33f8bba94d702bc53545db8bee02bc0b88e3301ee38b4a4293ef1d76176c73985b31d363b5275dc0cd290a399c996867f018e00040ba802901da38cc234945105e2531c7728dbb1ce61324040812c9d57369ca358df49ccf02bc6f24e2d815e38cc07b80d3018e17dc000867f079238b46f2932d02ea00a407682551cce3a6e95c8eca9ccf531c70e4e3381a6031c0578171000219fc519847b1bca3b540ba85b30052) (q (ReplayFast.packedGroup 6 0x6ec163813d063a0ed411c84fd1dc905766f2867f02ba0224154825500020814690845902ba08d41028d552902389401e8e4700be17dca0f8eb300fe0f2433f8089055209540e68ead07860a4c6d780f3034e004436087fd0dda02dc06d8dfe852700041498d20840b19fc0ae808905520954102817108b303a400f8019089b10f403c429382ba022433f82a905260952102c5f70c56187c1028325066a3b5220ec48f25250cd630f86270b263ba418c8d6916fe11445c642f3890a0352102c61f0cfe057404482a904aa00a400f862b040a05c2163c61f0c4e164c000867d1a2a34ec694852f198a34e2149c029003e18ac30f8205827a0c7409a415d840a17dc6f2815d058e3adc315861f064a19f433f8337052639446db8edd05f22d6435092851db50a4e19b84030c56187c192867f05e60a4c19a8bcb0d3616cc17c8e5c866b100c179867d0a6a0cca149c47f05250cce27e813b05f2396a179c3370cfa19fc5a88b5509fa16cc64a8eea858f05742fb8de500020b1c6908eb31dd216cc3c384fd1d723a540a4945c858f187c2fb86270b2605746f2862b040a0c9433f8337058e39446db8edd27ba0be45a942c782ba17dc6f2862b0c3e081419283370cfe0b1c5e58b510b660bcc72e42c7866e0b1c18cce5505e70be46dd42c78cfe0b1a0aec5f71bca18ac30f8205064a19f47328e6f1c7a369c73e82f905e6100c942867d1cf205743508b8485e739f467a86270c3e19cc33e867f1cd2164c69f8b5316fe2e445c6833509fe1a7467d42cd8d3e0ccc27c42c788a22d52102ce730bee379416382051d6e37947748ed5066e100c33f85b3179613f49e942058c3e189c2c9820501d21a24343867f059a3acc7238ead1dd224fc2bf85b317b6056c9e089cc859b19f419b82cd1dba275c35088da859b19f429a83370cfa19fc77485b317c21a8437942c79ce617dc10282c7027a3a7a163c61f0bee189c739820505264f242c985110cfe0b1c7238ead1dd215fc2d9878717b6056c9e189cc858f0cdc22c93d2852712142018ed51dca13f46a542058002189c30f867f1a2a34846978d3b066e16cc5e5852f2792164c2268d2882e300046994159a782028207bc451047102be27e8ea8800319f433f800101ee05640b882b707360e7c1d082f1063202bc1028d9d052611ec5dd420585e602be07b8171000219f433f82b7073e0c2c1cd86890776081407b8171000219f433f82b7073e0c64178839b074252145dd80af14660a4a102c0f702e2000433e867f056e0e7c18c948502b24e444de8a6a82e303dc000867d0cfe05c40458e6702ea00ac22e80d308f60e6c1cf83a105e20a4a0b8c0f7000219fc102808702ea00a49d48205265a0b1c77480af82b202bc0b894070b664f82163c0f7000219f433f82bb07360e7c1d082f10dea0a4e33f8087000205d4076934b02ee4cb40ac829328d606bc70842939b4206946e04205858e056405480b101ee02bc000805b0cfa19fc6e58dcf04560814044933b0566095412b839b073e07349b84205815e056405480b101ee000433e867f14d60b346e6415982b20bcc07b8159298e0814000867d0cfe0adc1cf831905e20e6c1d0948501160a4c9a58175083a2eec0bb80ed08fa3aac1508ee88527000407b94c7052608160ac808b000219fc163820502ea00ac22e80d308d211f46bc87e2840b056416392b901ee02bc02d86270c3e372c6ed8dcf04560a5c1028ee90b2611cc2bf8cf710de4db20acc0f702b2000433e867f056e0e7c185867f1cce000407b867d073e01aca36441d8cfe021c000817501da00a49a5817701ee19f415b839f06320bc41cd83a1290a019c02d8bbb1d560304234808126a202dc20e8da0852719f433f82b7073e0c2c0578dd282b303dc315861f02b20a4c9968cf9082b1fc4a5283af06410a4e06f80af1b8d056607b80010c56187c33e867f02b20a4c1cd839f07420bc420a8087265a4d2c0ba832102ee00a407683af04aa301c75544158cfe03dc000867d05260e6c0578dcb052e4bc46e7415981ee000433f85db010e05d401493a90d7e0b1c057817100b601ac33e867f02b23ba42d5847308de4fc42eb85d90d8e08ac502823d278d056635f84690cfe176c043800102ea03b49a5817701ee4cb4163867d057617c41cd839f07420bc4755815908d610546db46bf8bb603dc3f182b30d7e02040418e6e8d7f02bc0b882c701ee176c3f182b3057616ac774805b016e1bac3fd86d711c216cc35f8e508fc719fc043800102ea03b4014934b02ee4cb407b805b0cfa0e6c1cf825507420bc47558081016e1bac37787fb0fd61c5438181c5024a36822edc2c701ee02bc6e78de11b96176c2378da28bb708ac0578de1010603dc000805b0cfa19fc05b936d0dde29ac6e687eb05761c9c9ec839e858f03dc05780010c56187c33e867f055a0e6c1cf83af284e0c8207bc0af000219fc07b8dd5010e05d401582c708b63aca163c0af01ee50ac6ea867f010e00040ba80ed003a00a42ed8cf902e2020c1638e47290a399417d85b31dd20ae43f1892f035e3ae44dec48317b924be02d841d016d1f8e234846b08aa3ab220ec05b0dde1fac38193bf02490b1e05780f728560b1c0d08dfe858f176c07b8e81015e375433f8087000205d407e8d8919f24f7c36b87fb0dd60a5c041805b0cfa) (ReplayFast.packedGroup 6 0x4d2a2d8c0ef024902d675b8ea7001e02d403385b128a200a498681b7265a05549d885db029219fc343867d0a9217647038db71dae3b6c29c84c316ea2efc1b78c9c8bb352142fb85d88bb702d4a4280011a5e175e68b85f70b6634ea2d8ced5010602d4155817101d2003c2ed8067064e51f412b814302920bc4a42932d0d0e19f42a685f70b62259c9c0821f1b760734295805d035a175c3d5873d0fb617641218e7d1cf21a842f145d99c523ba227fc02b07fd117633f94708793000468f40b59d6e003c996862b0c3e0c9405a81552762021c34486870cfe0f241bb82a909fd0f26007932d0c56187c19285f707921a242ec83b508b9176e02285da88bb055422e93b08bb7021c34486870cfe511a2ecc0b5028603a403185d9008601e41e580e90086021c6c245d98d121a1c0cd934b036e06740aa93b1265a021c34486870cfa19fc35f819b02e603b42ec8e511c0e3b746db8d911db6357c17c86a102fe266a2ecc21701061a6c4b380b70dde1fac381812505f238f42d98e5c8baf1c1c09280ef1b2913fe12a802902e6066ca22814308bb03dc74f43cb8b4a0cba10bc05d00be369205ac15527624cb404380010cfa19fc68a8d2f1a0a0be42fb8d3b0b66345c154825500524c3422881b7170a1a8469c400f801e3792056c1db0572019c46f400f9d6e1a2405683b7016a521403380010cfa19fc0078d2f1d0e381c73783cb07460cdc02180e5174a2e8410b89bd1dba17549c08b9e86cf076c10043198262042a007c0ad001e4dda0ebc0bd018214d2007c0b508aa0ae40568689076e075c0d4948505f64e2c033868517ba031c060848306ce39cc27f80430bae1bb437787fd0fd61c2c39b877d001e0c6410f81db0bb10c6622a84ff00ce15ec18c842700f10c6634e84171d95075ea4280010cfe345c68d85db1a1502b675b8ed50bee117405a81710d8e1b8c19b80ad01d252142d882ab00ce1a1c33e867f1dd216cc5e581d70ffa1f542f0857b043e006418c46c7816a52149c5845d0bee05c407481a90b62019c37183370d8e1bcc23f844d087a163c00d841e8de719fc6b780b700c2239c2d98ece8d8f0cdc07482ab00ce1bb437887fd0fb21cdc3b286c705b6095c1229433039a074410f9381008e16cc71d46c7866e03a40d482ab00ce0e8416a8e59290e0bc49c0801928a11afe705869f81b6358a34ec46b1d95117675b8ed5016a17dca42845c89ff018476544558902115205ac0b51bc9115e044928c816b02d475b4333856a17c2149c063008e01e2120c4ff251d057638a81c48277022434486850cfe4d6c12840b582ba4ddc09d867f056a022412a81dd04a2095c0ae8bb3035201fc1208e511d0e38bc703805f044e0e8c07180b5265509060ae813b01120ad433f825503ba073400f80190cfa090405e80d10be20a4c9c080011a2a342c9f293f900be0e8c6a94293803e006400093811a350906342868901120ad433f825104aa077414881cd003e095c5d981a900fe000405a82410906035407282931a3509065d981a900fe3a2414980e501aa12049db8e5500fe06a45d985d70dde1fac3938689076e18ac30f8241064a08e427e83331c72089c109424180fe06a45d985d70dd61fec3a2845709fa04f412044579c2238e40718227286d0a4e0008d151a164f949fc805f07464caa09dc15d02760a4c0008d2f0cfa034406785f1017a032434483b71c0e4e0c1e542938c56187c09d80c9017a034433e80cf0be2115c0dd829288af1a240ae83b708ae4e0c1b3413b82ba04ec73783371d0e1a2433e83b71c0e0e8c37a82178cfe2e7433e8ba5042e3b6a1e5ce6f1d0e1a24342867f0795176e19b83a3174211445ce45d98512028a27cc6f1016d116609e832486cf1a2434386850cfe0a340cb8459066e13e42ec84fd1c220d9c6b345d98cfe2e7453183a304b6351a27cc67f1bee3544747817b09fa267222cce5f1a9e37d473c817b074613f44d14457800219fc68b8d1b1a1614bc19b8456827704ec71e833702ba3904344867d0cfe0edc6f983a3173a13f437a8e5a84831a24315861f063a0ecc11c413b82ba05c45d9867d08b21bd4072805f035201fc739833703aa175c37687fd0e161cdc1208257278a13e40bb816302be03cc09d45d79d12382c77280e3296113e607293ce88b31a240ae83b70d0e19f40cb86f50d121a1414686870cfe152473983371dca13f44ce8bc7173a298c04a81c31a8d05766f2815d1d6d0816021940e82bb3b54102815d019e030c34486870c56187c33f84f9064a175c1bb8255032e11640008d151a0a342c68082f902f6265c22889908baf18ac30f84f905270c9414945ab80be528a27cc15d037617dc10280cf018619fc0b8845d08b2095222ece731dca13f46f843198a5601e4163c4f10a990a4e7398337063219fc149420580fe05740ce93b70bee35bc1e482051d66391c7748ead25360f0c2bf82c71b5e03cc22e85b31cca3554a408e25007a004436087fd0dda1dec05b93af01b64e7222ec61f1c8e17dc7748ead0afe000469086270b261a24343867f0f0e2f6c0ad89cd1d2a0cd60a18194858f391c2fb8ee91d5a15fc30f86270b261a2434381211a8637fc27e87870b6639946aa837702f6065c4db42059daa17dc30f862b040a0c9419a429396aa11445a8420582ba17dc344862b0c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x91439e87ab0dd2025c1b1c17b220905d617c817520e10b3617d82cd05f601fc0d48415233646447a390831fc60a6419b805b04b609141b18738882b06a403f805f054610547b091c7211e3fbc19b81d501e6036401982470e721cdc3f587fd0d8a1c9c3768011043602dc1de840f0af611a48f9842580d2109220ac2a300be06a403f8415066e075412387390e6e1fac3fe87270ec24cc472c845584560e8c7974415854606a411cd08d1eae08ac11c4377a72a1d8a19ac51f016d0bee8d691ed21d6475c7ba8ffd052e01fc0ea822b01c2096c9cc8242859b435478f90e31f76436c02f82a3045601f412d8724847f085c123423981c22d9210bd4670e1d05d603f82a305f2423c789908d1f4e08ac070833703aa096c9cc824682b31eac3b340b5a3ca08ac7b540afa3460be484940a1801e18ac30f80a1265a1052050c00f0cfa19fc050839716ba0284057800f287a05641e440af816a379400782ad0cfa19fc050839f037a50f43448687032e085c0578cc9137234f40ba81450a8e37a2057c00f0cfa19fc1cf81bd015d085e000852f042d02d600780a1287a0f2405a81598086003c156867d0cfe0e7c0618397263e361205ac00f014250f46e980a10d121a1c0078197016a50f4156867d0cfe0e7c0de83971cc6152416a8159133a08f44bd415982b205d6708817b1acd056633e8bbd047a2a7c54a80f78a362a2a05ac00f055a19f433f839f037a50f405740a1801e0ab4315861f0cfa19fc050832103720e6c5ae80f70cfe003c156867d0c3e18ac050832103720e6c1af8159016a05d428886890d0e065c339867d026e34f44e882d512fe172c9ea89cf027e4bd20bacde50d121a1c0cb81371a7a02bc4dc41598c3e18ac19080e9010a010c344868702b102d6007861f0c56028419081b90d121a1c3138197016a4f242fb85931dd237942d98e3d1bea353c734817b0afe11444db40b59bca1a24343800f032e03dc33f82ad0cfa187c31580a1064206e41cd8175016a08e470840b58d121a1c0cb80b5047313f441f81371a7902d673c80b51acd05d6705800f0efe03dc30f862b01420c840dc89d902ea003c30f862b01420c840dc82ad13b203dc07480d50d121a1c0cb80830cfe398c2d98ee909021afc9db81371a7a267411f935082eb0ab4074877f010613f472d8e791ace017c14e817b01b64d4207bc0a1079102d60bd82d5106e20ba050c2f1001e0ab4041835f0d121a1c339867d0cfe0ebca4e839b1b3a030c0de80f702ea3794050948106ee4cec22e819704ae006411c940d028634f44dc89d1139e13f4a48846127a9028617881750cfe003c156867d075e0e6c05e80c30d121a1c0b880b50086050c0ca80a0816b19fc00782ad0cfa0ebc1cd80bd05b637940de82bd06be1a2434386730d0a065c1478047281a050ca2c8d3d0c6a26944dc80b52921085e0008d0b1bca1a2434381971a0205ec4dc417581ee003c33f82ad0cfa0ebc1cd81bd293a367410b80830d121a1c0ba948106ee4cec0cb82570472050ca028d3d0e061fac3868de5010603cc2288160847300046838d0b0a5e343c68080f3007a05ec06d809702c21b84102c7fb0e1105d6007867f055a19f41d7839b037a1a1c0ba8e73053a08fc6e58e5b09fa15245de41758cfe003c156867d075e0e6ca4e817501ee06f40418239040a0b3470542058cfe003c156867d075e0e6c3448687066a0812166c0d11b3a085c3448687032e1a7c0a194051a7a1bfc38287fb0fb21c5437894a7038a232405b42398d121a1c6e68df51cf213f40a481430a8e39dc0ca8d570a7226ca0bac0010bad03de007949d1b7502d62309294801f05d474f800f016a05d40aa862b0c3e4cb418f93b10d120ecc07b8e9482eb3adc34480b5076e003c99680010d0e05d46978e871c0e36dc0a180e30746052476b8239036e3b6c2a384c30a722fea11cced7265a36dc6c880ef00ba381c9f0934b02ee071438c87eb0e06049c261945d1db505d605a869d290a0bec34483b7001e08e40a18149059a01740d68175019e06dc2da84551ae6383c70880ef0986176a22ac6870a8e06b42d680e3074611522dac46d296d115602e8083010e19fc22a817302ee4d322d6c67d0cfe3a3474784c30a722fec5df83651939115602e8067005203b410e82f10bb204920bac00f016a1a241db948505f608e416681ad00ba021c343867f269605d40cd80ed01ca16b422a85b50bb7049c2ecc7050fb21bc42ed45b59c1e130ca2e8e108b5b019c23480d50572259a22ac00f269605dc05a948505f60b340d6805d0106115407183a32699115605a8e88859b020c05a948505f61a241db800f265a36846d483a3059a17642358cff08aa36d2166d48500c223cc6da84550d3508e6041932d0002346c9f28d051a1601740d683a3059a340c07785ad036e34e423680b70dd61bbc3fd87eb0e2a1c0c0e58125024e0bc428982388b5b00049968d0500ba020c33e934b02ee071438d87d90de202dc234846d0a6a34e2166c0011a2e346c67686890ce619f4342867f281203f4680828d261a096ca128a6d036e29dc52f85ad0b6a0b3469c469d9d6e3b5400780b5265a18ac30f83250d120edc11c815508a24ec22edc083016e500474445d9a65a36846d481a301c60e8c05b86eb0ff61c540e581c51b7e14e40bb8dc1036e) (ReplayFast.packedGroup 6 0x1f223a4c7df0f111d163ef87828e831f7c3de46c9901e1b2239ec80f0f991cde40787c28e6b1da43ee472b8f561f6a390c7ab0e411c9e3ec87a88e371f6438d46c18ffa1b0238fc7fd0e3d1a0e40586828e4b2024341472390021a0a388c8070d051c3e40286828c271fa4309470b8fce184a364c7e10c2511de3c68476879b1ddc1e640118d920042362c6c500211b0636080108d7b1af4008451f81be016c28f470985660df412a470580be2f22381c0f300ba4d9a37fc50d25d51bce03394508de319e440646a78cea1a9a377c67d0ea91bb604492ce8dd7022496540a7810a029a10ec0670439116e045845a8443019c110421f80ce087a111c067044509560448254849b0224126424f8112093a128c08904a1094e04482528d7719f435d46b98cfa1ae235ac67d0d690d2633f83488d6719f435946b78cfa1ada25cc63f0971107e034841e826b019409a409f810a027a052c085014915e631e8578897f18fc25f44bb8c7e12ea25bc63f096d12f631f84bc80f3018c03c46718c7619c21a7c67f069d0d2e33f834a868f19fc1a34109810e04220b7c08702dd05b6043816c82e7021c0b9442180d21082211c0690845028622380a088bb022422e46e387ae4a8a36dc0472531089603382248d8f000469c46bf800234da34fc0011a5d1a760008d288d37000469246738002346a2edc0011a2d17660008d148baf000468745b58002342a249c0011a0909760008d0282cb0004683407382ca01cc8d691ed224243ac8eb8eb11d5e16d47ba80b720be04e490140b78456038c0cf81d500fe0a5c02f80f102f200d49ef86d70ff61af438487230e6a004405b816127664cc4121855509260ce4329825c8b6b04f490145ad8ab60f8228fd47900dd064e12b81fa80e7059403990e32336471c03f81a9066e0a8c0ea82470e7a1eac38891e5222602dc09c9058816f01fc078817902bd01ce0c9816500e6436c8c88f570352442c1d180b720a604e48e840b781c205e4a3c93de816b1f7c3a040738326059428f80731e3e42e405b902902724392039c1d501020a64032833700e6091c39b87fd0e8e16b409c911b1ed602d4a4d45ad853216b228fc2991e8e435488280e103520cdc1d1851f209e04e48d140b78456038414c93df0db61fac3a4943680e70a6404081d5066e091c39b87fd0dda1ce43f587270db61b140d4805f01e208fc0bc8f2f01c208ac01a80b72766004403984690af60ef42038427083e44a22d6cf09207a038411594368a3f05e40ba81c486c703849ef42bf86ae0a220c9c165032604f48f2419382ca0afc1b1851e8323064c34a81908a3f04f48e844fb89f605ec0bc8f9e89f73f3c0be903c88c3020419b82470e7a1eac374823f0006025a1b1c36308ab04f4872436383aa0a641b1823f01e2105609e813720b50d8e09e813705fb446c0bc905a847f02040d48337047e057a15fc13d234505d6040871b0e2e1f643fe873b0e160afa0b2c16502ea46b48f690eb23ae426414b807f03aa448407182fd1ffa096c0bd82430e7a1eac37480970076417c0a1920285fb480c02180e521d6075407981a700fe0a5c02f806305fa090c39c87eb0e0601e40a4843d024e48ec262923285fb010c07280a28473089c164417582ea438c8cd91c7211e01fc19b82a303aa0bf20bac17504720d8c86d908d1fd6037488583a302f60dce0d481d928d207121b1c299010207541b190711f4e06a419b80dd04b6091c39e87ab0dd21c4483b817b012e000c0af436383aa020414c83631f7642e406e825b0746090c39b87fd0e8e0b2a1b1c1d501020a6419b82fd848e0bee39c82458fd61c0c0ec42398532464486a90831fc602040d4833701e6096c122873d0f561c441b1815e82eb05d411c90db211a06a4072829903b21bfc3fd87150e8a442c07183a3038a05dca2d93c4847308e483882fb01c642e217dc2f9035a075414c90b907460bf43f582fb21c90bf604080e50e321ce40e2824302ee095c9e242fb80be1c0c2d882c5828640a211cc1d50102017c14c81a9066e091c39c87370fd61ff438187270e2e1d8411c80e320ee0be499882c51cb108e60d481d9212641dc1d181c502f2050c80b41d98352017c17c943882eb43540ba80e3220905d68c8804301ca0214700908301e606a419b808102be1c2c3fe87170e5644120b2c1652471028e0428257014505960ba8239233646447a390d521060a64040833700b603840d480f305f60bf417a841502ca057c88283a302f2413c0ec91bb08aa1cdc3fe87170ec2072c1b985370d3214aa22ac04b01020a641238245039a074412b81fb2281076607980811c9a393c27d8335048e09140ec825c866b1ce439b87eb0ffa1c0c3768335024d105619b808105321c3c3ec873b048e09140e681d104ae4e248a042fb8352038402d833701020a64a1c86ff0e0a1c0c3fd87d90fd61b5c17d873b0ec609141608e5885f7016c040939b0f561cf46ac824684730a8c11c82f920e2423c789908d00fe08ac070833703aa091c39b87fd0e8e50dc83b42cd81e2405a11cc2a304723c7c871907101c208ac0d68b6484730a8c02f807f035208e419b81d5048e1ce439b87eb0ffa1c0c39387612662396422a9439211d08e60d482a30472471a0bac2fb059a05d48cd91911e8e43547f1829901020cdc070803304b6)) (q (ReplayFast.packedGroup 6 0xabe02f82f90b6205d681481638286439207cd1b9053a0754040805f055e06a417d84151a5634b47ba8f2f066e08fc2308175048e03e413081c70e764f349bd948d0ffe1f9c0b14415a47207543e185ab08290bee046829d03aa05ec27d8f2f22420cdc1238739272a076409b9076855f46e414e81d50102017c03982fb035227647ba8ef91e5e0cdc2d5808502ea091c78981c70e764f34032853726f652340b184690a2a3e1c0dd92af01aa3df415784731f1127668dc923903aa08fc2d580f1082b105480b81432125275e90181d5047e03c482d42fba3723e1414e81d505f605dc3e342fb85f63ff20d4c1a9033e448217dc4fb066e04dc12382fb1f4d08160bb9415013e3cbc02581791e11002e0de8394800b002c36b806f0006001411f400b866e0a7c10293f3133a002c12349cd80964da24dec0e71347013446d499d866e06a40af499b873a265e17292b291bf0d6c2e7828e91b709f49f145df837a177a3f4c1c50fd21c0a407c0fb02691fee29c81c68fb74f6c38b47d9806605ec28f47c988fe10922efc2bb253d0ef623f8422858b4fdc0e3428b88fe4aaa039c0732439099609b909280e701cc8fc410f84be1f6a05bc03301b21f62039c8db00e646e414b913101c602dc86d8fbb03aa096c121873927ea043c78f822b006601ba087c29721b63eec0ea82c501c605fc01d8996816f0a2c05b8feb006605ec7358e6d0456067c071851f00de1b5c36c820527b64cf404b82650d061d7c087905302724234079879724f2057a087c0f1021d02de14b81d5016e00cc4ce40b78456067c03f80e3052e356c6ae80b71f3e04e47d380f30f923f741de8039200215dc0fe82570ff5104e3a48464877b075402f806f0dae4e149b187750d7a1e6c9e58469077a104c407428b8516477a23bc2f107290a2e0ea82970516237c23b89bd133600ec0a1906688ef017c14b81d511be000c0cf807f01c6402c12d817b0486085c39c873b0e7e4f34198939526f61c6c39a948d0e06049c0b081c7038a0bc41078335091e14041d087a50f3e0e5c3d686990a76177c262847691bf2674805428b83aa237c4d1828b137b3be4789803b02723c22145c143051600ec4cd49a391be075414b899d1df2266e09e8fa691bf075414b805f1336268c079807f01c63be412d817b11be090a4d1c14303aa0a2c01d900a8517038c1458f9e9337075414b899d1df2050c4cd499d81c605ec4cb499b83aa038c14b84fb2016265e12d87d891b7236c8fc48fb8dee043a142c58b08490a0e14282830d2d236e8dc88db11f627c24c8d3eb0ffd25fe1e792aa92cf0bc4197493f8e6a178a497c02d07f523ee1158f8491e714e426181c728d2049a46dd1f911b6477a473c77526a5236e87882950102010c0728073237244c402f81d501c6050c403819f11b51fee07187fa91c3049ca50816091bf067c39d93cd26f61c6ca468161038e11a428a85371f0e06f429648db8e764f349bd871b291a23260cf906702f203c40e381610a2a23240de9264919314dc234852d24c91fa617887e89007200c1ca486f803e07ea41bc1d526c64fcc109824705e20cc41ca480f8af61094802480d86724a3a10bc15f042e091a405c04d26d120261e7841e900f028c1214805a67a043a401c2bb0d651f1e02193688517096c3e3428785161a4c1434437879e10dc1fe48018d620aec1ce47fda54a15aa3fdc1d50f8f0a543e347f38aee0ff23f5c79f0a011b9e04b800504851b96079819f0dca1b843739395040a1c6c092815f038a0bc419887e987420e5237dc6fb021d1f9e3cf85150a011f9604b86e527ea01ba3f1c19f02f200d428f47e1879e0ff23efc04b014d1f760e880370486268403747db807a07443ecc09728c6090a3eac68307ab1dcc1d343d387aa0f4c31947d384ae027a3e6c06f26821c0a3e4c0e1052a09640e887c7a732090a3e1c17d0e511ef639287770a751ca6078823e8e0b1c1439492a70e050c6e18d862506450cd60d783348d8706ac3614461853e118236ac6750da908fe14f823e8f770204a1947b58cea4f523d9c07d28dd0e6633a83988f5719fc95e47a997ce49d22d8c1a10b611e9e0319380889b01a4226479b8342524a3cbc1a11c9114be000852e8f1b01440fd478b8cea4c5a3c4c67525dd1e1e05f93788f0b19fc95d406f80b601ba038c05b00e101d602d80748b7b19dc2de45bb8cee16ea2dcc6770b7116de33b85b68a0b19e428245018cf214022b4c6370ad115ae31b856a82bf01fc0af421380be084a121c0810485058603f8160882f018420b409780fa025a20cc0610831058e03f81628437017c10d421580be0852093c05d024d04a602e812882570174095412580ba0492252c6390949128e31c84a2894318e425042478102091a333c6350ccd1a8e33a86a2867719ec19d45078cf2141a281c6790a050cf633d833c8cd718d4335449f8c72127a352c6750d491aa633a86a88acb18dc2b245678c6e159a3c1c7f30fc91dfe3f987c68efb1fcc3cd47538fe61d4a3bdc7f30f751c8e40187228d8b1fac36246fb8fd61bea3bac7fb11f51af63fd86bc8ee71dd43b9475f8eea1d7a3a1c7750e851cce3ba87328e271dd438947778f6a1eca3b4c7b50f4d1d9e3da87968ecb1ed43c547638f6a1e1223bc7df08ed0f363ef83cc8ec31f7c3e947558fbe) (q (ReplayFast.packedGroup 6 0x15442dd44158916141a207c2b3068a5072004d3bb00120852205c01703f50f9e2c187550e150f6e0279368879b014410043718076017406d83350b624e14370433582fe025a17ec63d0401056614c83a3285a05641b842fb8a16066a166c0390856105c3bc807084cb13c42a54247812e1f6c0e3424581d2085e0249296842706b417c8124840b110c03c41d9809e4f8a0d4d26508e2495209bc27f0d2d03e62868696815f197c35940ab87b60f643194005800a477a039c0af24050016002807301be44c2054c3d307f101ce8788005237201cc07c80a92262036c80540a99f0a487402182ad03aa02a405580d7075e04f416d814904ae090c39c93952142498c0798127098a113492a40f9826e03e48dc8005015606a47b58139042d06a60a192030b56099209bd1b9000a03e40d48f6b01560bec0bb8137042506a60a18f8481f346e40ea8005015603e40d489d7027a48e40ea85ab059a08fa0d4cf750e523c2207cc1d501f20cdc1238739272a07640d48205027a0bf2109c1d50426085e0ea8f751e260cdc0ec9431048d084e7fb941504ae090c39c9203048a424a102cf0902f23cba0d4d07702f2405a07cd05f02f24482059c5eb0d6501d60e78e19267e084a002d1df237201cc07c800521e201d40cf911b00ea067c0d580b3033a0ab414e81d5075e0f34899830d066a0e7419886990d62091c89a893f0e7d01d614e81d500be06a403a8229243a0d7c15e8205017a0f9c8059131006605ec10b80b700e2098436b86dd27e61c6c12381c50cf63b4494a43e7875e0ab4040942d2776527c3959395048e0cc419a839507360bc434c87030bc617dc8524217884e081406080bd075e0ab4805913102f602dc12b83e7081603c4850821706620cd2205c0f3042e0cc41ca88fb05e24e142d843e7a302419c2fb878d24ce00b40fe84730b2a107c92a4205875e0ab416d8257201602dc0bd913080eb06a40ea829d00ea090c102824706be19ec15e8ff722361f641308e9d252908160ea829d00ea090c12b824706620ab41d7833505b602f441b83950dae0bc4037870500663e9a0d4c2ad07ce1b7438d8205045206a41d083af22d2446ca3f93d0840b0a741f386d703aa4fcc12182570816446c207820520b5103e073810e88170f9c36b829d03aa4fcc121825701ce0ab41d782da87cf039c1568e1903520ebc4d191688353517c8c04005800a43c20bac3b10d2d00168dc8073000a039c0ba9238800b001491c41638bf21a5a002c073237203e4002822902c605d614e81d5066e091c39c873b272a4dec0ec8175214204e490e417589f62674078906682c705d414e81d5066e091c39d937b02c6267407890670096236c8c0416382ee4f4487e8179139a411a002c1a9237203e414e81d5000a01d41238337247101d614e808100be1ce49e693f527fa52340378075279611a401c8033084e102c2bd900110124012002c073237203e4002829d02c64484102810f20bd0816078803502f21be40374005853a0754040805f066e001412381770e724f349e893f527fa523470c806f00ea4f2c2348039084e102c2bd9175101245e20bac9a322e1058e12b827d0fba45c2087c04b27c503e68dc807301f243c40b18f85055a05d4046810f037204f4102813703220f9c0cf911a87cf0a7403181d50102017c88d83e70e2a07141d082db04ae090c42393cd01aa11a4a4643e781021dd4234884701a9081609e83e6821f0a740ea83cd040a0f9c087840f037a424c07991690db6446c20a921f11e6488220ac29d010210ec910921308e21b0a207c1d5053a0f3410283e7021e018c2079093002a0094156829d03aa03cc10b833122d2446c0fd825704861ce439d93950e361fa2207c3cd055a0a740ea808100be03542348775291a1c549e6824704860cc412b840f05b64dd483b43e782f6446a102c08d055a0ebc0a182db09f6095c121949f0dd2025c01d906682eb0a740ea820502ea3f3c0cf813709f63e7c078821706623fdc19ac1b9055a0ebc186839482eb06e403182ad053a0754040805f010a04f406a84692236067c0ba942d09f205dca4f871b038a52ec1214205853a075402f83cd040a3e9c7fb80f3055a02041d782db04ae090c39c93950e060bc40a184fb042e0cd4198800b201908161e683e7040a424c021808500c60ab414e81d50102017c07982170662103c0de9221066a201a207c29d0102017c06a846927764e5438182f1082a446a102c3e7079a0ab414e81d500be05dc102817504ae06f41218739272a103c849441581aa4d3c1ca440f81e6049c88d9221098605e490f814520b50f9e04283cd00c60ab414e81d50102017c1d7814305b6052412b82430e764f343e3937b0e3652340bb846901aa06f41f3833520ee1fec85143358e764dec079833502c10f9e4649132879b067c0d39076855f0e6c1ce8355132d05d60318081010a505406a825708d24ffa07cc07301f2058e0748f8481f346e403980f921d63c7c20a81751f7642e40d18ddf1bba0a740ea808100be0be40b19029007605fc2d880ef0e021c1c953801127b64cf49e6933909f21b9c088821b04c20f9c2468555081e0f343884175882a42e40ba90c90086236a0bac2f9055e05dc0ba805f0b6200fc07788050e010abe14e81d5282a095c1218739272a0abc20ac45520e1) (ReplayFast.packedGroup 6 0x172c39287230eee1fbc33284db12660b7c11e8d0f21b2422c7f391d106da0dac047817b19e611b429f482ba06a40840bd8f9883030cb446181811056206c43e86490cf618d4a2785c31111214e042801501120094100828e908b34e4685833710e1210e0428089051a0a1c2e88d329057060443f881b86ae021404482d51a7906060c088948eb7021404381998a1a046c0cc475386b2346a237c46f13b5113e395942c889740bc0bd8f9283030cb44618d47010a0224043889d0302112c227882b10ca056c04a8fae889f009412b801503f6113c0628025043a02e400a808922761d6c8a3822b0ea63cd23adc087011243040628025043a0ebc6a8444f818a009410e80890eb6206c8c98085011208a42278f0f1dea0ebc7aa8f2705f205ec41a481b828634e4419475b817200540448087219e08a478d87538b4201e2225c18108960cb4461889d004a095c00a81ff0ea61d6c40d88428eb7095c012801503fe1d6c415881b90a602240438d5b21811d6e2e4808901161a4404381f3218245448ab88a90b5e159c3e0874304d20af42fd475384ae009400a81ff0302351c19688c3113a18d406280c30112174c40d88570ea60e641cf895f03e6452a3a9c257004a00540ff80c5043a0224043875303e6430489d8d5b106a179c10788448ea7235432482df06761d6c3a98303041e179c4ac485784ae009400a81ff06be214c0628025043a02240438d512181206e12b8025002a07fc062821d0cf6022442b886b05be172440d833b06be214c6ab481b8c6a26420c0cd47065a230c44e80c5004a087411e881b075e19ec31a88d7108e22a4438810d0b9602540c0868290e302140438d4b1a15206e11e832d118622740628025043a095c00a881b1ac6353c0ff878d11ae21c44238d43041e16544b0481b913a08f4454444f8452089c7a8444b9a8e0cb4461889d04ae356400a802503f6357c457895b1a5e0314012821d0116021403d80891a42173445e8853228e356c8a88fd5227643dc83e8297106a206c415844b089e024404981a101e6081c9aa4d5f915e256c69780c5004a087404483af1a4217344298d519aae356c41a4d2f847a22f24adc8af1aa208f412b8085002a00940438d210b9a211c43881ff1a5e256a6a8c089010e4372457c0850112021c1d88d5f115e35446b1c085010e097c12c8fb0915f22bc4194d5f876220cc12b8015004a07ec6a788af82b62292429c85303e622ba6aec5510acd34e60448d391aba05ec0be90329abb34e404280891f2e05e47e24d5b810a02247ea817b21ed348634b8d2110662294042808702b635046b6817f1b89356606280c3011619f41cf800e9a5f02540f98faa915334bc423489d86b202140438d1b0322043408d87e78cf618d4454889d114a172c3f34d57a29641f417c913a9aab11442804d5388a216ea6a8cfaf04c6435a6a7c0850112021c7d590c104b6430a6a6c015004a07ea6a5cd4305f24054836817f1f49351e06180230269350e0428087215a40740bf8fac9a7f0bf41474d3d8b9e0a323aec7610eb934ee38887410ac934e60428089010e3ebc857817f203d34de4a5836f11a134ce00a802504011b0e36185b89a5f056c4a14d0f8cf633ea685c085010e342c6874d2d8a2e4a4a685cd0b206e05f47e44d2b8eb21d42687cd0f216534a63fb927c9a4b171446b4d218046005431f811e9a3f145c2814d1b810a021c28581969a2f05fc0bc8fbc8fcf138424587e70e1d265e4cb849e9a2b1a541dd4d0fa04605fc7da4d0b82f205ec7cd4d0782fa3f4a682c2b103c6087a681c2ab19ed282650b83eb14113406301860d099533fe33a85c50baa4c4267dc5c5047a1ffc9f5833a99f307a40f5863299ef076c10f4cf580be073c35e4cf381e60862678c08308da1dd2677c0dd01c63bc2676c5391f193316073827327c532560da834502d9301e32586a497cf120421142a98552093a5eec2a904de07741264bdba6321fb25e7d2890ccd2f2e2a8856a97930fbc1f48904860f513493e43018602181c183473183aa025ca318730978f069c079815e977f096c1b1944b012d2ef63bb87249777022415980d49767041c9854ba58d821b6210cc05d043126864d08730973b07543984b9580aa15dc100455f8abe2e16330863296ff06cc081813487af11e41eb4b6583424e5c0954b5d8b722d661af8235068d2d4630186a2952b039c9f14a8b86f20b941a34a7786be0ed2535c20f2341297e2a7856694bb122426984a094731cdc3db4a0589122812519c777102d281626986a709421e4c4094a018a121a5a4fdc509096d1c4e159839c87af0f5c20f41818e2606024fcc77b0fa127de2e6869693b318ec200c35b0b9e1a5a1fbc3f7003610024ebc0550801268e3138696933b013c1e883f8932f1d9c39244fb8b8213ea49fc7910f721594306849e91f70fcc25f48f387d21e4c24f48db8e2223263b085ba906f1e8ca178666901313442a2480786be0d22402c7af0a751fee28b85048fd31d9c3fb86648fcf1e4c25047dd8c8619923edc2b307351f663f786648f8715742ad802e8ef30b3c6d6473b86a61a5a39cc5ed01a91ca6a2b83a68e0f13ac2a2470589a21b9e08d84b88d9f135c24646c38ec21c422aac1470329145616a85fa89f7020c0408416891b513433244618de2115636787a2882f)))) (q (q (ReplayFast.packedGroup 6 0x4662191c88306560c8c42f88010b4a01a4033806500c63d2484288892365221603380631e92450c116919c90c3218448184d5124d218626984df11fd217e433888d09b2218a400c8010b32224426c8884900316642d288608647220c195885f0646225440048a9844e08a47b248559052070c896480180ce46f4009801f0b3e08042cc8063100246141148f8a9003215443680c900d20194853925905f215fc91e880124d922761af83249123234c107894c90bf0c8c9358323113e221c441806900ce01944489089213e10b419585a510ba232c2cc885e912b0cb4441489180d2227c262925a911b169442e488780d201940318f911e2e13147c148838646018c4418f710646220c4434889885a131447f488780ca01a49159219212e10b426285a511fd221649688cd041e218a441c0cd019219c432b853286470c8c06480cd0a6619bc913488186d21e2443fc3a510fb1dcc40c487b8d2e21c628683f890d70df41a883b690d3019c032838b05ca0c92432c22b04524562430c8cb10bf083c484432389a213d4277866f244e217c32b85990b3e218442c802100260ff403188690646242448f895707da3d9c11491648647008400983fd041e2194191486980d2018c7b4822922cd21962bf88688647019c03288650646232a434c06900ce01940318181081a1ac419188cc90c3008400983fd00d2218c42e886110da21a420683ed24192196033806511fe23f44818909120a194431c8489041e153c465838b0642237416e867b0e96201242fc06723492166009801f0401215e2cf8200909b1a3c69f484784aa093c172884586a60d2241fc1cf054a085241ec65f0d6920ee0f2821c8e7f020403f8f59068a3c82396c05d035e50b2227c1a701e605e447042c381ca01e2121c0610afe020c2d981d504860854227872c84870b0c121873f089f1cd42f042c38586113c2f047298e5219aa41cc7110ec216da41ac7610f4920ce1a88a8a905f0194031814c90471fbc3dc85648f4f19fc1a886968ebf179c32e86b289ff171c27f475387da1bbe2a885648be7142c2a4453f8cbe0e0435b44ff87d61592237c5b7266e1a8a087c6930d22065c087819488cf153c2e3856508c60db63b287be84db1c443a484668477145c2804237802e13fa0ffc5c903e60b04136419986d20e9a0c0d2111ee610ac90d4093903601ca03dc4ef0ce101ce0c0807310fe231c6a380c50172021400a8025043a21648d2820b041e23943d3859511c607fc0f98f391fae036483f8087218a022c8b488e51046231c06280c300f60be48b1839f034e1a642f3846f22dd023e3cc84cc80e706044488073011e024c27986711112031c06280c30cb2195c44385f1073e22342ea836f2415024e0c08753018a030c0448093108e08f427986710cae0e7c426836f2395024e0c080c70186021c049815b09e619c432b853521d2066411e89330a4225aa0ccc089010e4362049c1811a8e024c0cc823d1285024e04984e9253a34da049c35f04761d4c01380230932024a0ccc0c5018602248e5839f0cae0982047c0730ea6023c0c0888b109602540cc823d12d1066604280891fcd01ce047818101160224039888b128e06644b440918cba1bba039c09100e60db433d8881122a172c29f82370916249229fc3590302031406184d10ce2195c29f42378c72021404387250ece064408684a080e701cc0488181107a031c0618087124a14b411b40738122060403985f3124a08ec04580870112001427e80851f66220404a883c8be724944408089010e08f441e815b21b101ce2f9850d06b20604048875f0a2208ec4488599105e01ca1f3c20f07cd01ce6a380c50186022c1cf807310661144441894b1a6e245c4a0863919fd20ce4a789430a2e25aa2f9c35901221d7c288863b1ab21a5c0c080c5018617cc2fc86b3073e0eca3afc657124a24a428b893a812302441ac8181018e030c3af86570a5a20be35985f707751d7e1ac8181018a030c29fc39f076902464488181018e031406180870a5a024432b839f0a7e43a4904836f1a6e056c426453f8a7e24f428d894a8a7f144c29089548127008c00a83b50772211434a811f09de054412284b68123060433884ef0302031c061852d010e024441d891b0126245a11bc15b21d102466a38181046e1694048423b818a009410e4237818e030c2968087110a20bc441809382b6144c8744091818e021403d8027002a0224012808725560fe40488839012a167c48381ff10be0fbc0f98fd881230fa4876909b23b2491480181a701e6017411b823b080a1024049809126a909862798670811f060443d808f0a7e09843af88348d9f191c367475f91a2056c0428087012a3eca130cd47030221ec047853f1066229431a80c5010a0224012808702b60b7c33d90d91f6641bc13086830ebe0cf417c821d21a120ce41f8181011602240cc88468c27184c3f3c767093d14fe3a9808b011224f44a78199847a11448e8408f90f60214043808f0a7e1f9c1ac81988fcf21ec047883f0c6a19ec3f387ff0f3e211c41e845124ed1f9e2e288468a7f14dc29f88328eb70fbc24f453f810a021c0c8810d0fcd0db61ac875a811f21ec31a867b011e34943ff879f11a2056c37888ce811f351c0c0808f10f50dae29686b8811f192431a867b0116021403d8089010e) (q (ReplayFast.packedGroup 6 0x1b749c28775267a1c6c3cd8111038e126c29b851911a1147e49981cb01be032405d806900ce019400e801302ee05fc0bc91b3213a401c87781a1013e05b412b83310a3e4f44139917b23b638640e7829d1341147e00e80c902da0cc40328069213a019c8d991f50a3e0d8c1158bc10dae48d49f98c95173a476a28fc069003a0a5c151829d23d632548e2427b86ca2562126c93303960434416824d0f9a02340bf819100ce01a48d988290a3e08ac437827b23e91f364168069200e093434a868f126601a4031869d0396257c28fc0df006a032c064806900ce01948d9909d21de45ec0d081790452147c41487cd07420d5417882f9072a48d2126c069129e0934803482d83960cfe086888c849b072c0bf869312660324034801d049a05b41a9833f105a33b48ed424d80ce01a48d980cb0176007c1aa835b06b209348ed8bbf05b647d223bc47724692efe0bf80df006a2efa4a7c0c9017600740098189129e027a676c25b04be33b2362d39501de16c410386c492cf259c1b84ced8d2a1a3c03480630d3a21bc4c8915c95170a9414e91dc91ab032c05d88d493b708a48ae486f802621ba4c8c0cb017605d416d496b8176004c13b809e83ab02040ea86c092c30084009850907f1257e009801f050607ea4adc0650299255e31684bc91a7130c26c84dd0646254217bc0631e61072e0e580631eda0bdc0e5814711a524ee03280631e292476213891c922f144406680c900ca018c010801d0926363498684c90a5e248a42ac6950a911e5e17c8796858b0b1403741cb839621544ab806920c9072e17b81cb085641840a38855922e072e17b84270042004c1fc84b307f624ec0e580630aee3c2c03380652032414482484c910a904de06580bb02ea04dc16d493b80d2419449d8957828e0bda4aac0c9003a4c2c4a6c35502dd24ee213802100260fe417b84b311192456010801310c312bc1fc485b881a46d2368c6470cc913061f483cd8da2127a1e2c01d0026047a17bc2f703961444034893b0a960f341e29259084e01a40328861085e491484e84b50986244a1e6c5110a96109c03183cd10c210b42608429122612d47bd43cd80ce019400f8915085649248de90a7079a13248c288558452218a17bc1cb10aa0bdc48a89330a22018c260854510b524ce03480631efd0bde034806512aa0bdc499909d23ea130c4a6495580ce019421691bd214e25548fe400381c208ac14b877504321b5c001806e92ab13244a6c22b10c52506288854690ab215449dc06911a64194216906890ab072c2888063003e24ec4a6854512be21541e289150982216e49385391e612156033806510aa10b485389410992218a42ac3b1019602ec03482f722f608a416d886310b6219c1ad84d910a925360348955242a10b4912493b884e01a449d894b129a3b24215842d249124ee48d8162922b018c7c543c58a2201a403280631e5a3e046768f110986249a0e5c427039624544ad8957085610b41e2893b24910f161e289150a9915ce2b9869692af072c1e2891512b6109c0348933085e255c922495f84f61e3203ac22900e9256e48a83c5039601a40318f7f00c63e2c03184270852255c7bd495997b650ea4abc93b0a9925560318f6c929f0d4c0b6494d80d2018c69a8d270852348a4a5c021002618fc31e83fc9277008400984b507f12226213888882af055c2ed491b819a019c03180211b1a0286050869e922b072c48a891a923b2f241f5891c90d3197c434491f9a02160248ac1cb123e0f8c03481471229247e1e281cb084e051c2758889241d21ce06f806700ca426c8d89177034221ca444c02100260fe2439c2c51c310f1e114916a878b21cc45342ff85f248d217bc06900ce46ca0e5c06920ca234c43981cb0856418417b88e320910bde03390510452219a0e5c42711a610ac48f842d00c6097443980bb00ce0194010801305ee4064828906120d2150c81f80df034213ac3f9888907fa412434b8563006e073c1148e190db21b7438f871b03ea071c0e5825702ee0e8404f835d1f4205ec12f902b067e415217bd06b20c604b6010801309d60fe2006c57f054a4eec9dc8419001a0f1c1e2812d05fe0bdc33286c90fd9234e0318f0a90e7018c29b88731e1614dc469423f83aa08fa496c5510b82159a469c87311a5249642481c311ed234e19180631236234c7c5491b80c6051c7b64873925a21cc0a3891a90e724ec216892510e5250e2a7856490e724ec216842b125a0c8c033801f249221cc1e6c577079921ce4398941a30a08a48de493d8afe46f249dc32311a624ce0349258925b01a4832842b085a4184496893310b24122499c06720a208a41918928925b019c82883230aee4124114892990e62496963866a923f0084009863f0c7a0ff46c5491ba0ba01940318151084e0c8c27b84b3122f01a448ad215120f10ac90747f38042004c3f948e58222126c27b48e38aee2162470c8e1216e05f47e648e182fe05e47dc48dd8c7a27da46bc6430d45235613f82da91a7139426c893491a30c8c27b48cf819a00846c648c7823e052a457c8af1dfe3bb40bd8efc915f22bc778817d1e3122be0bf81791ddd15ce2b983fa912b0d5c16a83ba912306843ba488d80ca018c0a548898042004c2b983fc910708042e8869690bf122424f42cd877e0b32400d13f045a) (ReplayFast.packedGroup 6 0x11da04bc42700c63e14235808300ce3d240778297012e13247c6812d019a032429640978342038c10c401183f615e2004c0cb0192502c00740038002018c04b800300fa01fc77d894f1e41000e04b824d0002000c03180091ec60a5c17b80e30342072c077805900223dec0c983bf008207520c9c06300b23dec7ac83bf00821b040e78f3d04ea21ba04bc24d0002000c03180091ec60a5c41682f701c606840e580ef00b23dec1df80410326081c04b8011038a0754360817702fe3d640e78efb12d63cf2103c063003e020403f88251eb23c8419383b70e12103a0c9c003052e038c0658063003e0e8c7bb819301021cfc12a8f588327018c7bd8041077e068400180ef00b2004499e81d51eb2064c1f4811080231c04008948c8327018c00e817702f2325479040b181de1dd437b88e4812f1c6438a93950eea004620481268013000438d882d03960bdc33780090bf2246c031868f0d2a0ec446a899109fa3bea004c06300023dec12680630002072c416871b0bee3e3c23980030afe19bc17b891b057a03bc1df8d3102c600442ca8097001213242d592a908310026000871b09a2018c7c68543001224a4433409780c6004c040807d1eb2331477d400983960934000805900120fac4ae4011849a00040e5882d0e36000c33782f700c60af402c857f104e21b44b18f7b00130a942bf847301de0efc02086c50fae1794a1d87f5289208cc0e78011254e16ac10989588007019c0318f488003093421581cb006a000438d882d084e019c41482c500060bfc06f8097001246c4058806f08ee238c44240b18856019c0c991b08013037c213842b1052000402c80090162081c0c9847723dd081e0008e1908ee457a0c9c427006a03bc28f40098342037c077836304560a5c36b93f5270a4d8c3cd840d08120022058c1a101be109c2158829000203bc02c88e308ee47bc1b1822b052e1b5c9fa881f27764e14204879a812f10ac058809711c6400a04bc42b00ce025c47191b0812f05fc03e80df006a0164009801f089e01bc103870127b6064c04b42078342037c01a80ef0b621e6c1058207080a10249aa40b181de02c406f80cd0192019c7f28fdf0452386436b938526c616ac3cd8213201e10347ff8533107e1ac480840b18cde037c213842b105200d400080ef02fe02c437c806f0db24cf447246f98df22212058c66f01be109c2158829006a000407780590162113c1b1915f0df3058c2fc83b1132213f612b8966889f05fc01a80ef0df102c603e80b085ff109c215803501de019c02c9125220e0bfc7e8807d01b2238c87f80b1839e02c470c840517490bfe17f88e321fd0bfe0339107006a08a40e782fe8163073c114807d01b2386436b938526c633d4093840701620852001c1cb049a20b438d82c50856109c01080130006218489240038e36109c48a8002801b1e4424f40038e3620b433784270006143427b40038e3620b4126842b0cde3af476080672362068406f84d1039602ec02c801326d2400c03e817f1082212433587f70eee14ec23884c9000600348f785f724990b162158427019a0324010801d058a2584285854302de3634892924b21da491c26484fd089d0b162758537084e10ac41480010f9a218c1628889224a058c3f988d510b2400c0bf88728fe716543e9c89f081a22ca162c0350176019c0108013222a47bc8ce80df03420ff43f9856322be08a470c81cf058a1b640bb817f0e3e3fc43e981f490c720a4000806710a220748f7919d0fe608a48af482992963afa40ec3b102c51f36275842b084e1f3415e8067045622143f991b08f9b038401a806f0dae13ac215806700b21f34471881f10c646c48928409052e22423e6c0e1006a01bc36b9363270a03bc0338889085646c48929177052e1e6c0e7840d04291cc624c86328e4305fc0bc8fbe8e37072c086882e8e1b188c31883248dfb1afc34b42ff8176008400983fb27c60bfc2b182570dfa1c840fa46e5a45e48842d991d48b5706bc26481268a3f1b6499e82ff81760084009936907f205dc17f437384c6025a126c24d06e5146605d801327c511de2fc813686e701a4895424d80d2019428f824d06e6068484e43739266072c06f8035084e01a40338065236642748fa80ef06c608ac14b86d7058a4e1429b879b11a6496440f851885ff126c088424d86e6147c1268933039601a40338065242a46cc84e80ef0e1a11dc1d083af05fe51aa23bc06908ee43bc2d58427019602ec16d85cf00ce01a48d98ec900c61a74064801d0bee1a5c92e818b054a4c2c803833100fa1c6a2d5c0691d92018c34e84270042004c92c85f9085e1a5c438924488ef0194034909d021a109c031807f178e0cc423b814c86e7147c49981cb01be0434213806900ce0194031881d0296053439891b3213a43bc3868bc7066211dc1d083af06e648d223bc06500d2427403391b3006a032c06480590b561b5c28c9385054611dc2d845ab80ca01a484e80672366037c06580c9017638648bd82db04fa2f7412b900723b6025c2d586e524691c3607780350df71bec38647319266072c213801d019205b4198881d00d2019c8d9871b05460a7491a8c9523b51c6e0328069213a019c8d980df006a004c00f85191c3245ec0fd825704fa09bc803873123b514660d080ef01be00d402c86d70db2))) (q (ReplayFast.packedGroup 6 0x369e02680a69b4b19dc6d1c635289d218e2e186770c6a218a6d0c4ff0b362bca6cec9891b370fbc2e186390e4a1c3c40087650ef6119412f83729b331c443b08d8e9b2b36446c64d8b8b82362a6b3c02d0036359a6c8c0d3018235aa6c7c5530baa16da67fc35f0b8618e467f8d8b87de362267fcb3f167a293c67f8599167136262a886771a7536162e18d8187de154433b86391a7535f64008d250b322cf26b9c35105ca0de41a44d6f8b8e172c5534d6d856a17ea6b5c2db11c535a62e587f29acf0f7c1e880109ac715e42d083f8919700044654d5f83861f526adc3ef0175356697f8ac29aaf19dc31c8b35166e190c2e1848d1aa3135c58b4d4f8baa2baa69fc4e10b8634fa6a5c5511a8f0fbc6a1c0bb25121f7269fc6390f9934f62ea8c989a1f1a841d249798c8625e2051c3ef014520a64148d0f0c7234944138b411a730fbc2e380a29a6f0e2c697c65f0d6d349659d8b391297170c4a54d2387de217a46ac98907de23522afc67f05ca157a690c6770b861c8a687cb3d104e2d1a40cc9ef13ea27c42ea8c0687ab0f5440c499b82de266a685c1550a09341e5838b0b15c22ae45848b11161e2c4c28b85c106d21ed2679c63d0e75240e000890299df0cbc0a54ced8cee15442e08ce9a54a159a64cc6770aa2170441c4c3d904e22b260ec1c322712ff626d8c908e7719fc39d4bf58c9a148436a4bdb8fde1e84604927717f92f5e28d8c8c97a31f443bd86ee979718d431b8b3c978f0004488490d80022432476c00111d9242e000890a9783191c3a94bbf8f42201220bc5c1082d2ef632783690d492e961f186ee91932cf45a588c916692d961c58b64973b1de42fd4b658cbe1aea4edc7670f7d115622a893290db21b440949a189ae138c61e499189c2138c627497d8366040c0b7497989c212324b5c67510c5259e26b8b1c92c733ac663867512b92326464893292c31fbc335495f8ffe1e7c2808521193125769488932929f145c28d8c669297154c42c493b89b613946124933891608ea41bc48b0476190c41b49298cae02ca493c48b082a4b7c24f48d58aa223542b248e591ca02ca48dcccb19d23194657840d0a26497a48cc35f12b1245e49f87ee87cf18e44f68b25167e2ce4560848b0aa6192c2ea83e6922b304c5fa8c1f18123074424841525ba4bfa3d6c79f0f59244e00d820091cb185434b48c98aa223243d248e388fa17ea202c40502a1236e00f80cb04a923564fc85ba91a72f6c33248d1881a16022dec5530baa16f2467c7830fa216ea448c1dd0af122363238b2091130fb49614873819600ba3f4c7e9093d21c63b387f725fd21be0fc857890db50bca1d48678c6a18e458848638e461fbca1d486180ba2d9242cc67711b5213600088989093137c2708c609083146c58e482d800223f2414cb0b161e209e31b8800904b31ac26c8c2a9047078c1588254903f195c35b480f97a217545eb48018cee17042a888da8fe719d43f2c64309191f36a26866a8f8f2cf42e08b468f7719ec33b8ada8f6713842698b1e8f371f743c3d27d15911e1626f84e116011dd633a867716911d4e26d848c84870a54121424781b6091a108c0e304211cfe345884c88cf0fac233472181be071a1b9c5c106e5075602f81d48e3f17043a9433580760cd238dc29f0f7500ce01987b2873318d41cc409f81ce027a38ac5c117951be60708cee8def0da43c445b180ba16c2226c0e908991bae07387868db30d443c2469d8cfe05cc015932501a236340da800e8b13032403180690d3a033433e89170a6a1b1a096c58902590b0e02182c28d8b06dc08445e589060ad406a4573823612f228fc2e5063913f622a927688ef0e0441e446b83e6172452f444f8556088a20cc029002e0802204c1db0441101e3188320880b203c0a94401890606f435885308763014408f437387de2f2a1b1c7211a0e42f217fc6510c8e193467442f78cc21082162d2b304de1eaa0fac03303e909d607287c6849b25f41f789788013190c0044219873e0e741a892b28417078c37541f581b21f920e5c8010456276a057c39b015e0e520c9c96f12ee07cc4c441638a16100209bc1b9073904b631086190c4e18b40f282ab043d027e139804f013d02ee2e38564814719142a788230ccd01fe03f891909b6244a03fc4e109ae249a000c71b00ca018c000824d00fe028c786806500c6124c2138021002610ac1058193025a0fe2051c07f000209340e58137084e10ac10580df006a019403184930176019c0108013032642141fc83fb095e158c2bb81632102424411481cf1c321b649ed871f042207d40518fa8826f018c00080651e2901fe416806500c6000412681cb1e2a1a54347869300ca018c2498067006a064c84288e3210208a483c80df1c321b5c36c93db00fe424409b89911f52095c19a407fa6c601940339085039e0a5c10a840704223ea44a7907300fe03c467a421182fe0dca105c065129636c2103c22b052e4c9a0c9c065127610ac84d412d895e15ca058c48b093d00363f7848b0019002694186a280074bec335400183960934416871b0002000c46780ef084e019c03180590042004c004807d00763e147a48f3108d60f0c0d0817f01b60fe424d84eb09de044405886f7270a1af410885b0812f2ef42a04009884e018c7988efb012e3d8c48a80091296) (q (ReplayFast.packedGroup 6 0x8262d28b3b1682119c57f40b7816e20241f3815f016e08241e684c10be6273a260c6430916262c59d850b0a8a134433287ef0f221d6a1e6c5f3137108262f989d0816f057c05b8ddf041108362ae88908413111c10683cd09822ab466f8cd70b920822260c48b0cea18e441b8ccf154617244af43cd8cea18e454d8cbb198e32cc2e48978841b35bc6648ce119d6336433c848b09c2148a104c639106e258a05bc15f07ce111c12b884927ce116c47183df07a2165415e85a10af21b6c1e681ef04fa09bc2608cc7145e3304623866907d208241068f7b23b202dc801484982be111c4bb8cbb19c2337c41b8cce8983122c4248cd7189e2644260943a9093122c499883710921e8c4798c60879b33246758ce718c6122c4c883cc92ef111c46ac8d516522d1c41b8b3291ab33246758cd90cf2122c27085bd8b8e148e1f78996855f137c1f6849e82bf057c1f3808b088e0abc6ef88d51bba0d442f993e708b6170c06980d108fa00b40158599049e05bc96c92b325c2189433884d10b7a2a7c24585228b7b272c4da85bd1389235622393e708fa16643c4c5a511a916f624586770c72154c2ea864b1b1e16f43e888110f06376c35242af82be18ec1f38639088e0d4c39d93e708b6034c068847d0056167c28a8599055e142c4cd82351002252c4e242af86a6111c9f3845b01a6034423e802b07a214542cc85a5055e361433b86390b861e244bb8d99199925de24586391a591e26622878919710abe1578cbe91ab170c22a882711aa1edc1f786ee91ab1e7c39e8dd8904f2cbc5928b390a2e17549374455967e2d142338b0282bf11540af88099bbe1bee31e83530e76142c9f3845b01a6034423e88e300560f7c1e88515133609bc2bc452392f6373c4da415f82be11541f384470be619dc6ce897682bf209c22a83e706a6111c9f3845b0b86034c068847d00561454291850b0a8a13440af8b3d1656122c54f415f82be2022291c5c3133608d446a415f89160cc43ee87ef0f221e84250849f0a02105407880410a461bec0af4809964a261c2a8850b1012351a413c4550b86209c6c08ce2904f170c33b86390e461fbc33584d10a950abe2e186770c72209c39282350ed2266c20a8155055e0d2a65fcd85197d33fe2e287248b7b154c24586770c721e843e7874b082a33fc2de4d5782aa08d49594d4b8baa192c35147898baa0fa492644558f12115422393e708b611f41e885950b42352c5958b351b822c0428b83e924a5352e6ab84e1106e1f7459387ef0b86370a3c4c78908a9257624589968f132cb45a58b37091613842ca85a1168a2c0c1e6c3e9079a4bfa22ac4550f12257249fc7ef11930fbc49f47899b6a0d4433b8639088e371c6f48b3d16562cd44648551091624cc28b82350f461da44198817158e1e24327835f1a961e0a6f6c48b0aa2190c33b86391266145c3d187a50ed21e0c3b0881705ba105c5ac92fc9bd3190c6e384471bca15446f48837149a27ac6f5c1f3251537a659184e11a8d37965928837165d36d66e38b3f165a2d2c59b848b09c22a7e1f789c39b6a1e5424f495d88aa0f9c22389c3153e122c2e186770c7237944ae8dcf149937966968b2e953f2c946e78a4a93874f9c069845b005a093c06885c30cee18e40458447153e1ffc3cf8de5082a270c0aa8355055e4b626f2cce31b9e2ac254fccbf1b9e2a7a6e6cdcd14ad378647193e69bb70d7c6a5c2dd068d11566f08353088e115459e8b2b166a122c3d98dda88ab0d4c22a8b2f1646122c6a88dda88ab13846a584e10c8611545924d3f89ae32724e1c6771a7e270a6f0c353088e2cfc5968b4b166e122c2708ddb8b820fbc24f87950e821d243b0837308ca105c0f7808d046a0a3a1f3cddb07ce377e6b3845a9bbb36449f34ddb82ee0d4c9f3845b01a6034423e802b07be0f4428a899b07ce15e46bec26f11c50f9e1f38447169219d46be4da98b8e1c8a6bec63916522cec24585c707de1c3c3ff87110f261e7c3a484a3082a05f42324cff846a376a66ec155069529c62e28a70904f209c4a58cdc87cf0f9c0bb808b27ce116c06980d108fa00ac0b78d7d06a2145496c8d6719fd35f60bb863927ce364422d802b27ce0344069844706a6266c11a8d7d1296167c2ca8b4287cf0f9c6d44ddb82aa0b7495943e786a219dc0bb92b927ce116c06980d108fa00b401583df0a2a093c0b785c31ace20cc959821d05ba18942c98d8107cd36a66c28da8933705bc4cd4dd99b1e2c9c4998b309b5318e422d8dd91ace36a26ecc17727ce034422d802b0b8605bc1a9845b07a20f7c9f380d101a619dc31c84470e1e50bc6ec85950af216846ed839d06961e6c11a84e312962bf26edc35305ca0b144714dd98c7236a65928b3f09164a4c2908b189337266c1a54da18aa218dc3318da90e1e1dec6d04dad9b5a29526eac235082d374e172883306f2196c194820b0639373e33b8d9a9b9b19dc6cd8b3e9b97083c4f84dc98aa62cc26e3c5c10b8a293a6acd27d1ab123462a985d511a1370e3e78d8e986f135c2718c36932f18e44cb4dc1969617545a14d4f9a9e2bc26dfd38714ad36ee2ea8b309b6f195c35948398ba620e26cac6530c6e513a2b5cd671b290db6232836d0ad536d63a086ee9b671acc2e985b69b5f19143334dad949e028c5284da98cee170c58688671b31) (ReplayFast.packedGroup 6 0x13bc274499185ca0e2c1a4495d85ca0e2c1a3485989be209e33c895c8f470d1c1058858888f0f4422d43df89961df43d143cd814626d41ee844707be209c1e68b46904f0f741ef8b3b0b8e2ccc5948635088e209a1efc3df07ba116c1048d6f1666111c59d86371652209e33c882692f319d432185c71b450f7e22d93e701460f7c4bc48d5a496496c2158f8c87bf0f442e783df0af2034405988e30c4a09bc46a4979a7ce11f441b845b07a2173c1ef8579005635f41a985cf01a2034c31f867f01f2266a494c5170da9209e3ff879f24ee2c72274c11b097d11562e7873a87cf07e40fb802e87bb028c1ee83e70a1213a42a243e787ba4f9c22d83d10b3211f42d2859f1252111c41385c108aa0f9c4c88978904f209c22a49918a2e02dc57e83eb249525ee28b8bd692f32be4598897b162d2166195851e87bb028c4da83dd0146111c9f3845b01a221643af80b30c4a2cac59a8b43163e170c2a98513091e49dc3d287610b7608d446a8bcb25252356015863f0b9a359c1a6873b0a1a05ba42cc3dd088e2cac59a8b4b0b86145c05b8b430b2a2f2c20e8b1e90672e0c605836919951ed607385fa8983148428b8c9a87bb4f9c1ee80b30c8218d446a43dd88b60f441ee80a310b226d45ed93e701a6116c016847d106e093c41985150b860d441ef802b01a24ae4045844702de4b64260835f132225e44488b31164e145c3da4991967e224459c4859814626d422d83d107ba028c4c88a7117b615442e0835308b600ac9f380d101a618d42238858989f145c5734a7188b60f441ee80a317b64f9c22d802b13220d4c06880d31336170c22d83d107be4f9c23e8677088e313c2ca8a70989f08d431a84471a4a173c2bc8c1384de17ea4c8c45b07a20f74015802d27ce034c051824f13222f6e28685729323034406080d313212f3e105834689832a0431285930982082c15b834a95034acc1a482b3049d29c631a87ff0f3e2c945979277163127463228647195121664cd823510b1272e31a848c93730d7c1a549b58a121c1a4c8c99b0d2635aa4bdc64d0aa217546c7840d0fa21dfc2c0497994ae18d467681f313e925de944866492c7014c1fd495f8b8229c2499c4ed0971201e97e8155100d08262e68d668147028c1048b0e922b0da494a48f385824a52448c5d51b1e4cdc6034209a7ce082449485990146111c2e18b0716262c345828521016d19a631d867f05ca196c319420984121454334420d841a093a42acb071626291c5848b0d0b8a224228ac5cd27ce116c23e85151acd19a610486690146111c42a48e5891e2a0246ac5c30cee513a448c517016d215633b8b1116262c2c2e18da0906f173c28a4789a5f6199a3b7d2c70fb91d6e172834e8df717045e786ee8abf123c63742c58c8a513a104c0a316220b14104855f10aa2c2a2afc0a31a6e2ae43af8b0d0b8219dc6ca4209858a028c1048b0b0b9a1bec27e42098aa2028c58982c51622219c583844727ce116c06980d107ba34f4586855f04121484582455f8abe1a342cd854515e613441f58d42858b028c5888b07088e2c24162875f161a36bc3f787a124ee2c12162c0a3160e2c245898517058a111c2e18595016e2c32162c0a316122c1c58985171622190c4338677088e2c2c2e086d51002341c392835f046a0b943b48d0b069d08265898ae115720e741b4832f241102de6c793371a95028e22380b70ebe19a410480a30c7a173427e83530e764f9c22d80d108fa02cc49488e300560f7c1e886b90c4a190415e85a10af20d7c13782c5106e05543b78914814702dc3ad80a28ad7172439140a3816e1d7c334820927ce02cc31286150c8211f435c835f0ad635bc59d8b4701462d022b5d3e701a2116c01584470b9e1cec47187890ad620da3c4c2bd0ede307c6098bdb0ccd1dbe1d2876d0ede1e84a17866719ae32ac93b8cc6841302dc33482090eb61e2442ac63d0b9a13f41a9873b27ce116c28580d10166238c01583df07a218940b782c50af121261f689c290130fb438f87e78fce1efa3c4c209016e4f9c22d80d3005a00ac3c4824f101120de34a850b02de4aca414c489192520262e186770166189469b875f088e202434886930a8a4acc26881550c721c9439187690fde10546ac8b2a901302cc31280d10cfe20241aa850b11c920260b7885525651e2605b93e70ebe116c05986150c4a082401580d1088e173c39d850b02de0d342b5c235105113f62e6856a8413082405b84fd0eb724a49f344fd816e13f4334c37d000f001c35c44fd8b9a02dc69b93e708b6238c01583df07a216842bc832f0db613dc27e4209816e1d7c9f3847d016624a435c86250c2a19041be820889fb34dc0688467826a0542104c45b003600b49f380d30cee18e422385c30412093c6d687250ed2364434992b302aa10546e78b248413170c22385cf06a61cec28782010412154423387d1082e08d4147818b2565119e3bd83ef0ac908265978b3d164a2c6427084fc82bf4a9437740b7816e1a442a480b70b9a111c0af8599041202dc9f3847d02be16642e684470f110f9e593846715ed057e05b85cd088e057c46a8b3a82bf111c05b86930b9e17341f3815e898308742c943e78cee0f9c2608d9b14a9130633b8d9b149a37b452543e79bca2cf20afc4471b9902de05b859f02be02dc22383cd8b32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d4459d845107ba3b625a8c3550e46350c4088ca10dee392435340b79832306c602845112f602dc2cc8c168ff710540af87fb0c6e35bc3ba835516a22dac28b8d430e46204437b8b1d0c6e1ffc3cf872310220d54353927706be09043d1854f0b322e325b5c6370eea1ffc3cf8b4908a249dc59042418ffe1e7c39188110c9a1a9c3788b6b04812d4631b8b510c6e0d546a18aec96d70d7c0aa82dd06911fee20a815f0eea2b9459686371ade1c8c4088dcf0dee2dac64887fb17012dae31b8d6f0e4620446108b6b14e20f8c6c44c21962a134c7224b6b98ce1fec5b54c0d88a2366a3fdc7fb0d4d2d466008c0d1b0a3082354c5170c721c8c354881116a11aa628b87230ffe20443cf873d0d52347c2dc835f19b939261af87a317150f561ea86a696ef19343278b7681ef145c07b4e478c9a193c55d4df5823613bc25c4bf98a2e2fe2539c5d514e537562a885b89b3319e433b8cba9b030ad49714c09841e160a5dfd2e30906207a5d2c47b0a59270e41a85b682bf0d544dc815e90b32bfc5948e23161d057e20a815f1676057c2d2841515f62c942288b1909b22efa0afc85906aa057c5878d9914e1057e20a8d6f13860fac33b863702bd270e20a85a510b235bc33b86370e1e1dec5798ba514e121662d284151ade21644e18c5707d2137c4138cba938721646b78b250f5a2bea42ccd6f10b2270c6c08aff09be18e46fa8a9a938735bc42c8c0915be137c1f68ae30912270a42ccdd507de216457f4dd58cf218e4392876507de1eaa21ac7bf0ec610d2493c45107de02c4493879502aa1d846ea92b29093137c4244e45964a2c541f7893a9b0b123c6c24e4196760fbc4134d6f8b8635ba71dc67f15024acc0148e3a9c7b02ac2124e3b805a126467c4ced8c6e33b2306c79f0e7a18321b9c6770c724a941b94e3987d24922209c4130f491bb633f86ec99ff19dc67f44618c8e1182719c5d30a2236da717c0d3056a0daa716c6350fe538a623d93e69c4b1e7c281480589be2012711c3e909be4bb4058460d88a24a1c282860d0a2216dc2e98db69beb37d43b687af0a76144440f835f193628ba70ec3e9132d1c4e95987130691385e014802d0931384e1c587a291030b0444044158b3e10523a9cb0f15722c1433b87529c2303042994d6b86fa35aa705c6750cee33aa6fdc3e9258536ce33b87229a531fcc5964d0b8a2236ca66bcce70fe50aa60ee82a8882b168420a49f786aa37ea231c5111a15105670789f70f0a10545808b1116562d1c245845108c510564fb84151c1e1e146ef886719ae34a4702c307157934a67078ddf10ce34a41838ab69a53122c1f48463016211443b38d291589201624583e908c602c422887911be6201266bc9f7082a383c3c28ddf10ce2156a26927d15711eb6245845109be118e1f4849f08c61d243ca47ab88a2118a2acc5cb0b862a1a20ace0f13ee1e146ef886705ca0d5433f84151322055469b85110f561eb4595944d0ab11eb67078ddf252238123d5cb07161e1eb4584441593ee1e1442a8e0b10ce383c6ef82e50cfe1c9439187670ed21fbc20a85591655105670783550916105441384a102aa0f8c0868cd70f5615e434881948ab32bdc1f492ff132e15645934e0f8b86172c52944159a3e10542288b489c172be45918aa31c0f0fa4413485593ee2c1c58784510b2a2152702c48b0a05380624592869bff006401683f89bf726440b38dfa9beb1e4439186790c1619dc6fa849e996719e433b8cb29bf70e2c69b883d1bef17ac2964559890e15625c2c605132d156631e85591709339e2e18ce69a3f122c68f4aa38b86172c5514a6d8a2e29b26fac3e9188d1fa630886070fd131de33c867718ed30ce63f84e51865335e317855d15012f965f28bf299370b041d24be589ca2f9263ecc5119b6335c64d8cd3081a17549304c298cbe0cba49dc489132d1e166148785127637d261bcd9d068d30a66148c371bed30a66348c7d09ba30a26fbcc5109aa326a6facc6f09b230c25c8c6430c9219145c84011805a006c2ad80109b33143408d84ef0dfe066c0ec80e51b32054c1958b7e9be721045a44df19656136c58a49b98cae0df46ac92e3090614b406189b88f5b11443d64deda7ce37a623d847d1b6d379628684d109d1377e33c8677165137763248ddb8c8e2aea3d6c53b0f5a14126eccdcf165a144c5904dcf8a36145c58a4dcd96464a1c5994dc38c6a1f326dac349069602246ce4dad810e02241a54da1a47e14e48914d9d85d60bb40174d99833603940a64d6b86960d2404486251ad536561be83b49b230d5437f4d8f8cf219dc6634d858a264a4a6bec451177d26e60db89b89ad70df496c834b056a1ad26b3c2e50716197c5e783248ddb0d1c37686329ab30df435b4d478ffe1e7c9434d4388a208ea557c5c30b962aba538c50d14e134f633c87ff0f3e14343788c4182aa4baa603c4db09ca31025dfc513177e49da5aec5530baa2d746034d2d8b86172c5564cdd846a33724fbc50d06aa18f433f89f69a4b143408d84ed097d341e08d819a99cf172c54d4bf98a362fe2666c451016d21fe43f86a4997f05549434c638a42235a4dcc0cf037a4b623fdc35f0f451d4e3248752847719dc3ff879f0e221d8428b87fb0476055430686050b761b5411a89b897af07840fd47a38cb60b941aa87a294e3) (ReplayFast.packedGroup 6 0x13ac12043078aa216da120c30704820b942318414860f0c1c12082e505ba105433b85510c6e0fbc20b8a4b1482122c3248612882f18345ae430784820b9420a85c10cee18dc42a424184822c3c6b78e41165109061838355124e105412085c10cee18dc3f28b2c860f090420a85c10c6e1fcc5894241882a105c120830708c72ca433c8a530c6e17245a84307882e0d544938b5d149509065878417082a0c1c1208a82882f02dc1aa850b1ace197c1c5855f0a0d0c1e20a897b06aa2c1c63b830684830d5452c845124fa1fbc3d087cf082e08d49598241197d0c1e31b830719fe1c3c3888769285e1d8422892ff082e2dbc11a875f08c64aca20ac4151001201e1be83b70bea1ad2400ca8716211e7679f822b22891e6e0a3854c8ea7142c382c4f30a991a8e326879d0d451bc643e86a48b5f13cc980438d871a17b435a455f8282153220ac0b70a16153427980b68483122c472423b8916157a07bc835250d02de05b8415165e105405b8b3b047602dc20a85af048208ec05b841506aa1bc42e28aab151e2a5c07b864309b6201a378c241047618d433b80b7082a0d543678c8d1a8632922d7c2e5149e16bc58c46cf8c6a2f022d7c4db171909064fb823b0c6a19dc05b84151582371c18384db163108ee20a8b6b016f090459985af0c6208ec28687050b5e090405b82e505ba2afc3248b230aa219dc31b86650fde1d2c2478b16816f02dc1208b34847708ec12085af05ca293455f86490de109062d786310d9e143438282410b5e294c2e480b7168e0b9456286371bbe0c1a367c24104761b3c2708b0e8d9f16bc1208b0f04761b3c1728a530b9224fc3cd4715a5aa0eea120c2410e2a0d543a98b8114951d4e12087150b5e0b9405b875311a62dda120c6cf0e2a170433b85af05ca18dc05b88010fe609025e7c6771a8d26e628892928b5f16bc59985af149a26e45e786430de31bc44f54bcf8b5e2ccc2d786370cee17045e78b171646123c6c88155252237325e7c5af0d9e2cda4dcc5af13711e763ce84cc900f123c33287878fde1fb43d09281100e140a378c5510b8237aa2d7c7150b5e136c5248b1d0b5e1e1c37888d38b8218dc6f283e319fe1d943d546f18e2a16bc05b88008b5f1e1c33c87150c6e0d542d78a530b921c943b48679060e2b1458e86f10fca05544c88b488d77190c46945af8f0e1c541aa8bcf0b5e2f444c886bb02aa11845244bd18b8218dc1aa87f30b8218dc69e8b208d7714342a885c10cf218dc1aa8991071625746b3865f02aa141c08d8235028212e424386ba8b5f170438a86370fe616ba5e7c78716ee1c525c5c15508c12e062868a49188211825bbc63716ee361455d4b778b8219e431b83069003136c3d98b04811f023c3f647878f0e1a6438a8637016e292c6f885c91a511e1e3c389f716591e1e38a80b714961d4e6f88b5c8e2b1c5405b8637168e361458f4715816e2caa354c5c11001118626d84608a0b1c5422887b70f3e14122d7c23b0d9e0d5458984e11692249c59642418c6a170439187ef0f0d08ee3a980b7082a1b3c7058ce319a2321431c8cdf155217141aa8cbd04761aa42d7824119451d4e05b8b35016e2a9c31b86cf1c160d543a98ab1155a2a742a8823b04822a423a9c0b7168e02dc3678aa70ea60d545bb86371a862caa5bbc60d19952a9e2e485c115592a861a283248ea702dc58846cf96ee1d4c553841518f62a8466785c50cee18d43678c96954f2ddc3a9841516162e0455386770c6a2a3c6b786ce97032ddc20a875316160d546cc8b81179e27dc5c54bcf89c218d46b783069703366427086350b8a2e041c5865f132225740aa82350d9e123430186050d7632325c0c6350b8a13845c04b8d8c6a19dc2e28b81860e2b025bbc753082a2dae05b8b3c8d7733fc3ff87690e7a140c35d85b896bb172431b8ddf1c092a7e5e88dd48d7714442e986ba8ea71d4c58489b90c6e2ccc58b86770b821b3a4dcc0b716691d4e20a8d6f0ea626e44fb8a9e96a30c1c5624a9f9bba1fae6ef84e10fd52a1e52a8b2b0c1a2d1a4dcc753016e2c7c3d98b4709122a7a291c6770b82148a3a9c0b7162225ec4fb875292f717242e08a868ea718dc3a948018cca4a246ae47eb8c6e12323d1c7c10e6649ca0afc7eb0f6d02de0af80b7082a2cba0afc0b702be2cca306c6771819141e1728bcf0a3d057e05b835502be26e459b8b23162e18dc24785212525057e05b835502be183417287a306be141c2e086770c6e1ffc940873d16ba20045fa8b169003166465845078b8219dc31b8cb7193a123c3ff84510f3e141a306c0b70c6e17040af8ae7166e2c8c55f8b1706d22fd2283c5071aae20020afc15f02aa02dc2e086770c6e1ffc3068b228ff7207c5df852c82bf36441aa863b0cae38ec16e8e130aa219dc05b85a50c6e2c8c55f8b1716122be4247865509aa0fb430940b7816e374c0af841506aa1fec59f8b7712f6293c59d85c5065a2d441da8b0b06be18e436a4b518a1a2d4242cc5f907751fee31b80b71ba6057c31d841506aa2dac7238dd90ff614343d385bf0daa0d7ca2047fb8cea18dc1aa8d6f0e1e1e4c3fd8b810b4a21625c0c6371a852dae31b815f16422d245968dd908391d8e3b187be96a34c0c3118df48ff72c5458383dd89a6348a05bc4150ff635bc0af87750a5602dc5928b3f12f6)) (q (ReplayFast.packedGroup 6 0x18d43f9943b0ff21dcc3f69281073216a45298c9b10311fc65f18361172d0cde4ad83368aab4f8c298c0e718810046634801114b1107e5368a6e802304dc2ca800d002231a420f85cd026e16545478c68883f0af407385f705b60ab43c280d3083e033c29884f710f631f42aa85170fe121eea1d880f0ff211f43b98d0f248621ec9284a8f8bf6174c3c28a8f101e1e2c27b847d10f6449c1d191f098d30034605cab30eea2abc5eacdc316952e061b283a696bf295464d89f292b727d41608a568023003409b85cd002120a689c9241074647fa2aacae706ca490211fd2311eee10ac91a40f19ec647bc21591f4814303c411f400d826e16542e6863d06b61554006850b11a6189c2bc845b04fa2e042fd400d8f0a00342b88555001a116c2ae809b06b6165416180850b9a18f44148289059e17dc050818f09ee1084295848512b603546059224905309cc3f4cd6d04a900363c285cd026e15e42ca800c8c3f2134017400d84fa0234006861f182108ee11d88288c3f02343f4800d14b2187c5af491b847620a463c461f901e11f46ec8489162d15561ad81370b2a0b0c2e6863d0ab615e45ea891b11a60f24285802b065e153430f855502824d1c9868325019e33da48dc7850b9a04dc2ca855b0af209f448d4c679b762cca3d6cb031996322c66d87ad19d52d862bf82cc923702346f08b6107c2121c27b8c670fd23044295891a8fd327dc52c880f08fa1fa443d83990ba617ea43dc3e910f5319e0068a5916be3042629c49f08f92d7e3ba86350cd62d7c32187ed1bb21b246e48b3297ab17342ad81370af209f42ca8de117a92d7e4078b3717ca2d7a5eac63107c22d865f385fa920337045a343cf9be6145c2ea8b2684db09b45ea839884db0e6400483650a2e2b4a006cbe5001a09b209bc5cd0c7a0f3c33f835501f204da230c8ff08c2240209bc595079e19fc2e6863d06aa234c09b80b6908f19fc19782e509ee0f4c18a814c826f0f3c2e6863d0aee04da389c57f146d119e0b38389026606fa09bc04f07f200b44ce83550586119c2fd82cf198a02840c7818b069a0d2c172813719dd0bce197830f108e14ac0b382f288cf013c1fc92c1133a19fc1aa88d3058617dc5c0828903160ccc06884f708ce21141e98713061e2d4e3c2922488cf0b941978466879f16541e7494f96a2253a43dcb6106ca2f02058cb1301622cb2432c87b16a51f6e3ed8f3910ca44f25fbcbf706ca2ee21cdd3e3017e02f41cd4c41974617ea54acadd047a2d1a4a9c86d101e254a539cceb047a2f8a1e7c04f079e2a545394c3389ee054a60dc4eb0a9909ee13d8008891b2e442464ba185ce2e824d0c067019626825c0cb810d2d29ce2e68c1b0bf509ee539827b14cd30860dd815094cf299c2ea8a6894e729cc53a4c1b879e013c606cba327c52f4e098814c974702fc06085f096d72a9428b8a9c8fb71f6c5b543cf8aee0f3a5d0c2e9005d2e7e15c821e97034c240074b6f9bb22be25b0cbf917d52d7e1368b1317024b24302849e84db33ac705826d19150f3e22383ce929f2e8c1b78b6281430b3c10f80a10d2d1fc628d8c9288fb253c5b743cf86b6173431e8b5f05120f3c286811b0d2e003c3f88194879f0d6c2e68b5f05120b3c027847d058618f41fc802d043e02844698697031e013c1fc83cf0042026c161808516c2144424280d509ee30325b0c4f70f0a14ac935480fa87600244ac87f706ca1ddc29d880e96bf09cc027847d16ab17342fd4b53801225645aa836f16a52d565b085d516bd2d4e5d085d5173d254e6a78aec90f750ec4ac87ed06ca0da49408b551a962d4a407c80f17a509b62e1863904d91eb62e187ac8fb708b41138f4088fb0d6c2e6847d0bee0a2223ec5cd0c7a0ad4199825501a211f401687db001e21ea4a4c9531292144c49c4c17891e148497c41178a1a49ec01781170971304659a8b1116562c045bb8e22952f2a5c60a4b818ece1fdc59b927f16052ace5c08ab31865246e48d8cda981b054c605c32f180b04cc0a64c0398062ee2547cb351656145c5474c0387d22ec25fdc14503212f9658983e9160500363358b2d001a2c4a5eac36515a92f467b781f51ff52f065d5852117512d3e1b28369169d2e365c68bef17ee137c60a4b8d97ca138c2708bea9703319464584df19b52ace27184e118a52a5e5598a9696ef2cac2908b1e96df31a42908c7296d7465c4328f5c95072fe45414b5d85de0f4a5a8c36906ca2d5a573cbb9179a2f547118bb09567302c28b8c1495572e0c5b88b691c462e1a4fbc9f716592a5e6058bf71c462fba547ca8f152e21b45808b111c462caa54bcb03165a388c5894a8f966a002459b4a2d8a2e285663c88d71891282e50a8a2d1446282c245852109aa1a8a543c66f241d2a0e5f58c0318222fec290840d243129665738adf15ca2b8428b8e2293ef2cdc5818b131bb2388a4efca35041e334a4d0c06501920e6c18d493f8cce50ec4e849278c8a32a2472c36507310cde8e1919723c2438419b8ad913be083c55948d787d2137c92448d38a161a5a436c86d11ad215604d828c906b06e4400c4f702990b4e1ad809b05a60a323f2c0130042018c03483ff0889184e4d08c2f09ba31b22afcddf0919141e3258ca688c702fc05e839c8483090405b84178a16153220ad155230616cc8c54241816e) (q (ReplayFast.packedGroup 6 0x9b628580b68477030416d40a1800a173431e83590142142c4698197033608eca0993a681430d6400285cd0c7a0284286869704da1734286823a859708246c6423b8c7a0d6434b86270f4e0b2c11d857884db0b549ae83b684770d640cb819b026e1e320abc26d050502860ab8005066e02841ac85cd05aa0a340fb823a81431e1405041d5832206a60da930a81430cdc1ac88670b2a02841da835f035102864338327014207543d640a190ce02821bcc02908150cde1ac80050b9a02dc16a8895051a0edc1a28191021a051c3c2837906be0cdc3d68595172219943f78791103218442508b12866f0d7c0ab83370aee2cd441b8401145a49aa1cccc9308a232aa19bc59507310b2e2c481970336021c09b80fd2826014c00783d1005d0a0e551896a84db002428b8ce712d5094e28889588393116c2ad83d10af1055e2e6800506b203cc0ab83b506be1e1443381a984a6062e433818b10ce06a469681c882af1e140ab425d89c215644b54157800a055c2e6835901e6219c129c775155e1f343d64157864e055a0e4cb111656201458041a992b2145c66b418f803200b46b141578b9a00141ac80f302ae219c2ca80a1831602844338e0f0fe5062e0c48b34814319d4433818b01422caa0c5c18b0a2e2b9c1b78aaa83172f341b78b8282af17340028359016e03ce16a8290801b11b40d44005800a0d64006863d0b9a1e9c0c580f302ae19fc46985950a1a0d7c4fb83991821055e2e68349076e18bc16a80e703b215e2079c00d000a173431e87a7031635cc0c7850d06b219fc46982c3291e4acc1a5837b10020bb409a400d800a0d6416185cd0c7a003428686970c4e03cc2bc804f0a2a003c0e485d70a1a0d641d7867302ae094c09b92ea8393225437593e281e7001431e85cd06b20034286869725d618a428681830aee12f2050cd2d0392145c57386d50c0e192c67d8ce4801b00141ac85cd02ee00342ca80f30a16063c0c580a1009e0fe401682530b9a14c40ec40a18b9a165416185790ab6157412980a11865094e16a828904770edc10cc2b304a9028622d82c304a602841d782530c5e17ec4ad82bb01a20c9c10c40a1876e17dc09680a11001075655787750919072654e8a8916d608ea0c6ca6714c6145c436418995461fca050c3a1028202843c2818921be3d6c8ca910d20ae08a43f141898eea219c70787cd02c32a5452a40a18f0a45548a2841520964334050917281e717342ca835907420b0c04281770c7a1a5c31385890792175c2bc899d001e0ebc33985b527ca06240ca81650272067c24980f3031a14dc0e487170e3a4d7c36681610a5e055c12b809b05120b2c2ef8d051af1055e10181568313267400792c1268d003600283590586173431e800d0a16234c2bb83c90f360622006c00506b20b0c2e6863d001a063c34b83c9031b051c3c286be801b165400283590586003416a83b7031a22541938835073d02c63c88be50161063615d8836801b17340064189a91e01341ac83a10b9a18f434b869b0792176c12e8041031207ec12b82d50a2a19cc007869f052a4df41e085d9032a4f949a382cb01da07543a3418986b2065409bc02d00524c2c9a380d11b1a003a008c4c1142a32d2006c04d0aa9001609b8005001a143431e85cd0cfe0d544698011013a02140c6948f03ee15cc318927b25660004486815508c2240a002c00d0a1a04dc2e6811b097a00143168578800b013431e8005001a143409b84bd0c520a0c2a481d727c500160068137000a06340c4863117b5090e4a98243189e2b92121c63504da0f3c59985c30fe5063628685cd0c7a268c2bc4189801a143409b8085009a06340fb8189030612f424b927b01924c2a0c6c04d001a04dc0fd802903b6062428682c303064c2c25e84bf036a06cc3118a730295062600686ff000b003428681370b2a17340c4818d06b612f425f86230c5a18c424a8497000a15e20c0c4c11926146c65a4005809a10846068005073601340fd81db291e14ac1618a7302960c7409a80cf01a20674a2f8d8d030220cc121887b18ca47347a9842b239d090e5a884c10dca307a0c0d1e1241646848e592092402480c23a8242800b01341cd84d1009a07ec0ed948f08420b0c539814b063a04d406780d128be3634002833715e100162958865150606040024a7394e60cba30fcbeb07d22fca11dce2314fd0036006867f0b9a18f41aa88d30f0a003409b80110cfe173431e835511a608ec2bc855b0aba13dc04e82c30c3e054c0c7873a8c3f0b0c042832f1562044c30f4ab197a60534032802e84770034008867f0b9a18f41aa88d309ee08ea40cc66b17221fb4940874f10320e6456492e516890e661cc8959079e319a11dc27706aa0b0c558823b02a52ac613b8183069a0b9419792248a0f3dbc8f4822b234d08ee197814d05ca0c341a340118cfe173431e835511a602da006c0110a160034268854c801b00342ca823b0a0d2a6654d85d51531141e5a58aaf0eea219c3e6423b8eea219c5588b771a5a141c577823b0da9141e17f850696ef09ec5afc6351ad12ac62af8b7684772fdc1b2823b1806265a0c0c6a106ca06045e0455f8c8618d4707855e951f0c74539c141064929be1b28b5e94db0adc10f495b857617c243dca73156116a61e78b34800b18d41cc85a9000a1fcc2e28dbe8b53) (ReplayFast.packedGroup 6 0x1a9426d86bf00ce46fa35fc6410d7e22cc330888f011e1224263889b00ca42a4276884c8d7f15fc004408f8d760be404786d08d4b229c45f889f0646195c28d88c4838b037c0e293f700e11a8645389490a36145c491461fa10e21da303c06900ce146c26484c312ca21dc10791b48bfb23fc28d89108bb7143496645d792da146c49a45a9919a146c46c457380ce01942b5c62f0c420c822afca390b09156616f8361060515562e087b90f9e297c274c46103de08d4144448d8fde1e4442f447d92ae15e2236c07f1242134c4a844678b222e7a108c03b04210036288800c860f170418344618b82375220fc67d11b90cd62e086ee81b7036c19a427b8cea09ea09bc67f026d098632d832b04c1102e02e86ca82b3068c0ac43f98c6e15aa1e8c53b14664ba218cc40d242d0bee02983f885e705e489b42698bd61ce2129c527016507d61c2838301a9062e1a88d94830f070c29e411782620c82058c0e527c5028e1b28acc8143031443940118c5e188418f4005800a045c1ad80110a1a341a008c595022e0d6c00285cd00220a3414881dd030e028c08b80050b9a0d6c008828d0162028431e841509ee1e140cb83450f5a14ac54b81811051028e2858117000a17341ad8011052207e41468d050162095c0bb87ad09ee1e14295818123fe470480981f51f22310403c4011822e0d6c00285cd0c7a028c008818b04a60bec36d811706b61734134418b8b9a18f439d81568023142c05887ad014613dc3c2852b002249aa051c577022e0d6c00285cd0c7a028c39d83188147028c2e68117000a0d6c2b7818f036504063f88c228147045c05185cd000a0d6c147824b0a16341496080b1121a095c05081770c7a15bc12284f70f0a0404179818a84d318f427b87850df902c608b835b000a173431e80b104d20f4417dc8d305f6065c136811303520f9e068800fa7ce003a1e8c005022e0d6c0588269063207dc2e6863d09ee1e140c3828d0db61bf20c3cbdd030d0c660ab85cd051e022431e856f031e51cc34b42698162045c129c5cd19e507d611581f48163142c05884f716a5090e2ae818e814738a405141019ede45b45e88229234d02c628587850142142c0808243156602c20c3c7e90519055e2e6828f052215e4167855d04a9040628589f7022e0d6c050832f05ca0f3c129850b000a173431e8157020200842ad857909ee14ac3c2893f079a119c3f783d10f22121c31183d904d20a3418c810d030e12841a4847d12310c66285852b127e1fbc3c883e71a0a1fdc3bb83cd0632102c0c8834510520b942858345064a048409e86f9083e1a841d18a0b221208ac799441f8f163de48d7923708ea2d82205c40b12b20e8c29e440b88fa145c28d83e918690f9e629924e863347c47f9845f23f509a62fb84850ef104060ab8643022e028419782e504a6142c34380050b9a18f413484f7063215c43198499020205a40c8431985ca0d6c18a830f0692061c0b4814d00c60c62134c2e506b60a3c148857904d2341415e862100ca22743c44157822e028419782e504a6142c1ad80050b9a18f45c688ed0fba0bfc18c855b0af213dc29583cd07a2121c0ab861f17f249a422f901287a31a1c172863307c20c3c211848118260d1a18cc35b05ca0f3c1f3826885ff05a4089819084d30d6c17283cf051e15e41258d050c5a1884134802f02d2044c18c426985ca046402b813d15420642058c0b112c1094e134811706b600142e68253005a15dc0d9425384d2045c1ad800504a509a696080a1022e173431e82f304d10bde17f892685e70cbc172850b0d0e0d6c00d83d3061e0d240c3884700f20b5c620426987f2116c00c801303f215bc0c5c4990315094e2e683f9003207e40d9c28f05220b3c12a418b822e00142e6835b05220b5c147824901420cbc17283cf0a161a1c31e86330bee0bdc17941578fde1e4424f8bf317e2145c3c341178b2a18f42e680a1022e055c20a8d2d08da2d2a0c4c3650da9055e0ab86350c7a173408b8415155e09eca26893e830b08f413441578c7a173408b84150312055c05081850816062a0c6c63512d5062e268841f06ca094c2a341858c6a0f4423041178312045c5a58c07166d045e05b80a1031213440ab811709d2062a08bc0b7014206240c6818b07ea0fc40c48005022e046c0c8411789a2021c4aa81850052045a0c2c4d1030a4c2c05e81b300f205320c6c0b7014206240ab80051a0e062e5c6818b031906262ca863d0b9a062420a848d155e09ec5ea448d8142062431e85cd082a157c696846d95de2b741b28b2b16862d1c2288890883f18d420f8a6888c318d453a841f8b8625aa20ac67f06aa234a0c4c189169602dc5578dc304f719ec33b8be08313165405b80a1031206345774189816e02845af8189083e09ea0c6cd2d0cea2b741b28a6f0eda1dac39192810bfa1a942d492e8831318d413d818d06ca1e2c54c85170311102e31a83d18b9625aa1e7c08701124aca0c7c5cd031d0f2611d85fa878306f41a4439b873647247f9825f22c10e6e1cd825904c63fb21cdcfe104b645520c6c18d14c90a0e05c80c505b509b634b947b032d08ee069823a84bb08f419d418b8c6a2acc12e828282af143413680a10a1616546058a590f0a219c0c583650736203c3508156873734b45dc8c03104e2f3219bc0cf2691)))) (q (q (ReplayFast.packedGroup 6 0x2f145be8361180124660748911809201e2486c019005a0ff2481c5c3179d23fe28582c691d3122426b84a08e7708f404580850112021c04a8feb1f5e11440ad88e886c70d8c39d44e789ce153246fc0850112237a0ccc1990ded23e622885c31386140247bc29f081523d631b8c988897112c80d48f19f8242ac0be902e91c3022404382e50699234e0be8fc28e3b238438e425f91a6097c77982591ded097e12d825f1e6d031606280c300e60e523adc089010e0e2c3ad48ef86de1b52063c0c5018e17c21fdc027002a0fea476c0c30a6523660498089010e0d441a548d39dea3cd41318f50919b00b401582ee918b19f434b486f8ba20fd4437489d851e226607393688de30d943788b8091270fbc58848918c3a1a3c3458089010a0f3c1468072911f18ec31f8b050f662c5a443c9eb165e07cc526487b90f61344346863b0f66153458b487b8c7e2c123e5c6d30f9521de31e8047040207740fe868f0d160b0c36d828c90e71a3c345843d089a0b0c14648658c7e2c22427c42f1d7d085614b82148a73382429c8ee2908f153c69d48358c7a18ec31f89cf139226ec0af89ac906717046c4407f80fe24d23f0c63d0c7e1f82414c68d0a9920863298c089033026c14848158cf64a5207cc63f06b603e2407ca872491201679e842d22f5200600c892e878306dc1e044c7841e131a0d3c1a7033e06ac83d406180b601823f9c0e101c63cc2030c05d00c23c423f8c6470a264b22123c19f048d1fa6285816e8fc71a4434a828c8163010c058415f891615441f780bb08a2057a38fc71f09c625da3cdc85f09124b6a37fc48f1aa91bf63cd86fd0dfd1f7613180dd256d1f4e28684bc8f5b1a3c34681948f3705fc37f478982fe05e47d64787856a09522acc653041e15623abd27906c21d5a0ccc87d03311e063c08dc502fe35023c0c17d02f235123b5c76b02fa05e47e5476b9f6e05fc85a471d8e3a3e7238bc7171f291d1e00d80788e773e8c816817b20811ce6812817b20711c7681d817b204d1c5e80e817b20611bfe7e381791f651bf60be90b08df307cc59e46ef958207cc52046eb808e2f5a037c03700dd1b9e01b80708627088c10f831303c91b961ac819680df08b403746cb802e1b2a19ec2df06791b2e01583fa8d9300b40158b5c8d7f142460d46a59b4248f2158c99312e2083c4df41e383c60ac410e412d825a340c2bc42bf8b9e0afa350c2b90445198634a84b88c3f0dfc1dc46118eaa20522b3c327077113a62a887410ec213a42b3460786ae4e9a2fec5cf0f4d123626b848d0fb9175e0f282208b5302240428287109d14f6277929c86931e443c043238b9e4ab2047c8a7011e0c8c1a488c509a21b4428d92c68693023c191800111fe0d2449c44c58b8e272a1a4c4d10c6a1fcc2e385a112550c8e04788a7000222fc19184f50bf9023e41788c5021a03340648533114e019c032801d0026007c047811f02ee227c28d8887064611b48e090a9000244e406f83490a7a0a8c3cb807523fe46240fd825704fa00cc80943498a361aec5028920824701940318150811f227c35080cd019214cc3268323114e019c45f88a309b6123c8e0808f111e048c08d88308247228c45380c9003a05dc0b790f302b6224c6b98c1d112d016602c812309a20194031866d02a10166453812300b2136c44f40598246016431188a7098a0d2449244c580b2048c268806500c605446148935114e0334064806900ca175c299907b098a44ba1a4c3491269155e43e8b80869313442ab846c8247048c1a48323117d0d2602c81230692229c06580c90c0e24d432b865b073a16a449c8369000217f427a866d240d181e3038123114e144c4a24607914e146c32b865b0cb2236400085fd09ea146c4b2806700ca181c30f4349914e23dc191865711f2146c47741238246229c44f85131145048e45380590c8219943f69281113e048c330865f069223c447c8d4b11e90d2632f86410cca1fdc3bb81870c4a231441886bb06ca0d7c449835506922e2c4514123909a229c32086650fee1ddc3528187113e1fbc3c880590c4620c430881231135184633186108d4b016444b461180ca018c52e810d19dd155e28686e68a7b019c03291c105f242a2182c5f7076d048e286811b1265016644f88a700b21afc352851109b6190433287f50fda1d543a781230dca197c447865d1166190418283010c1e0d7c35c85d30b05048e320865d1166197c447851109921b2c26d86650fda1d3c3fa875502460d7c1be8893098f0b7c18141238d72174c2c340598d7e1a94453889f09b6190403480670dca01648da884d0da213b43f6889b0f3212242654059914e1a9435f86e50cbe223c32e88b3113e136c31a864100ce018c33287ed0e9e1e6409184cd00b2344c7a686ab0d5e3d3c7a182e18afa0bd436441238c22131c18240598c821a94453889f09b61afc32e88b30cbe223c3e988990cca1fb43cc84111042016426681230a7a226c1708677117114f644f86a5114e136c35f86e5019a032403384ed0a5a4702170c4db0c6a1fbc3f687f70f221ddc42f853d0072037c03886d70d7a0b842ab86c88dcb197c447865d11661b2e10788508d7f1a94453889f09b603340648533118a146c35f806700d246dc032909f0d76486417c8327111d1afe453889f118a146c06680c90a66) (q (ReplayFast.packedGroup 6 0x194427f87b70e6e16144f8820f04c22b1241ac6910a9920ae58e8ddf0d2216fc4158b470c8e0b1c57f84dd139520ae348870490471b4458e429f86ae0a7a3eec2270fb9200e2e085c914e918e631b8639185516de148828706a61e1a07bc45101ee16da3f8c54f1ab51f863248da28f9b136c36846a786ca1a9a3e5d2d504151e060fe82010b9e525a21fc43f07ed0e7e193839e838f06840e3475d8b1a1a822f7c65d0a4e17bc359473f8ca21e6439b891e8e43194468085848e3702ac955471995f61c0e1f78af28de7282437983e914191bf6131825b22991bce1f78a088dcf098c12d913a8dbb200c35b420780b6081a2b2c70f0c1215922dcc4c70f96208219dc5b90eba0cea199c33312b60d1a35dc0fd02dd16ae2d586bb09de32ba36bc0ab08411aee35d85ab0a12134436b84ef1afa332a36bc4ef19b51aee2d584ef19d516ae2d58cc90a12336426887f1195916ae3ba86350b8613443e64591969e2d6a23dc18119b511e623c847b1e5208a4880447b845a089c7924479a1f23c8c11590f4821f173c08744678a5606f4048443b86fa2efa212c6092515102e3238b1487ff14242a643c3929a0d1a1d9c35107690d9e34a83b4863f06dc5d243118c4618c418f429f85aa0eca14ec36919350a5626b8d2284e706f429942599e3a434c11490c684170d641db4205865e19bc0a641e78d62256a0f2c1e5043d074612a8845049d063e422820b069d060e67c825480df0384037412b837204d2094c29504b20b22089c06301d20352085c2690bf50406924842b1f1501d637e882a80bb253c080404386a6249201fc02d03ce063c1ff4033806600fc684803f0086052449c8e0c808737e401fc2d50c7600fc178832f1d4500fe0198d31128a051403a8113128a0524094868f0b9e010c0f186f31b56387c6c1828f1cc2073402e80ef0b6200fc16180810e0210ec21f86c11d320efc74b404380ea044c4a2814902521344085868d0c2a187434782d70b9e0c7c1af820500860a3c0cd8c95088604ac28888230716364c3c088350d76263a095c68d0c7618fc2a484f68227011c0894129928a00cc09f812881b3120406c41138c7a0d9a06cc4670b2200b42124075806601d406c81130253050468e4113806624e469a40d980ea04f47514075806634c403a8ea30286052412b89391aca36f41b88d9680eb09cc2fb80331a6201d4021887280eb1a3431e86190c2a18ec2c985a7058e34c4221892680e303bc20540338c760b54089803304e63a8c19782f100e20c2c70480df0bee394c03a829d054a39ea038ce091d4603640a08db91d4603640a38d930342037c08981290c3a185416a863b1d460cbc06c8141064a0bc401b863d01de16c495386dd00e2109c2d385f70b1e3ad47738ec908e60f0a094c03304e639c206cc03304e639c4019806b0c760b54751811304e60cbc23c829f029a18fc085821d03060bc412b81d101b237f46cf81291b890366019863b05aa3a8c0898273065e11e414f8eb502260744019806b0c760b54751814d0c7e042c10e8183065e0bc412b80d91b7a379c094c1290e0503666dc81a3006601ac31d82d51d46053431f810b043a060c0bb832f05e21a3418887210e324e5406c812a8623068c08981d105aa18ec751832f05e2095c29b886502561c049e6871b1bc50a7e1788139062235c46bd8d871aee037c14f807488f30b5431d8ea3065e0bc40198273022601ac346810d029a0c4449a8e0d1cea395c06f829d00e90f0e04088f682531c049e6871a81b31534432403381b2042c31f8257078600cc08f801b00a6358422d8128806705dc0198d608787364c06c82571ac200cc0bf8e0881b3044c31e863b0c7e109c2fb85a70af6358477380d91ca6163c166cec908561f8206cc0d90452386499f883e825304a475f421d8096047a089c1130c7a18fc16782d51c623afca2f826f00aa1cfc1ff412f80a6047a089c11304fa38c2089ce091ac2042c12b811308563b2495c812988be3b4a089ce310c7e00cc0bb817f0762364a085c63d083238c431e863f046e24cc16a863b1d460cbc178810b022603f407d801705ae087409781291bae36c438192a70dba213c373421d81be03649b48d4482530b5431d8ea3065e0bc4085814701f624cc076868d025e10bc37386d7270a153443281291b7104be751810b028e3b7a085c21d0c3a186c097810b0c7606dc4a2868d0c7e152427b82cf0052087430e861b025e042c0da861505aa18ec499806b02960cbc192859b043d08764a289330c7a106401482cf059a04c40a08103043a37e43d68dd11c3e360c7218179045225ba166c63d083238c4499803701da2514167801d00461de44a4802b002e00a46dc89510dae4e1416684391d9216ac771847b0b363b4c10f8083078633d472942cd88d2016c31e863b0c7e0ff475f85f70b4e3b9c2bd82cd1d9211e423f858f1da63b8c72981af054a33c24a8c9330056005c31e863b0c7e1b9c70c84271ca60ff42d3858f1d7e10ac764494981be38224a2cedf09a224e634689358a9a223a499c01705ae34c403c84430d1a0b1c493cedf111f223c432c63b0c7e219426984db1621219631d892710c924be2408424925718ec1978d1c924f135c59a47e187ee3afa39fc02d00361cfa027c04f0fc124961a681b5068d248e0db93249243) (ReplayFast.packedGroup 6 0x48a19fc89f0912138436887ef0f220cfc250400180ce019400084070ae619a425289a0819713d44264001912e032c06485a5094a0e74416859900020da45e340018002019c4848a6b10b920b62d288ca8cb3196433844a5a53a13442d2806500c6167c277814b021a23bc252882c91df2f2448e88fc894b12943ca87410002242c19a890491d30da453548c98b86370a45ec22d1e95139e28484e691770acc0c148b98a1a12fa45bc33510fb27e4183444b90fa112a0bec8b702fa05ec81f48b79f4205e47e848818e320fa4585487d91e205fc0bc8faa906737644198b2281bb3fe406e91e690e702e403c41858e860612438c9d3137614844d8484f86a60d1a3a2c509097d161608a84ba834f04840d081a7035e42fa2b4c04704010ec61d8812f0af110ce1f6854f0f2a1d043a287550ad210cc114858480f70cac32d807a9083013410040af815e1ae21e1c40d0e390d3e1e1834e8bcb02242f2483fa2a63f7c12d915e90672cdc2908b1690570df4414c351068d208e4fa81f314ad1f5e24185fa80fb020403e8fe88fa70df41054431954e2aa42e28cde8693135496183490861164e38d85928f330d6c4c6433d867a34ac2ac476f8c6e20ca0c3c6b70eee14440c34763865e053a3a5c085050d1cfe10f8d0505560a1a21bc02b0036047a02ac0550aee10da378d2c1025d0cf61b0833c8c57070c37841838c4a1874315863103051c86082812a87bf144c24783df0dfd04760c08cca822b045408e802e8c33171c46441858b8a0612120c5630481161e0678586856f186415b42bf85aa0afa383c4f11051187e193861e85ef198c17b40f38b9e03ca313c5cf03650dce2e383728bbb17346b1436d8b8e0db20acc0e302b1161e1c18e2e85ef190c17b40f386ae03ca2bec5c1153d13ae1a88d6a898f07f410081dd0fc5131602892f2875b0eb434b44078c46101a080c4c5020210b42148f7a898b4964922842f1efd0ade310862f0c4e1b5a0d6c2b7044500de01b8b3304362d1c0d68b1d09b6191c33287f70eee1502243c3ef0af90bd63c08290835b086c5a38b1d0c8e06b459d84eb1bbe13120d6c037166606b457682f5161e070c4c5850d0236177457f8b1d09d616545a085870fea1fb43a28799090e1f4c1f19270890f00dc5998487098e4be22eec4ed11f50bd658e80371666086c5a3849b098e0bd22c3c21b25fe2d1a2bec9170cd5140e3b1927087a3146c1e844c78a262ca207cc5cf01f1124628d823085e71954206854f041e16120d6c1ad1692124459d859f168e00dc59985a115fe1394420876e835b124459d8037166616545a082f30b3e11dc5a38ac513e2191410786670fea1fb43aa874f0f3206b457f84e5098e1ae458e8511081a1c82263c35f06fa131c56d41ad892206b2179c491167616842488b3b0b2a2d0458e865105e6174c57f840d0a062d1c97f87f50fda1d5439f85870a2214fc6e58ac48a07124442744eb85e62c72248cb1d09d62d1c6ef85c7092113ae2cc8b4109d60cb42d2818b15fe1dd40f844eb8b322d043dd85a503e22bfa267c51b11dd13362f3847689970d7c3034491806e1b3c599421b9bbe169410d448d865a2252239c5cf05aa1e04079443589fe0fac21a42f5961e2c74323803705ea2cca208c64705eb138496442f3806e2ccc26d84d9168e169457f42e18a9e13fa119c359285108c60e18198845f19341b2947510fa4ba20e9c2610269068e2a78820806f00dc2a584d1006e068c3af8b4103a62bfc27984eb168e2c7458788711bf5068e11781a3168d08be3ba81d304372bfc2cf859916762d040f8c6370a9e171c95284fe83a713c401b85450a122c3c2d28b470b3616845a08d391675070631f8a008347068c5878509006e1c1a0d1c1a307d20fbc57f81ad8b422cea0d1cb49091a2c7207ac7bb1b8500de41f8b47006e03d44b38b0e81eb00dc26883fe806f140c41f8b4710560bcc41187ed0f324a043fa94490fde17ec15e86350a2227c407a81a30a52377c5948b49163a123c32192fd09961334239803681eb27c4281883f168e20ac17988230fda1e6494087f528921fbc2fd82bd0c6a14442348527163a377c5948b490c8e123c97e84cb099a00de0d688b7117607045a0857d0afe10443a58231045e03d417a803703a61b043808124838306b415388b7117615ec2cd85950bc22bfc59d87d70e6a4ff4224806d046608c40f882f90435068e4f88503107e2d1c41582f310461fe43b987ed0f321fbc3dc85fb057a144445c88bd25aa1de45768a53074a50fc15381a305c21dd45a48881038216541fc8b3a83832d1c5a4864313e2144445b88bb168211ac2ee8b3b0b42001457f898b03824eec9ca8b1d25f210342488125099d0b861af8799107e2d1c31a851101221ad441e8ddf16522c745a08641158a123c26582e10999140e41f8b4710560bcc41187f90ee617ec28888b9117a00245a485290a4e4b543bc8aed14a627c464d835f012220f45a08ac5065e113c10791a885e720fc5a385110ba60bcc2a684d110e60bcc2a684d1107e2d1c28885e716522c745a0848f10461fb43cc92f909e22bfa179c83f168e1444284850b0a862c3c4c58b2909162c7426b88230fde1e443d088e905e6140a439c0091691219670789ca907f169457f883f109f167c59d483f963a16645a0840d0a9e))) (q (ReplayFast.packedGroup 6 0x278c1608a4486c319a402c84ef07fd086e3348059067a19f42e780f906a6070414a8afb15be18dc1a985cf1bbe260c57c8d5f0e220d7c97185d30bee13a410d433d8cd2016403d8adf067a1c2c0648715156e18dc1b089e3148a0b0440a47158c6e377c5cc8b4d13fa29842e481f305821a0c94a873306be49cc0488bae8e170cf402c866917da2eb453d8a0d0e160b043ab823d18ad0cf602c833d0cd11b7629686dc867b19f407c807b0b322adc4c18acd15ee056c56f8afd067a278a385c07b16cd1bb611e88ce8bb718fc2ed46698cd22c02367c0f9016d19a633482958b8e0a52334cddf0a022bd231cc6cf15e9118611e84608c331edc39e84608c27071425c45e58a1a066a2efc0eb03e9117e7fc921d08be483a062c381018a07d22dec5290d6d164e1f188b8864311e419045898c5a18c42c945858a1a306a162c37d058a35622b9c6b50c4a20aa28cc6c502de0bb4376405980b22bca280c6471b45084e07380a4830b07cc23582c10f45016602c818515f618e46ef85c70e1e1dec3c985010b32084a280c719128513d624485bc800300042f244f180021612262c001098904560008114894b00043e5410b8002042a251c0010f8512860008c3683eb00040fa4269800209a223cc001174111b60008714882300046ce43c5800236d21bbc00117750cfe0008778867300042ef42fd80024b5206ac00101a900be000802e838b000493d418580b21e1431c818503890b166fb86b4838b01640e242958b86315a02cc2950b320984162805915f6195c1c683f70b8e0bf428883390912122c61a433987de0ce425187950e82250c57e433984462adc57e8af713c6083c4a191030f6e05e471242fd89e6152a162c2950ea6260a159c7c510410a565808afb0c72377c2e3870f0f260a5457a42338f6a02920c2c3ef0b8e377c38789970f2618144e58184842731341ee8c3a838b377c62c8c4b18ae170c3678c38830b31441ee8c3e81770fbc25286030c0a1f9c05d41238c321f6208fc3810465032e12a878705661ad2064c5c90b8229f2047c92d030a1f0203fc00104a62e7202cc0590c7201fc6138c2b185e03244dc8451024636da03fc0590c72032c03f8d8b188d01fe1f785c7011e01fc2cc8c5a8197311424580cb0ebe14449498c56819731142458c5518ae154c06589b91b6d032e22885c31bbe20e2064c48f1849016631c8ddf00b231146138c490b8e1c3c3c982951869016602c86391bbe03242e3811f185e30c422887250ed2032c616875f0a2214043028da2823f047c3af851107de171c0af8c610c26209a08fc639023d048e2e988f4823f122c1f785c71bbe047c228855102be0cd406685110f6e1d042e986b30f3e1cf43208e010b760ce4385411f9bbe211c62d40cd88a222da065cddf0589032602c86391bbe30ac62c848b18ae170c2288903252614443af8c550c8a154c406894a80b32eb45d88bab174e0fbc2e38059104d023e1f7845102be38cc45b407f9bbe211a034c3570775019e3228da280cb30c41f78c5880c7356c4ed8d2280b32ea426b8ba680270d1499240018002004c1968013024601640658670806b10ac8d8401380262142010d217234e15fc916401f8b8e19a2009c013109900763f78d21006d004e27a8013114e007445f889b1146227c2898410803b01a403184ed105e12d4222401380ca018c009833f002613d4010801f09da166c2d0882f0ac2000402c832709da023c31f858900d2018c00e801f006a0bbc31984ad088900d61a888070f4d004e27a88a705fa0334009811f028e016404787cd006a01fc29d87b1285e19ac45f40358002109c1d080c900ce018c00e85111ab21adc0b683af0f3a11e401a81a5038a22140bc8229219503363e68013019a084a151c2271a21084e000858900ce018c684881d08f1004e17e806500c6007400988c6823f0bf4250407f88da01fa066c2fd09ea033406483c50a660074009811f00ce0194031814b0f9a3d2434c8001074201940318f0b1e2a3cf40d080ef044e3d8c1d78f7705460be4109837586ee0dd21e2c4f50002019c0328063078a052c02c808f0d6e1f341d78f491e7a089c7b143c585fa0f12250c06500c60074009857285fb13d404787cd05fa12840a384f100020d6428c819a8f9b004c00f87cd03f50bf600083590b12019c0318013003e1fac34b82fd1c3e34741148e428fd700041ac88588f3b019c031879d0fd63c0c1138f048fd708a4116904c8f9b00041ab85890026007c17e88828f3b019c03190431e0208ac82247098c7e142446246d1885644aa091c4f3024513c6000801f07970afc384860680031e74368800107960cac45f882d1156213427684f1114e1914252889a8f3b214444f86d110ba229c00f801300020f2c41682010656019c03188bf11561f3426d87ef0ff21ee43b9846b10f21fac459879c8fd7173c44b83cb011e21a44538059003e004c4168201074a0ea41af81c30d6a20c446d85f70fd522ce0338063045a089c7a5485d89ea2132368c6d1116513d627384f4905b168442647eb86b60a223f2c0370b86368a368c59b10990f2e1e5884c8cd319e43874573823e053227ac4f1094112962e387ea894316843f243cb87960002203c5c7108d0006000889b109a0194031833f89da0542000c001117e0cfc453884d09e2) (q (ReplayFast.packedGroup 6 0x1c54212885d00ce27ba212cd6f099a1eec212806714a110960f984248f13253c4a68789099a35bc47a89388e2b0d4438a4789929a253c3c4894d149e2b0456b85cb0fc11e261be80911ade1e2449c4959891e23e22c9c4d10b25253e4a7894d167e171c446c775111a368a4abc35705aa4d82212c4250c6a4a94496803687f350ec3f7867507f12556014816e83af075c2a5495389c60fa4305494d8b2a2532000d2b1000125467078dc2926319e433b8bfd196524863238645126111e61fa83f1094e197c33e863d08f215bc319404b809624824a7c7e70319182e31a860b0fde19943008b848c171e44305494d8fce377c4178da29297034c98349078396241c79d456788ee0e042fb856692934c542238484928f0d649b049459bfe231a3ebc7d70a6525061c083b48b0f161c12849399bbe368a49acb1502b62612499c2c3048a0a1a493c695052124966ef8dc28c17182c3914921913a273405f8254867b0cf442243ab8756095248fc5a1000924760528ba30465245e1f4879a8b530214454839b0b5103ae2fb80ea921718cc0f681c4921306441a286b4920f072c7a282271ebd03ae07582688c33186449648198b9e1abc358807e8087010c0b747518b9e20622acc7230ea215622afc653041e157c23549058cfa33e40654303844e0c0a475c1f308f503de0ad848f01ed0ace2a885550565101e1f784068cab19545bd8651171d19563298655194d1bb62e286ec91bf04d40a645df8bbe0eda425c20f02b643523fec42307c11dae6378c87081a30c2032c8df00c91cee31b87fc8e7325a442588eb11161cec4a344578ed61ce47d0420388ae080c35a48fda64a06d40db86b68e630f4c39848f58c8e191464f45838a9e160a35dcd4b0baa155440842318a2e08c20f5c8f503d61aea423c637108d1aee54088fd0d7523d695988f50d751b4679886d1224923f6067824f11e923ee6308451189123de34a84bc91eb0d1c0da92b291e313544d6440598421012477cc89190e175464543e18c4618841f04591924216441b78b4f1735227644e828891bf0fac1f48c8488f718dc67441818cf219ec5e6411d830211ec08e8513195d22fe2e685788117022c042845e892715dc2d342f9a12a481417c91a4833f10ac8bd4165833e06840b2932d092522be45f88ae916f22dc51d48dba0c210ac83248d78a1a0fda059d3e71c5202ca463c5cd0aba15e245fc44b04521c5a45ec8bf244920a684d88c71e290b4616883af049e20a2454c8bd11523cfc1159160917b467c45e914480a7014c1fe48d387ee0402467cf49085a46ca01ac0351e9103ee07d83b4855309bc15448cb9512235c552487d90fa24b201ac0352365231e215909c918b48544838f6c917f3db4216921491770ef45f38db6916f114451848b383e6023a3c7c7370f1d22ae06993e886930fa41a448a787d210341a44885806e22142e186351b661fbc6ed8666910b221401b45658cce1fbca1787b90ac91f8633d87e091470b0c148489f89ae048a410c5530baa2082429c5cf10a5206646f833f10320352349c6250f0e1c8435a447d8d2a1a4c23e489b9136138c26e8b0491372bd426b8af2912f0b0c122829090d321a458284db161111962288464910b170c3248da4819b0fbc0664883889e1a842fd48418a1a1684420487993c207cc52148498cfa03e20b5c02302d50d861c483608d9f19fc36740c586fa031205dc4e1017510963008424807f076c01f4013836a004a390c34111750c5e18b872088bb1a24342829108ba0a3a3eec2970fb91b0e33b86c28acb18dc2b245b98ca616e2340c6351319081e070820681ef170c07b44258d02109201fc019007d16262e08848894336b425042fb8c4616220e0c5cf0381054631983d3095a0bea07dc15101f604aa434c4e11aa103ee0a980fb02a11fae0288190837306ec0dc86b68f1319243228b888beb1fac2708d3e878b170c667416b86a600ac00b84a1078a09240b580d4821f02f41c2810f041606dc2fa86b88e2f1c5c3c488d32159217633d86771405214632288509007200c4af8c1890b325ec54285c519051bb616f86ec90a3191c3248b788fa70b543e947cb8f960a22426c1f512b5210620f80048a3306dc28c483988a208f404a8fea8c17182c24f48318cf619dc534482f8c8e191458d482d925e1f2435940e781ce2732413c65f064e0c7240ec04d00a2066a40ac1bb06490e461c885ed1079203628592cc900f272c71689d0875702fc1ed437f87561a5a099c32706fe04cc18d47eb98fe136c63847e78b8600da3ecc5cb14891f3695083cc8f97202c14647c38a263352189c2ab062516f632f83930b791ed61b28bf48f471a4416346698cf619a2188c31103c91e7e06885f08f3b052c0a784bd09da24423cac0bd1c2111ce1ab84728f2718fc319868709711de60a6830d02a5116622c831c870f0e1c1c480d48eaf0a24420828c8e83005c04e81d48e6735bc39147198a7e120c23b411785d2045a38ac38128511c2e33a930e8d0719d433b8ce08cd319dc5ec44e992821b521ffc5c70d0506662e084e88193145c0cc405980b219a498280c887530df46ac82c5036e181c275436185ca06ec0db818f06490cf64be8324843718dc69d40c980b20cf433e821b06c21b3c57d80c915f2260c56f86371bbe070c34187730752) (ReplayFast.packedGroup 6 0x3b401f85cd0586071c2bb86db0a9637840a4845e838f167c4a680ed058600fc2a486bf0a9617cc0a28149038e085c96080bd0fd201d44c641c7807e152c0a485cd039203b4096c2c308bd03b601f826480ff0b9419e403f8b3e253401f8511165616545a18b1f091e256401b403f807e1654288859f1186248433387ef0f4200dc45086ff114900fe03f89fd129a167c2e68595168616841de80ed038e153490a857f234a04b444182ab08f200fa0e3c5950b420ef45a18509141246942bf921481db16542d083bd00fe27f44a68a031202167c5a18e290a221f74237840d0a6a03b4284854311de135490b40ed857a23741a98271239e484c2d9822e80ff24042e989fd129a280c2cf86bf065e0bc42e6859516861684288863d077a28040de82ad061a0c3c48b852700fe0e2c08994831602149c06a80d70d7e14dc5058177082e051c0c8930b01da4b04368882903420494a3481c694171afc1ae86970a8605343788100922f1f7448b88ee9403174c2ca8901129a167c35f832f1686168441e8a0111dd2826155803e94031f7428889178ca211bc20684d5122d24062cf89fd129a28044804a038cfa167c480c59512012806293852905f927f62e98b5493a300dc2ea8b4a88df11bc655420984124a824a4c1c9090a252415b857888df154c3288caf0732170c2ea846e8ca3192c3288cae845f08bc65548e58ab615e23f6c8af13f61c72189cb0106261fb49408b0318c62fa44728baa933b25d44e8890690e321c44ce49fb968628a42068a0e93f31bbc4ee482390462cfa4fbc1711c3d27c60c98729910e070c43c46198ba618620c3c1c30e5219ac1af81870fed0d3e1c582e5069d276e10791a4845f33ac60f822f17bd27464d8840d135127362d28079002e0114497c12b029d0b7e2a985d505bd23362cc896483e7279c0f98a488acb0f8c2b2483b8a1618022e2c2230cba20ea19dc92f119a38f216fc5c5047a0b7c19d46538c8a194a02ec05d222d079e24181e6868b0d1410c49cb8a120fda4e4c9fb086d147e434851e90bb34cc42e400b8cae36dc00586b48eb34c4c1bc849884bb1d6412e41838822060a0b2c1650b6902be0688527015d0926124828c88e7142c1ac80f3103a11ca48ac6751229234e46980588ca7194c3258b9693871f64a2649bfa37a47f41158f8a9373197c44248f9891e23e2467c8cf237905c60b889f28df320740fd41718df22952007c01b02e219f433f807901824c7400749a3837a0dda2abc5570d4d0cee1b7833a93430b94427499f8c6e2bea402c80523090c4e333943b062523a611f80f107461b42189c64518bd001e442800701824f9a003c3130b420a4c2bb80070b2a0f5c2cf8515065e23145b48c65141e2fbc4748c5c862717340e440a381462b7a017c1f903ee00ba008c6210c5e0c4c008499d933e26c44e9822f134d1c4e8b58f6d234a485491482290e25264e2d085cd131615e412285fa93171b6c2fd40079c52001a3eecc5d18ca17546304215839e1f74113821490f321e457449838236260c42487750b8e164a4c1c5631ade00dc33b85938aca164c6e14251816e094249ac93513c525ee6618b83041e28c20adc35316ae0d5c197879906b625ec21180d117064c940ad90e692f72da45bd8b8f081a0d5c197921492ef20045ca4395817e02f41ca49718b162f9a4b7c59f00b125b61a18bb292d7385c0f040ab815620b236bc0bf017a0e543fd466d820219b436b4969838a12ea4b3d00922fa098c8fb4965835a1a849714961877a2f9c35942e985d24b5a4adca371476154c4ad43c988462f9c1e448278aa6209a0bec17d217605f468b902a88af115c1b184290e39257e2e88d05043e04b405f87ca80af015c2bc455d8ba215740fb857890df18b443781c492770fa449d48d18a36234247cc51311f114d619b823b0a69256e5148a3f1462209c51d403f8b9a04b401f821e92b3154c47c494f8aa61b0a468c64d1a96184446844a38c8e2c62190c047027e0c8202bc057094523ae10f8e1703c9076e0ed88ea9283114480649398c6e36a249ac1f31489244e1ab89409207146c3268a770da90c6e4f481f314950c4632d863b06220c6a46dc8db1e1514fe38c852d0a7d20261f6879a880f18dc203450387d6140c17047b389121354404479b89be192c206851b0f35147e59a87b316210e1e32f851e82d70e1c0b548f58ede00da475cb9f1a0617ea3cfc0cf0f3d147e1c5851e8e9702243a5416982d24aca3cecb7f0f3922360708f6c90bb1314417c02d122518162e488ea8c0700ac0b74601910a18043f385010c051806300894d1b31180e3f3818d0c02253431a8ca5194219dc3ff8da30e7a180c302404b809606ca413c52112b107fe04a81fe8c03209c2e388850c020e2c01b86771b46024441748278b8e063444646058c0a197c31a840b08a2342c9494601806e1eec2e386351b4618143238ad1162a24d448145658c6a159430186011a751f8633c81f08f1319ec23d4693966e02ec589455f8a9e157a0f4c1e90d251c5633e85da80ff173c03f44cf8c9a133a266c381104d0f4632683d086270c4c19240fd833603f40d44425884a253c26686498702181a266c94f084a253432485c7099a37743dd8da28c93133456b8ac10cf619243f244cd86fa181a212c94f129a1e2444284cd1ade))))) (q (q (q (ReplayFast.packedGroup 6 0xef60bb8600876b0e1416a830d8b9e042a03ac075061a48721d9c805119e089c1148f6286971284301834a8757525c148405d872e01721b7c32f08bd0d9e348889d0d220eac0d9419fa2ee067c79e42f3940e25d40e18a3485bf478c90083a322310abe10f8cf7118d077e18588bc83bb153c302404383be077402192be85170a2c2ce87c8853f09a497141f38aea186a0e3c1f31631053e196814e82a70a4402384c6829f053c2cf81531632279c97a8abb253a2c8414f8a49038e00da14fc35705aa173c01b85d50565054e2d2859f029e0a7c4f189ed02a6140c154429f853e19d42d2859f029e196497a81530552146c16f81fd055e0bcc2a7836f09b20d9c1078a410dde172423d436f8c0a29121b3d1c1228a0ef442d893485e72b0457d820f081a13648da83bd23810b7e28d835705aa173c01b88d10d762bea14fc5a50b3e053c32c929d25ea2c0c5648b3f081a083c2af829f14ad075e92c893d24d9053e32c81d7029e1afc58641d78cb2075c2cf8b3883af19640eb92f515864a745a285c70c6e0aa448184cf06a22b620ebc6591635053e32c8b1b029e196494e92f515862d140a982a9140a0d7c1b783b315b1054e97a854b080a1c1494e92f503ad053e0a7865902a62c3416f85a50b3e2bf459c87b3006d0b7e32c814f1635054e08684a2829f0434251814f0866196494e92f502a60bcc50f415385be0ed416f810d25ea134c0a942df8866053c97a8659055e4694107835106ae27fc4ea82df14350bce10791a5055f06b422783b8829f0d9c219929d1642053c15489f5091216942cf8b03167e0bcc3c782ae829f0d9c086929d0866196497a8417131e054c0a78b7f0b0a27d21b3c49f021a4a7497a81530e0a075e1b381d713991616107870506ce09d40d68716893f127c2d2859f15ea2c641f68b190cea171c42344d3877603a44e6449f8552134c244810d054a146c3518121029d10ce338810d0c82196497a85a50b3e2aec56189dd156e2b0420684a31572122426a83ed0866127a251c59f0ce2188c2d284bb0d9612e434a92f5125e0ed21e2c339076d046e08d83c508cb161430043c58236226c41d82c6823721a41e2811b0c010f163008931129a0f146b7859309450f164a684d111720f8c498863506b6179404683c50e2214042c987491942119464643c58d3a136c2e383c48d3b170c2e38ca08947128c6d140018cbe0d4c4c8838b12ba34dc0db80010d690ab613480d50d6a0ab42fd46898b160a2c6db43c7878e3db2333c72f24e5195632b86dc8ca317dc97182ad001518a645d88c48c37173c0fe42fb8c360bea0c1c0890305185e323871e8c2316944b745e38c8a19422d9c8510ca90f9e0da896c84db185c34e86850d121a1c09b86f904fa09b40da83e68a33146449145a98cee1bb22a4c0890b51150e29488188a6b110444b41eb8c5e07aa17dc62905f51496220893289f30d6c3a8448f8b861eaa237cc6518c22d0c4138c48882b10640b743d793be2e1a1d8c57707b603ca19ec409044a0afa14fc29f035a4692194c4af07ed0a9e1948912839300dc1538af905522cd42e181c912a62c220e4c01d166207241548b3513061802154c01d0b322cc2153c01d0b362cc2152c5d5006d06c61af89a0803b007415482a5157e00dc2a982a7165e13fc3db8737036227aa153c59f00390a9600e859f006e154c00e8b2f054a2c246ad87bf0ece0a9c154c5a515f10a9e5848889162d0a9603d801c8543170c6a9424987260cfa00ecb350c6a00746d741c98b2a2cba0e3c46b147220820d8c2f3162d06be44191a483570d4c167824881bf2cac06f8b1e8127030c29f809282f724e43f741038d92258a076c461006d03860d18a391285037e37f8036815f078c98d8288813f167c48f407d804a005442181fa807f253401f405b8baa20843088bbc807f167c2ca8b43007e016c036c40d163d016e2cf80ed160100fe01f805b00fa17cc2ca80ed07ae108498a801b1132117c2ca80ed00b600fc03e854b08420cf42f985cd00da108c4a4802d0036519406984370b3e0aa444c80d1005613442a48695057a0cbc04f8b65015d027e0b787751336027c01b85c3100d027e0be887080fb2d54036c0ed12e1016e01f805b08d24f9c006925a80b7167c2ca894d16860cf40e380ed007e016c2fb80e10a9601b404188fb116e01f4078809f11aa231401a81030282051c1158297041e3c440388f06813f16540568243173d01f62bb8dff173e241a036c05b0bee17346f0925480b70cf42ca803f0b9a15242fd8a0900da027c8d9805b0206496a02dc07d00b644aa03ec2a51516495c15481c880b7037c02d853724aa072422d93e7055226f401580d1200e01f43f488e702f643ba04fc1c71efd01b60e38f7f0b3e253445b80ed11f60cf42ca85cd0bf628240e3803f00da23548db8577045245fa036c33d0b2a03b42cf894d24ba00fc2f98b43038e14dc081859f116e23ec036830d0b2a17342fd8a0903560a9415382a1006a46ac8c785770ade4b0404f8013076222ba0d5c05b0732020ca1684f90e561c9c0d58cc70baa14920d5c52108a2178a070c0e11e5a038c7af40e181c2037c88841038b9a18f40d281ab036206bc85b911f20ea040c0d4841512f90cf601f89b4861b273c22889ba84e319f435b83170c6508be0958cee838f) (q (ReplayFast.packedGroup 6 0x33c33e863d0cbe17141f985950b3e124c4a693150b9a1c541fa80a70e7201b434a84af01f617ac2fb85de81f717ec32f898d01f60ebc22587ec80db173438a80730b3e0fd405383f30b2a124c4a6803f01260294067867d0c7a197c2e28641262a12e426883df00da17ec16c81750f3a0daa036c5950b3e2d0c2fb8b0100da241a052c56f1326091435683b9076e052433040938b9a1c54039859f129a18f425a87a7007e0fd40538587088e101203ac05109c901ce01f80cf00e617ac16585cd041a08cc04980a5070a168417e867d037e165431e838106761c5447e88830b3e01d468a813302861f7c07541338b2a16cc1c185cd007e34540998579118e253431684f1160213440a4819f006a03c411383de826716cc6d3820906d501d605283810b2a01cc2f5803f0b9a033c10682330b3e16cc165867d037e18f438a88fd083e0dfc0998074870712542d6407588fa369c1048074826719f4052863d0b9a0dfc1c0859500e617ac01f80cf041a08cc04983850b3e16cc4418715059616843ef80eb028a08245a18b01035a469491284d907ad02962d08073007e1734067820d0bd608cc0df86b70a5a06ec2ca82af25620ea438a80a511fa167c2fb83b9076e1a5409984bd097e1c3426885b307060daa099c0730b2a2f9c01f80cf055e17341068233028e04cc08085b304122c021d4c29300f2011423e8304837f173438a803f019e083403982330b2a188c31086410d5a1aac32b865f0b4222fc46c8be706f217dc0b98da704122c040df83b9076e050c47b41bf820223140a081bf01d508ce4158625075101ce2e6803f019e0834039837d0ae501ce2e680730bf5082608d838280e701cc1c282090d7101ce11988bf0b2a1684989842108ee01cc17e82090a2a1212104c03f019e173411988bf137a11dc2cf85950e2a16cc3dd820d0412101408d886489cb19f45eb42338c421acc10486b5070a11dc039803f0b9a1c54958810b075e08cc22f41ad93620e640d643df946228ec51489fb07be28d21c1c7bb10c90dae0be898c819f033c06983830bda0daa1fcca4f148e0fe4524408189ca2c22038c08100e1081e04082068aeb02043964569810233d22b2c08110c105660408158899f020436044b181021af2224c0810891123604093ba88db02043a6446ba41e15dc8b540a18142087a225c9230d7110ee01f8000875b134c5a141ad82ee324c2bd8a2907020e141be81ad16f64c944258bc28637157410c429f87d61c0a109c4ef029d031628b852116e9002e2b1800b03fa166418d82130d3203140058283066e08ec033829f22d6195c2fc866f055a03a4402429f8d32019c21388ba84270314005856315ca292c0fe831b13d20b048af40c5829e03141c292e30bee0a7a062c00b0ad214fc23680c5177e18ec235867d065a17e41d685990cae0c6c21d8de90ac607f40a782130bb61592109c69900ce23f4109850f0b9612c4225446b865a11ac1dd446d865a0b6406080b908da11ae435865706b223f434c85990ad214fc4b2806700160c6c2b181fd029e109c98184cf08d61efc246876705860514444844b135511ae4968cc1153611ac51745698cae16ba294c14f053f19bc1dc40c5818a236414f448d8ac607f43ed89e888cf0e1430341b5836a06dc40f40e18cde2312005c699001615a41da865704a6173c03384270ac618ec07084f308aa0d4c2cc850910a622ec469833f0b090ed6294866f0a95038624686990016171c2e7806709e609842cc86510bf6174c1da8abd164e0fac07043b58d32019c5108a2f0a9a1ecc2848a1280171a64033800b08ce2c540e48503164d002e1da88a500150ed6195856880171a6403384270b9e166445d87fb0cae158c31d859301a603042f583b5001615a422a83530cde167442485cb0bca15d416183db020117960a184b5020115d621385e50d9625dc29a85748bcb05f408484ba8b9726bc4db8503136516761a985cf11a6143c16181431316242414745938d32019c21385991176158c19f85930cde15a22c9c5cf0ff6109c31d814f253a195422a83530b0a040446986cb096a04ac10245858586054a2bac12b029915a66f6853d0acb1a6403384270ac60fdc2cc88bb025a2312205c66f2349019e5968067081601642d28b2a88cf119c3af440b8b4225bc624406780ce102c59287bb0b2a2c9c32287e488172b4c33d85c70816368a033c56500ce377c02c8a79007e172c31c8c4280cf1684442838b012235bc2b48d9900ce32e22b4c38b0122377c5938a4b080e0ef435f8b068acb15a42b2888506a6197c1c5895d0b36341447f807e8ad3016401f8565800222122afc25b04c6453a27dc3ab0ad1136e5a1897b07ae144c269cb7b13b628a2267cc8f16e6276c51043c19ab20b141a883c0898f122c70e449f807e1f1a209c5c307de104c7004095931a025452a4405806e26345958add10722952041cc4918c223e46284081806e020420284fb0fa250bc21940818106020424f87ef0f9e131c45a80370aa6170c2dd44c78b2a22b2251c03f0a1d127e2028433823619aa1ffc63707fd0e8e901911b07464792202c8c10b3e020c0408c3d006d0fe6323889e877b0fe420283bd131e260c20286930b92198c28f8e2c880b10142e48924880b07241de84db130a07242b184e500b2172443485651a49) (ReplayFast.packedGroup 6 0x15742db40a18c0223541ed8291050e0d4c3cc8d05264a22bc25983b280eb16844b88595018e17dc0fc81f7052615dc0e28383005e045409884bd02961a5401f859f0b4215dc056829300ea25c427b8785020226fc4f14075801a167c2d082930aee15c42ca88430ba60bc40fb803f0ba218f4437897100ea0cc433f845505ca18cc6f0833307c20c54187846909e2018426885ab01422bd45b7800908dd028636880f102b208fa03ac52b0ba601d441988d480eb0c4c57a40138f961e1c00c93690755003641b800d0aee03cc03a809f0b2a174429883b0801b168444a85d105aa01d405082b5013e0d5c40d803f0c7a1574006814902860b0c079813b03f21a5c4b4850e801b168444a80a70ba20b5403a80a10b2a0294682809f007e2f9c16a83a104ae00d408080f100be05043f982970c0e20a40098401034e2354006846c81730b0c07940a780ea167c2ca85a10ba62bd44a6846e814b0ad447185f0814301d416a83570ba20afc1468595013e14c440540758c0e0df403a85d10cfa02842ed860080eb174433e80a10bb6206c2ca82d5007e18f419185a10b3e181c1c280750b660cf406781c906ae2d0c2fd85d317ce1ab40f382690a2a01cc06b81ad09b20f7c05285770a6a12bc1d940a5903616542e882d50bf62f9c03a833d007e072431e83230742095c2ae83cb04aa21bc2b887e304e20b0c03088d501e200d4006851d052e11b2050c0a5007e033c40d82d50ba21f4c2fd85a10bd6082c0fa80a105a5029631e84a30645028610c93591289024e424806c80eb19240134049865e0eb2013c59f014201b433e865f0c7a009c02485710eb218ca024c65f00ea009c01f839100da16843c285950092024c2e68124812700946a6821f099a0a0c2a440498b42012400a8872809301242d082c300ea197c0528203007e01b43c285cd022603a40498571073625344658b008127173402480270cbe01b433e863d0c661d642bc40498b42009c32f806d0cfa18f402480a8804f168432f867d0c7a18c4317802713261bac07d85eb0172024a013c03f0cbe18bc03a85cd004e044c06081750bee029a0bac5a10cbe00fc2ca896102ea15dc08089e30c7a18c42e6807500da1e14317867d0722079401381130182141c184852d1a5d05d62e680750c5e197c013812582260304049402780da00540138d4d0bb9044e1c880d502161c6411d40758cbe00fc2d0859512c201b43c283910cfa18f405e8393107a34bc2fb81bb11d60c94386862f01f6044c03a8c04822700fc45489e3129a05d207dc293122222fa075c393102a34ba052c03f0cbe1d6c69b838b06c220f49588268814300fc03685a109ed024e05e80bf00da168401f859f0f0a13dc2ca89610486253410f824f1a5a2d0c04180930162044c1cd8a91155a2a2453f86771275024e3c284f7115217dc0eb408393c6287451489fb069101c61f888e480db168407d859f012601b42e6803f0cfa18f42ca83c909fa020c1c180a106f217ec0ed85d30bda083405280eb03c201c408080b1052602f495886b706be0dbc092834f028606a43dd88b908ae1a040c18d2d02ea269c479898083071eec08d8950824b0404058845e80e33534254807101620524190836e80e3236c46280f1006a050419787f3052e1b44414870d05e2068403881e7001a2352075cd4d0d3207ec3c6804d008e040446d88c501e200d40a0832f052e03ac41482f1033a0e4c0778125047e23a41ba40a18b9a165403683c909fa020c1c180fb0b3e00fc4a68579118e2d0c3168bdb014217ec0c185d300e5060e2fd8b9f026602c409f81490ad60dba099c19f01e200d4368822705e502863168bdb096e12ec34a81eb0e720452041c06d0b9a16541e4859f01f6024c01f83f507e2124c4a68b430142020c0c180b103b204cc2fd92b10d42174c05281df0d6d060e2ca85cd0792124c4a6803f16022d0c52a81c9163e103426c896682eb28a451a89fb09b24962099c94d16022c7c206890713e502865a18493004a022401180850172243c43a888b126e028410b840d0396097a041c67d012618f42b784a70c66167c01f84d10b2a124c4a68b4307e20fd403684fd0b9a0f2407d8479082216cc19785d704064694269808307be174c052820f0fb6103452d80b123c6157c7fa40fb812601b401f85f704760cdc053c52d0d65029657a8ddf0fb214040398b42812701b427e85cd0cba18842d083c90cbe195c19788850c4600fc041865d0cae2d0c32f85d30d561a8403984d3234a103426d9218810717342d083c9065e22144c980830aee2f6c6d3836e81072d0c04191692426488c7b589fb0afe08b48d2844f23c9020e5a1839911f622dc20691671ed208a411691a5089e478a039caf518c2154c041406d80e60fcc1fa85cd0e2a00fc33e863d0b2a167c2b78493129a01b431186310782033c2c387391216088c23b853f0bee187a036c0930b2a167c039856f07e625345a193150b9a1c541fa80a707e200fc33e863d019e111c036863303ca060c05288fd01f601e49588b010d6e06b41e1898c81f72d0c98a84930e2a19f407d869502661ad42fb87ed133904ce1bf8317029503ee33e8697095e03ec18b814c81f70c1435a40a586a20df4250406d812601cc2e6863d0cbe029403684eb0f4e2dfc257814c80db01cc04980a5007e))) (q (ReplayFast.packedGroup 6 0x18e6b780f480c3180444284330fde01841c885bd00ba094c01f850b0cfa0d6c27c816310a600cc06a881d01361e02030c061007e046c6b786350e46182c1f78d9880c300fc31a87b90d32216439186790c1231d427f806680bb018c32b865f110a19745a18061009600d448d805d10ce19043128ac711862cf4595803700e601d403f8357106e0b542e982b313e501fe2288a55012a16a42098add02aa1b6203ac037167a2c7c3d987a3160101ce30a867d101a17cc08786af0a4e1292031c6570cbe221432e8b4300c2012c01a805d163e2cf45958893006e1ecc2288b0100c623fc0b8809506d9018e5a185cf065e02940d74061807e00d202ec65713722c4201ac9b90069012e2a7855319bd00d601a86571622195c58f865d168601740258b3c80bb16844538b0080af2d0c025c54f00c500d632b851e80631adc24186b4803b0d6407e86e4800f0b04333829c800b167c003801d087600142ca8409014d007600e811b006e1eec464401d800e167c2d0803f030200740498b01006e1e145888b2b0b86131a00ec007007e00342ca859f000a007432f85a112c206045a181c9131a2c0401b8aef163e070c20684d90b86380c04b401d9686102400e4007800e00fc006859f013e16540188b43006a2d2a018c635006100d632581c9131a2bbc56e89d10c5500c613d893f0fde00be3f38722804b25c42fd401d865e02948d24007800e0b5c01840078b2a00142bb81f7013e0d4c4af85a10b3e00344058007018603449f3836f071205ac03f87fd005d001e2e88005013e202c0d585a1052616542bb81f706a6257c2cf800d03f200fc012832f110a0e748d2834b000e00741378f2b221e08ac03a40258ba2001404f880b035600941a985a10b2a003401f88e101aa14ac1e6803104de266c242802b084100c62e885fb004b165404f83530cfe00fc31e8ba325a6017428740218cbe03aa00ec0cf05e5004641e82490bf500162d0859f0b2a00fc4a680c700220d6c42080050486020c3c284f70cfa197c1c8843b12c2087c00e88a90bee20f4580863d020222f42b792c106121cc200ec5d10a6a0b0c0ab40118b2a167c4a68b43007e00742cf894d0b422c042cf894d163e00440638021107a17dc3a5865f0b4216544b083910b3e25345a1800d007e103426c9259242a13dc23c8149055e04ca010c59f129a2d2c01f859f129a16545a1801d0b3e25342d0802500422c02012c94d0b3e2c7a010c59f0b2a25345a184d90a36234429d87b10efa305c6634011801a167c4a685a1007e0d7c0088021004a274c4e089b109b20f42012c03f001a167c2d0894d06be00440188595168600940e1801c8063305461187a907a22ffa012c03f001a167c2d0894d06be0044010859516860e9c00e8b1f0ee21ddc26c854080432fbc62889a918ca2bd40e183d48023167c4a685a1160200842b780c70716197c33e85a10b2a17440088071084218f40188025096612b40a889050612149445e40258b2a167c4a68b430f322c7c2068695004216842e8801100e2108406380250096021c01a404b87ea11e43094035810a1c72012c5950b3e25345a18799163e1034010856f018e0e4c1c585a10ba200440388421004a00a4173847902da00d429281df03d900d613c871c80630fd433e85d10c7a107c1b3889d095633e2010c0c707260e441c585a10b2a174400880710842126c4a6803f0b3e0bc4006855d117e0c6c157862d264a0084025847d051e0a2444e82c30bee00c4389814100c22c0401a819f10521b4446d81cf0b6203bc1798701267a133c08883e502f20962025c115028e022a010c4b709761a540254011818e16542cf894d16861684006803f0ba2090c3c284f714da004432f838b12c2015c18d80a1058601cc313828700421e6416b814300f20d8c00b8172814304045f78c511352070c89b4057818e00441c5865f0486168401f859f09ee1bc406585250ef100462d080c706be00fc4a6859f0b2a020c3c284f7048629b400886f10ade174406b807313261de2008c59f0b2a25345a185e30b42031c006803f117e004415b82c311520af405080570fb9035e29883da818f167c006832f018d033e5a183d7041e2d8c0e18998818f17442ca85a11106031c2cf894d168600340678919042e14d41a9815b0bf625c41ca91a5041e281c4fd82de819f25342d0859f0b2a033c06b835b1082020a06bc5a1007e25342cf8595018e033c00682f3262a27ec88c40cf878e4692063c5950aba08842cf80a7801a0cbc4a691a5168602964f9820f158d00462e885a10aba01cc2fd82bd117e11742ca873f013e18042cf800d014a00441af80a701410046310862f0021029e2d088bf0ab61884317809f0c02167c2ca803f014e1f346c6894b0023004418e40a7856e18043ee862d08be015c0a1814909761e1471c88ee80af14ac08e88d480231884317862d0c7a11640088a8f027204c415b8101121e015a052c09f0c02167c2ca85e3168502865a5887f15dd01ce2fb85b680bb00342cf809f0bee16542e885a1007e1e7c0398885065e1d745a191a500ba1f2c15a80a512f60e7403a820f16c62e4c22883a280eb281c45b83a280bb2d0c1a9815b00ba083c17940738ba216844b885950f3e17dc01f87d7013e167c2e98de100ea18045a1895b023a01cc05082170586) (q (ReplayFast.packedGroup 6 0x2cb4042805b006d02165938599000502062d28074800701dc0408b2d1656000c4c1807701022cb4595800301262c92040c08110c62caa040c08100ee1a6448f8cba810325e4595407780ee00fc592807700e60204300863716560984279800b157a16645968b270cea0da4327840709d2142458340818c0201dc040859f0b8e2c92040c5c70101020e1f68074810300fc65e407d8012115203bc0770b3e2c94005807d157a2cb403981c9130e124458a407d80ee167c592800b165a072403d85990b4a2c1c5938b15101201d2039c07315c901de3008b2a80e701cc2128b2a80e7053c27985a500ea084c1548b15160e167c2cc8b25164e002c1f6879b1659013e2cf8b24806718dc2e383ff252a086c2b686d30c1e0c0a012c7350e5611242ba805f060100861f785048013021c010800908863b7c0108707111d008600480330d1e1a2c01288a30041009643b80088043002416180091d46050c0a4807500421a34347863b0c7e066c012804f00e637bc6a48e3502fe23c443d4073804218f431d8170809f00cc6ba8d7f04c63e82012c63b14a9008601084830c7e0184019868f004a01f402788ec804b0084012810d00e60204751800900ee04f424186150c3a0ce419282b901aa06dc3d686008103002403b8ea3027a0524019868f0c761d8c44883c480e701d40398ea3001200cc31e863b02923a2c2d382c310ee15ec2c68d651c6a085472b407389ba21ea012cea300121a3431f802500ea05240a18d970a9a01ca012c0251d4602146cb80210a2218fc03085d30d1a21b42a685f4804b110c00440219d4600240a48ea3004a008404080831dbe18fc24e85391611020e0428d970a720722040c63f010614e40408b08810b050c0044083801211047614025804218fc751807500e63b7c0a4800880433a8c004868d0292151a004c00900661a2c2fd80210d6206f437a40218d1a0024019868b0bf6120c01280830c3a1a3c31d83b7058e14b429581bb004224ac1978e7f1d2646940428df8810f00cc34585fa81070094004851100661a3c34585fb0b3602b42e98d05051238c431e863b0c7e05c4030886d10450096698808300661a2c0124009801236e404381411d45021e0438ede80c7162c2d34009810e00cc34585fb0ba600240f78063011618ec31e8ca319560e6443e408b8c7a2c6431f808b0c861aa40918c6c8117171c31f8061090e31c2031c0330d1617ec31e8009105e015c77184c91d91015e24082848013021c019868b0bf6174c31e868f0c7618fc045805700c6163468280d90512025c0b88061104600242648e83045a349a04bce37099238aa02bc1210c7618fc04b80a10146015c50e40a380661a2c2fd85d30242025c050863f00c20bdc33287f50eaa028c50c8a1f0a9e00242648580814718fc0308121012e0bdc44f80a18c7a27b204bc0330d1617ec2e9863d0bce166c2c6807513da18ec31f8097143a1ecc51d40978c2a187431f8885064a0d7c3c58a1f0c2e28f2045c0330d1617ec31e863b0c7e022c2f3859b0b1a01d40318a25145228445138a2b07da190c37d408b8c76021c31e863f011628945148a1100c20bdc091408b80661a2c34780631a0a0a24718863d038d021e34684d10a8a223a042c7971b55020626b887a80c7018c0408d0d04563852040c22d0545018e0198d191c3608a471f404f8d1e18741e780330e9618ec68d86010e7100ce027863d0c7618fc01981fd1c620fe40b8404f8c7a095c0fe808100c6013c1618d60809f02046988d6100c618f431d85a70c7e38c4042858f009e394c75f82290de50216031808380ea18f431f82cc8103020412b80630d1a18f431d863f0a9a1e1467e8e3504ce370c0b840818c7a095c046863f010a020c0408e1e810b018c31d863f0d1a18f4347814703360fdc300817100ca389a040c26700c2063441140638d1a0b1c31d863d006607f4718888f02e2020403140838c7a18ec0fe89f6810302dc300407580ea166457e80750b3e00dc04285c301021754041864b133e132c3854085806e021c4f187c5010a02044108ab6810f01d42cf8afb0c6e377c6d440858102192c04180750b3e2bec4cf854f010e00dc2e086c3010a1c2c11a81b0810f0a94040408581461c2a040c0811605020e03a859f1bbe2bec4f181dd148902064b78075960201d431a8ddf138610ca03ac075000a2bea03acb0108661fbc2b186351bbe0a54391405996120164213882518d601d45b68a1700c2321402e88cd0b3232044b0820f081a01fe20591b480b3018464285a500b101d60308c850b320cac2d2805d12c232043088c6b081a4852030cddf00ea0184033c885000a009a030c4330fde000c31a807f0006018402e8081039213840334081884a018402e8b0915c2046c0c3407f9a42271a033c425039226240c38ae880072214001800500cd01ce2718080806319a4391400388661fdc3bb80610236000c1c98d2f0a2214ec0e4400380ce0d6c429842500c200042e7839100ba01cc27c80c10062042c1af82bd039218d421987ef0ff21dcc3dd807f0236000c05d8ae080ff1c8c1d285c3183101d60bd843280e7019c1ad885300c200041c8805d0cfa4d640398033067e1064417896b0062126410084c50e8101ce2e7835b10aa042a033c63500c210cc3f780b7004e1ccc41883bd0cd1) (ReplayFast.packedGroup 6 0x173c148809b00260d4c002801f008600da009c38f002501362cd8d05025e00145e5801f011208d40318353001a173c034807d071e17ec026826903de03940324069806e1704098894e80cb00dc00f85c1179619dc1af838b065e02c48d287db0266357c051406386a6000c33c803f003e19fc0e08037026e154408e821a80870454021404d806e173c002801f0c3217ea021c5cf0b3604bc35d80ca803b173c17a401386b6210c186400d8c0e00340a0800f00ca004c04085cf06ae0b542fd82bb00c602f4034801d057e0a3402685a7040210642f38043073d007616a85cf0bf6174c006801d003d018e16a85cf0bf6174c0068141001e01940098081003e0d5c3e5801d846a15f401b401382820074007800d05aa173c1fb84f7002500761ab800d0b9e00bc05c40138bf6018c04c400f92ae0d5c2e780130a120704384808b006e0504303800f00060d5c16a83a10b9e095c9ae88ab015e0b0c6c686730bb21a7c14b805f08a64f940b2846c8027000c00e814106ae0b5400685cf0c0e17ec15d84010b4e179c2c585e90026022c03b941d001e4d746c68146802710041ab8585029202f41bd8012829301d408a88d5095e12d436588de828f0b0c2974141828200da072c0e502a5050641b82d500d2181c1af800d003e174c2cd812f0aa20c9c0a08ba310d603d407985b9014d05062cd860705aa01a4193800d003e174c1ab85cf025e15543e2881b109a17ac32980a50b0504ee01b8005179604ec07d413d81f603e406581c901ea193428d81888277000c08a841c81bf000c01b80df01961e943b4864d08a21d8440b92e916b216ea09cc061000a042a00fc01f1679014e00f80528097007c02540a5803e0292024c01f009104de00f849e812b007c04a40df803e037a099c01f07ad04c600f89d0825f007c5a14125803e05c2091c01f02c1048600f876a823b007c4494065803e019208dc01f1235045600f811c8227007c0c04111803e10c2087c01f1c15043600f8d8e8217007c6964105803e1302081c01f118503fe00f8c6e81fb007c5e140fb803e2c7a07cc01f15dd03d600f8adc81e7007c56340eb803e2c42074c01f16e1035e00f8cae81a3007c66d40cb803e2d2a061c01f14a902c600f898c814f007c4f940a3803e281a048c01f1439019e00f89ac80c3007c3e340318cbe0e2c697836101220b9433e8845000a1b14061816e805f0b0c36d84fa803f253401884330fde007c3418635005d00c601881c908ca0182018c06700c200c408d8885084a007c4248ae9003e197c0c389888063028c3008537016e10cc3f7801f0c6a35bc01840a3804e221200ec01d01f1007e219942f003d01fe2138657081a13644b0807e81430a341a28190803b02041ac867f0d0a19f43438003003a0b541448947076e0eec455840f04e64f9c0ca81430a5d0076343835901421a1c33e867f01020d640bb83a1128e0edc455931b003a09cc13b93e7014616d40b286730bb21b1c34f93e5273e017c678815c81471a1c33f8359076e007413b83bb0d0a050c0ca8137001a1d5a050c27d04da065a040c7530d7e23fc0068081084a0192040c00d11fe1afc1fb80a308e60b0c34d405789aa01d2029c0910d6e1ad45a185110ba6256201dc4ad00a500ae1f48074802b13cc00a85a50b3e036200ac5a50029008e1f58074802b005494e83b50a961d4c04c828b12e200ac06b81d30299005602b929d002a195c33e8537004610f416181430e8a25c44b092e30bde165c34480a100360f9c390841702fa064c824844d032603ac8ad8fd9218e43ec37e803b048d008e2a686950a16152c06580810046149c00a80b1106a4a741da8657055a050c07480d10bf61ac40534081802a02042cf81928103015c04040eb907e0932040c0870101034622b8080819716942a6929d076a1fa428580150162015c03a814308ae167c0c98087a30a45dc214917a80af00542cf81fc802b021c00a80cb105e0a2c02b8db68197165c2d188ba810f021c00a84f3013215dc040842712ed0266080844500e9021e00a84f30cae19f4023854d0a12031c42b4029a37a46c421491b2802b00a416b80290cae13cc94e83b50b3e16642d28253067e0fec4b08075002a01e40804029805203ac382402989e64a7438286910d2a0a243a583b5005203cc293854a805313cc94e874b0e0a0ed434886950512142c05f80cb010e25f40e98029020a0742043c7050a16142413a84f30b320264043814c8197150c2a540878a964a741da82750cae19f410e843704c203fc3e480d100ea021c06540f381aa0ddc6c040f18032005c00d805b05de126403940eb8d22249a06cc9cb0a99035e6db852711761a242c7897f05f62722068c5a3029e111411b81d3025e0812049c093123d00260048102819f002496940cb801219b2063c00912d502ae00480aa8187002417440bb80120792056c00911d502a6004885c814f002428c40a38012058a050c0090e35025e00486c8811700242fe4087801202a2042c00907a501de004869680e70024319405b8032006c2b0401f800618d400f4003800601ca027c4c92429002e46280748007002c02780028017016c0018abd04c201dc56981c90006002c5968675127220443538b1480ef000c0058b2d00ee1b3c58380850b322c9a042c675080d016e4f480030016)))) (q (q (ReplayFast.packedGroup 6 0x1b9c45d857f0069012e01485670b3e2ba401480450ace167c401883d0ba6012443c8a5f0f6e1cf456580ed148501260108aea808b004400a80b68053004400a80b700110046025804d00ea00a400480450022008400a812f0b4e0cbc036805d071a088c024896109ee1e1418c404b80a2013403a804b0052008400a859f12ca07245608b39041e01fc58c4051809a01d41f588f4809b00a40088045004216842d2811103fa04bc00f8125065e153c710847a8097013402580750b4a029a026c0a70b3e27b2025c0150392012c28189e6809700844f7404580520024008837d09d6011443585f70d6a1ae431281b712aa0b42022c02903160022014c0110042009c025804d0bee00a41c085290b4d00a6014867d009a033c0258011004e00841ae85a71a6e0b941c5804b0022009c1c8865f004219f4022866f070e063c36280ba809b00dc00a80210022009c025883d071611dc03a804d1ade0d7c029867700ca21e40c980510e5217fc1d38a4f15ae09743b6406583fa0cac8b540538cee00540088027107a11dc6b7835f0c6e33b4028c88710f2357c0c9404d825e007c08981f080970044013804a80530044013802900971694021c0370086007a014c0210022009c01485a6808b197c97b85a680770e44010867d0cde0c42014c01500f6143a008c0210022189432f86570012004c097800d109e089402840118022002403e80150052143a018c3f700c500a60088009002a00a423382c48053005400880090062169403a80211176000c33c838d044601f4002867d00760af42fb82d70d6a0d7c1c780650096018c035827500f213bc022802902fa261415884d900a601342e38052809b18dc02692951349014e4ca8973041e2712026c5510869012e3658329096a244409a804a807700542e7801100120d4c01885a500ea008445d807d000a19f42c2803b017a1fec0318087009a0d043ab404d865212d425580850ac21e4a01dc5cf00120d4c2d285fb0bd6001403e858500ea008445d838d007603540dc8063065212d4025c2050ce100c62e7801100120d4c0028021002a004c2d386b50d6e17dc04092b1046a1f2a008c00500d2007c01b8021025e00c41f180108063170433b8846802300540018037000a01a400f85c11796008433b86490116169c008809909a213b408d80530a460d7c0264011806201a4010812f000a007c01b80150cfa173c2d38ced0162040c0f78003009620b4055843900360f6420d81e9002222742e98695011203dc06684b701fd022e059803100d223f413a80b108be050c0be4069800a00842d2807512c201ec195929d07ee02cc034408995aa23e407e40878b4a2002040c5d30042169409780371796012c03086c280cb05bc08481070111010e0928cec807700141a988528013010c32b801500ca19f4010859f001203c436b85a500ea22ec03c80630cfa022a004c0430a7a010c27780430cae005401d87fb037206d440f92b10042169445d80650b3e021c33e8911001100ee021808100ca0e542d2859f0122125c24a812b0352025c488803b0409025e01085a51176167c043ca7100ea026413a8143052601e40be84bf010e006434886950366064a048c043010200842d288bb012212ec0a180988123010c32b8065072a16942cf867d12221b2c095800980120812032c043029e13bc032408b812e0ff2032c0430cae019404580b30b3e053c33782c307ee117a045c0430b3e01941fb80750042053c337862881134b44039408189de010a034c12d01c1019e03a807900c501962d2804280c7038408040438042010c2e6888300c6010c00285a100ea01b402e8203004204bc00a806507d20294091918d0aee44ea032c05d025e0244074820f12c2048427b87852369018e010812f0086001403681ef048608842d0805d0406005405281230f0a13dc8ca4051865e019a021c021025e007c5e585c70086049400680a701e603d407c867b0ab1010e00f85c7004204bc2a7878901e900d68a78fdb04b64572010c59b000616542cc801f006e008419a87bf0eca123a010c023003d00560018015006e008402e80350d66144401f801f02be03aa01ac015000600dc010805d08a2046c029803f003e174c2f386b1060e04bc3e8877b05c2099403a4021802a00dc01f801f09ce019403a4013801a173c1a98013004200dc0028035071e0e2c424804305120a3c44e827501ce005c11740438cfe212400f81ef00a218c431282ed00860f8c1f5807509da02a425d405186a6020201ac0630275008601b80050cee018400683530b9e004c0108289057a01a2010c01300c60d7c00681ef00420e3c1c58035006e0014030867701160d4c33f800d014204d40638201065e0144023814a804302241f38020811300341af806303de00dc002810f00c2022c009834d011202743f540a185da05a2045c01f10ce0dcc0264089800a0bac1004021806e001400f855100c2018c0f7801306a64acc0aa811501be000c08a802101fd01a6433806881031054959404d809a2c22009c00500c200340028bcb00260af401b867700d30d7c94a80f880cf02948d2406587d61dba009c0370cee004c03a8005003e01842a883eb043501365708d5f00cd010e2a885c10cee1cea009c00504960d4c2e7804d002609dc10080510141004e026806306a6) (q (ReplayFast.packedGroup 6 0x543718019234a005c277801b01a60304234847f0526489c7b68055241e00e400e820723ce517c22f401d834a4472005c005002e006c06082931eda07bc00a84ef0806009c005846b13ad006e002859f000a00648d2805f002e005427789d7105e07f490792ab04ae485400583bf027e05141618047212a41747fc911d040203bc02080db039a00d200cc005002e16640f981da802f00142cf800522d600542798017110e00647b6801b13ce0014014801509de13447508ea5003a144429d87bd0f5e16fc01b879110be16641e48048803b489c28d800113e9006e002802922d6005c00c8f6d002a13cc44383c7038e08b48d291e705560b6c0008795007e208a00cc0050052005427984ef027e0b0c84a911d13e200bc21f81c708be0c7c371804f244d005e8b5801504ae00648f3801b1ff2037414380171eda04fc0a2909520ba44741b8821105e21ba40f186cd234a0a5c11c4017845a005a00dc257058600147b6806f0dbe1b34116888d0b3204a416491d3052e34148d24019800a005475380191ff20b0c140827f002e0f1c8d282ab00ee166410f8329005a008a00cc00504ae45ac00a803d0b320b5c167801d027e051448c8079212a417488e920f0032006c07780db043e108437091a5242a0efc2b4401d800a00542778017078e469410f802d121a008a00bc005002a13bc0184015800a16649128015003a005c7b6401d802a007c21080c10e8d00569129215003a3db416180050052489400e8f6d002a483c12291e7253a03742cf86710d96085c32d80bf017a030488e80d908c6088c2998135240a489c84a82f9053211c42618564802f005c98a920e807f146c913403b89de001201bc9d50b92285a018c3f70de6483a017c2c317f500a600285a5000a167c002802f00520fdc196920e805f00a414f88808053084c00240238842002a00fc0050b32108a008c0050b4a004400280030a120004295807b0a1a053c0098ae316422aec11889848027144c009926a802314240e4400f8b4a0012004c59f000b0024001810b001e00a40008005007e00c40978ccd006d003e2ca80058052000c07d800f00760184002801f0c6e1ed407a400f8012030c00f863700c200a40028675005d00362e38010800b03e40068005001e010a006c595001900460118846801b00340018005008a00fc00085cd00a601c4008845b123a0132029c001008a00fc001852b00624c4c008845b1b4e02544a08036809b00dc2958031012a2502022c005001e00040978111021e0014007804c800b00040658675000a219c09c872501d61d9c07d81c907ba122400f85a1008900160758001000900be0588711016a00ba028cb1b0a421f0a025c879110e208c4fc89f1019101260139214800b0014061803f003e00dc3068002808b03ac09c8785005500ee01d801f0012090426884168077002405b402b8056265a01ac4b10dc100c608280d10a26035a017c1ff014d00a600080ca804f10ac03a401d885a01d200bc42f00e9005621480748027136403a40118002027a004c001000b001407a80030272032c0068009179603e41b28bf501f50026002803f0012219c09c800d0279002601f800d039203d406580f9012602c40e1855701f5001601b8677000a007c5e585c10aa21c443b08009046a0a840014009800200345e58677003e1704387855101f2032c0098353068e0b7417280f30c9e0da43c180030002032c1a9867f1252122c0e481c101d500060008015004e167c6b74001804e169403a859f0022008442483f71176018c013801d177e03042d2801100f2046400480010e81002601380150b7e00441ad85a5003a030403c80171092006c24c82c30b3e00bc1478bbf0cfa195c01080090682016c039401d804e19f400889d906b600542df85a50b3e007401782c30b0a0a3c2fb82d725c6268c6db401d8042009c2d288bb002221242cf803100e9005601a801d001200440148027002a167c2d286cf07ee008404e809b1176019a00ec011002a00d400486cf004e167c32b80210cfa0bfc00e801b0232016c0c8816709321fec1a18072803b004401a800906aa009c2cf8029002a1b3c2d283f7004201d400e82d700f222ec03140358722009c2d280750cae167c00880210cfa0114198803510920fdc195929d117602b4462813f0076045c161814503a900d602480270b3e005401a807b00b100d60258049004e00d403d8a46806b00d402282c1116600da025c049004e01ec4f240458092009c025804500f62b3a025c0270b4a01d42cf8011004221240008bb5176e1f840014049804e169403a804909be381c0014049802a0722000c0150001009e02480090096009c0888113009200240258027004204bc026c01f0a9e049423d404b8022212407580490226001400f8021080e04ba024c011002a0d54367805d008a173c0028013003e043435a803700c2174c2fb819910ce1c4201ac03501f2004400a800d016e047c0044035802200d402487d3054e0022024c0350022000c42485a500ea00545708049091607242c480368093004401a884915c216942cf867d13b2235c03a8015181e137c1f4880e806b16942cf8011004200540148391008a159c024804b10f207f4128880315d2297c3db87c10e7a1d0c5658a43006e08f4230808f229209ac15e830b011a) (ReplayFast.packedGroup 3 0x144fa8b7d030a2a4a009c001000a003c01d80250a6e00b4001852b0d4a004c01840258d7e072200cc021054a2ce415289ef006e171c31b864f054a19d401c836911621ffc48a86d50faa4a043a7829b01c611d40d2848d004a4e542f0801919da089c962830105c6049a01cc2a5004d00de15280211585006601b86f6801700640054005800a002a01bc521000500d628981c8805300a4025403180521642002c32b000900be0148ae0805b00a41cb402780522baa011c02913c1007e0148ae8803b00a4578401b80522ad200cc66f0009005e6528517192d00560148ae2801700142d280150016485200ac029000a))) (q (ReplayFast.packedGroup 2 0xda45de864f10261dfc0d18b0d010600ca006cac30cea0032005c001003a00240058021004d002e001801f004600bc15280050036068c3e287b90fe1001e24480570055000e00580110012004c03e86bf0d9e000c0fe8021000200142958029230e00d40288015002e009428b80c51446001c5464025802a) (q (ReplayFast.packedGroup 1 0x15c27a4005801e000c002800900022c2c59f867516321f9c003400580060004002800f1626020c47a4005800a000c2b18019001619d40078021001a) (ReplayFast.packedGroup 0 0x300020024007800513ca27b44fa867513ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38581 : (runProg 6 (evenMask 217) (s38581,get4 s38581 0) p38581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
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
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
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
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h40 h46 h64 h76 h80 h84 h90 h102 h104 h107 h109 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s38581 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,Z7010,(R u1 Z4 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5107 u84 84) u109 109),(R Z7734 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1764 u102 102),(R Z5624 u107 107),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2938 57),(R Z6320 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4220 u107 107),(R (R Z7210 u40 40) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R Z5268 u107 107),Z1118,Z1118⟩,⟨(R u71 Z2022 71),Z5774,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z3181 62),Z6500,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4482 u109 109),(R Z7412 u80 80),(R u65 Z422 65)⟩,⟨(R Z1362 u28 28),(R (R Z5361 u26 26) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2316 u46 46),Z5956,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3424,Z6734,Z3424,Z3424⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4935,(R (R Z7552 u40 40) u104 104),(R (R Z677 u30 30) u46 46)⟩,⟨Z1586,(R (R Z5484 u109 109) u117 117),Z1586,Z1586⟩,⟨(R Z2634 u52 52),Z6128,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3653,Z6865,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3911 u26 26) u90 90),(R Z7058 u28 28),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5157 u84 84) u107 107) u109 109),(R Z7756 u28 28),(R Z967 u84 84)⟩,⟨(R Z1815 u107 107),(R Z5649 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2955 121),(R Z6363 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4280 u26 26) u90 90) u107 107),(R (R Z7278 u40 40) u104 104),(R Z295 u102 102)⟩,⟨(R u7 Z1145 7),Z5292,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2159 u46 46),(R (R Z5803 u107 107) u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3231,(R (R (R Z6549 u28 28) u40 40) u104 104),Z3231,Z3231⟩⟩,⟨⟨Z493,Z4582,(R Z7455 u80 80),Z493⟩,⟨Z1391,(R (R (R Z5389 u26 26) u90 90) u107 107),Z1391,Z1391⟩,⟨Z2413,Z5996,Z2413,Z2413⟩,⟨Z3495,(R (R Z6774 u40 40) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z710 7),Z4978,(R Z7588 u28 28),(R u7 Z710 7)⟩,⟨Z1606,(R Z5517 u117 117),Z1606,Z1606⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6176 u80 80),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3735,(R (R Z6896 u40 40) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4094,(R Z7078 u80 80),(R u1 Z44 1)⟩,⟨Z1044,(R (R Z5193 u26 26) u90 90),Z7791,Z1044⟩,⟨(R u116 Z1860 116),(R Z5679 u107 107),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z3018,Z6408,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4307 u26 26) u90 90),Z7308,(R u71 Z322 71)⟩,⟨Z1193,(R (R Z5321 u26 26) u90 90),Z1193,Z1193⟩,⟨Z2194,(R (R Z5828 u109 109) u117 117),Z2194,Z2194⟩,⟨Z3319,(R (R Z6611 u40 40) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z582 76),(R Z4632 u109 109),Z7495,(R u76 Z582 76)⟩,⟨Z1484,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1484,Z1484⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6038,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3531,(R Z6808 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z772,Z5040,Z7627,Z772⟩,⟨(R u1 Z1666 1),(R (R Z5555 u107 107) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2777 62),Z6224,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3783,(R Z6932 u80 80),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4150 u84 84),(R (R Z7147 u40 40) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1086,Z5223,Z7829,Z1086⟩,⟨(R u38 Z1934 38),(R Z5703 u117 117),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u121 Z3059 121),(R Z6454 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4392 u109 109),(R Z7343 u28 28),(R u7 Z340 7)⟩,⟨(R u57 Z1250 57),(R (R Z5342 u26 26) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2254,(R Z5859 u117 117),Z2254,Z2254⟩,⟨Z3372,(R (R Z6676 u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z621,(R Z4696 u117 117),Z7518,Z621⟩,⟨Z1554,(R Z5439 u117 117),Z1554,Z1554⟩,⟨(R Z2556 u117 117),(R (R Z6082 u40 40) u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3608,Z6833,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5075 u26 26) u84 84) u90 90),(R Z7688 u28 28),(R u65 Z847 65)⟩,⟨Z1706,(R Z5583 u117 117),Z1706,Z1706⟩,⟨(R Z2848 u56 56),Z6272,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3833,Z6955,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3878,Z7018,(R u1 Z13 1)⟩,⟨Z921,(R Z5128 u84 84),(R Z7738 u28 28),Z921⟩,⟨Z1770,(R (R Z5628 u109 109) u117 117),Z1770,Z1770⟩,⟨(R u57 Z2942 57),(R (R (R Z6330 u40 40) u80 80) u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4240 u117 117),Z7224,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1124,Z5275,Z1124,Z1124⟩,⟨(R u57 Z2086 57),(R Z5784 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3199 126),(R (R Z6516 u40 40) u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4494,(R Z7419 u80 80),(R u65 Z431 65)⟩,⟨Z1368,(R (R Z5375 u26 26) u90 90),Z1368,Z1368⟩,⟨(R u126 Z2386 126),(R Z5970 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,Z6742,Z3441,Z3441⟩⟩,⟨⟨Z686,(R (R Z4946 u26 26) u90 90),Z7561,Z686⟩,⟨Z1591,Z5494,Z1591,Z1591⟩,⟨(R u116 Z2643 116),Z6136,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3675,Z6873,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4050 u84 84),Z7062,(R u65 Z31 65)⟩,⟨Z973,(R (R Z5163 u84 84) u107 107),(R (R (R Z7762 u28 28) u40 40) u104 104),Z973⟩,⟨Z1820,Z5665,Z1820,Z1820⟩,⟨(R u121 Z2959 121),Z6372,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4288 u26 26) u90 90),Z7287,(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),Z5301,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2166,(R Z5810 u107 107),Z2166,Z2166⟩,⟨(R Z3235 u64 64),(R Z6560 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4596 u107 107),(R Z7468 u80 80),(R Z517 u12 12)⟩,⟨Z1427,(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),Z1427,Z1427⟩,⟨Z2437,Z6004,Z2437,Z2437⟩,⟨Z3503,(R Z6782 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),Z5000,(R Z7596 u28 28),(R u7 Z719 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5523 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2722,Z6192,Z2722,Z2722⟩,⟨Z3754,(R (R Z6912 u40 40) u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4114,(R (R Z7090 u40 40) u104 104),(R u65 Z65 65)⟩,⟨Z1051,(R (R (R Z5199 u26 26) u90 90) u107 107),(R (R Z7808 u40 40) u104 104),Z1051⟩,⟨(R u38 Z1873 38),(R Z5685 u109 109),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u57 Z3022 57),Z6420,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4319,Z7314,(R u71 Z327 71)⟩,⟨(R Z1205 u56 56),(R (R Z5326 u26 26) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2207,(R (R Z5834 u109 109) u117 117),Z2207,Z2207⟩,⟨Z3323,(R (R Z6634 u40 40) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z592 76),(R Z4646 u109 109),(R Z7502 u28 28),(R u76 Z592 76)⟩,⟨Z1496,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1496,Z1496⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6046,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3547,(R (R Z6813 u40 40) u104 104),Z3547,Z3547⟩⟩,⟨⟨Z782,Z5045,Z7639,Z782⟩,⟨(R u1 Z1677 1),(R Z5561 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u62 Z2790 62),Z6240,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3789,(R Z6937 u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4166 u84 84),(R (R Z7163 u40 40) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1098 u30 30),(R Z5231 u117 117),Z7837,(R Z1098 u30 30)⟩,⟨Z1977,(R Z5754 u107 107),Z1977,Z1977⟩,⟨(R (R Z3094 u28 28) u64 64),Z6468,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4408 u117 117),(R Z7359 u28 28),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),(R (R Z5346 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2280,Z5868,Z2280,Z2280⟩,⟨Z3378,(R (R Z6688 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z631,(R Z4716 u117 117),(R Z7525 u28 28),Z631⟩,⟨Z1560,Z5452,Z1560,Z1560⟩,⟨(R Z2584 u52 52),Z6100,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3613,(R Z6841 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R Z7693 u28 28),(R u65 Z854 65)⟩,⟨(R u38 Z1723 38),(R Z5590 u109 109),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u120 Z2857 120),Z6280,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3840,Z6975,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R (R Z7030 u40 40) u104 104),(R u1 Z18 1)⟩,⟨Z928,(R (R Z5148 u84 84) u107 107),(R Z7747 u28 28),Z928⟩,⟨Z1779,Z5633,Z1779,Z1779⟩,⟨(R u57 Z2947 57),(R Z6340 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z4256 u26 26) u90 90),(R (R Z7243 u40 40) u104 104),(R u38 Z263 38)⟩,⟨Z1128,(R Z5283 u107 107),Z1128,Z1128⟩,⟨(R u57 Z2099 57),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3207 126),Z6532,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4510,(R Z7437 u80 80),(R Z462 u12 12)⟩,⟨Z1375,(R (R Z5380 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2401,Z5978,Z2401,Z2401⟩,⟨Z3447,Z6757,Z3447,Z3447⟩⟩,⟨⟨(R Z699 u80 80),(R Z4958 u109 109),Z7572,(R Z699 u80 80)⟩,⟨Z1597,Z5502,Z1597,Z1597⟩,⟨Z2658,Z6148,Z2658,Z2658⟩,⟨Z3708,Z6878,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4058 u26 26) u90 90),(R Z7069 u80 80),Z35⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5170 u84 84) u109 109),(R (R Z7771 u40 40) u104 104),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R Z1839 u40 40) u52 52),Z5670,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u121 Z2963 121),(R (R Z6382 u40 40) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4293 u26 26) u90 90),(R (R Z7297 u28 28) u80 80),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),Z5312,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2175,(R Z5818 u109 109),Z2175,Z2175⟩,⟨Z3257,Z6579,Z3257,Z3257⟩⟩,⟨⟨(R u76 Z522 76),(R Z4604 u107 107),(R (R (R Z7474 u40 40) u80 80) u104 104),(R u76 Z522 76)⟩,⟨Z1447,(R (R Z5398 u26 26) u90 90),Z1447,Z1447⟩,⟨(R Z2451 u109 109),(R (R Z6010 u40 40) u104 104),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3512,(R (R (R Z6788 u40 40) u80 80) u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z725 7),(R Z5027 u107 107),(R (R Z7607 u40 40) u104 104),(R u7 Z725 7)⟩,⟨Z1643,Z5530,Z1643,Z1643⟩,⟨Z2732,Z6202,Z2732,Z2732⟩,⟨Z3760,Z6921,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R Z7102 u40 40) u104 104),(R u65 Z69 65)⟩,⟨(R Z1073 u117 117),(R (R Z5203 u26 26) u90 90),Z7814,(R Z1073 u117 117)⟩,⟨(R u38 Z1879 38),Z5691,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u57 Z3032 57),Z6428,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4340 u109 109),(R Z7322 u28 28),(R u71 Z331 71)⟩,⟨(R u120 Z1217 120),(R (R (R Z5331 u26 26) u90 90) u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2242,Z5841,Z2242,Z2242⟩,⟨Z3337,(R (R Z6653 u40 40) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4666,Z7506,(R (R u76 Z597 76) u80 80)⟩,⟨(R u126 Z1530 126),(R Z5423 u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2512 57),Z6060,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,Z6818,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z817 1),(R Z5053 u117 117),(R Z7646 u28 28),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z5567,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2816 126),(R Z6254 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3805,(R (R (R Z6941 u40 40) u80 80) u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4176 u84 84) u117 117),Z7182,(R Z163 u12 12)⟩,⟨Z1104,Z5241,Z1104,Z1104⟩,⟨(R u7 Z1995 7),(R Z5760 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3120 u128 128),(R (R Z6474 u40 40) u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4450,(R (R Z7383 u40 40) u104 104),(R u1 Z392 1)⟩,⟨Z1341,(R (R Z5351 u26 26) u90 90),Z1341,Z1341⟩,⟨(R u76 Z2286 76),Z5890,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3386,(R Z6716 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R Z649 u109 109),(R Z4914 u84 84),Z7533,(R Z649 u109 109)⟩,⟨Z1574,Z5471,Z1574,Z1574⟩,⟨(R u116 Z2590 116),(R Z6110 u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3618,(R Z6845 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z868,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z7708,Z868⟩,⟨Z1746,(R Z5609 u109 109),Z1746,Z1746⟩,⟨(R Z2877 u117 117),(R Z6296 u80 80),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3860,(R (R Z6987 u40 40) u104 104),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R (R Z7048 u40 40) u104 104),(R u65 Z22 65)⟩,⟨Z942,(R Z5152 u84 84),(R Z7751 u28 28),Z942⟩,⟨Z1791,(R Z5639 u117 117),Z1791,Z1791⟩,⟨(R u121 Z2951 121),Z6356,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z285,(R (R Z4266 u26 26) u90 90),Z7259,Z285⟩,⟨(R u7 Z1137 7),(R Z5287 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z5798 u107 107) u117 117),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3211,(R Z6542 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u76 Z477 76),Z4562,(R (R Z7446 u28 28) u80 80),(R u76 Z477 76)⟩,⟨Z1384,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1384,Z1384⟩,⟨Z2406,Z5986,Z2406,Z2406⟩,⟨Z3471,(R Z6764 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z703,Z4964,Z7581,Z703⟩,⟨Z1602,Z5509,Z1602,Z1602⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6160,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3716,(R Z6891 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4076,(R Z7074 u80 80),(R u1 Z39 1)⟩,⟨Z1027,(R Z5186 u84 84),(R (R Z7782 u40 40) u104 104),Z1027⟩,⟨(R u116 Z1852 116),(R Z5674 u107 107),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6392,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4298 u26 26) u90 90) u117 117),(R Z7301 u80 80),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R (R Z5317 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2185,(R Z5823 u109 109),Z2185,Z2185⟩,⟨(R Z3261 u128 128),Z6592,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u76 Z575 76),(R Z4618 u107 107),(R Z7483 u80 80),(R u76 Z575 76)⟩,⟨Z1464,(R (R Z5403 u26 26) u90 90),Z1464,Z1464⟩,⟨Z2461,Z6020,Z2461,Z2461⟩,⟨Z3521,(R Z6796 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5032 u109 109) u117 117),(R (R Z7618 u40 40) u104 104),(R u71 Z748 71)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5549,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2741,(R (R Z6214 u40 40) u104 104),Z2741,Z2741⟩,⟨Z3776,Z6925,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z88,(R Z4136 u84 84),Z7122,Z88⟩,⟨Z1077,Z5212,(R (R Z7823 u40 40) u104 104),Z1077⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z5696,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z3046 121),Z6436,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4366,(R Z7333 u28 28),(R u7 Z335 7)⟩,⟨(R u120 Z1228 120),(R (R Z5335 u26 26) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2247,(R Z5849 u117 117),Z2247,Z2247⟩,⟨Z3352,Z6661,Z3352,Z3352⟩⟩,⟨⟨Z606,Z4676,(R Z7512 u28 28),Z606⟩,⟨(R u126 Z1542 126),Z5430,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2535 121),Z6076,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3591,(R (R Z6824 u40 40) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5065 u84 84) u109 109),(R (R Z7662 u40 40) u104 104),(R u1 Z830 1)⟩,⟨(R u65 Z1700 65),(R Z5573 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2839,Z6264,Z2839,Z2839⟩,⟨Z3823,Z6951,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4190 u26 26) u90 90),(R (R (R Z7197 u40 40) u80 80) u104 104),(R Z190 u84 84)⟩,⟨Z1110,(R Z5250 u109 109),Z1110,Z1110⟩,⟨(R u71 Z2016 71),(R Z5766 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6484,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),Z4466,(R Z7400 u80 80),(R u1 Z405 1)⟩,⟨Z1358,(R (R Z5356 u26 26) u90 90),Z1358,Z1358⟩,⟨Z2306,Z5930,Z2306,Z2306⟩,⟨Z3413,Z6725,Z3413,Z3413⟩⟩,⟨⟨Z653,Z4927,Z7546,Z653⟩,⟨Z1580,(R Z5476 u107 107),Z1580,Z1580⟩,⟨Z2611,Z6120,Z2611,Z2611⟩,⟨Z3642,Z6852,Z3642,Z3642⟩⟩,⟨⟨Z909,(R (R Z5094 u84 84) u109 109),(R (R Z7718 u40 40) u104 104),Z909⟩,⟨(R Z1760 u102 102),(R (R Z5617 u107 107) u109 109),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R (R Z6310 u28 28) u80 80),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,⟨Z3864,(R (R (R Z6996 u28 28) u40 40) u104 104),Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R (R Z7011 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5111 u84 84) u117 117),(R Z7735 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨Z1765,(R Z5625 u109 109),Z1765,Z1765⟩,⟨(R u57 Z2939 57),(R Z6321 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4224 u109 109),Z7221,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R Z5269 u109 109),Z1119,Z1119⟩,⟨(R u71 Z2023 71),(R Z5775 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6506,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4486,(R Z7415 u80 80),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),(R (R Z5362 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2318 u46 46),Z5960,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3425,Z6735,Z3425,Z3425⟩⟩,⟨⟨Z683,(R (R Z4940 u26 26) u90 90),Z7553,Z683⟩,⟨Z1588,(R Z5486 u109 109),Z1588,Z1588⟩,⟨(R Z2635 u52 52),(R Z6130 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3656,Z6866,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3918,Z7059,(R u65 Z28 65)⟩,⟨(R Z968 u84 84),(R (R Z5158 u84 84) u107 107),(R Z7758 u28 28),(R Z968 u84 84)⟩,⟨(R Z1816 u107 107),Z5652,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2956 121),(R Z6364 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4282 u26 26) u90 90) u109 109),Z7279,(R Z296 u102 102)⟩,⟨(R u7 Z1146 7),(R Z5294 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2161 u46 46),(R Z5805 u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3232 u64 64),(R (R (R Z6550 u28 28) u40 40) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z509,(R (R Z4590 u107 107) u109 109),(R (R (R Z7456 u40 40) u80 80) u104 104),Z509⟩,⟨Z1392,(R (R (R Z5390 u26 26) u90 90) u109 109),Z1392,Z1392⟩,⟨Z2417,Z5998,Z2417,Z2417⟩,⟨Z3498,(R Z6779 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z713 7),(R Z4983 u109 109),(R Z7591 u28 28),(R u7 Z713 7)⟩,⟨Z1614,Z5519,Z1614,Z1614⟩,⟨(R u116 Z2706 116),Z6180,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3737,Z6897,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4100,Z7082,(R u65 Z62 65)⟩,⟨Z1046,(R (R Z5195 u26 26) u90 90),Z7793,Z1046⟩,⟨(R u116 Z1864 116),(R Z5680 u109 109),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u57 Z3019 57),(R Z6410 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4308 u26 26) u90 90),Z7309,(R u71 Z324 71)⟩,⟨Z1194,(R (R Z5322 u26 26) u90 90),Z1194,Z1194⟩,⟨Z2196,(R Z5830 u109 109),Z2196,Z2196⟩,⟨Z3320,Z6614,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4636 u109 109) u117 117),(R (R Z7496 u40 40) u104 104),(R u76 Z586 76)⟩,⟨Z1485,(R (R Z5410 u26 26) u90 90),Z1485,Z1485⟩,⟨Z2481,Z6040,Z2481,Z2481⟩,⟨Z3534,Z6809,Z3534,Z3534⟩⟩,⟨⟨Z774,Z5041,(R Z7633 u28 28),Z774⟩,⟨(R u1 Z1672 1),(R Z5557 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6232,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3784,(R Z6933 u80 80),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4154 u84 84) u107 107),Z7149,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R Z5227 u109 109),(R (R Z7833 u40 40) u104 104),Z1088⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),(R Z5704 u117 117),(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨Z3071,(R Z6456 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z342 7),Z4400,Z7347,(R u7 Z342 7)⟩,⟨(R u57 Z1251 57),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2256,Z5862,Z2256,Z2256⟩,⟨Z3373,(R (R Z6678 u40 40) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z623,Z4702,(R Z7522 u28 28),Z623⟩,⟨Z1555,Z5441,Z1555,Z1555⟩,⟨Z2560,(R (R Z6084 u40 40) u104 104),Z2560,Z2560⟩,⟨Z3609,(R (R Z6834 u40 40) u104 104),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5076 u26 26) u84 84) u90 90),(R Z7690 u28 28),(R u65 Z849 65)⟩,⟨Z1712,Z5586,Z1712,Z1712⟩,⟨(R Z2849 u56 56),(R (R Z6274 u40 40) u104 104),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3835,Z6965,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R (R Z7022 u40 40) u104 104),(R u1 Z15 1)⟩,⟨Z922,(R Z5131 u84 84),(R Z7740 u28 28),Z922⟩,⟨Z1771,(R Z5630 u109 109),Z1771,Z1771⟩,⟨(R u57 Z2943 57),(R (R (R Z6332 u40 40) u80 80) u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4248,(R Z7228 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1125,(R (R Z5277 u107 107) u109 109),Z1125,Z1125⟩,⟨(R u57 Z2089 57),Z5788,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3204 126),Z6518,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z436,(R Z4498 u117 117),(R Z7428 u80 80),Z436⟩,⟨Z1372,(R (R Z5376 u26 26) u90 90),Z1372,Z1372⟩,⟨(R u126 Z2390 126),(R Z5972 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3443,(R (R Z6743 u40 40) u104 104),Z3443,Z3443⟩⟩,⟨⟨Z687,(R (R (R Z4948 u26 26) u90 90) u117 117),Z7563,Z687⟩,⟨Z1592,(R Z5495 u117 117),Z1592,Z1592⟩,⟨(R u116 Z2645 116),Z6138,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3677,(R (R Z6874 u40 40) u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4052 u84 84),(R (R Z7063 u40 40) u104 104),(R u65 Z32 65)⟩,⟨Z976,(R (R Z5164 u84 84) u107 107),(R Z7763 u28 28),Z976⟩,⟨Z1822,Z5666,Z1822,Z1822⟩,⟨(R u121 Z2960 121),Z6374,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4290 u26 26) u90 90),(R Z7293 u80 80),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),Z5302,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2167,(R (R Z5812 u107 107) u117 117),Z2167,Z2167⟩,⟨Z3254,Z6572,Z3254,Z3254⟩⟩,⟨⟨(R Z518 u12 12),(R Z4598 u107 107),(R (R (R Z7469 u40 40) u80 80) u104 104),(R Z518 u12 12)⟩,⟨(R u76 Z1430 76),(R (R (R Z5395 u26 26) u90 90) u109 109),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2448 u107 107) u109 109),Z6005,(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3505,(R (R Z6783 u28 28) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z720 7),(R Z5013 u109 109),Z7598,(R u7 Z720 7)⟩,⟨Z1633,(R Z5524 u109 109),Z1633,Z1633⟩,⟨Z2723,(R Z6194 u28 28),Z2723,Z2723⟩,⟨Z3756,Z6918,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4116,Z7091,(R u65 Z66 65)⟩,⟨Z1054,(R (R (R Z5200 u26 26) u90 90) u109 109),(R (R Z7809 u40 40) u104 104),Z1054⟩,⟨(R u38 Z1874 38),Z5687,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u57 Z3029 57),Z6424,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4322,(R (R Z7315 u40 40) u104 104),(R u71 Z328 71)⟩,⟨(R Z1206 u56 56),(R (R Z5327 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2210,(R Z5837 u109 109),Z2210,Z2210⟩,⟨Z3324,(R (R Z6636 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4648 u109 109),Z7503,(R (R u76 Z593 76) u80 80)⟩,⟨Z1497,(R (R Z5417 u26 26) u90 90),Z1497,Z1497⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6048,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3548,Z6814,Z3548,Z3548⟩⟩,⟨⟨(R Z783 u12 12),Z5046,(R Z7643 u28 28),(R Z783 u12 12)⟩,⟨(R u1 Z1678 1),(R (R Z5562 u109 109) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6244,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3792,(R Z6938 u80 80),Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z141,(R Z4168 u84 84),Z7167,Z141⟩,⟨(R Z1101 u30 30),(R Z5238 u107 107),(R (R Z7843 u40 40) u104 104),(R Z1101 u30 30)⟩,⟨(R u7 Z1990 7),(R Z5755 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6469,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4416,Z7364,(R (R Z386 u80 80) u104 104)⟩,⟨(R u121 Z1279 121),(R (R Z5347 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2281 76),(R Z5871 u117 117),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3382,Z6708,Z3382,Z3382⟩⟩,⟨⟨Z637,(R Z4720 u117 117),(R (R (R Z7526 u28 28) u40 40) u104 104),Z637⟩,⟨Z1564,(R Z5465 u109 109),Z1564,Z1564⟩,⟨Z2585,Z6104,Z2585,Z2585⟩,⟨Z3614,(R Z6842 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5081 u26 26) u84 84) u90 90),Z7698,(R u65 Z856 65)⟩,⟨(R u38 Z1724 38),Z5591,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u120 Z2859 120),Z6284,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3854,Z6976,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,Z7031,(R u65 Z19 65)⟩,⟨Z938,(R (R Z5149 u84 84) u109 109),(R Z7748 u28 28),Z938⟩,⟨Z1782,(R Z5634 u117 117),Z1782,Z1782⟩,⟨(R u57 Z2948 57),(R Z6348 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u38 Z266 38),(R (R Z4258 u26 26) u90 90),(R Z7251 u28 28),(R u38 Z266 38)⟩,⟨Z1129,(R Z5284 u107 107),Z1129,Z1129⟩,⟨(R u57 Z2100 57),(R (R Z5794 u107 107) u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3208 126),(R Z6534 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4554 u107 107),(R Z7438 u80 80),(R u76 Z467 76)⟩,⟨Z1376,(R (R Z5381 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2402,Z5979,Z2402,Z2402⟩,⟨Z3458,Z6758,Z3458,Z3458⟩⟩,⟨⟨(R Z700 u80 80),Z4959,(R (R Z7573 u40 40) u104 104),(R Z700 u80 80)⟩,⟨Z1598,(R Z5504 u117 117),Z1598,Z1598⟩,⟨Z2665,(R (R Z6150 u40 40) u104 104),Z2665,Z2665⟩,⟨Z3710,Z6887,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4060 u26 26) u90 90),(R Z7070 u80 80),(R u1 Z36 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5171 u84 84) u109 109),Z7776,(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1842 u52 52),Z5671,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u121 Z2964 121),(R (R Z6384 u40 40) u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4294 u26 26) u90 90),(R Z7298 u80 80),(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R (R Z5313 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,(R (R Z5819 u109 109) u117 117),Z2177,Z2177⟩,⟨(R Z3258 u128 128),Z6580,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4608 u107 107) u117 117),(R Z7476 u80 80),(R u76 Z525 76)⟩,⟨Z1458,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1458,Z1458⟩,⟨(R Z2452 u107 107),(R (R Z6012 u40 40) u104 104),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3515,(R Z6789 u80 80),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z742 71),(R Z5029 u109 109),(R (R Z7613 u40 40) u104 104),(R u71 Z742 71)⟩,⟨(R Z1654 u128 128),Z5531,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2735,Z6204,Z2735,Z2735⟩,⟨Z3762,(R Z6922 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4128 u26 26) u84 84) u90 90),Z7112,(R u65 Z70 65)⟩,⟨(R Z1074 u117 117),(R (R (R Z5204 u26 26) u90 90) u117 117),Z7816,(R Z1074 u117 117)⟩,⟨Z1885,Z5692,Z1885,Z1885⟩,⟨(R u57 Z3033 57),(R (R Z6430 u40 40) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4342,Z7324,(R u71 Z332 71)⟩,⟨Z1222,(R (R (R Z5332 u26 26) u90 90) u109 109),Z1222,Z1222⟩,⟨Z2243,Z5845,Z2243,Z2243⟩,⟨Z3339,(R (R Z6654 u40 40) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4670,(R (R Z7507 u40 40) u104 104),(R (R u76 Z598 76) u80 80)⟩,⟨(R u126 Z1535 126),Z5426,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2518 57),(R Z6064 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3575,(R Z6819 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z819 1),Z5056,(R (R (R Z7647 u28 28) u40 40) u104 104),(R u1 Z819 1)⟩,⟨(R u65 Z1694 65),(R Z5568 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2825,(R Z6256 u28 28),Z2825,Z2825⟩,⟨Z3806,(R Z6942 u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z164,(R Z4182 u84 84),(R (R Z7183 u40 40) u104 104),Z164⟩,⟨Z1105,Z5242,Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R Z5761 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3124,(R (R Z6476 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z398 1),(R Z4453 u117 117),Z7392,(R u1 Z398 1)⟩,⟨Z1352,(R (R Z5353 u26 26) u90 90),Z1352,Z1352⟩,⟨(R u76 Z2287 76),Z5898,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3388,Z6717,Z3388,Z3388⟩⟩,⟨⟨(R Z650 u109 109),(R Z4915 u84 84),Z7535,(R Z650 u109 109)⟩,⟨Z1577,(R (R Z5473 u107 107) u109 109),Z1577,Z1577⟩,⟨(R u116 Z2598 116),(R Z6112 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3619,(R Z6847 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z877,(R (R (R Z5086 u26 26) u84 84) u90 90),Z7712,Z877⟩,⟨Z1752,Z5610,Z1752,Z1752⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6300 u80 80),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,⟨Z3861,Z6988,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3898,Z7054,(R u65 Z23 65)⟩,⟨Z943,(R (R Z5153 u84 84) u117 117),(R Z7753 u28 28),Z943⟩,⟨Z1792,Z5642,Z1792,Z1792⟩,⟨(R u121 Z2952 121),Z6358,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z287,(R (R Z4274 u26 26) u90 90),(R (R Z7267 u40 40) u104 104),Z287⟩,⟨(R u7 Z1139 7),(R (R Z5288 u109 109) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,(R Z5800 u107 107),Z2136,Z2136⟩,⟨Z3228,(R Z6544 u28 28),Z3228,Z3228⟩⟩,⟨⟨(R u76 Z479 76),Z4564,(R (R Z7447 u28 28) u80 80),(R u76 Z479 76)⟩,⟨Z1388,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1388,Z1388⟩,⟨Z2407,Z5988,Z2407,Z2407⟩,⟨Z3472,Z6767,Z3472,Z3472⟩⟩,⟨⟨(R Z704 u80 80),Z4965,Z7582,(R Z704 u80 80)⟩,⟨Z1603,(R Z5512 u107 107),Z1603,Z1603⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6168,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3719,Z6892,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4084,(R Z7075 u80 80),(R u1 Z40 1)⟩,⟨Z1028,(R (R Z5188 u84 84) u117 117),Z7783,Z1028⟩,⟨Z1853,(R Z5675 u107 107),Z1853,Z1853⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6400,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4299 u26 26) u90 90) u117 117),(R (R (R Z7302 u40 40) u80 80) u104 104),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2186,(R (R Z5824 u109 109) u117 117),Z2186,Z2186⟩,⟨Z3263,Z6600,Z3263,Z3263⟩⟩,⟨⟨(R u76 Z576 76),(R Z4620 u107 107),Z7489,(R u76 Z576 76)⟩,⟨(R Z1469 u30 30),(R (R (R Z5404 u26 26) u90 90) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6028,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3522,Z6799,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z749 71),(R Z5034 u109 109),Z7620,(R u71 Z749 71)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5550,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2744,(R (R Z6216 u40 40) u104 104),Z2744,Z2744⟩,⟨Z3778,Z6926,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4138 u84 84),(R Z7131 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,Z5220,(R (R Z7824 u40 40) u104 104),Z1079⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5698 u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z3048 121),Z6440,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4371,Z7337,(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5336 u26 26) u90 90) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2248,Z5852,Z2248,Z2248⟩,⟨Z3353,Z6664,Z3353,Z3353⟩⟩,⟨⟨Z609,(R Z4680 u117 117),Z7514,Z609⟩,⟨(R u126 Z1546 126),(R Z5434 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2541 121),Z6077,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3593,Z6825,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z840 65),(R Z5072 u84 84),(R (R Z7668 u40 40) u104 104),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),(R Z5577 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2840,Z6268,Z2840,Z2840⟩,⟨Z3824,Z6952,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4192 u26 26) u90 90),(R Z7199 u80 80),Z194⟩,⟨Z1113,Z5252,Z1113,Z1113⟩,⟨(R u71 Z2018 71),Z5768,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6490,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4467,(R Z7403 u80 80),(R u65 Z415 65)⟩,⟨Z1359,(R (R Z5357 u26 26) u90 90),Z1359,Z1359⟩,⟨Z2308,(R (R Z5934 u40 40) u104 104),Z2308,Z2308⟩,⟨Z3415,(R (R Z6726 u40 40) u104 104),Z3415,Z3415⟩⟩,⟨⟨Z654,(R Z4929 u109 109),(R (R Z7547 u40 40) u104 104),Z654⟩,⟨Z1582,(R Z5479 u107 107),Z1582,Z1582⟩,⟨Z2613,Z6122,Z2613,Z2613⟩,⟨Z3644,(R (R Z6858 u40 40) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5101 u84 84),Z7719,(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1761 u102 102),(R Z5618 u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R Z6312 u28 28) u80 80),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨Z3866,(R Z6997 u28 28),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,Z7016,(R u1 Z6 1)⟩,⟨Z917,(R Z5114 u84 84),(R (R (R Z7736 u28 28) u40 40) u104 104),Z917⟩,⟨Z1767,(R Z5626 u109 109),Z1767,Z1767⟩,⟨(R u57 Z2940 57),(R Z6324 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4228,(R (R Z7222 u40 40) u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,Z5271,Z1121,Z1121⟩,⟨(R Z2024 u104 104),Z5777,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3197 126),Z6508,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4490,(R Z7417 u80 80),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),(R (R (R Z5373 u26 26) u90 90) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2319 u46 46),Z5964,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3427,Z6737,Z3427,Z3427⟩⟩,⟨⟨Z684,(R (R (R Z4943 u26 26) u90 90) u107 107),(R (R Z7557 u40 40) u104 104),Z684⟩,⟨Z1589,(R Z5487 u109 109),Z1589,Z1589⟩,⟨(R Z2637 u52 52),(R Z6132 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3658,(R (R Z6869 u40 40) u104 104),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3923,Z7060,(R u65 Z29 65)⟩,⟨Z969,(R (R Z5159 u84 84) u107 107),(R (R (R Z7759 u28 28) u40 40) u104 104),Z969⟩,⟨(R Z1817 u107 107),(R Z5663 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2957 121),Z6368,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4284 u26 26) u90 90) u109 109),Z7282,(R Z297 u102 102)⟩,⟨(R u7 Z1148 7),Z5296,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2162 u46 46),(R Z5806 u107 107),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3233 u64 64),(R (R (R Z6551 u28 28) u40 40) u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4592 u107 107) u109 109),(R (R (R Z7463 u40 40) u80 80) u104 104),(R Z514 u12 12)⟩,⟨Z1393,(R (R (R Z5391 u26 26) u90 90) u109 109),Z1393,Z1393⟩,⟨Z2425,Z6000,Z2425,Z2425⟩,⟨Z3500,(R Z6780 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z714 7),(R Z4987 u117 117),(R (R (R Z7592 u28 28) u40 40) u104 104),(R u7 Z714 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5520,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6184,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3738,Z6901,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4104,Z7084,(R u65 Z63 65)⟩,⟨Z1047,(R (R Z5196 u26 26) u90 90),(R (R Z7798 u40 40) u104 104),Z1047⟩,⟨(R Z1866 u104 104),(R Z5681 u109 109),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z3020 57),(R Z6412 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4310 u26 26) u90 90),(R Z7310 u28 28),(R u71 Z325 71)⟩,⟨Z1199,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1199,Z1199⟩,⟨Z2198,(R Z5831 u109 109),Z2198,Z2198⟩,⟨Z3321,Z6620,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z587 76),(R Z4642 u109 109),Z7497,(R u76 Z587 76)⟩,⟨Z1487,(R (R Z5411 u26 26) u90 90),Z1487,Z1487⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6042 u80 80),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3545,Z6811,Z3545,Z3545⟩⟩,⟨⟨(R Z779 u12 12),Z5042,Z7636,(R Z779 u12 12)⟩,⟨(R u1 Z1674 1),(R Z5558 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2781 62),(R Z6234 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3786,(R Z6934 u80 80),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4160 u84 84) u109 109),(R (R Z7153 u40 40) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1092,Z5228,(R (R Z7834 u40 40) u104 104),Z1092⟩,⟨(R (R u38 Z1949 38) u46 46),Z5707,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6460,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4404,(R Z7356 u28 28),(R u71 Z361 71)⟩,⟨(R u121 Z1274 121),(R (R (R Z5344 u26 26) u90 90) u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2259,(R Z5864 u117 117),Z2259,Z2259⟩,⟨Z3375,(R (R Z6680 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z625,Z4706,(R Z7523 u28 28),Z625⟩,⟨Z1557,Z5442,Z1557,Z1557⟩,⟨(R Z2581 u52 52),Z6086,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3610,Z6835,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5078 u26 26) u84 84) u90 90),(R Z7691 u28 28),(R u65 Z851 65)⟩,⟨(R u38 Z1713 38),Z5588,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R Z2850 u56 56),(R (R Z6276 u40 40) u104 104),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3837,(R (R Z6966 u40 40) u104 104),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,Z7024,(R u1 Z16 1)⟩,⟨Z924,(R Z5132 u84 84),(R Z7741 u28 28),Z924⟩,⟨Z1773,(R Z5631 u109 109),Z1773,Z1773⟩,⟨(R u57 Z2945 57),(R Z6334 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z247,Z4252,Z7232,Z247⟩,⟨Z1126,(R Z5278 u107 107),Z1126,Z1126⟩,⟨(R u57 Z2091 57),(R (R Z5790 u107 107) u109 109),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3205 126),Z6520,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z440,Z4506,(R Z7430 u80 80),Z440⟩,⟨Z1373,(R (R Z5377 u26 26) u90 90),Z1373,Z1373⟩,⟨(R u126 Z2393 126),Z5974,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3445,(R Z6749 u80 80),Z3445,Z3445⟩⟩,⟨⟨Z695,(R (R Z4950 u26 26) u90 90),Z7570,Z695⟩,⟨Z1594,(R Z5499 u117 117),Z1594,Z1594⟩,⟨(R u116 Z2646 116),Z6140,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3684,(R (R Z6875 u40 40) u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4054,Z7064,(R u65 Z33 65)⟩,⟨Z982,(R (R Z5165 u84 84) u109 109),(R Z7765 u28 28),Z982⟩,⟨Z1827,Z5667,Z1827,Z1827⟩,⟨(R u121 Z2961 121),Z6376,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4291 u26 26) u90 90),(R Z7294 u80 80),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),(R Z5308 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,(R (R Z5813 u107 107) u117 117),Z2171,Z2171⟩,⟨Z3255,Z6576,Z3255,Z3255⟩⟩,⟨⟨Z519,(R Z4602 u107 107),(R Z7470 u80 80),Z519⟩,⟨(R u76 Z1439 76),(R (R (R Z5396 u26 26) u90 90) u109 109),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6007,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3506,(R Z6786 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z722 7),Z5019,Z7599,(R u7 Z722 7)⟩,⟨Z1634,Z5526,Z1634,Z1634⟩,⟨Z2729,(R Z6196 u28 28),Z2729,Z2729⟩,⟨Z3758,Z6919,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4120,Z7096,(R u65 Z67 65)⟩,⟨Z1070,(R (R Z5201 u26 26) u90 90),(R (R Z7811 u40 40) u104 104),Z1070⟩,⟨(R u38 Z1876 38),Z5688,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u57 Z3030 57),Z6425,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4334 u107 107),Z7316,(R u71 Z329 71)⟩,⟨(R Z1207 u56 56),(R (R Z5328 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2212,Z5838,Z2212,Z2212⟩,⟨Z3326,Z6644,Z3326,Z3326⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4654,Z7504,(R (R u76 Z594 76) u80 80)⟩,⟨Z1498,Z5419,Z1498,Z1498⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6052,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3550,Z6815,Z3550,Z3550⟩⟩,⟨⟨Z811,(R Z5047 u117 117),(R Z7644 u28 28),Z811⟩,⟨Z1680,(R Z5564 u109 109),Z1680,Z1680⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6248,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3801,(R Z6939 u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z160,(R Z4170 u84 84),(R Z7173 u80 80),Z160⟩,⟨(R Z1102 u30 30),(R Z5239 u109 109),(R (R Z7845 u40 40) u104 104),(R Z1102 u30 30)⟩,⟨(R u7 Z1992 7),(R (R Z5757 u107 107) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z3106 116),Z6471,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z387,Z4422,(R (R Z7372 u40 40) u104 104),Z387⟩,⟨(R u121 Z1280 121),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2283 76),Z5874,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3384,Z6713,Z3384,Z3384⟩⟩,⟨⟨Z646,Z4730,(R Z7527 u28 28),Z646⟩,⟨Z1565,Z5467,Z1565,Z1565⟩,⟨(R Z2586 u52 52),Z6106,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3615,(R (R (R Z6843 u28 28) u40 40) u104 104),Z3615,Z3615⟩⟩,⟨⟨Z859,(R (R (R Z5082 u26 26) u84 84) u90 90),Z7699,Z859⟩,⟨Z1726,Z5592,Z1726,Z1726⟩,⟨(R u120 Z2860 120),Z6292,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3858,Z6978,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,Z7037,(R u65 Z20 65)⟩,⟨Z940,(R Z5150 u84 84),(R (R (R Z7749 u28 28) u40 40) u104 104),Z940⟩,⟨Z1787,Z5636,Z1787,Z1787⟩,⟨(R u121 Z2949 121),Z6350,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4260 u26 26) u90 90),(R (R (R Z7252 u28 28) u40 40) u104 104),(R u38 Z267 38)⟩,⟨(R u7 Z1132 7),(R Z5285 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R (R Z5795 u107 107) u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3209 126),(R Z6536 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4556 u107 107),(R (R (R Z7439 u40 40) u80 80) u104 104),(R u76 Z470 76)⟩,⟨Z1377,(R (R (R (R Z5382 u26 26) u90 90) u107 107) u109 109),Z1377,Z1377⟩,⟨Z2403,Z5980,Z2403,Z2403⟩,⟨Z3469,(R (R Z6759 u40 40) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R Z701 u80 80),Z4960,Z7574,(R Z701 u80 80)⟩,⟨Z1600,(R Z5505 u117 117),Z1600,Z1600⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z6152 u40 40) u104 104),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3712,Z6888,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4064,(R (R Z7072 u28 28) u80 80),(R u1 Z37 1)⟩,⟨Z1023,(R Z5176 u84 84),(R (R Z7777 u40 40) u104 104),Z1023⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R Z5672 u107 107) u109 109),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6386,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4295 u26 26) u90 90),(R Z7299 u80 80),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R (R Z5314 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,(R Z5821 u109 109),Z2180,Z2180⟩,⟨(R Z3259 u128 128),(R (R Z6582 u40 40) u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4614 u107 107),(R Z7478 u80 80),(R Z545 u107 107)⟩,⟨Z1459,(R (R Z5401 u26 26) u90 90),Z1459,Z1459⟩,⟨(R (R Z2453 u107 107) u109 109),Z6014,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3517,Z6794,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z745 71),(R Z5030 u109 109),Z7614,(R u71 Z745 71)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5545,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2738,Z6208,Z2738,Z2738⟩,⟨Z3763,Z6923,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4130 u84 84),(R (R Z7113 u40 40) u104 104),(R u65 Z71 65)⟩,⟨(R Z1075 u117 117),(R (R Z5206 u26 26) u90 90),(R (R Z7818 u40 40) u104 104),(R Z1075 u117 117)⟩,⟨Z1888,Z5693,Z1888,Z1888⟩,⟨(R u57 Z3034 57),(R (R Z6432 u40 40) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4348,Z7326,(R u71 Z333 71)⟩,⟨(R u120 Z1223 120),(R (R Z5333 u26 26) u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2244,Z5846,Z2244,Z2244⟩,⟨Z3341,(R (R Z6656 u40 40) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z599,Z4672,Z7508,Z599⟩,⟨(R u126 Z1536 126),(R Z5427 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2521 57),Z6068,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3579,Z6820,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z823 1),(R Z5063 u84 84),(R Z7649 u28 28),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),Z5570,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2836,Z6260,Z2836,Z2836⟩,⟨Z3820,Z6947,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4184 u84 84),(R Z7195 u80 80),(R Z166 u12 12)⟩,⟨Z1107,(R Z5243 u117 117),Z1107,Z1107⟩,⟨(R u7 Z1997 7),(R Z5762 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6478,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4454 u117 117),(R Z7398 u80 80),(R u1 Z401 1)⟩,⟨Z1353,(R (R (R Z5354 u26 26) u90 90) u107 107),Z1353,Z1353⟩,⟨(R u76 Z2288 76),Z5906,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3390,Z6719,Z3390,Z3390⟩⟩,⟨⟨(R Z651 u109 109),(R Z4919 u84 84),Z7540,(R Z651 u109 109)⟩,⟨Z1578,(R Z5474 u107 107),Z1578,Z1578⟩,⟨(R u116 Z2599 116),Z6114,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3620,Z6850,Z3620,Z3620⟩⟩,⟨⟨Z887,(R (R (R Z5087 u26 26) u84 84) u90 90),(R (R Z7713 u40 40) u104 104),Z887⟩,⟨Z1758,(R Z5613 u117 117),Z1758,Z1758⟩,⟨(R u120 Z2908 120),(R Z6304 u80 80),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨Z3862,(R Z6994 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3899,Z7055,(R u65 Z25 65)⟩,⟨(R Z964 u84 84),(R Z5155 u84 84),(R (R (R Z7754 u28 28) u40 40) u104 104),(R Z964 u84 84)⟩,⟨(R Z1813 u107 107),(R Z5643 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2953 121),Z6360,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z290,(R (R Z4276 u26 26) u90 90),(R (R Z7273 u40 40) u104 104),Z290⟩,⟨(R u7 Z1141 7),(R Z5290 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,(R Z5801 u107 107),Z2151,Z2151⟩,⟨Z3229,(R Z6545 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R u76 Z481 76),Z4566,(R (R (R (R Z7448 u28 28) u40 40) u80 80) u104 104),(R u76 Z481 76)⟩,⟨Z1389,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),Z1389,Z1389⟩,⟨Z2408,(R Z5990 u28 28),Z2408,Z2408⟩,⟨Z3473,Z6771,Z3473,Z3473⟩⟩,⟨⟨Z705,(R Z4971 u109 109),(R (R Z7583 u40 40) u104 104),Z705⟩,⟨Z1604,(R Z5513 u109 109),Z1604,Z1604⟩,⟨(R u116 Z2700 116),Z6172,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3722,Z6894,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4088 u107 107),(R Z7076 u80 80),(R u1 Z41 1)⟩,⟨Z1032,(R (R Z5189 u84 84) u117 117),(R (R Z7787 u40 40) u104 104),Z1032⟩,⟨(R u116 Z1854 116),(R (R Z5676 u107 107) u117 117),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6404,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z7303 u80 80),(R u71 Z320 71)⟩,⟨Z1182,(R (R (R Z5319 u26 26) u90 90) u109 109),Z1182,Z1182⟩,⟨Z2187,(R Z5826 u109 109),Z2187,Z2187⟩,⟨Z3317,(R (R Z6609 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z580 76),(R Z4624 u109 109),(R Z7491 u28 28),(R u76 Z580 76)⟩,⟨(R Z1470 u30 30),(R (R Z5406 u26 26) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6032,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3524,(R (R Z6801 u40 40) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z751 71),(R Z5035 u109 109),(R (R Z7623 u40 40) u104 104),(R u71 Z751 71)⟩,⟨Z1659,(R (R Z5551 u107 107) u109 109),Z1659,Z1659⟩,⟨Z2745,Z6218,Z2745,Z2745⟩,⟨Z3780,(R (R Z6927 u40 40) u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4142 u84 84),(R (R (R Z7132 u28 28) u40 40) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1080,Z5221,(R (R Z7826 u40 40) u104 104),Z1080⟩,⟨(R (R Z1923 u109 109) u117 117),Z5700,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z3055 121),Z6448,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4374,(R (R Z7338 u40 40) u104 104),(R u7 Z337 7)⟩,⟨Z1235,(R (R Z5338 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2250,Z5856,Z2250,Z2250⟩,⟨Z3355,Z6672,Z3355,Z3355⟩⟩,⟨⟨Z618,Z4686,Z7515,Z618⟩,⟨(R Z1547 u90 90),(R Z5435 u109 109),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2542 121),Z6079,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3594,(R Z6829 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5073 u26 26) u84 84) u90 90),Z7672,(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z5580,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2842,Z6269,Z2842,Z2842⟩,⟨Z3825,Z6953,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4196,Z7203,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R Z5254 u117 117),Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z5772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6492,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4474,(R Z7405 u80 80),(R u65 Z418 65)⟩,⟨Z1360,(R (R Z5358 u26 26) u90 90),Z1360,Z1360⟩,⟨Z2310,Z5939,Z2310,Z2310⟩,⟨Z3418,Z6732,Z3418,Z3418⟩⟩,⟨⟨Z657,Z4931,Z7548,Z657⟩,⟨Z1583,(R Z5480 u107 107),Z1583,Z1583⟩,⟨Z2625,Z6124,Z2625,Z2625⟩,⟨Z3645,Z6863,Z3645,Z3645⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5103 u84 84),(R (R Z7723 u40 40) u104 104),(R (R Z912 u84 84) u90 90)⟩,⟨Z1762,(R (R Z5621 u107 107) u117 117),Z1762,Z1762⟩,⟨(R u57 Z2933 57),(R Z6314 u80 80),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3868,Z7003,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R (R Z7017 u40 40) u104 104),(R u1 Z7 1)⟩,⟨Z919,(R Z5125 u84 84),(R Z7737 u28 28),Z919⟩,⟨Z1768,(R Z5627 u109 109),Z1768,Z1768⟩,⟨(R u57 Z2941 57),(R Z6328 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4236,Z7223,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1123,(R Z5273 u117 117),Z1123,Z1123⟩,⟨Z2083,Z5781,Z2083,Z2083⟩,⟨(R u126 Z3198 126),Z6512,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4492,(R (R (R Z7418 u40 40) u80 80) u104 104),(R u65 Z430 65)⟩,⟨(R Z1366 u28 28),(R (R (R Z5374 u26 26) u90 90) u109 109),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2320 u46 46),Z5968,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3428,Z6741,Z3428,Z3428⟩⟩,⟨⟨Z685,(R (R (R Z4944 u26 26) u90 90) u109 109),(R (R Z7558 u40 40) u104 104),Z685⟩,⟨Z1590,Z5492,Z1590,Z1590⟩,⟨(R Z2638 u52 52),Z6134,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3663,Z6871,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3955,Z7061,(R u65 Z30 65)⟩,⟨Z971,(R (R (R Z5161 u84 84) u107 107) u117 117),(R (R (R Z7760 u28 28) u40 40) u104 104),Z971⟩,⟨Z1818,(R Z5664 u109 109),Z1818,Z1818⟩,⟨(R u121 Z2958 121),Z6370,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4286 u26 26) u90 90),(R (R Z7283 u40 40) u104 104),(R Z298 u102 102)⟩,⟨(R u7 Z1149 7),(R Z5299 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2164,(R Z5809 u107 107),Z2164,Z2164⟩,⟨(R Z3234 u64 64),(R (R (R Z6552 u28 28) u40 40) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4594 u107 107),(R Z7464 u80 80),(R Z515 u12 12)⟩,⟨(R u76 Z1426 76),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2435,Z6002,Z2435,Z2435⟩,⟨Z3501,(R Z6781 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),Z4989,(R Z7593 u28 28),(R u7 Z716 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5522,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6188,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3739,Z6911,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4108 u117 117),Z7089,(R u65 Z64 65)⟩,⟨Z1049,(R (R Z5198 u26 26) u90 90),(R (R Z7803 u40 40) u104 104),Z1049⟩,⟨Z1871,(R (R Z5683 u109 109) u117 117),Z1871,Z1871⟩,⟨(R u57 Z3021 57),Z6416,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4316,Z7312,(R u71 Z326 71)⟩,⟨Z1203,(R (R Z5325 u26 26) u90 90),Z1203,Z1203⟩,⟨Z2204,(R (R Z5833 u109 109) u117 117),Z2204,Z2204⟩,⟨Z3322,Z6632,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z588 76),(R Z4644 u109 109),Z7501,(R u76 Z588 76)⟩,⟨Z1495,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1495,Z1495⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6044 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3546,Z6812,Z3546,Z3546⟩⟩,⟨⟨(R Z780 u12 12),(R Z5043 u117 117),Z7637,(R Z780 u12 12)⟩,⟨(R u1 Z1675 1),(R Z5559 u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6236 u80 80),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3787,(R (R Z6936 u28 28) u80 80),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4162 u84 84),(R (R Z7158 u40 40) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1095,Z5230,(R (R Z7836 u40 40) u104 104),Z1095⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R Z5753 u107 107) u109 109),(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6464,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4405 u117 117),(R (R (R Z7357 u28 28) u40 40) u104 104),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R (R Z5345 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2279,(R Z5865 u117 117),Z2279,Z2279⟩,⟨Z3376,(R (R Z6686 u40 40) u104 104),Z3376,Z3376⟩⟩,⟨⟨Z628,Z4707,(R Z7524 u28 28),Z628⟩,⟨Z1558,Z5448,Z1558,Z1558⟩,⟨(R Z2582 u52 52),Z6092,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3611,(R Z6840 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R (R (R Z7692 u28 28) u40 40) u104 104),(R u65 Z853 65)⟩,⟨(R u38 Z1717 38),(R Z5589 u107 107),(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R u120 Z2856 120),Z6278,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3839,(R Z6972 u28 28),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R (R Z7028 u40 40) u104 104),(R u1 Z17 1)⟩,⟨Z926,(R Z5136 u84 84),(R (R (R Z7743 u28 28) u40 40) u104 104),Z926⟩,⟨Z1777,Z5632,Z1777,Z1777⟩,⟨(R u57 Z2946 57),(R Z6336 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z261,(R (R Z4254 u26 26) u90 90),Z7242,Z261⟩,⟨Z1127,(R Z5279 u107 107),Z1127,Z1127⟩,⟨(R u57 Z2095 57),(R (R Z5791 u107 107) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3206 126),Z6524,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4508,(R (R Z7434 u28 28) u80 80),(R (R Z461 u12 12) u26 26)⟩,⟨Z1374,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1374,Z1374⟩,⟨(R (R Z2396 u102 102) u109 109),Z5976,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3446,Z6752,Z3446,Z3446⟩⟩,⟨⟨Z696,(R (R Z4951 u26 26) u90 90),Z7571,Z696⟩,⟨Z1595,Z5501,Z1595,Z1595⟩,⟨(R u116 Z2649 116),Z6144,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3707,(R (R Z6877 u40 40) u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4056,(R Z7068 u80 80),(R u65 Z34 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z7767 u28 28),(R (R Z992 u28 28) u52 52)⟩,⟨Z1833,(R Z5668 u117 117),Z1833,Z1833⟩,⟨(R u121 Z2962 121),Z6380,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4292 u26 26) u90 90),(R Z7295 u80 80),(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),(R Z5309 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2173,(R Z5816 u107 107),Z2173,Z2173⟩,⟨Z3256,Z6577,Z3256,Z3256⟩⟩,⟨⟨(R u76 Z520 76),(R Z4603 u107 107),(R Z7471 u80 80),(R u76 Z520 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5397 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2450 u107 107) u109 109),Z6008,(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3510,(R Z6787 u80 80),Z3510,Z3510⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5021 u107 107) u109 109),Z7601,(R u7 Z723 7)⟩,⟨Z1637,Z5527,Z1637,Z1637⟩,⟨Z2731,Z6200,Z2731,Z2731⟩,⟨Z3759,Z6920,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4124 u84 84),Z7101,(R u65 Z68 65)⟩,⟨(R Z1072 u117 117),(R (R Z5202 u26 26) u90 90),Z7812,(R Z1072 u117 117)⟩,⟨(R u38 Z1877 38),(R Z5689 u117 117),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u57 Z3031 57),Z6427,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4336 u107 107),Z7320,(R u71 Z330 71)⟩,⟨(R u120 Z1212 120),(R (R Z5330 u26 26) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2214,(R Z5839 u117 117),Z2214,Z2214⟩,⟨Z3333,Z6652,Z3333,Z3333⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4660 u117 117),Z7505,(R (R u76 Z595 76) u80 80)⟩,⟨Z1499,(R Z5422 u107 107),Z1499,Z1499⟩,⟨(R u57 Z2509 57),Z6056,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,Z6817,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z814 1),(R Z5052 u117 117),(R Z7645 u28 28),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R Z5565 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6252,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3803,(R Z6940 u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4171 u84 84),(R Z7178 u28 28),(R Z162 u12 12)⟩,⟨Z1103,Z5240,(R (R Z7847 u40 40) u104 104),Z1103⟩,⟨(R u7 Z1993 7),(R Z5759 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z3117 116),Z6472,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4434 u107 107),(R (R Z7378 u40 40) u104 104),(R u1 Z389 1)⟩,⟨(R Z1282 u90 90),(R (R Z5350 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u76 Z2284 76),Z5878,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3385,Z6715,Z3385,Z3385⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4905 u26 26) u84 84) u90 90),(R Z7530 u28 28),(R Z647 u109 109)⟩,⟨Z1566,Z5468,Z1566,Z1566⟩,⟨(R u116 Z2589 116),Z6108,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3616,(R Z6844 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z864,(R (R (R Z5083 u26 26) u84 84) u90 90),(R (R Z7707 u40 40) u104 104),Z864⟩,⟨(R u38 Z1729 38),Z5596,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2868,(R Z6294 u80 80),Z2868,Z2868⟩,⟨Z3859,Z6986,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,Z7047,(R u65 Z21 65)⟩,⟨Z941,(R Z5151 u84 84),(R Z7750 u28 28),Z941⟩,⟨Z1788,Z5638,Z1788,Z1788⟩,⟨(R u121 Z2950 121),Z6352,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z268,(R (R Z4262 u26 26) u90 90),(R Z7254 u28 28),Z268⟩,⟨(R u7 Z1135 7),(R Z5286 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R Z5796 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6538 u28 28),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z473,(R Z4560 u109 109),(R (R Z7444 u28 28) u80 80),Z473⟩,⟨Z1379,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1379,Z1379⟩,⟨Z2404,Z5984,Z2404,Z2404⟩,⟨Z3470,Z6761,Z3470,Z3470⟩⟩,⟨⟨(R Z702 u80 80),(R Z4962 u117 117),(R Z7578 u28 28),(R Z702 u80 80)⟩,⟨Z1601,Z5508,Z1601,Z1601⟩,⟨(R u116 Z2694 116),Z6154,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3713,Z6889,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4068,(R Z7073 u80 80),(R u1 Z38 1)⟩,⟨Z1025,(R Z5185 u84 84),Z7778,Z1025⟩,⟨(R u116 Z1847 116),(R Z5673 u107 107),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6390,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4297 u26 26) u90 90) u117 117),(R Z7300 u80 80),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R (R Z5315 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2183,(R Z5822 u109 109),Z2183,Z2183⟩,⟨(R Z3260 u128 128),(R (R Z6584 u40 40) u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4616 u107 107),(R (R (R Z7479 u40 40) u80 80) u104 104),(R u76 Z574 76)⟩,⟨Z1461,(R (R Z5402 u26 26) u90 90),Z1461,Z1461⟩,⟨Z2454,Z6016,Z2454,Z2454⟩,⟨Z3519,Z6795,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z746 71),(R Z5031 u109 109),Z7615,(R u71 Z746 71)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5546,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2740,Z6212,Z2740,Z2740⟩,⟨Z3775,Z6924,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z87,(R Z4132 u84 84),Z7114,Z87⟩,⟨Z1076,(R (R Z5207 u26 26) u90 90),Z7822,Z1076⟩,⟨Z1897,(R Z5694 u117 117),Z1897,Z1897⟩,⟨(R u121 Z3045 121),Z6434,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z334,(R Z4356 u117 117),Z7332,Z334⟩,⟨(R u120 Z1224 120),(R (R Z5334 u26 26) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2245,(R Z5848 u117 117),Z2245,Z2245⟩,⟨Z3351,Z6660,Z3351,Z3351⟩⟩,⟨⟨Z605,Z4674,Z7511,Z605⟩,⟨(R u126 Z1541 126),Z5429,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2522 57),Z6072,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3589,Z6823,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5064 u84 84) u107 107),Z7654,(R u1 Z828 1)⟩,⟨(R u65 Z1698 65),Z5571,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2837,Z6262,Z2837,Z2837⟩,⟨Z3821,(R Z6949 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4186 u84 84),(R Z7196 u80 80),(R u76 Z185 76)⟩,⟨Z1108,Z5246,Z1108,Z1108⟩,⟨(R Z1998 u40 40),(R (R Z5764 u109 109) u117 117),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6480,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z404 1),Z4462,(R Z7399 u80 80),(R u1 Z404 1)⟩,⟨Z1355,(R (R (R Z5355 u26 26) u90 90) u109 109),Z1355,Z1355⟩,⟨(R Z2289 u107 107),Z5918,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3412,Z6720,Z3412,Z3412⟩⟩,⟨⟨Z652,(R (R Z4921 u26 26) u90 90),(R (R Z7541 u40 40) u104 104),Z652⟩,⟨Z1579,(R Z5475 u107 107),Z1579,Z1579⟩,⟨(R u116 Z2602 116),Z6118,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3627,(R (R Z6851 u40 40) u104 104),Z3627,Z3627⟩⟩,⟨⟨Z897,(R (R Z5093 u84 84) u107 107),Z7714,Z897⟩,⟨(R Z1759 u102 102),Z5615,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6308 u80 80),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,⟨Z3863,(R Z6995 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3903 u84 84),Z7056,(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R Z5156 u84 84),(R Z7755 u28 28),(R Z966 u84 84)⟩,⟨Z1814,(R Z5648 u117 117),Z1814,Z1814⟩,⟨(R u121 Z2954 121),(R Z6362 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z294,(R (R (R Z4278 u26 26) u90 90) u107 107),Z7275,Z294⟩,⟨(R u7 Z1143 7),(R Z5291 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2157 u46 46),(R Z5802 u107 107),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3230,(R Z6548 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R Z491 u90 90),Z4570,(R Z7454 u80 80),(R Z491 u90 90)⟩,⟨Z1390,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1390,Z1390⟩,⟨Z2412,(R Z5992 u28 28),Z2412,Z2412⟩,⟨Z3489,Z6773,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z707 7),Z4977,Z7584,(R u7 Z707 7)⟩,⟨Z1605,Z5516,Z1605,Z1605⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6174 u80 80),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3733,Z6895,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4092 u109 109),(R (R (R Z7077 u40 40) u80 80) u104 104),(R u1 Z43 1)⟩,⟨Z1038,(R Z5192 u84 84),(R (R Z7788 u40 40) u104 104),Z1038⟩,⟨Z1859,(R Z5678 u107 107),Z1859,Z1859⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6406,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4306 u26 26) u90 90),(R Z7304 u80 80),(R u71 Z321 71)⟩,⟨Z1187,(R (R Z5320 u26 26) u90 90),Z1187,Z1187⟩,⟨Z2188,(R Z5827 u109 109),Z2188,Z2188⟩,⟨Z3318,(R (R Z6610 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z581 76),(R Z4630 u109 109),Z7494,(R u76 Z581 76)⟩,⟨Z1481,(R (R Z5407 u26 26) u90 90),Z1481,Z1481⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6036,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3525,Z6802,Z3525,Z3525⟩⟩,⟨⟨(R Z754 u80 80),Z5037,(R (R Z7624 u40 40) u104 104),(R Z754 u80 80)⟩,⟨(R u1 Z1663 1),(R Z5552 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2772,Z6220,Z2772,Z2772⟩,⟨Z3782,Z6928,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4144 u84 84),Z7139,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,Z5222,Z7827,Z1082⟩,⟨(R u38 Z1931 38),Z5701,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z3057 121),Z6452,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4390 u109 109),Z7339,(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),(R (R Z5340 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2253,(R Z5858 u117 117),Z2253,Z2253⟩,⟨Z3357,(R (R Z6674 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z620,Z4692,(R (R Z7517 u40 40) u104 104),Z620⟩,⟨Z1553,Z5438,Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z6080,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3596,Z6832,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5074 u26 26) u84 84) u90 90),(R (R Z7673 u40 40) u104 104),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),(R Z5582 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2847 u56 56),Z6271,(R Z2847 u56 56),(R Z2847 u56 56)⟩,⟨Z3830,(R (R Z6954 u40 40) u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4200,(R Z7205 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,Z5256,Z1116,Z1116⟩,⟨(R u71 Z2021 71),Z5773,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6494 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4478 u107 107),(R (R (R Z7406 u40 40) u80 80) u104 104),(R u65 Z421 65)⟩,⟨Z1361,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1361,Z1361⟩,⟨Z2313,Z5950,Z2313,Z2313⟩,⟨Z3422,(R Z6733 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z663,(R Z4933 u117 117),Z7549,Z663⟩,⟨Z1585,(R Z5483 u109 109),Z1585,Z1585⟩,⟨Z2632,Z6126,Z2632,Z2632⟩,⟨Z3647,(R (R Z6864 u40 40) u104 104),Z3647,Z3647⟩⟩,⟨⟨(R Z913 u84 84),(R Z5105 u84 84),Z7727,(R Z913 u84 84)⟩,⟨(R Z1763 u102 102),(R Z5623 u107 107),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2937 57),(R Z6316 u80 80),(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z3873,(R (R Z7004 u40 40) u104 104),Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38581 ok38581)
