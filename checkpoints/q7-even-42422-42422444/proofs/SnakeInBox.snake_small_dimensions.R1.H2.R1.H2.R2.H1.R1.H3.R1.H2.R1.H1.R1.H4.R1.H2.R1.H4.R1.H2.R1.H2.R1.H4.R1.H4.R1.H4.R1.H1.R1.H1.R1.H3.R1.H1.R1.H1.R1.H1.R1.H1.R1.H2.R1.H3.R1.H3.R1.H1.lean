import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s28655 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 123708011454609) (lf 126459138850916) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893165251) (lf 9150666049822886068324) (lf 13893165251) (lf 13893165251)) (node (lf 2023669) (lf 6494019617145101828134) (lf 2023669) (lf 2023669))) (node (node (lf 352267) (lf 1026906486276390940) (lf 352267) (lf 352267)) (node (lf 1351104630041640972) (lf 9150539918246993887276) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12396716473473078771728) (lf 122053643321438) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3252619) (lf 122058139566174) (lf 3252619) (lf 3252619))) (node (node (lf 11879587985) (lf 1026932871938015243) (lf 11879587985) (lf 11879587985)) (node (lf 101716973740181) (lf 1080969471201902646) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510338079) (lf 792710507210866700) (lf 6510338079) (lf 6510338079)) (lf 3375405)) (node (node (lf 8043618171440365453450) (lf 116560312827956) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 864796144299262110) (lf 9150539929242110165056) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 127008828350631) (lf 6272613645666841002010) (lf 127008828350631) (lf 127008828350631)) (lf 3490135))) (node (node (node (lf 1597573) (lf 1105974) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 864776894657511452) (lf 15235080355) (lf 15235080355)) (node (lf 50032947060803) (lf 666609718516678668) (lf 50032947060803) (lf 50032947060803)) (node (lf 2040053) (lf 855775196047982630) (lf 2040053) (lf 2040053))) (node (node (lf 112711552868493) (lf 1116987274916986924) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 864790088797044788) (lf 7449468971) (lf 7449468971)) (node (lf 48933972254741) (lf 6272559594774731063308) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178765) (lf 972881980499361854) (lf 3178765) (lf 3178765))) (node (node (lf 1220629) (lf 1117012563684425818) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 1080983764853276726) (lf 16711688377) (lf 16711688377)) (node (lf 53332690018385) (lf 6125012668180596998164) (lf 53332690018385) (lf 53332690018385)) (lf 3522869)) (node (node (lf 103914654638229) (lf 16107044918) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557171377) (lf 9372026958916594040896) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906463915) (lf 999887084515000352) (lf 15906463915) (lf 15906463915)) (lf 3514795))) (node (node (node (lf 2483134469) (lf 14630469643) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 8412697168098940895260) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 855771897982861344) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130791) (lf 972878685991010346) (lf 16712130791) (lf 16712130791))) (node (node (lf 81605370723245044590002182) (lf 1116991672963498036) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124835161333678096) (lf 8855355988668131672116) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6376022039) (lf 675616915288408076) (lf 6376022039) (lf 6376022039)) (lf 3326229)) (node (node (lf 954848892909928580) (lf 1144046255204073483) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855786745484361882) (lf 1144050653250650166) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6913024067) (lf 7010555462912068419604) (lf 6913024067) (lf 6913024067)) (lf 3473729)) (node (node (lf 4228112407) (lf 123158187999296) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 8855464092651374805076) (lf 14161584323) (lf 14161584323)) (node (lf 15906480301) (lf 891800694532128800) (lf 15906480301) (lf 15906480301)) (lf 3285391))) (node (node (node (lf 581639) (lf 16643981323) (lf 581639) (lf 581639)) (node (lf 10994520702000933650442) (lf 1026915279751790636) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436465223) (lf 134703463465030) (lf 5436465223) (lf 5436465223)) (node (lf 2007229) (lf 104465953325118) (lf 2007229) (lf 2007229))) (node (node (lf 1187857) (lf 864793387331960843) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 8855473082258443518004) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 76972793561100) (lf 52232909840411) (lf 52232909840411)) (lf 3178785)) (node (node (lf 85231410240267290920763402) (lf 98967589650476) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356211759) (lf 9371954898024021098554) (lf 35738356211759) (lf 35738356211759)) (node (lf 13134604255219359170628) (lf 8191147084731138834454) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3342667)) (node (node (lf 53328528793629) (lf 125358553464916) (lf 53328528793629) (lf 53328528793629)) (node (lf 15369543875) (lf 9150621008329054142554) (lf 15369543875) (lf 15369543875)) (node (lf 1657386792662138928) (lf 999892582073188388) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 3424633)))) (node (node (node (node (lf 155655) (lf 3539327) (lf 155655) (lf 155655)) (node (lf 8265006124671624773776) (lf 131956831289446) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14564253893) (lf 9372026979807314968678) (lf 14564253893) (lf 14564253893)) (node (lf 2023651) (lf 882806693175001126) (lf 2023651) (lf 2023651))) (node (node (lf 1400971) (lf 810742494416699403) (lf 1400971) (lf 1400971)) (node (lf 130304007577741) (lf 9150566939844758159404) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 828753600028393480) (lf 6107603027) (lf 6107603027)) (node (lf 3416479) (lf 8191237178713918963774) (lf 3416479) (lf 3416479))) (node (node (lf 1812111379) (lf 981901276328181844) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 1008918473160097846) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123710025195727) (lf 101164465848332) (lf 123710025195727) (lf 123710025195727)) (lf 3506477)) (node (node (lf 18143888236557) (lf 126455917625396) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019871287591070) (lf 8855419045659984740416) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 127008761233574) (lf 101165404815386) (lf 127008761233574) (lf 127008761233574)) (lf 3391835))) (node (node (node (lf 1335435) (lf 12483354682) (lf 1335435) (lf 1335435)) (node (lf 29140078338083) (lf 1008892084880850972) (lf 29140078338083) (lf 29140078338083)) (node (lf 120410416455883) (lf 1103475376589717516) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023543) (lf 999890383721447462) (lf 2023543) (lf 2023543))) (node (node (lf 112711552966797) (lf 837768490630152203) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702699) (lf 1035926877187260468) (lf 11879702699) (lf 11879702699)) (node (lf 12544308436063486509076) (lf 7231790286609372577804) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3293453) (lf 891820483728162884) (lf 3293453) (lf 3293453))) (node (node (lf 46732801187861) (lf 1117015860944044043) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629418) (lf 1035951066443415606) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1585320401457315920) (lf 7010483405318030360596) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522871)) (node (node (lf 846764701413228692) (lf 112162668904506) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 869299194305118384) (lf 8486529206778466173004) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15839346858) (lf 792721500716531744) (lf 15839346858) (lf 15839346858)) (lf 3457381))) (node (node (node (lf 4630814725) (lf 15033524320) (lf 4630814725) (lf 4630814725)) (node (lf 12416589961) (lf 8855464061865049227292) (lf 12416589961) (lf 12416589961)) (node (lf 1495237412451287052) (lf 134701985955876) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13872496543863466164312) (lf 972870984980430890) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1433745) (lf 112159514787894) (lf 1433745) (lf 1433745)) (node (lf 12953460911) (lf 8855392017465150701620) (lf 12953460911) (lf 12953460911)) (node (lf 1777753) (lf 6493947545257412608012) (lf 1777753) (lf 1777753)) (lf 3277079)) (node (node (lf 954862087519248516) (lf 10469425180) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12685107357) (lf 8486367067296275890234) (lf 12685107357) (lf 12685107357)) (node (lf 15369789635) (lf 7010456384819777716246) (lf 15369789635) (lf 15369789635)) (lf 3178821)) (node (node (lf 10805829783) (lf 136352327729216) (lf 10805829783) (lf 10805829783)) (node (lf 15235342531) (lf 9150666041026793046100) (lf 15235342531) (lf 15235342531)) (node (lf 69826572574767) (lf 972865487422292000) (lf 69826572574767) (lf 69826572574767)) (lf 3441009))) (node (node (node (lf 1630343) (lf 17046790270) (lf 1630343) (lf 1630343)) (node (lf 12550774955) (lf 7084387488397454164012) (lf 12550774955) (lf 12550774955)) (node (lf 6375989323) (lf 16443179118) (lf 6375989323) (lf 6375989323)) (node (lf 1720444884563640414) (lf 104465953570878) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5435957261) (lf 1080966172666970119) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 954865381221548086) (lf 3959873587) (lf 3959873587)) (node (lf 1558295504352788506) (lf 828755799320117260) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326241)) (node (node (lf 85232590957989897410068490) (lf 112161729380396) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576148527) (lf 9371972912422530613306) (lf 34638576148527) (lf 34638576148527)) (node (lf 134156258156770) (lf 7969849206241004863510) (lf 134156258156770) (lf 134156258156770)) (lf 3211601)) (node (node (lf 53330676293661) (lf 139652204838996) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369609413) (lf 9372063002007264231514) (lf 15369609413) (lf 15369609413)) (node (lf 16175169712) (lf 855780690384781348) (lf 16175169712) (lf 16175169712)) (lf 3539321)))) (node (node (node (node (lf 286739) (lf 10470088732) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 139654083887216) (lf 2617548835) (lf 2617548835)) (node (lf 14497136836) (lf 1103478674856214536) (lf 14497136836) (lf 14497136836)) (node (lf 1859763) (lf 972878685722574886) (lf 1859763) (lf 1859763))) (node (node (lf 42334217674757) (lf 918828887084204043) (lf 42334217674757) (lf 42334217674757)) (node (lf 1062952877965025420) (lf 9371972904725949218860) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14295916739) (lf 855758702970912776) (lf 14295916739) (lf 14295916739)) (node (lf 3547567) (lf 891817186803892286) (lf 3547567) (lf 3547567))) (node (node (lf 10403094675) (lf 1117009263874179083) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 1144026463994478646) (lf 30239992635415) (lf 30239992635415)) (node (lf 140202699612367) (lf 855760901994168332) (lf 140202699612367) (lf 140202699612367)) (lf 3244337)) (node (node (lf 1279038238836817932) (lf 12482723894) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 8486529200181396406336) (lf 175926223028272) (lf 175926223028272)) (node (lf 62129454243941) (lf 7453277323980437848090) (lf 62129454243941) (lf 62129454243941)) (lf 3539291))) (node (node (node (lf 1597603) (lf 12885426187) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 7084387479601361141788) (lf 1368103) (lf 1368103)) (node (lf 14698520779) (lf 134700107169812) (lf 14698520779) (lf 14698520779)) (node (lf 8121147447) (lf 7231916403891613597738) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046286980976582794) (lf 981883680853491723) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226795) (lf 8412553066105004310580) (lf 12819226795) (lf 12819226795)) (node (lf 1098997070630109380) (lf 7969660049559096819724) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3244303) (lf 972886378545872966) (lf 3244303) (lf 3244303))) (node (node (lf 99516339626131) (lf 1080989262411497483) (lf 99516339626131) (lf 99516339626131)) (node (lf 105016045559979) (lf 1080989262411497526) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025179297) (lf 765693303332306964) (lf 123710025179297) (lf 123710025179297)) (lf 3473723)) (node (node (lf 1302559) (lf 125356808634426) (lf 1302559) (lf 1302559)) (node (lf 869298094524989600) (lf 9150621000632472748108) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1941733) (lf 891813892027105312) (lf 1941733) (lf 1941733)) (lf 3424615))) (node (node (node (lf 10000375941) (lf 15436144742) (lf 10000375941) (lf 10000375941)) (node (lf 12349390984) (lf 9150666010240467468316) (lf 12349390984) (lf 12349390984)) (node (lf 130305886822541) (lf 101166210785318) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905775325369) (lf 101166881816624) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695883) (lf 123154631229494) (lf 1695883) (lf 1695883)) (node (lf 16174686381) (lf 8486484157588052852788) (lf 16174686381) (lf 16174686381)) (node (lf 66526963769429) (lf 693631315408535564) (lf 66526963769429) (lf 66526963769429)) (lf 3244315)) (node (node (lf 86871553228934) (lf 116558702215196) (lf 86871553228934) (lf 86871553228934)) (node (lf 12685058221) (lf 8855355991966666555450) (lf 12685058221) (lf 12685058221)) (node (lf 15504007331) (lf 7010483406417541988374) (lf 15504007331) (lf 15504007331)) (lf 3342661)) (node (node (lf 12819095707) (lf 123158993305676) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 8486511200076538052698) (lf 1613893) (lf 1613893)) (node (lf 13503584177088541343790) (lf 101166210138148) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3359091))) (node (node (node (lf 1188959098322862084) (lf 837755296490422283) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 6862972516324592599178) (lf 8043645201829859950636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198023) (lf 134703462809670) (lf 13893198023) (lf 13893198023)) (node (lf 17114775774) (lf 108864000081990) (lf 17114775774) (lf 17114775774))) (node (node (lf 3288604689) (lf 918839882200645643) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 1080966172666970166) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 7969759128750899150860) (lf 122610245001371) (lf 122610245001371)) (lf 3227943)) (node (node (lf 120407060603027) (lf 125355869110316) (lf 120407060603027) (lf 120407060603027)) (node (lf 96114251527134608856825886) (lf 9150666026733141884986) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1892455) (lf 891795196571336726) (lf 1892455) (lf 1892455)) (lf 3375445)) (node (node (lf 87046201075363972919820304) (lf 131956025983066) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15369543813) (lf 9150621011627589025888) (lf 15369543813) (lf 15369543813)) (node (lf 958515) (lf 999895880608120868) (lf 958515) (lf 958515)) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 11543085067) (lf 1106053) (lf 1106053)) (node (lf 3422871587) (lf 810733698457960476) (lf 3422871587) (lf 3422871587)) (node (lf 14497136776) (lf 1103492968507588616) (lf 14497136776) (lf 14497136776)) (node (lf 991349) (lf 7305766428382346068006) (lf 991349) (lf 991349))) (node (node (lf 86321394720901) (lf 1026915282369413164) (lf 86321394720901) (lf 86321394720901)) (node (lf 4228259887) (lf 9150666019036560490540) (lf 4228259887) (lf 4228259887)) (node (lf 981901281160872082) (lf 5682263784414951669772) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3227913) (lf 999903577189777470) (lf 3227913) (lf 3227913))) (node (node (lf 14161207443) (lf 1008926169741606923) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 1080980466318344246) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1144037465621479582) (lf 5903633724897170210836) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3391797)) (node (node (lf 103914654638235) (lf 14630469686) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691421857) (lf 8855473088855513284672) (lf 106115691421857) (lf 106115691421857)) (node (lf 1621357445551800420) (lf 909811792493494298) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3375457))) (node (node (node (lf 1409359877) (lf 14228185172) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 9371810766343270563868) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8043708269824413548682) (lf 765696606900404250) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974951) (lf 8191147095726255112234) (lf 974951) (lf 974951))) (node (node (lf 385035) (lf 1080962874132037639) (lf 385035) (lf 385035)) (node (lf 62126769446957) (lf 8043645206227906461748) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376071239) (lf 5682272791614206427148) (lf 6376071239) (lf 6376071239)) (node (lf 3178773) (lf 118754638495824) (lf 3178773) (lf 3178773))) (node (node (lf 117108525670533) (lf 1080990363735162982) (lf 117108525670533) (lf 117108525670533)) (node (lf 855787295844221098) (lf 1117019159478976566) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123709958062240) (lf 828755799856988180) (lf 123709958062240) (lf 123709958062240)) (lf 3350935)) (node (node (lf 6375612447) (lf 139650460008506) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 9150566961834990714964) (lf 5033746499) (lf 5033746499)) (node (lf 16175177933) (lf 8191210140623480274976) (lf 16175177933) (lf 16175177933)) (lf 3309929))) (node (node (node (lf 1105927) (lf 16107044875) (lf 1105927) (lf 1105927)) (node (lf 32438747504683) (lf 837764092583657516) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062962225558880396) (lf 134701315375142) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1121531563521802424) (lf 972874282441506864) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433759) (lf 131948911968267) (lf 1433759) (lf 1433759)) (node (lf 16174817457) (lf 8855446060660679245876) (lf 16174817457) (lf 16174817457)) (node (lf 16711885013) (lf 101164465291276) (lf 16711885013) (lf 16711885013)) (lf 3440925)) (node (node (lf 1269787) (lf 126454307012636) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 8855392020763685584954) (lf 1564735) (lf 1564735)) (node (lf 57731139264581) (lf 828753600967917590) (lf 57731139264581) (lf 57731139264581)) (lf 3293511)) (node (node (lf 14966841503) (lf 136353133035596) (lf 14966841503) (lf 14966841503)) (node (lf 11953940561512599404548) (lf 8855464095949909688410) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129856913457) (lf 882798990016725028) (lf 62129856913457) (lf 62129856913457)) (lf 3539315))) (node (node (node (lf 1187977) (lf 954848892238331932) (lf 1187977) (lf 1187977)) (node (lf 24741897609229) (lf 9371810775139363586092) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 16442523728) (lf 62128917192783) (lf 62128917192783)) (node (lf 140204243140798) (lf 12348932176) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10805715085) (lf 1026926274868150283) (lf 10805715085) (lf 10805715085)) (node (lf 1387172460461703204) (lf 981890277923356726) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 120410617757850) (lf 828759097855049740) (lf 120410617757850) (lf 120410617757850)) (lf 3162411)) (node (node (lf 120409073868947) (lf 12080037940) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200686117039) (lf 9371864829330008408128) (lf 140200686117039) (lf 140200686117039)) (node (lf 56631493189671) (lf 972859989864153110) (lf 56631493189671) (lf 56631493189671)) (lf 3490133)) (node (node (lf 123708011454623) (lf 126458870415456) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172895966150788) (lf 9372063005305799114848) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 811091) (lf 972881979022753828) (lf 811091) (lf 811091)) (lf 3506557))))) (node (node (node (node (node (lf 155653) (lf 3441023) (lf 155653) (lf 155653)) (node (lf 864779649745649808) (lf 131956697071716) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15503777987) (lf 9372026978707803340900) (lf 15503777987) (lf 15503777987)) (node (lf 2007267) (lf 828755801064947750) (lf 2007267) (lf 2007267))) (node (node (lf 614411) (lf 1080949679992307723) (lf 614411) (lf 614411)) (node (lf 1351106279510409228) (lf 8412697176895033917484) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12396716473473078755344) (lf 16442572904) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 3260675) (lf 122058139615326) (lf 3260675) (lf 3260675))) (node (node (lf 792721505079361672) (lf 1117004865827602443) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 103915996995733) (lf 1116998268757737526) (lf 103915996995733) (lf 103915996995733)) (node (lf 69825498701855) (lf 882806691430170636) (lf 69825498701855) (lf 69825498701855)) (lf 3391789)) (node (node (lf 8043618172539877081226) (lf 119858847760436) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1144019871287689390) (lf 9371900858127027437632) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 135805189808295) (lf 7010483408616565243930) (lf 135805189808295) (lf 135805189808295)) (lf 3211609))) (node (node (node (lf 1138823) (lf 442379) (lf 1138823) (lf 1138823)) (node (lf 12013887651) (lf 918820090991263772) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 1103463281961631756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007269) (lf 7969885243834116915238) (lf 2007269) (lf 2007269))) (node (node (lf 95118293049477) (lf 1144008871808172043) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 918833285130797108) (lf 4228243495) (lf 4228243495)) (node (lf 12544308436063486623812) (lf 6493920523659648335884) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3195149) (lf 999903577860980798) (lf 3195149) (lf 3195149))) (node (node (lf 46731190509587) (lf 1144034161448697946) (lf 46731190509587) (lf 46731190509587)) (node (lf 136352328261812) (lf 1117012562409111606) (lf 136352328261812) (lf 136352328261812)) (node (lf 53332690018337) (lf 6272586620770541846548) (lf 53332690018337) (lf 53332690018337)) (lf 3359031)) (node (node (lf 103914654638221) (lf 16643981366) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557171361) (lf 9372062987713613070400) (lf 106115557171361) (lf 106115557171361)) (node (lf 15235375275) (lf 828753601639006240) (lf 15235375275) (lf 15235375275)) (lf 3375461))) (node (node (node (lf 4630618117) (lf 14630871130) (lf 4630618117) (lf 4630618117)) (node (lf 12416589991) (lf 8855419025868775440412) (lf 12416589991) (lf 12416589991)) (node (lf 44535388872717) (lf 87968782614560) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114783975) (lf 101166479114282) (lf 17114783975) (lf 17114783975))) (node (node (lf 1187979) (lf 1144013269854748683) (lf 1187979) (lf 1187979)) (node (lf 11216124835161333661712) (lf 9371864822732938641460) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6375923735) (lf 693631310845132812) (lf 6375923735) (lf 6375923735)) (lf 3162391)) (node (node (lf 954862087519248530) (lf 1144050654123114616) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953559227) (lf 7822284280641524072506) (lf 12953559227) (lf 12953559227)) (node (lf 6913024035) (lf 972878684514615316) (lf 6913024035) (lf 6913024035)) (lf 3506497)) (node (node (lf 6375596055) (lf 125357211287616) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 9150611997831264501844) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574823) (lf 999887084515360800) (lf 69826572574823) (lf 69826572574823)) (lf 3309935))) (node (node (node (lf 1122439) (lf 16644137080) (lf 1122439) (lf 1122439)) (node (lf 102816082665643) (lf 1080958476085542956) (lf 102816082665643) (lf 102816082665643)) (node (lf 6376005711) (lf 134704671424600) (lf 6376005711) (lf 6376005711)) (node (lf 1941693) (lf 972881985465417790) (lf 1941693) (lf 1941693))) (node (node (lf 1140957193) (lf 918836583665713163) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 9150620987438333214772) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224275530) (lf 6272640659568023879692) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211553)) (node (node (lf 85232590831888008332066826) (lf 11543167020) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356211743) (lf 8486529196882861523002) (lf 35738356211743) (lf 35738356211743)) (node (lf 13134604255219359170596) (lf 999900282413105174) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3457357)) (node (node (lf 53330676293663) (lf 126458065109076) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111747289283) (lf 9371981937213971415130) (lf 117111747289283) (lf 117111747289283)) (node (lf 1657386792259289136) (lf 93465468026916) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 3449251)))) (node (node (node (node (lf 155659) (lf 1105931) (lf 155659) (lf 155659)) (node (lf 1008911880453079184) (lf 136354877866086) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13356277897) (lf 9372063008604333998182) (lf 13356277897) (lf 13356277897)) (node (lf 2023635) (lf 891813892429758502) (lf 2023635) (lf 2023635))) (node (node (lf 1663115) (lf 94561624227851) (lf 1663115) (lf 1663115)) (node (lf 1062952877965025450) (lf 8855446056262632734764) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 745555) (lf 6494019600652427411464) (lf 745555) (lf 745555)) (node (lf 3449251) (lf 882809987549134910) (lf 3449251) (lf 3449251))) (node (node (lf 1812127763) (lf 1008922871206674443) (lf 1812127763) (lf 1812127763)) (node (lf 1098979476296319124) (lf 1035940071326974006) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 140202833862875) (lf 7231979437793722482700) (lf 140202833862875) (lf 140202833862875)) (lf 3522861)) (node (node (lf 15944730714125) (lf 131953475846196) (lf 15944730714125) (lf 15944730714125)) (node (lf 1144019321196232862) (lf 9150566950839874437184) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1108012517094375590) (lf 828753601236353050) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3440987))) (node (node (node (lf 1597579) (lf 12482723851) (lf 1597579) (lf 1597579)) (node (lf 55528894275619) (lf 1026906483658768412) (lf 55528894275619) (lf 55528894275619)) (node (lf 13893214411) (lf 1103475377126588436) (lf 13893214411) (lf 13893214411)) (node (lf 8523817079) (lf 999890384124100646) (lf 8523817079) (lf 8523817079))) (node (node (lf 6346382602072256233604) (lf 864790088797028363) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 1080962874132054068) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530389) (lf 7305577262904345001996) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326221) (lf 999906876798517316) (lf 3326221) (lf 3326221))) (node (node (lf 46732801122309) (lf 1117015862219309152) (lf 46732801122309) (lf 46732801122309)) (node (lf 1414164371814629402) (lf 1080987063388209206) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1585320401457315872) (lf 7305631310497920057364) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359035)) (node (node (lf 846764701413228684) (lf 116560715481146) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 869299194305118368) (lf 8855464088253328293964) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 129757540335786) (lf 8191147090228696973344) (lf 129757540335786) (lf 129757540335786)) (lf 3506533))) (node (node (node (lf 9463472261) (lf 15301927012) (lf 9463472261) (lf 9463472261)) (node (lf 101166882275464) (lf 9150611967044938924060) (lf 101166882275464) (lf 101166882275464)) (node (lf 1495239061920055308) (lf 16443179044) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1693419988264583272) (lf 855785096081817648) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695889) (lf 116557561364534) (lf 1695889) (lf 1695889)) (node (lf 16174686383) (lf 9150539922645040398388) (lf 16174686383) (lf 16174686383)) (node (lf 6510288981) (lf 828747003226963980) (lf 6510288981) (lf 6510288981)) (lf 3293463)) (node (node (lf 3691175955) (lf 102265050841116) (lf 3691175955) (lf 3691175955)) (node (lf 12953559221) (lf 8855301948771138011194) (lf 12953559221) (lf 12953559221)) (node (lf 15369789603) (lf 693636811356061718) (lf 15369789603) (lf 15369789603)) (lf 3195205)) (node (node (lf 12819112095) (lf 139650862661696) (lf 12819112095) (lf 12819112095)) (node (lf 14161633475) (lf 9372026969911710318676) (lf 14161633475) (lf 14161633475)) (node (lf 69826438291535) (lf 972865487824945184) (lf 69826438291535) (lf 69826438291535)) (lf 3457393))) (node (node (node (lf 1122313) (lf 810733698323546123) (lf 1122313) (lf 1122313)) (node (lf 11745452195) (lf 8486340038001930223660) (lf 11745452195) (lf 11745452195)) (node (lf 7449731147) (lf 104461457031230) (lf 7449731147) (lf 7449731147)) (node (lf 1720444884563640382) (lf 107764488208452) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214731785) (lf 1080966172666970123) (lf 2214731785) (lf 2214731785)) (node (lf 12550840499) (lf 1008908577555300406) (lf 12550840499) (lf 12550840499)) (node (lf 12765570287405265141786) (lf 7010528436916257636364) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3178789)) (node (node (lf 102815008792731) (lf 116559775957036) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823216705591) (lf 8855473085556978401338) (lf 69823216705591) (lf 69823216705591)) (node (lf 134155788370116) (lf 8191210135125922136086) (lf 134155788370116) (lf 134155788370116)) (lf 3244369)) (node (node (lf 53330676293649) (lf 123159932829786) (lf 53330676293649) (lf 53330676293649)) (node (lf 13758931077) (lf 8486529217773582450784) (lf 13758931077) (lf 13758931077)) (node (lf 1974448) (lf 882802288551657508) (lf 1974448) (lf 1974448)) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 10469212171) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 139654620758136) (lf 2885984291) (lf 2885984291)) (node (lf 118760544960648) (lf 134702523547656) (lf 118760544960648) (lf 118760544960648)) (node (lf 1728691) (lf 999900283486847014) (lf 1728691) (lf 1728691))) (node (node (lf 42334217805837) (lf 954857684640038923) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 8855473077860397006892) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 891787498379329544) (lf 14295916691) (lf 14295916691)) (node (lf 3383707) (lf 891817187206545470) (lf 3383707) (lf 3383707))) (node (node (lf 12013707411) (lf 1117009265149542484) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 1008922871206674486) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202699612319) (lf 891789697402585100) (lf 140202699612319) (lf 140202699612319)) (lf 3309873)) (node (node (lf 1279039888305586188) (lf 12885426230) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926223028256) (lf 8855464081656258527296) (lf 175926223028256) (lf 175926223028256)) (node (lf 66527500755045) (lf 7969849208440028119066) (lf 66527500755045) (lf 66527500755045)) (lf 3162463))) (node (node (node (lf 7158066364012550996100) (lf 12886040640) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 9371783744745506291740) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893198019) (lf 134700107415572) (lf 13893198019) (lf 13893198019)) (node (lf 8523800679) (lf 7453277332776530870314) (lf 8523800679) (lf 8523800679))) (node (node (lf 7527046286980775231620) (lf 1008905279020367883) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 8855274923874838855732) (lf 12819226791) (lf 12819226791)) (node (lf 1098997070630109332) (lf 8191020978444014092300) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3260687) (lf 999907975907491910) (lf 3260687) (lf 3260687))) (node (node (lf 117108525670547) (lf 1117018059967332363) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916399583387) (lf 1117018059967332406) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101313240) (lf 792714901499183124) (lf 15101313240) (lf 15101313240)) (lf 3506491)) (node (node (lf 2214846491) (lf 126456320278586) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 9150666036628746534988) (lf 4765294659) (lf 4765294659)) (node (lf 1941709) (lf 999900283084193824) (lf 1941709) (lf 1941709)) (lf 3457383))) (node (node (node (lf 13221601413) (lf 15435874315) (lf 13221601413) (lf 13221601413)) (node (lf 101166882275464) (lf 9372026939125384740892) (lf 101166882275464) (lf 101166882275464)) (node (lf 129756131049668) (lf 134702523793446) (lf 129756131049668) (lf 129756131049668)) (node (lf 136905708437720) (lf 7969849220534656024624) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1302663) (lf 125351036895243) (lf 1302663) (lf 1302663)) (node (lf 106114751766673) (lf 8855419039062914973748) (lf 106114751766673) (lf 106114751766673)) (node (lf 1549304248956297300) (lf 6272613637970259607564) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3277083)) (node (node (lf 86871553228934) (lf 119857237147676) (lf 86871553228934) (lf 86871553228934)) (node (lf 12685058205) (lf 9150503897146556252218) (lf 12685058205) (lf 12685058205)) (node (lf 1859779) (lf 720658411133599766) (lf 1859779) (lf 1859779)) (lf 3162439)) (node (node (lf 14966579355) (lf 125358016593996) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 8855446081551400173658) (lf 55531042086981) (lf 55531042086981)) (node (lf 110621361578709332299202606) (lf 792726996127137828) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3391859))) (node (node (node (lf 145136138895364) (lf 864776894657298443) (lf 145136138895364) (lf 145136138895364)) (node (lf 1417261) (lf 8486367059599694495788) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 134703462858822) (lf 14966972619) (lf 14966972619)) (node (lf 17114775742) (lf 118759604551760) (lf 17114775742) (lf 17114775742))) (node (node (lf 5436088337) (lf 954868679756480523) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 1116994970222805046) (lf 12550824083) (lf 12550824083)) (node (lf 122060489244874) (lf 8191120057635816423436) (lf 122060489244874) (lf 122060489244874)) (lf 3260711)) (node (node (lf 120409073885339) (lf 131952938975276) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405487) (lf 9372026955618059157562) (lf 106115691405487) (lf 106115691405487)) (node (lf 61029942616135) (lf 891795196973989910) (lf 61029942616135) (lf 61029942616135)) (lf 3391829)) (node (node (lf 10625756967207516225552) (lf 136354072559706) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377247941) (lf 9371981940512506298464) (lf 125908377247941) (lf 125908377247941)) (node (lf 974947) (lf 96764002959396) (lf 974947) (lf 974947)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 11543863340) (lf 1138821) (lf 1138821)) (node (lf 6644097059) (lf 8412526031313100505116) (lf 6644097059) (lf 6644097059)) (node (lf 14497120392) (lf 134699301863432) (lf 14497120392) (lf 14497120392)) (node (lf 958565) (lf 7969849215037097885734) (lf 958565) (lf 958565))) (node (node (lf 95117487743109) (lf 1080958476085460999) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449485359) (lf 9372026947921477763116) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 5903624713299868942348) (lf 1744981) (lf 1744981)) (node (lf 3260681) (lf 104460584615998) (lf 3260681) (lf 3260681))) (node (node (lf 12013756563) (lf 1008926172627337306) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503480342) (lf 1117009263874179126) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1144037465621381278) (lf 7305586274501646270484) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3424565)) (node (node (lf 86322065875085) (lf 15033172022) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389105) (lf 9150620994035402981440) (lf 106115691389105) (lf 106115691389105)) (node (lf 1621361844068098150) (lf 909811794506760218) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3408225))) (node (node (node (lf 2483101701) (lf 14227767307) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 8855355975473992138780) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 1103492969715548186) (lf 1679437) (lf 1679437)) (node (lf 7986798647) (lf 792726999885283370) (lf 7986798647) (lf 7986798647))) (node (node (lf 647179) (lf 1080962874132037643) (lf 647179) (lf 647179)) (node (lf 62126769446929) (lf 8486367063997741006900) (lf 62126769446929) (lf 62126769446929)) (node (lf 7986733145) (lf 675616912335618060) (lf 7986733145) (lf 7986733145)) (node (lf 3195157) (lf 118754638626904) (lf 3195157) (lf 3195157))) (node (node (lf 117110136348821) (lf 1117019160754192486) (lf 117110136348821) (lf 117110136348821)) (node (lf 855787295844221082) (lf 1144040757645852726) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101264032) (lf 765693305882492948) (lf 15101264032) (lf 15101264032)) (lf 3375425)) (node (node (lf 2080595991) (lf 112163071557696) (lf 2080595991) (lf 2080595991)) (node (lf 6644392003) (lf 8412724220483030745172) (lf 6644392003) (lf 6644392003)) (node (lf 16175177901) (lf 855771897110446112) (lf 16175177901) (lf 16175177901)) (lf 3342697))) (node (node (node (lf 73735) (lf 16107266160) (lf 73735) (lf 73735)) (node (lf 32438613270563) (lf 864785690750533676) (lf 32438613270563) (lf 32438613270563)) (node (lf 129756131000460) (lf 134701986218032) (lf 129756131000460) (lf 129756131000460)) (node (lf 136905573990584) (lf 8191327243009885143088) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1695903) (lf 136347495350283) (lf 1695903) (lf 1695903)) (node (lf 16174686353) (lf 8486529193584326639668) (lf 16174686353) (lf 16174686353)) (node (lf 16711950553) (lf 855760899175383052) (lf 16711950553) (lf 16711950553)) (lf 3473693)) (node (node (lf 50031738724379) (lf 131951865233436) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 9150539925943575281722) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731139264549) (lf 7305658333195195957270) (lf 57731139264549) (lf 57731139264549)) (lf 3162443)) (node (node (lf 8191210140627843104918) (lf 139651667968076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953940565910645915652) (lf 9150612001129799385178) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129856716849) (lf 909820588183601188) (lf 62129856716849) (lf 62129856716849)) (lf 3252619))) (node (node (node (lf 1138699) (lf 981870486713761803) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 9150503889449974857772) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 7852638288) (lf 62128917192781) (lf 62128917192781)) (node (lf 3162371) (lf 999917876880851032) (lf 3162371) (lf 3162371))) (node (node (lf 11879456909) (lf 1080969471201902603) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461703188) (lf 1008911876090232886) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1826911) (lf 7010555458514021908492) (lf 1826911) (lf 1826911)) (lf 3195179)) (node (node (lf 6862900449933387776138) (lf 102266661453876) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200686117023) (lf 8412670166292385923136) (lf 140200686117023) (lf 140200686117023)) (node (lf 61029808136231) (lf 972859990266806294) (lf 61029808136231) (lf 61029808136231)) (lf 3539285)) (node (node (lf 106113677893777) (lf 131956428636256) (lf 106113677893777) (lf 106113677893777)) (node (lf 1630279) (lf 8855473108646722584676) (lf 1630279) (lf 1630279)) (node (lf 811059) (lf 999903577189629988) (lf 811059) (lf 811059)) (lf 3539325))))) (node (node (node (node (node (lf 286725) (lf 3473791) (lf 286725) (lf 286725)) (node (lf 1008894837821505680) (lf 136354743648356) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15503843527) (lf 9372063007504822370404) (lf 15503843527) (lf 15503843527)) (node (lf 2007251) (lf 828759099599880230) (lf 2007251) (lf 2007251))) (node (node (lf 1155211) (lf 1116978477548142603) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 8486484153190006341676) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 5460866824533992112136) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 12348932200) (lf 3318163) (lf 3318163))) (node (node (lf 1204243) (lf 1117004867103031372) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 954875276826345526) (lf 103916265447573) (lf 103916265447573)) (node (lf 8523604059) (lf 101164465651724) (lf 8523604059) (lf 8523604059)) (lf 3440941)) (node (node (lf 1286173) (lf 123157382692916) (lf 1286173) (lf 1286173)) (node (lf 1144019871287689374) (lf 8412697187890150195264) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 135255434215622) (lf 765696601867190298) (lf 135255434215622) (lf 135255434215622)) (lf 3227993))) (node (node (node (lf 1204359) (lf 1138742) (lf 1204359) (lf 1204359)) (node (lf 15235113123) (lf 954848888547098652) (lf 15235113123) (lf 15235113123)) (node (lf 12175202411205714526218) (lf 1103466580496564236) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2007253) (lf 8191246172719034187814) (lf 2007253) (lf 2007253))) (node (node (lf 112710479093893) (lf 98959670804491) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 1008905279020384308) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486623764) (lf 828743704692031500) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3244301) (lf 999903578263633982) (lf 3244301) (lf 3244301))) (node (node (lf 46732801122323) (lf 1026943867054456843) (lf 46732801122323) (lf 46732801122323)) (node (lf 1531963) (lf 1144034160575987766) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 7010456383720266088468) (lf 53332689952801) (lf 53332689952801)) (lf 3408183)) (node (node (lf 103914386137229) (lf 17046683702) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557105825) (lf 8265096220299510841420) (lf 106115557105825) (lf 106115557105825)) (node (lf 15839543498) (lf 8191102054232423186464) (lf 15839543498) (lf 15839543498)) (lf 3391845))) (node (node (node (lf 2483200005) (lf 15033491552) (lf 2483200005) (lf 2483200005)) (node (lf 11879637129) (lf 8855446047466539712540) (lf 11879637129) (lf 11879637129)) (node (lf 1495239061920104516) (lf 999887086058979360) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 139654621749478) (lf 7969849217236121141290) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1187975) (lf 102258474139659) (lf 1187975) (lf 1187975)) (node (lf 11879702701) (lf 8412670159695316156468) (lf 11879702701) (lf 11879702701)) (node (lf 12618104422856315781190) (lf 6125012663782550487052) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 3211543)) (node (node (lf 954862087049461892) (lf 94568469331996) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685107381) (lf 8265006138411358617658) (lf 12685107381) (lf 12685107381)) (node (lf 15504023779) (lf 999900282278887444) (lf 15504023779) (lf 15504023779)) (lf 3522881)) (node (node (lf 6375858207) (lf 126456722931776) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 8855473099850629562452) (lf 13624729795) (lf 13624729795)) (node (lf 62129856897071) (lf 87967910199328) (lf 62129856897071) (lf 62129856897071)) (lf 3342703))) (node (node (node (lf 1237127) (lf 17046757502) (lf 1237127) (lf 1237127)) (node (lf 11745468587) (lf 1116987273641377836) (lf 11745468587) (lf 11745468587)) (node (lf 7449747535) (lf 134705074077790) (lf 7449747535) (lf 7449747535)) (node (lf 16376496316) (lf 999903583229689918) (lf 16376496316) (lf 16376496316))) (node (node (lf 2214731789) (lf 954865381221548043) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 9150666023434607001652) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224275482) (lf 828753600296828940) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244321)) (node (node (lf 85232590957989897477251082) (lf 102266124582956) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823350956087) (lf 8855464078357723643962) (lf 69823350956087) (lf 69823350956087)) (node (lf 13134604253569890156580) (lf 101165136986134) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3490125)) (node (node (lf 35736342732817) (lf 131955623329876) (lf 35736342732817) (lf 35736342732817)) (node (lf 125907840311491) (lf 9150666044325327929434) (lf 125907840311491) (lf 125907840311491)) (node (lf 1974508) (lf 93465870680100) (lf 1974508) (lf 1974508)) (lf 3473785)))) (node (node (node (node (lf 286731) (lf 9328574471) (lf 286731) (lf 286731)) (node (lf 1008911880453062800) (lf 139653412798566) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14564253833) (lf 9372063014101892137072) (lf 14564253833) (lf 14564253833)) (node (lf 2023603) (lf 909828290939273254) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 837764092583575563) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 8486529189186280128556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 679955) (lf 999900281473581064) (lf 679955) (lf 679955)) (node (lf 3482023) (lf 7969885257028256448574) (lf 3482023) (lf 3482023))) (node (node (lf 3422740499) (lf 1008922874092453972) (lf 3422740499) (lf 3422740499)) (node (lf 1098981675319574676) (lf 1080976068271767606) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 140202833862863) (lf 7969849200743446724620) (lf 140202833862863) (lf 140202833862863)) (lf 3178801)) (node (node (lf 18143888187405) (lf 136351522422836) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 8855446067257749012544) (lf 1581121) (lf 1581121)) (node (lf 135255433986214) (lf 6494019610548032061466) (lf 135255433986214) (lf 135255433986214)) (lf 3473755))) (node (node (node (lf 1335443) (lf 12483387450) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 1080949679992520732) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 1103478675661520916) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121147495) (lf 828759099868315690) (lf 8121147495) (lf 8121147495))) (node (node (lf 7526974222789667537028) (lf 918833285130780683) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 1144013269854765108) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 7453151215494289850380) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162383) (lf 909835981749305414) (lf 3162383) (lf 3162383))) (node (node (lf 10182836931262867980292) (lf 1144037459110920203) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1414164371814563866) (lf 1144037459110920246) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1585320401457250336) (lf 7969714097152671875092) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391803)) (node (node (lf 846763051944411276) (lf 119859250413626) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 869299194305052832) (lf 9150611993433217990732) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15168258218) (lf 792721502327144480) (lf 15168258218) (lf 15168258218)) (lf 3539301))) (node (node (node (lf 10000343173) (lf 15301640203) (lf 10000343173) (lf 10000343173)) (node (lf 12349472934) (lf 9371972895929856196636) (lf 12349472934) (lf 12349472934)) (node (lf 112713566560397) (lf 16442523684) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988264583256) (lf 101166881570864) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1302667) (lf 119852807667723) (lf 1302667) (lf 1302667)) (node (lf 12953460909) (lf 9371900851529957670964) (lf 12953460909) (lf 12953460909)) (node (lf 8120901717) (lf 7010456379322219577356) (lf 8120901717) (lf 8120901717)) (lf 3162395)) (node (node (lf 3691241495) (lf 105563585773596) (lf 3691241495) (lf 3691241495)) (node (lf 12953559213) (lf 9150449853951027707962) (lf 12953559213) (lf 12953559213)) (node (lf 1892579) (lf 6493974572352735019030) (lf 1892579) (lf 1892579)) (lf 3227973)) (node (node (lf 14966595743) (lf 116561923440716) (lf 14966595743) (lf 14966595743)) (node (lf 15235375299) (lf 9372062998708729348180) (lf 15235375299) (lf 15235375299)) (node (lf 69826438291503) (lf 999887085186564128) (lf 69826438291503) (lf 69826438291503)) (lf 3482023))) (node (node (node (lf 1188959098322862084) (lf 810733704162213916) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12550791339) (lf 9150422824656682041388) (lf 12550791339) (lf 12550791339)) (node (lf 7449731143) (lf 134703328591940) (lf 7449731143) (lf 7449731143)) (node (lf 1720444884563509310) (lf 999907981276201030) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 3288473609) (lf 1116994970222805003) (lf 3288473609) (lf 3288473609)) (node (lf 12148170915) (lf 1026922976333217846) (lf 12148170915) (lf 12148170915)) (node (lf 122610245066955) (lf 7453250294686092181516) (lf 122610245066955) (lf 122610245066955)) (lf 3162407)) (node (node (lf 120407194837147) (lf 119858310889516) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216705567) (lf 9150620990736868098106) (lf 69823216705567) (lf 69823216705567)) (node (lf 1099008066820260036) (lf 855766399552307222) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3260753)) (node (node (lf 10625612834976808796176) (lf 125358956118106) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15369674949) (lf 8855464099248444571744) (lf 15369674949) (lf 15369674949)) (node (lf 16175169712) (lf 96762392346660) (lf 16175169712) (lf 16175169712)) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 10470121500) (lf 548899) (lf 548899)) (node (lf 6644080675) (lf 8412490002516081475612) (lf 6644080675) (lf 6644080675)) (node (lf 13289160840) (lf 1103489669972656136) (lf 13289160840) (lf 13289160840)) (node (lf 1108019663920054450) (lf 101166210678822) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 80999653353768227677749252) (lf 1008900880973791243) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 9150620983040286703660) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 999873890375827464) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 7969903271426765963326) (lf 3178761) (lf 3178761))) (node (node (lf 14161191059) (lf 1144030862041055243) (lf 14161191059) (lf 14161191059)) (node (lf 11437260579116744491030) (lf 1026937269984591926) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1144037465621479630) (lf 999876089399083020) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3326257)) (node (node (lf 88521223397525) (lf 13690830902) (lf 88521223397525) (lf 88521223397525)) (node (lf 1441187619047604256) (lf 9150611986836148224064) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 66528037642343) (lf 8191210137324945391642) (lf 66528037642343) (lf 66528037642343)) (lf 3244383))) (node (node (node (lf 1089541) (lf 13690830855) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 8855301932278463594524) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698537163) (lf 134702523662358) (lf 14698537163) (lf 14698537163)) (node (lf 1040503) (lf 792726998274670634) (lf 1040503) (lf 1040503))) (node (node (lf 253969) (lf 1008905281906409524) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 9371783757939645825076) (lf 1450033) (lf 1450033)) (node (lf 1098995421161226388) (lf 666609717644263436) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293455) (lf 999907976310145094) (lf 3293455) (lf 3293455))) (node (node (lf 117110136283283) (lf 1117018061242564708) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911276699) (lf 1144039658134208566) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709958062240) (lf 828753600833699860) (lf 123709958062240) (lf 123709958062240)) (lf 3522875)) (node (node (lf 2214846487) (lf 131953878499386) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 9372062994310682837068) (lf 5033730115) (lf 5033730115)) (node (lf 1941677) (lf 855771895499833376) (lf 1941677) (lf 1941677)) (lf 3178857))) (node (node (node (lf 13221666949) (lf 15436177510) (lf 13221666949) (lf 13221666949)) (node (lf 12349472904) (lf 8412526040109193527340) (lf 12349472904) (lf 12349472904)) (node (lf 112713499443340) (lf 1103490771497566246) (lf 112713499443340) (lf 112713499443340)) (node (lf 136905708437688) (lf 855780693203468336) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1433735) (lf 126453166161974) (lf 1433735) (lf 1433735)) (node (lf 132504104607917) (lf 9150566944242804670516) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101272277) (lf 7010483400919983849484) (lf 15101272277) (lf 15101272277)) (lf 3326235)) (node (node (lf 10134634630) (lf 123155772080156) (lf 10134634630) (lf 10134634630)) (node (lf 12684992669) (lf 9371864826031473524794) (lf 12684992669) (lf 12684992669)) (node (lf 1859747) (lf 765694402843934742) (lf 1859747) (lf 1859747)) (lf 3211591)) (node (node (lf 12819095703) (lf 126457528238156) (lf 12819095703) (lf 12819095703)) (node (lf 46734412128261) (lf 9150593986731289870426) (lf 46734412128261) (lf 46734412128261)) (node (lf 1974385) (lf 101166478606372) (lf 1974385) (lf 1974385)) (lf 3424627))) (node (node (node (lf 145136608681990) (lf 918820090991050763) (lf 145136608681990) (lf 145136608681990)) (node (lf 26941055131685) (lf 8855301941074556616748) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 111058526797898) (lf 14966972615) (lf 14966972615)) (node (lf 140204243140798) (lf 122058139484240) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 5436219409) (lf 981890277923356683) (lf 5436219409) (lf 5436219409)) (node (lf 837768498751226002) (lf 918839882200645686) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122060489244826) (lf 765688909446594572) (lf 122060489244826) (lf 122060489244826)) (lf 3309863)) (node (node (lf 102815008776339) (lf 136350985551916) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691405471) (lf 9372062984415078187066) (lf 106115691405471) (lf 106115691405471)) (node (lf 61029942616103) (lf 909809593470238742) (lf 61029942616103) (lf 61029942616103)) (lf 3424597)) (node (node (lf 106113677910173) (lf 139652607492186) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111747289221) (lf 9150666047623862812768) (lf 117111747289221) (lf 117111747289221)) (node (lf 974931) (lf 111063023042596) (lf 974931) (lf 974931)) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 12080701492) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 8855247889082935050268) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 1103500665089097736) (lf 1663051) (lf 1663051)) (node (lf 958549) (lf 8191210143922015158310) (lf 958549) (lf 958549))) (node (node (lf 95118293082253) (lf 1080958476085461003) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 9372062976718496792620) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369429) (lf 666609713080860684) (lf 48933972369429) (lf 48933972369429)) (node (lf 3293449) (lf 8191327250706466537534) (lf 3293449) (lf 3293449))) (node (node (lf 14161240211) (lf 1026940568519524359) (lf 14161240211) (lf 14161240211)) (node (lf 12953526453) (lf 1144030862041055286) (lf 12953526453) (lf 12953526453)) (node (lf 1144036915530023070) (lf 675621313334919188) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3473717)) (node (node (lf 103914386186381) (lf 15301640246) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691389089) (lf 9371981922920320254016) (lf 106115691389089) (lf 106115691389089)) (node (lf 1621361844068098148) (lf 999883785980477466) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3440993))) (node (node (node (lf 4630585349) (lf 14228217940) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 9371864809538799108124) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921925) (lf 84670247731226) (lf 44535388921925) (lf 44535388921925)) (node (lf 974903) (lf 792727000287936554) (lf 974903) (lf 974903))) (node (node (lf 385055) (lf 1116991672695062580) (lf 385055) (lf 385055)) (node (lf 11215908654132681342992) (lf 8855301945472603127860) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376071191) (lf 6272568601973985820684) (lf 6376071191) (lf 6376071191)) (node (lf 3227925) (lf 122053173510238) (lf 3227925) (lf 3227925))) (node (node (lf 117110136283269) (lf 1117024657037197323) (lf 117110136283269) (lf 117110136283269)) (node (lf 855787295844155546) (lf 1117024657037197366) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1859683) (lf 765693307895758868) (lf 1859683) (lf 1859683)) (lf 3408193)) (node (node (lf 4228112411) (lf 116561118134336) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 8855446078252865290324) (lf 13356277955) (lf 13356277955)) (node (lf 15906676941) (lf 8191246169420499304480) (lf 15906676941) (lf 15906676941)) (lf 3162479))) (node (node (node (lf 188423) (lf 16643981319) (lf 188423) (lf 188423)) (node (lf 90067113590792198824411146) (lf 918828887084285996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 134701986414640) (lf 1695823) (lf 1695823)) (node (lf 3113076) (lf 972874283515314224) (lf 3113076) (lf 3113076))) (node (node (lf 1695919) (lf 139646432886795) (lf 1695919) (lf 1695919)) (node (lf 132504104607889) (lf 8855464075059188760628) (lf 132504104607889) (lf 132504104607889)) (node (lf 136354476007636) (lf 972854491231846412) (lf 136354476007636) (lf 136354476007636)) (lf 3490077)) (node (node (lf 50031738740763) (lf 136349911810076) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244527) (lf 9371900854828492554298) (lf 35738356244527) (lf 35738356244527)) (node (lf 55531981545509) (lf 6494019608349008805910) (lf 55531981545509) (lf 55531981545509)) (lf 3195211)) (node (node (lf 1318945) (lf 119860995244116) (lf 1318945) (lf 1318945)) (node (lf 11953940565911115702276) (lf 9371972930014716657754) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 62129454063665) (lf 93463857414180) (lf 62129454063665) (lf 62129454063665)) (lf 3375481))) (node (node (node (lf 106507) (lf 1008892084880637963) (lf 106507) (lf 106507)) (node (lf 1351106279510458404) (lf 8412670155297269645356) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12396644407632502292496) (lf 16442572880) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3187075) (lf 118759604682840) (lf 3187075) (lf 3187075))) (node (node (lf 10805715081) (lf 954875280517398604) (lf 10805715081) (lf 10805715081)) (node (lf 11363716796102272647188) (lf 1026926274868150326) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510338139) (lf 7969786150348663422988) (lf 6510338139) (lf 6510338139)) (lf 3244331)) (node (node (lf 8043492070650799079562) (lf 105565196386356) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200551866543) (lf 8486457142587358347328) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798918) (lf 720660605190799386) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359063)) (node (node (lf 123705863938193) (lf 136354475212896) (lf 123705863938193) (lf 123705863938193)) (node (lf 6912794691) (lf 9150621013826612281444) (lf 6912794691) (lf 6912794691)) (node (lf 679987) (lf 104460584468516) (lf 679987) (lf 679987)) (lf 3359103))))) (node (node (node (node (node (lf 548869) (lf 3506559) (lf 548869) (lf 548869)) (node (lf 1008911880453079196) (lf 139653278580836) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1035941177349128326) (lf 9150666050922397696102) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007219) (lf 855785095410728998) (lf 2007219) (lf 2007219))) (node (node (lf 1269899) (lf 1116978478823964700) (lf 1269899) (lf 1269899)) (node (lf 103915460059277) (lf 8855419034664868462636) (lf 103915460059277) (lf 103915460059277)) (node (lf 696403) (lf 6272523563778688778248) (lf 696403) (lf 696403)) (node (lf 3326211) (lf 7969876249829001691198) (lf 3326211) (lf 3326211))) (node (node (lf 1543675923) (lf 981901273039798283) (lf 1543675923) (lf 1543675923)) (node (lf 1098981675520925874) (lf 981896874993221686) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 105785658228184424664121374) (lf 972878683977744396) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3457325)) (node (node (lf 18143888236565) (lf 125356405981236) (lf 18143888236565) (lf 18143888236565)) (node (lf 9371810785588751483038) (lf 8486484164185122619456) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 135255434215590) (lf 792718200034066458) (lf 135255434215590) (lf 135255434215590)) (lf 3359067))) (node (node (node (lf 1204363) (lf 12482723847) (lf 1204363) (lf 1204363)) (node (lf 1017911383730471075) (lf 981870486713974812) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 12175256455500754599946) (lf 720652914045222924) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007221) (lf 972868785957175334) (lf 2007221) (lf 2007221))) (node (node (lf 112711552835717) (lf 98965375074356) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600047) (lf 1026919677798301748) (lf 7449600047) (lf 7449600047)) (node (lf 12544308434414017740820) (lf 7010429357724455305228) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3260685) (lf 104460987465790) (lf 3260685) (lf 3260685))) (node (node (lf 46731190509573) (lf 1026943869671735392) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638576050203) (lf 1026943867054456886) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287299617) (lf 6272613642368306118676) (lf 53332287299617) (lf 53332287299617)) (lf 3424567)) (node (node (lf 720662262378037388) (lf 105565599039546) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115288670369) (lf 8855392030659290234956) (lf 106115288670369) (lf 106115288670369)) (node (lf 15839543466) (lf 7305703374689027883040) (lf 15839543466) (lf 15839543466)) (lf 3424613))) (node (node (node (lf 4630683653) (lf 15033171979) (lf 4630683653) (lf 4630683653)) (node (lf 12416508041) (lf 8486529180390187106332) (lf 12416508041) (lf 12416508041)) (node (lf 1495239061920104460) (lf 87968782811168) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2039929) (lf 855777394668585002) (lf 2039929) (lf 2039929))) (node (node (lf 1302673) (lf 105557411676171) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 8486457135990288580660) (lf 106114751783085) (lf 106114751783085)) (node (lf 12618104422856315781142) (lf 6272586616372495335436) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 3227927)) (node (node (lf 7822230220957683957892) (lf 98966515908636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685107373) (lf 8412580091001303466042) (lf 12685107373) (lf 12685107373)) (node (lf 1876195) (lf 5903651740395191353366) (lf 1876195) (lf 1876195)) (lf 3547567)) (node (node (lf 10805829787) (lf 131954281152576) (lf 10805829787) (lf 10805829787)) (node (lf 14161600707) (lf 9150621005030519259220) (lf 14161600707) (lf 14161600707)) (node (lf 69826572574799) (lf 87968312852512) (lf 69826572574799) (lf 69826572574799)) (lf 3408241))) (node (node (node (lf 1368199) (lf 17046683659) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 1144008871808253996) (lf 11611234467) (lf 11611234467)) (node (lf 5302214727) (lf 16443179112) (lf 5302214727) (lf 5302214727)) (node (lf 2089087) (lf 104465953521726) (lf 2089087) (lf 2089087))) (node (node (lf 3288473613) (lf 1026922976333217803) (lf 3288473613) (lf 3288473613)) (node (lf 3557187619) (lf 9372026952319524274228) (lf 3557187619) (lf 3557187619)) (node (lf 1558297154224209946) (lf 6494019602851450667020) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3277089)) (node (node (lf 85232590957988797898440714) (lf 105564659515436) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 69823350956063) (lf 9150611983537613340730) (lf 69823350956063) (lf 69823350956063)) (node (lf 13134604255219358924836) (lf 7305766419586253045782) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3178833)) (node (node (lf 53328528777233) (lf 136353669906516) (lf 53328528777233) (lf 53328528777233)) (node (lf 14295867589) (lf 9372026973210245202010) (lf 14295867589) (lf 14295867589)) (node (lf 16175169712) (lf 101166881308708) (lf 16175169712) (lf 16175169712)) (lf 3506553)))) (node (node (node (node (lf 548875) (lf 136348770959367) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 136355548954736) (lf 1335331) (lf 1335331)) (node (lf 14564237449) (lf 134699301502984) (lf 14564237449) (lf 14564237449)) (node (lf 1859795) (lf 101166210482214) (lf 1859795) (lf 1859795))) (node (node (lf 42334217707533) (lf 864785690750451723) (lf 42334217707533) (lf 42334217707533)) (node (lf 1062952877763674252) (lf 9150611975841031946284) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14698586323) (lf 7305766411889671651336) (lf 14698586323) (lf 14698586323)) (node (lf 3514795) (lf 8191246185913173721150) (lf 3514795) (lf 3514795))) (node (node (lf 10134659219) (lf 1026937269984591883) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675520925844) (lf 1117004865827602486) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 140202833862815) (lf 8191210129628363997196) (lf 140202833862815) (lf 140202833862815)) (lf 3211569)) (node (node (lf 1279039888305635340) (lf 139650057355316) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356162593) (lf 9371954901322555981888) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108012517094375590) (lf 828755800259641370) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3490139))) (node (node (node (lf 1597587) (lf 12886007872) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 1144000075715231772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13758980291) (lf 134702523645972) (lf 13758980291) (lf 13758980291)) (node (lf 991351) (lf 7010555475006696325162) (lf 991351) (lf 991351))) (node (node (lf 7527046280383705464964) (lf 954862082686615563) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 7084387492795500675124) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 666609716033650700) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211535) (lf 972886378143219782) (lf 3211535) (lf 3211535))) (node (node (lf 10182981046450943836164) (lf 1144037459983581280) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1414162721943142426) (lf 1035953265466703926) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1585320401054597152) (lf 720657311219318804) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3440955)) (node (node (lf 846764701413179532) (lf 123157785346106) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 869299194036617376) (lf 8855473095452583051340) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1974509) (lf 792721502729797664) (lf 1974509) (lf 1974509)) (lf 3408231))) (node (node (node (lf 13221568645) (lf 15301959780) (lf 13221568645) (lf 13221568645)) (node (lf 11812520072) (lf 8855473069064303984668) (lf 11812520072) (lf 11812520072)) (node (lf 130305886871693) (lf 16442572836) (lf 130305886871693) (lf 130305886871693)) (node (lf 1693419988130267224) (lf 972878686393663536) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1433739) (lf 119856096297014) (lf 1433739) (lf 1433739)) (node (lf 11879686289) (lf 8412697181293080428596) (lf 11879686289) (lf 11879686289)) (node (lf 8120967257) (lf 7453178237092054122508) (lf 8120967257) (lf 8120967257)) (lf 3195163)) (node (node (lf 10256632915856606773254) (lf 112160655638556) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559197) (lf 8412634134196832010298) (lf 12953559197) (lf 12953559197)) (node (lf 15504007363) (lf 828750302432985110) (lf 15504007363) (lf 15504007363)) (lf 3260741)) (node (node (lf 10671579287) (lf 119860458373196) (lf 10671579287) (lf 10671579287)) (node (lf 8338874188302428700867) (lf 8412724223781565628506) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13503521126143398363182) (lf 87968313049120) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 3539313))) (node (node (node (lf 1188959098322862084) (lf 85771235541020) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12550758563) (lf 9371783753541599313964) (lf 12550758563) (lf 12550758563)) (node (lf 7449862223) (lf 108859503542342) (lf 7449862223) (lf 7449862223)) (node (lf 140204310257855) (lf 108864000032838) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 5435957257) (lf 1144016568389681163) (lf 5435957257) (lf 5435957257)) (node (lf 12148170899) (lf 1035930175722176566) (lf 12148170899) (lf 12148170899)) (node (lf 122610245066907) (lf 765688907835981836) (lf 122610245066907) (lf 122610245066907)) (lf 3211559)) (node (node (lf 102814874558611) (lf 123156845821996) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823216672815) (lf 9371981919621785370682) (lf 69823216672815) (lf 69823216672815)) (node (lf 134156258156740) (lf 891795194960723990) (lf 134156258156740) (lf 134156258156740)) (lf 3342673)) (node (node (lf 10625756950164884652048) (lf 126458467762266) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14295801989) (lf 9371972933313251541088) (lf 14295801989) (lf 14295801989)) (node (lf 958547) (lf 972874282441244708) (lf 958547) (lf 958547)) (lf 3375485)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543830572) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 8855211860285916020764) (lf 2886000675) (lf 2886000675)) (node (lf 118760544960648) (lf 1103490769484300296) (lf 118760544960648) (lf 118760544960648)) (node (lf 2007157) (lf 101166210727974) (lf 2007157) (lf 2007157))) (node (node (lf 81000833945388945089052676) (lf 1026915279751708683) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 9371981911925203976236) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 5534689831825006821388) (lf 14698569875) (lf 14698569875)) (node (lf 3211529) (lf 972881979022901310) (lf 3211529) (lf 3211529))) (node (node (lf 10403111059) (lf 1144030862913814612) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 1035944469373550646) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008928926708908190) (lf 5682272796012252938260) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375413)) (node (node (lf 88521223397517) (lf 14227767350) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926222913568) (lf 9371972915721065496640) (lf 175926222913568) (lf 175926222913568)) (node (lf 66528037642341) (lf 891797393983979546) (lf 66528037642341) (lf 66528037642341)) (lf 3318163))) (node (node (node (lf 872488965) (lf 13690830859) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 9150449837458353291292) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698504387) (lf 82471224475670) (lf 14698504387) (lf 14698504387)) (node (lf 8523800631) (lf 7969786166841337839658) (lf 8523800631) (lf 8523800631))) (node (node (lf 385041) (lf 1026919677798285323) (lf 385041) (lf 385041)) (node (lf 62126769446959) (lf 7822284277342989189172) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098997070629994644) (lf 666609718046916620) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3326223) (lf 118754235842640) (lf 3326223) (lf 3326223))) (node (node (lf 99516339626117) (lf 1144039658134208523) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015911211163) (lf 1080990361923141686) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101313184) (lf 6494019607249497178132) (lf 15101313184) (lf 15101313184)) (lf 3162431)) (node (node (lf 4228128799) (lf 136351925076026) (lf 4228128799) (lf 4228128799)) (node (lf 6644342851) (lf 8412697198885266473044) (lf 6644342851) (lf 6644342851)) (node (lf 16175177957) (lf 7969849211738563002400) (lf 16175177957) (lf 16175177957)) (lf 3228009))) (node (node (node (lf 882786900221427845) (lf 16107233392) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1400875) (lf 8486313016404165951532) (lf 1400875) (lf 1400875)) (node (lf 129756131049612) (lf 134701315325990) (lf 129756131049612) (lf 129756131049612)) (node (lf 1121531563521802424) (lf 8191246178216592326704) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1695879) (lf 131948911968263) (lf 1695879) (lf 1695879)) (node (lf 12953460881) (lf 8412724202890844700724) (lf 12953460881) (lf 12953460881)) (node (lf 136904298930389) (lf 765688905285795852) (lf 136904298930389) (lf 136904298930389)) (lf 3375389)) (node (node (lf 10604437638) (lf 125354795368476) (lf 10604437638) (lf 10604437638)) (node (lf 7084401006900703232156) (lf 8412670162993851039802) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1876069) (lf 792716001010810902) (lf 1876069) (lf 1876069)) (lf 3227975)) (node (node (lf 14966579351) (lf 131955086458956) (lf 14966579351) (lf 14966579351)) (node (lf 11953868503918561476612) (lf 8486529214475047567450) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129856913489) (lf 855777391849848868) (lf 62129856913489) (lf 62129856913489)) (lf 3506547))) (node (node (node (lf 1122437) (lf 954848888546885643) (lf 1122437) (lf 1122437)) (node (lf 26941055131661) (lf 9150449846254446313516) (lf 26941055131661) (lf 26941055131661)) (node (lf 122059683872966) (lf 122053643190352) (lf 122059683872966) (lf 122059683872966)) (node (lf 17114579134) (lf 12348883024) (lf 17114579134) (lf 17114579134))) (node (node (lf 9731940489) (lf 1008911876090232843) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 954868679756480566) (lf 1482805) (lf 1482805)) (node (lf 122060489179290) (lf 765688909849247756) (lf 122060489179290) (lf 122060489179290)) (lf 3326247)) (node (node (lf 120409073901723) (lf 139649520484396) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200686117051) (lf 9150503900445091135552) (lf 140200686117051) (lf 140200686117051)) (node (lf 57731273252903) (lf 999881586957221910) (lf 57731273252903) (lf 57731273252903)) (lf 3473749)) (node (node (lf 123705863954589) (lf 125359358771296) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907840311429) (lf 9372026976508780085344) (lf 125907840311429) (lf 125907840311429)) (node (lf 974899) (lf 12348882980) (lf 974899) (lf 974899)) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 12080734260) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 837755296490635292) (lf 12013854883) (lf 12013854883)) (node (lf 50033081294923) (lf 134699302060040) (lf 50033081294923) (lf 50033081294923)) (node (lf 958517) (lf 855775195645329446) (lf 958517) (lf 958517))) (node (node (lf 112710479126669) (lf 1116987273641295883) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 837768490630168628) (lf 4228243499) (lf 4228243499)) (node (lf 46734814781461) (lf 6124985642184786214924) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326217) (lf 972881980096708670) (lf 3326217) (lf 3326217))) (node (node (lf 7748434236364146507923) (lf 1117012562409111563) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622837) (lf 1026940568519524406) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 693635708891643924) (lf 1843297) (lf 1843297)) (lf 3506485)) (node (node (lf 88521223348365) (lf 15435874358) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691323553) (lf 9150666030031676768320) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906660555) (lf 972862188887408666) (lf 15906660555) (lf 15906660555)) (lf 3490145))) (node (node (node (lf 1409392645) (lf 14630838362) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 8855392004271011168284) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921869) (lf 134702523744288) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114800375) (lf 101166478917674) (lf 17114800375) (lf 17114800375))) (node (node (lf 647199) (lf 1116991671687872523) (lf 647199) (lf 647199)) (node (lf 11216124826914795126800) (lf 9371810779537410097204) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5973270551) (lf 6493929530858903093260) (lf 5973270551) (lf 5973270551)) (lf 3277077)) (node (node (lf 810733704834072708) (lf 1117024658312331376) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 846779546229620890) (lf 1144046255204073526) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6913040483) (lf 828759098391920660) (lf 6913040483) (lf 6913040483)) (lf 3440961)) (node (node (lf 6375596059) (lf 119859653066816) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 8486529211176512684116) (lf 13624713411) (lf 13624713411)) (node (lf 15906676909) (lf 891800694129475616) (lf 15906676909) (lf 15906676909)) (lf 3244399))) (node (node (node (lf 319495) (lf 16644104312) (lf 319495) (lf 319495)) (node (lf 10994466657705893576714) (lf 1008900880973873196) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465227) (lf 134701986463792) (lf 5436465227) (lf 5436465227)) (node (lf 2007277) (lf 972874283917967408) (lf 2007277) (lf 2007277))) (node (node (lf 7600842271574581133446) (lf 139647305891894) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8855301943827497320592) (lf 9371972909123995729972) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1794139) (lf 999876089398722572) (lf 1794139) (lf 1794139)) (lf 3522845)) (node (node (lf 50031738707987) (lf 139648446742556) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823350956091) (lf 9150566947541339553850) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731139018789) (lf 7305703369191469744150) (lf 57731139018789) (lf 57731139018789)) (lf 3244363)) (node (node (lf 35736342749213) (lf 123159530176596) (lf 35736342749213) (lf 35736342749213)) (node (lf 14295802051) (lf 8855473103149164445786) (lf 14295802051) (lf 14295802051)) (node (lf 1657386792662138960) (lf 972870983906312228) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3408249))) (node (node (node (lf 221195) (lf 1026906483658555403) (lf 221195) (lf 221195)) (node (lf 1351106279510458380) (lf 8855392013067104190508) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12396716465226540220432) (lf 134704670769240) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3195139) (lf 118759604731992) (lf 3195139) (lf 3195139))) (node (node (lf 11879456905) (lf 1008918476045942860) (lf 11879456905) (lf 11879456905)) (node (lf 1387172460461588500) (lf 1035933474257109046) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 8523620447) (lf 8191147079233580695564) (lf 8523620447) (lf 8523620447)) (lf 3309867)) (node (node (lf 8043618172539944263818) (lf 112162266251316) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140200551866527) (lf 8855392024062220468288) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798886) (lf 6125039693076896153626) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424599)) (node (node (lf 123708011454621) (lf 139653010145376) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736546106338197510) (lf 9371981942711529554020) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13651122103079349665842) (lf 122053173428260) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p28655 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b363f586cc9fe7041c0a74ff185ca3b8a0a8c1c902a13fbe0e480de8d6711d42c7423780be08da060c6b3018128c602f83131f05287e50f836514613fb616580de8d7f1f0435f4feb855a0e2a7f4c38f03d93f9e3a986949f833f040f94f839f0603023aec7ed0eb91ab604482a901bd01c602d80c10d5a1fac34a8071000a3d7a7f2c0670556037a37ac3130de93f8e3b3847e9fc303ec2f646b78d6e030253cc6990ed51a0602d868094d31ab40604a5b94d229e41b58a5a9ebf3d7c11b47d38fe61f4c2ff4fdb80b63f6a7efc6990e213f76075807580b601d27edc03b00d93f6602d8f7a80df016c01e806e9f0f0e3c1604f6d8a4a120237ac05b1f0e1e5c37a8235002200147b64f8780b61a743658f869f073e0c11c4f73830a07ba33fc01701823dcc33f46ff8f2e1bfa7ebc10f1fab01940eb81528e9b1f6c3a646af8d5e03027bac32701823dd40b04ef58182120477a86ac9fa700e402d80eb030e01bc35d812c9fa33e940f64fcf80b6038c04a806f1f9b1a643524fcb8216053a7e4c48b09fa13927e3c4fd17dd0976040825c9f7318647dc4fc586be0e427e1c8010e5b1fcc3964fc19f0a1b927dfc76f0e721aaa354c6ff0f2e1aa27dec7e10e7d3eee32587f18cba1f7c3f987f08d1f1a3c3bc4fb98c56192a7dbc8010f131fcc3c447e18fc61f8235ac6b501813ed63c087a1100d1dce3f987729f670b9417d473b87221cae39d872a9f630b9417cc61f05f13ebe31a84ff0cd93eb60e8838a9d973b2c32e4fab85d20dac1954f3f81f23cfa3fec7ff0ffa3bba35dc6bb0fda1a5a7d4c61905ca0cac39587ff0fba192a342c0f70d093e9e1ce80fd04051bee12f80c11ee61bea37cc7eb0df11bc63ed86f09f4b1b9434cc7db0d313e8e38682c09f431ffc3954f9f81b60e2a387c6fb0e1e0afa351c7ed0d453d6e7ad82be9dc717fc32e8ee30fa13e76349866c9eab18647aa4f9b9daa1e8a7ccc5631ec717fc7b187a29f1f3c2c2b146ef8102017c10b8f8f04be1bbc7cbc7ed0df53e0e7c186f08eaf07fc1d846ed80be3e3a342c085009602aa33ec04b009a06b2003c6ed0dea19f434286950eb2001a358c6b101811a0606086ad0d6219f434086950eae001e00380709f2b03041ff86b11f271f6c3ab4f918dea1e5c3ac4f8f842e08da7c6c1d51f1701940ab4f8982163e027c3c06d0006053a387c7ed0e1d3e067c080c09f0b1f6c3634f838fb61ac27c0c6b30d92053a389c6850e25001e00383fe9e7f02140cf8f3e8d871fac3614f7f80ba00ec7bec0eb1ef701b47acc0c11eb21a52369c7c10da53da67b486ec9ef306ec0a74f778fd61bb2367c7ed0d9d1d4e3f587529eeb1b3c7b9c7ed0d5d3dc637081ee82ff021c0bf4f6f821e05427b6c14f00da3dae3618f698fd61a527b3c6e31ecb1fb435d4f638ffe1f427b0c6850de93d7e37a80c10d0a1ad27aec2bd1eb703043868f598fd61ab279fc05101551f2e064838a8d1b1a343e54ed98d2619aa0c1c08703050e163158ed887070e1406c83828e5318941f384b08d231a4439442219e7e1caa10fc21f044218526b9cf4f0a5135c66b98d5b0aea35c27abc63f0cab188419086548ca7188426c86528d1f1a3c3f34f558d263bbe315866c8d131a243f88eee9e5f3cbc3954f538fbe1c663f987188d171f84345873f07213d4615a8390870f07641c38f4581ba146a296c65d0a5a3d143f846938ffa1a4c3f7c7ef0cb93d3e79d879a9e9b188432a473b8d261cea7a5c52b0f3e1a3c3a183929e9318dc3364f478e761c8e3ff87228eeb1dd434587f58fea19727a2c7f30f353d0e24584e49e831ff479fc7ff0e2d3c2617d871b8cba3c2438d4f3d87261cf479dc6890fe21972326c6190c991f563ea85fe9e731b6479bc7e30ee93cd631f86729e671e3c3d087329e631dc43c3c7ff0f0d3cbe3ff87dc9e5b18843294f2b83fe14ea794c68b0e4e0c62793c5ff0f161f8c3ea477d8ffe1df2792c7e30e353c8e3018ee89e430ac41384f1f8b7a0fcc2294f1d8c12180c26b86529e3716cc78cc43108a53bce324879d8a521f843f1879c975b18dc1b28316975711d47814ba9878a3bca5a9c627063a0d2c1834b5196a22d4c2c8859717612d4e5d98593175d2d465d68bab0b2a2ea25a7cb4f16a6165c5a84f17868e0cfa78ac0c70196145a39bc7eb0e6d3c4e1a686649e23032c06d82048d931f043644f0f868a0bac1834f0d81a2035c0194f0b8cba1e9c784c7e30fe93c1e07e81c904053c1608a84989e07073428b46598c821962780c0fd039208123c9c7eb0f253bfe0878140841b03140698208840f083406382068cb7136c32d4efd8c42196a77dc6210c7e195a1d2c3a51df3040416f4ef788fa1d4c77ac7eb0ecd3bce045847108711466313856e8a2b146406d85149de319741c887f10fe61cf2765c7f50d161c6c3f886890fbe3b2a777c6190cb93bb61aa86649dd71814774c34f0cc93b9e2718ee58cba1e1c771c7ff0fdd3b8610e82709dbf186432585631dbb1f7c3d2c7f30f4909f613e865d0e0e1f343fb4edb8b82199276cc64b0cd63b5e3ee8ed58ffe1ff2769c11d02f93b4626784cd17793b3e30c86310c993b36248849300653b2e32685f705f13b26174835b06513b1e7528e8f0af63872762c21d055e0902761c4fd1d83122c2714ebf857209f2324c6190c91) (ReplayFast.packedGroup 6 0x1dcc2515107891e12d2882c35f0659440e03e8081219944061f684b6a1ff0d2c18750fd85c60d9418c50fb87e615b287cc72f1e4a3eca87bc2691e2d439e26690e7094943d62a385a4a1e7181c33250f183fe0eaa877c359067543b63b984ff0f3614a2875c17309e943a633185e4a1cf1de43f3864ca1cb01fc041909309121e2c79b84a4a1c718ac32650e18fbe193286fc7e1094a17d432645498a96152401950dd88f6436e3fc8446a1b3123c27950d7868e199286acfbd0725434e0fe81f701bd43462d78664a19f04ec18650cd857209fa865c7070e6143260948190a18f133484e50c5886213ca861c3ed0961430624584e8a17f0d641c950bd9f421b5a85dc6030b4d42e613485a6a16f1ccc3c784e6a16b1b7c32e50b38a8e15a2858c61f0fde0b947d0832ea15f18bc2cb90ad8fe21922855c269067142a6172832ea14f186c3f750a5810601f484c50a38eca186c3ec50a1899e186484fc629213b1fc4326509b859a0ea284cc47b088d19be337833aa12f01fc03e81e9031d42560ee83aaa12712242745091810611ac3d0508f8cc6114a846c053015913be23a81c720fe13bc0fe8516a11703b47fe50898a9a1692843c03d1fcf0ffc7f38ffca10b012c0564151822e0542841c0870a1a142c06f802502f942060e7811702f541fe2778ed2a0fb175c2b985cea0f7046c175817a80db0e3c0db806ca0f30704189814ea0ef04440e3819502f541062d89040a0eb05ec0bf811d09e541ce13a82130e1d41c63128664a0df1804332506d8396082a82cd0591e0d401e2aa9006a0d7137c28b5069855a0b7a1e3c3c9078e18527bac081053e3dd2833c353060d3da67b482368347068c332506588c61e82831c1cb07010e861d08664a0c300dc2218ffd1f9b3f3404b505f8b6616aa82ecf470721416e2d785a8a0b30b343424fef80ca3fba82bc0d90405415629f8564a0a707641c050518b721992827c37501bd41360a0814902260c1a825c54d0b554126293847ca08f1ce437b504588ea101a821c2970aea17642e750418a8e16aa81fc07514f211f281ec527207701d481ccfa503dd40de36681628d5309e4354503585ca0ca2819c443012d40c606480c7070140be01b8ffca05b0be438c873d072140ae29381eea0531b2434150278f42405a812c2e90656408e7d087eea04318843324f718f423dc27f1c7a11fc5407e250812ea03b076428b501b8e360be280cc3bd080d405e34a807494d303b453450158c4e188419150138aee40461d983fea01f03741c04ff38b6617b27e9c3e708a51c3e14a870f04bd3f3e3b3847c9f5316cc3324f9187d216f4791856c9f0f0c941c683809f071a6403a4f7f862e3cec39246a98082084c04a86a904bd3db63fd86a487870f0c1e086149ebf06fc3d04a698bb6119423f47ff8e461c5a3fdc6991ff91fe63b287d88fef3e441ff47f380be3d7a3f6c05f1f051fae3188fa8800f018400347e3836a3dfa3edc0ef08f91f562318f6c8f9b0a647c347c582123f4a3e1c07d1f9d1f060da8ff28ddf0a74377465b8c42196a039c05b00e5159630d856482c301fc0b0423580be08d212fc08104bd058e03f816282d301fc0b443ff80c20ffa04ac07d01291096041842482cb01fc0b2423b80be08ea11cc05f0471053e02e814e8847020c211409780fa025a222c47b08890bf630f82fc85f7187c17d42ff8c3e0bfa254c61d0951129e30e84a6894b1874252426181020982213c083084d192e30c864a8c9f186432744a38c3a128a0b3c07f02cd159e30d85668ac3186c2b045638c36158a3dec7e30fa91ec63f187b08eff1f8c3bf47278fc61c9a3d3c7e30f4d1c0e3f987028f6f1f6c3db47858fb61e1235ec7db0d791e863f58a688cf71fac33d475b8fd61ef23a3c7eb0eb51d163a387448e6b1d1c39a47218e8e1c82385c7470e151b7e3a386de8f3f1e843cf478f8f421e3a3c0c7a10f011de63d087788ecb1e843b246dd8f421b723d9c7cd0f651d8e3e687628f531f343d446878ffe1a1a39cc7390f891eee39c87ba8edf1ce43b747518e721d423cbc7970f851ee63cb87b88dcf1f04373474b8fda1d2a32ec7fb0cb91f663fc865c8faf1fdc32e45ff8fb217fa3e8c7d70bfd1a1e3e885fe802f1a1c00b46838d06005a33dc67b002d01b6075805b00d93de6085805d1ef140260d990089f67187c7d94fa783963e9a806c6410ca53c860448f208cb3188432c4439811610e2059c085016502be04280ae8ad3188c2b4430b8c4e0c2a186c62706190906033824084e302241384ee181123b82259c625096502b604280ac8157021405540b1810a02c20a9c06502a515be311856e8ad7188c2b5456d8c4615b225bc625096d12c631284b0896b189425a43098c4e0c22187c627061d0c1e31383068caf188432b4ed3810e3b4a0bec08702f905ee043817a8303021c0c04fd18c823cb2787c6271e1d3b160338ec480db3f44036500b83923dbe0328f6ea01301fc084818702c1401e2a98032a00b043c0aac06502a9400e140871d0e0f1f343835001869a199430185aa82a301940a8415780ca07240ab4fcb869a3b6a363c07f064e0a8c10b82610dfa1f6c3638fca9fff17042294fcb837a017c1898fca9ffb016c0364ffb839a14c4102440780d2101a7fcc5311fef073428d4ff59e22146a3b0c7390ec1)) (q (ReplayFast.packedGroup 6 0x13dc27c88df09f61214305860f0c5e133466487ef1e761e0476a87df098a19a432483fb0ae6161446a41239196203430c808500f60224043815b0cba1fbc36f8787212638bc46480930842331c65c8191031e096c093812311ff40a43e048fd9a2e233c440c15b010a022404388fd1b1d21e640d8d7d0082375c44082e9010a021c43c815b187223f666582791b1121e668f8878910318c430c808b01123cec3ef864b11fa410444048fd8b2e164c49c48b58b2e3eea43cc81b1afa01046eb88790c32022c04488fd2082249c32e87211bb622d4313834b12123ea447f4909921a022c0449041124e0214015801b0876024c68148fd903635f40208dd710f2022c0428087198a38bc47e80931996056c4848d2309ee466448b4e2f811602147174879998a21e2717c5b308ad38061e985609a070fe41e98d029bcb1f443bc84a29baf039c4244dd38b6e19926becd7d1bae374a6edc22d1f61375e40a8619010a021c1a781ad024204ec32e87211f66207a6e9c825232220f26c2c619213935f630c8d7d1b0a232c3f78d170f0e233c6c6c15b1f9136163188d7f8c323cec3ef84cf0c9935f62688d418c3234c679d87df19db18bc326493999c6022c044893919d715342d64ce38b5e462a66ac64d19a7461c3ef4cc98c321f62020c0412002206a662c6310c32431a661c2fb19171c843f4864c864f334c66a83271989321e26a84b0914f1ea438e486d85c60bea235c085010e06b2020c0411059039e1a78085010e46aa020c32110c646540428089010e0c74436834f1b0e0e9c1ce8cc301ce010466440e78c32229c8d3919a80830d3c6c383a7073a330c067808b010a01ec044802901ce11ac0208c8704f632f41898ce2990f35741898e0080830904123804088d702140448e2f04f633aa020c571037a0da41b5804119da32f46738cf5190e01740768cf70bb211aa020c27b008235746458e3300ba038c71e90910d2a3ff2235c46b0ba6335e3cb86b481cf0d3c6c383a7073a330c1c6808b010a02246eb8d5519ae376c6e981bd06d201740738de31bca17648488fa299f7186432e4cc3810a330c1938cdb99f6336a436c31d10da0e9c1ce88151a62330c013801b027e02140ad83271afa329c13b8d409a630e9c013801b027e021404480871992056c8d88d7d194209ec6984d7da34a347e68b88429993331c6c6827b1b09330e6648d7e90db0c7419088630c32022c0448cc310da4104440822d235d330e013801b063a04fc04580850112021c66991ad1a3e35f440f9041109e08b466151ada35a056c421441f883e108433f4d7d84f206346be4d1f810a021c64c82791a3d46ce68882791bf9449e893865c998b02140438cc519a946c6042808919ce062c69b4cfb84f209d467d51af8e363ec28d6c08b0112021c6f4c4f90c1e16b2664c085010e09e413a8cc899b7336c13b8de89a4f022c04284569a47022c043850b09ed334e0448d2319a606240c58d2699a7348c04280891942061c66951ab83fe06aa86fc61909a21f643fa877921bd46a624484a4a34f021404381210359345e04580871a2d469640a881f025220f28d1c4a505f64686390877a9b0f021404381aa9aff021404480871986361413b8d869a2f123c27c4cc5998a0c4c68b8d47031a32e2690c351051d331604280871afe34840c68cc4a33b1f5c34685de98730224043832f1872408a800c08b011216d48004d818fae1ea42b04d23810a02240438cc71b020634691518b811602242d44cd5810a021c666ccd5199934a6318919c99ab462c694818b19a9467e7948802999b33346c14ee59dca1392692c7211a49467618c864d0d221fa28cdc2e51e11466627d836b1ea9465e1ad8f3ca32b009c0668152a3271a3c25251918c3a13448b647bd8f7a200a8c7c7750945463630c90ac9a4b1fa43254ccd9a4a0634666518b830e0624653518980a602ba8c3c61f1e75088e11182250c29461615181c50d61460e028918181f60a14057517f83a20cdc0bd517d8c6619aa8bdc1010396037a8bcc10122ef073406f517583960ab41cf83808ffb1ff43ee4edd8b2e159c76e864aa2e73b141275171a2b2037c043833ea2df10fc21e8ca8a2db1fc4767516b85723bc28b4c5e122cf1a343f25165a1aa3b3a8b1c6331f393ede7db84e4a2c316b42d98438863703e46574315862a17dc18d515f806e10fc04b41618376042c0b0515d855a0e028adca7908fd407e023901ea2b3022415880dea2af16cc2d346bb89421aec7fe5155820e042c64c46bb8d7604ba8a9c46d0ae60ffa8a8c5db0581453e0e7811702a545360e8833705620e028a5c3371e4145261ac825706710a2614480fb015d1cfe792873ea28f0dac7678ed70cd9451605481aea12b0d6484a51438a7e158a8a0c4870996129289bc487226d3e6629f8f98a27f13fc89ecfaf227714ac89cc79f100d44de2658faf094a3cdc4015135859a0ec2899c3211df90526088817a8287052400e8142a263187c3f7512f891e1ca2896c2b1071144ae24784b0a253135c88951278dbe0642892c61d22471dd425251218eea12a288fc5b70bd9447630f87d6a2371f5c34685e2a2333cb43048568a22f0b8c88ac72105f1444e24784b2a2231fe4224510f8d121f7c871510d85d60cfa885c7730f4a15842fc84a289d714142755109890e) (ReplayFast.packedGroup 6 0x22442da84469123020403e822d11130a043f2c70b0e83187c32e44478b66224213fc8890b6222dc041807d04fe428c223427f8b6222dc90785af1176020c03e85b3115a11ec459827f0ec611241e883d30e8222ba13fc8050fca09fc2d788bb0bb6177490792110a66132426d864f117d484627d850b118618d4334520fa426186c3ec85b3115a4844459808300fa1d943c7920ea42716c445b52119162020c908878d1d8548462d788bb0ec64294444c5b311591d0626a912a84ff09fc2d788ba84ff01f404085b511121d0413f47cf8c8219523a0c5b3115a16c445b808300fa1c04384870b0f0e1d943e78741117e165c2f1847b1166483e224807f01060f441e988af09aa483c25847418e0e1d0438287a70b6622b42d888b72422214c29f85910ac20f441e988af09b212c43058f2ca423190432a88ab114a0e441ac83651e6a230a907c485091e13a4458520d868a0ce2905c6110b1548262a385b10ad145868b085a6a40f3dac7fe400785d60d1419d4005800a001a11dc217047548162cb859516c5480e50189d707a62792900c1010a7147fe2a285848f8700dc3e151fd8a4e1202842c0f7210947ee0268efea3f3123c27a51f783a605228fac615078647ce2a88032a3e313448c651ef876a10f421151ed87160e241a1833ea3d7065476951e98092157c1ec51e78b66154c21785a4a37f0d548df51e584d20a2a77ac29901ea177477a51e380a602aa49fc62d0a7e24fa8f0c2e31dc524fe49f864a9c7b15ec71e51df8e8e10928eec1970159476e3348ed70c993d3e7a7852ea3b313c40be503981d600e481c51d78ca2217a8eac75d08490e5e15c8396a3a706d40759038a3a306340728096a39f04bc35e86d0a39b182c25951cb8c1e12d281cd0391ff947262e1857ca38f170c1b2917c9ea7192c7a982faa38b130c6bc51c3842e1fca376c29d0dd947063fe8fb8a37f16ec33251bd8c6234944364c8b99163eca8ddc5f705f546e63ef871910d946de2a28568a36b0a8c37a458d8e3621b22c4c58d0c1216228d8c4310b4946be2e080a908b5431e1089000a09718ac84e4fe78772108a715c7df1c531c6417c4567845a159a002c015000a3f9a328ce29210e194471584c901ae034c062806900ce018c0128019108a082c41784d9082a20e41e8848709461dec3b987450f3614ac0f48811063e412c0a2882110ca093c15a839106b20d6c33a88290a2e39b61a490c69c570c84714cf4d0c8238a44288e6d00ce38ac70951ad8b6e15b28d5c74b0d2d469e31a8f9ca34716fc33251999fb61a5411987a0a32b121c251508780d2018c20c502d85c640b275ec3b3210d3ad620f91429d673f7c15f4e2981ae034c7144e2b8aee3a02714c63f0a3538967598e291c4a15cc7154eb39d7a3acc2ba8eb49d7b15dc2bd8ebc9cdb01a4736519186ca3d241c891458e8a2022825c06700c61954417882106ca18dc33688090e8a412c1c8511586aa4512863c1730351412e15a824ea08320747d88828a05346847d95001852e1fca003c007046d3e8e08d811303513da61a3833a9cd7084471ec2a5046d1fee3fd876a9c671d343af4df581b6032c1054ddb8a9a16126ebc44d1b1f0efc21c4d898212062c0b14d7d8692199268fc3cd0c29342e2788ba884770a7411d4d0380aa0fe4674c4af0831335e08c81529997335c2e74cc9a1a614da49dc93b0e6532e64c389570252278261cc811107204a440e4943933e164c4ce493f8fbe1e942b0493b8f1e139249cc63f1e5924d61a18664925f190c338492b8b2e3ee2493c4d90e51248e2fa85f7234524860e59158922718ac324490d8bf2127c2b24905835606a402880ae91a310c422c48c98a8a15b2460c2ef026a0c32450c7f908890a361aa85c101520a32443c3e107e200ca440c3650725206e02980b2901f022c044904a901b187c8d747c98f4e1f2220fd1150f590c9e800808e84b7022c044904082470fb420b40e79ed23ff2047c08f1059024612c8f4c811f209404780911036039c40a80411102010446480e704b2195c26b812284b3022c04486090b59048e013801b0282210c8ca80cf019a022c0438d2309ee0e2c29883268123023c07388250246010445088871c5e022c0428089010e241404990410122248c4904091926a241406780cd010a00ac00d8d171a46244c1fc838b12860f4c1b58d0a811f048c406804111a224344828d1712422284407808b010a01ec0448087208224d44938887069e06b409d88c1045a362466c8df51baa05740af8091011e096412d841e924f241404280870126248e0ad8cca921b022c04285b307ce1162468c123101a209417489130c3a2344486808b011216cc2d5853d0a9a3b8c31d893a9237190c339491786b219ca486c08b010e121424484f9124124261a5830691fb09ec67448d18082048c406892b11a224fc46fc2d911ab16bc2f648d1920a244c045802b0036022423d9041126a0fe41e98e6a90df14fc30d8ee2901b010443784fb119e232c40648cf8116021c27b486f8082209443788cb8c7e3d32437c04101a2033c066838b0a3621ba464c0cf0052090443cc6411e9921be732836b10d12036406891b09fe248a406c4fd0a0a24ba210c47b1ae5049e7a7852a824701048ca808b010e186440d8d7d1bae21e443788d111fa232c09188cf1a46))) (q (q (ReplayFast.packedGroup 6 0x4b8e2ca920ca497492c25a52e18c62335296fc6230b7a35f286dc47b0126436a96ec4ff245d47d632191f49dbf1fbc31985c31daa4aaa76ec2b9045a40b2714cedf0fbe17ec7144567845a165c76e8567083f17dc20f52db87e64b662de856ca5af07a429552d5845a4a02969c5bb21ad42d630f90b4a1f716e487d4f098c3e3c22968cb2317160d945f452cf845a4ab2966c05101f602aa965c4c91b094b263088338a58f1324436812122254b161b28ef0a5873c94945468b8d16192a960c38906714afe1b2902ca52b18b494a52bd87a6128a95dc61d1e7515662ac8ee2a5730f4c95152b789124a8a870c2e30fa6438295ac62f19a91dd61e98774a56718043018584a56318343088584a55f130c65952ad85c6187c80d47ab8f721d62254c4a90f5549ee30e927aa4eb04a430e9274a55713fc33452a985c618ec3434f5186b23d42953c2d90751229e45382fea54b18dc1b284ff1f39484e9099140a247187489152a38c3a463a950c3651f5d4a7e16c8ff2a53b08b4715ce2b1d9d4a161a4817325094a6e11691ea9fdb0b6c7f6529983d2261294bc63f0ce14a562c98fbaa52718fc948c4db1e5949de3169276a51f134466a528d845a4a2e17182f8916718744594d1f8796347a944c4cd094911260498448a50f3d3412185e6a50b13d4941c6050cc94a0688b865ca46704843ec8485246549fe1b28f3c85fb229c17e527d856a0a2a93dc7d90e360bec3bc92798bfa129a254c779095149de2c9864aa28f451c2535275890e1dd2939c61f2247121c8915271980a0d9459949238c3e248a937c61f0252248e491909ca4db0f4c8ca526b89fe049a934c90b0ce9499e27f8f54a4cb0ce40e8817c9c570b8c715526380fe01f489350bda19242f43f04f398252064479c9140a4c33ecc17d82e315d9497e0f489f6a4370d3490d525d81163b3425884b3077e04cc019525b83d248ea92cc6350a0a3e7292bc0db071149561a69020a4a7044409f5077a0ee14d2928c35b22c9493e31290d6a49b0d948b248bd8c32187c45e50a982b242a2925c12105f5492617182fc8cd718dc1b2866aa48f18c43255245805e00840a2524382d606aa110c2212069466e30f919aa4831de43d5523f8c86163a464c3e9119148f60e7811702f948ee27e8126a4730ddc33b51bb9e761fd43ef8f252376192a91bc53f23c1064e0f48192a46b42d40c952338ef2129a918c53f0b2236023bac775094d48be31985c30cd148b631090d6a45719042c252298252257a798cf050c29128e24490931e62128a913c1291299489676a8cc6a44707a4093522181ea3f8a873c48721cd487e1698290a43b03641054d31899e34c23fec7fd0c9944f627f84cb06be07a489e521b859a0a4290cc4db0a65439e09490e6a1bf04a486f5217899a34c2873c62f21cd48561f5845a8b1b04a42c651b9a3723b3a909c77b0e4221b2908c6190c3a2b2a8bec5c322f9483e0e380dea41b3cec3ef8fb8a3df04a44aa51eb8c3a04a48f2c71b05fd19263ef86489a5b04a40f48d2ca3a318fc33a51c983d22e7a8c2c1c7041145ee1678290a2a33f0c33551478bfa0bea893c61d0252449a888c62b0c622ab2881c4d1131943d60f48f4e9d6b164475a50cb8c6e451a7bac1bd1ee940f6077903c927f164c49f50b38c664722851c0f522a1420e02f9184a0ff03ac0f7507d88da41f2830c1d3210540ce2da91e49dc303a48194d9b855a45ea275c48b09d5364607490608fab03cc3ea47cd81e21f321c2c619070933de22f91ee99df074c8ec4ce7807e4742667c5912285331e1b28f48923316dc85947c180ba1f02487c2eb2419228e2d890f49113074c83f427f855e3b820c7c5af031e16c4498827f0b6a2274116807d0102222444e4895849217aa449c57b00091f8603f808121511c061e8853d0ad5111e23d8528831f09fc30f87f904fe111c0c785b100fa020c224870119de20ea380c08300fa111c22483d1214a1c042da807f0102135429d84b70962073479f848f23d6333c2d08cc6831f09fc44a818f0fc201fc040889311c216d42d882e5121e432c1974893923216d42d88447010601f485284490e0214cc26a8cef112621de88e87072205063e223861f00fe020c03e85b11146246422485370a66077426a8cef10ee42d40c7490f80fa0204447828111f1228e88884468fc3428c38085b50b62339c30f87d70e0214cc26a8447010601f438387630892136c677861f11461fd43f0890e99df0f4c426490f921e24ac4884ce799de14dc0fe85b50baa198c03e80810ce219dc306837d05be364419f920f19ee176c6734d9180fe020c19b85a11b36176c6c84cef80fe020c33886770c1a33bc19b85a11b3133be331807d01020cfc677920f832e14da44ac27f088e2254888c9250e01428e2238925a14a24663b1911c9217183419c48a380fa02044518281126d225613f88950a650a061168280912b135444a890b0b622132485c4470c3e020c03e88b387a6444244ac07f00fa02042da85b11126243c11682810e121b7429b81dd03fe063c43b47058c5e4632380c447010601f404085b50b622254492822d05021c1438087091e4a1e1c3b2844907a20f4c48588b3096a048417f48b380fe020c242848f09d22462457c4d50a6522b60ff8536912305cc8fc44478b62111c2d98900888f) (ReplayFast.packedGroup 6 0x17e492594218c4a0f441f6884b0ac24a742cb881710ae16ec7894c8b8c5e322aa0fc4c90c8e322c26e94198242441a8ebd41923ad50762a690b8a837009400c84d902895036a068650a3af219442284ff23ad19be306860b02e643ac1a4866ea8334cbc422448d820e1234263541786920cea3fbc46d04221fdaa07c72d2821428642290a1281d5056094886ca82713f441f541185ca0caaa07d40f10bd104e1e88412a81f2114328863f281b13fc432540b87da46b2a04c4c91a81501e0948f08a2cf459c325540585d20d6c18b54038b760b542f354018c4a1854255830ca7ff44243ef50ab868e42aa9fec06900ce16229fdd0b904d24b22851c29b21454fe62d785a6a79b16fc2b75033868e40ca468c5b311a147861a293cca333187c8f0512180be46627c0c05d1f011fde2bd87f71c790b4e30e9120858f0b4c16380dea7ef135429a53f586a20c1a9f9c23f0b0d4fc61a88664a7df143c29b53ed84024faa86ad0d50c954fae1bd837901bd4fa62858536a6534ca49e1521f813a487a22cc085011611629f3c087011613e20cec19d0cc94f9621884f8a73f021c04280c3019a4e7a2dbc5b70c463ba29f1c0f7015d4f863678696a7bf033428d53dd8a3a14d29edc34f03fe06ba9ecc35f1de14f261af8990a7774bbc9dd8032a43b032490e53c5838e060a721c055028939069e28ba29bef00cc0b792f69bdf0d4c0d781ab026237ba684cdf71a1209e47214e379ece04ba716c275072137be04380329bab021c044833e91fb38b447e8dd49a0f390472782771a0d377e0c181aa99fb022c9e44cf183b20cea66eccdd1c6e33f413c8dee99bb337413a827b19e1337666e82771bbd29661b2835f14b14f5e1ad8aaca72f05c49cb53d58552169a9e9c5b7236d4f4600f93cf855209c2770c0431dc14f361758308a79707440c153c9877e00ca9e3c3cb08712f5628284ff17a94ebe3368f49275d4d9e0639366a423187c90850fd8c6e43f29e2cb7506b62d029e1c35f07252ee6245848717711ffe94587ff21f94f060b684f4a77704cc97dc16f25f52bce57993baa77f04c401953bd85da0bbc01951db8c56476a9ddcb4d06d62c0a9dcc17109f13f0e1af866d1f860cb29dbc13b061d4e369c689c8a76b3b34019813309654ece0548456a2a30d7c8a8832ca763134457453af8c662ce29d6c35b13714eae27f850513d54ea627e89f4a74f191430a4b4396860dac57b4af386ca0d7c57953a58e4e200a9d1c113022a18529d0c2e505c62baa9cfc20b034d4e762a3939b8b6a15a29ccc35f22f94e5e24b84f4955f2a841b58aaea72b151c85cc5b521714e4e2da826906aa4e46054828ea09f0dcc827538f8b6a3c4a9c6c4cd1379483630d920ca71711d420c53898b2e47029b7c02726dd4e1e266896aa70b3b5433553838c2612c29c0c48b1dc94dfe2c9859715c14df60ee853aa6f705cc27c537983ee06548965377824247929bac0c9018e0e229b9c5330a761434869537186ca0e429b7c01b028a11aa9b6ca99045a2b927daca9d174645ac60646698c6a3ed4334536b8c824a429b4c4db0a754d9e065851ca6cb0d94349c69322f94d8e1b2916a9ec73d8c66752e186fa19ca825d04b140d47ce17191f325c14cbe30c8d30a2db133c8b65149a2920e42987c61b024d47ce264932f0965406e30d901a883f107c2b1454f8a9e47ca7e9c5b91fa515462a8930ea6c313344ef43e387c612d27dacfb5098d4d069a08fc88ffb18ac3fe535f8c3608b43fa87a71e4a0bfc17c81210bf6159425a500385c6400a9aec4050b154d6e59f9359a59e2a6a9abc389056616229aac7790fce33b29a9c5b908b54ad630d9280a2db18648b692b5154d4d4631888b58c3622d29a7cfbf08f9464e8c9864ea69b165c4f250e18c624382988c15926214d2e16d85eaa13b18bc30d909ca63f16e46be47d18c7a0b8c3e847ad8f5a1d1498f83909f6f18d424585051f6e19b29a4c61b22d54d1e26c8938a68b0f4c981534389f63e729a0c159035144ee89d866ca67f132c936533d88f63d3a99dc35922d54ce68c3873ca66f0c7c32b53359e761cf41cb456587a215927a0ccc71e824a2a999c2b920594cc630d8f9ca00708b4801532f82423c22996c61b1e754cae79d81270e7a42fa994c73f05f54c9e2398516a607132c981501b845a406a85fc4fb217e4742992c31f11954c8e0d481ab00a2051297fd2ff09f14c863058f4ca42f186490b531f86b23cd298ec41d08a54c6e27f8d72a63318649065317a6124c5602981aca25b0cfc896833a8a9700c42a553138196146a89bd13718194c4609081a8a61f08f42c5530d8cf61d241ec530b899a4b823bbc7630eed1a0e36986828f3b1e743265309835206b407c80aea007400c17c4b178c6218b458b530785c618c418b50018af64002982c42908a54c0e24392a28a9700b424c854aa6034bbc19c52ff88e6146a97ec4cf13094bee1a492ed0676072c0d452f9815e06ba97bc33b067a022497752f5810e022419e52f3818603341058d869b6b36d474c85271b7136d629185211b693a5e6db8e970a4a3a72978c2e31e114bbe17882f300654bb60d481ad01f2082a975c12f1ece07ba974c3770ce9152e31182f10a9618527c4c05d1f114b9e34986689ba7188c6e9524b890a17f492552e585c20be2464c5bd1191)) (q (ReplayFast.packedGroup 6 0x5246018802f05e9472e1f991cb25b550a627c942909e5523e1a38285055a0cfc0e880dea91b00cc0bc92f6a91709a41a39033051e03ec056548986a20a2aa43c2850d0952164fe847b13b13c2e7858ccea90725e44cb81291291520621585a48bdb197c2f64adba6fe2b6c2ca8adca8ff13c4781547d81de03b462d4fe59fca161a692c6311a4a4a2aa3dc44d211951e63a98748a8ef11341fc54758a7e3602a39c0ef00dd435631890d4a8e351a4a37ca0128db1654501546b931a08b450254698b2e519e2c98a08a8cb048433086250c4e11ac8d2546397862f242c88bc6a8c316445024b5b86b62d6aa2fc5950b2e2efa9d5cbc10b262f12328c0470ca14ea69d593a913fd515e31b836b1db14a9e2da91f6a4fb0c7495351f78a9a169a2b4c35b1d920e4412b927c866315a44fb91d713f60cc48fb89fc8c93186c7dd43318c92188433287cf0c86153494b94570b4e19cc11f833120a54cce3e786430a9a4a5ca2b8673047e414a985c6251dd9491e9d18032a4671534a2b51f78b2e186c92351f5856a0932885c4f923ee13ca324c5b30c9142be48b8390883f08b420f46498ad227dc4e890af13be0f4c32489fd23ea46543bd8721264a266c4c2930b251519262b489f713a242bc4ef83d323ae27ec2cb91f50c5e442c32451f58992133449c89fca15f475c4fd856913ee190c857860f091e47d44c292330b6a19cc338896f06b20764116851708e616b4790837713824ccc4cd5233a15e123c3079232a3eb42bc247860f109221148fa813d1d9a48ce32186730ce2076428b847508e6163c10e85aca3eb184c331830ca15f198c32f91d713f615a44fb8849108a42bc80689fd07be0fbc9198985277a23048fa523387a2159c919530b845a48ce2da896ea15f12c426c856923ae12c426489fb13ee186c85789fca143014405945698a8a21244228569246626142b59461214148ce2a2945f13fa48cc4cd45698a8a517c4fe8643133615a418e8985246748cc98589dea4670fb42b5456993fa18641918623109221142b583d107e20f841f68569277a277c331861524660c32a2fc5451272403426489df090e517c95152478fe2491aa30c3f107c24ef2a2fc3d10ad5491e923899aa8bb0fcc258545b86460932a2cc473211133c60e98cf0a8af190c2c354558c1e182c2c354538c46068c22885bf231151461a4833f06020bcc0a2544f8cc606aa15ec2bd1fb5291e2cb8a469de718bc27e8ef2a5d7041c0da92ea9c670ed42128e3307b14f8e02593e2a89b0154258432986d60ba4194544b8b7e46daa24c5b504d20cf419c8611023633bc2d554478c3a187c4c054458a9a4fe2a21c5bd0add2e76088811509e92bfe5ce8b4906d62bfa449c46d112551060718ffca87f06dc07986b68e773b241ad873aa87b4fac33a4881a28a22028b3c4d71e59178e8b385e2812b00dc04a543b8b621992a1cc10b02c550de1a781aaa86b11cc2788d8ea867137ca18c4731b1d3f7e26f817c8447088c79042bd9fbe0af26a4c1b71a9150be1dc846707fd50b60498974a8570ba4195542983a605eaa13c1d71f1550962ba8a089f8306d47e0814ea847103c29d54218ea21aaaa0fc3550b6a4082a0dc98509fe263a815c0f320553a5e6da8e96a82701340a2540f81fa082a9ffc471078a101a9f0c5751cd61bdc3dd85988e831c843a05355939627fc0f4895e829b16c40a6532b8cc617b2714c50b09e9107e71485f3083d38a6714864a9d6703b47598ffca1c34d548ca4e2b890e187c870855b1c554ba622f847ea3af16bc2f2519f868a0c32850c545060e198c2b447bd8f7a19b283fc473087141069c389749ebb16cc81047c98bbe1f242b04e6f81fa08126d5c54d0b0d369e76684b09a9b095c81a47b38f662012694c2cd20650dbe21b84f2838b07141b78d289a571f3c1908ec5049934a607a84631eb91dde49c84c92655111626584450eee465268cc4cd27fe438a3ffc6370ffd322e2bd85751cdd22f631b919f1e9120fe2d98d7c857f03d415f847f0e2b1dbc38a480b807204240c380eb02c64f847fe477d821206cc0b1422584e208942d245238a4606e483f46bb822e33ba343c0390d751a0e1cc86648ca30ecc1dbc4a107ad086e6d58da7098635320a6c5470b4d035ea07873c80b3421c41091d701ae428432884fb0cea0d6442284fd0a02132431e8059103a202c30f82e32836136441c8487029a4ba4414877d030a0eec092812b04360be49518ee307a214f42ae856b1095086e24382e30c3e18f438b871f0e463e843438779062e50448ca821b02c60edc34143bb87763eca3bec839103a30e490943bba34245020a6c84509fa20fc06a80d3018a01a4032820b105e0e047368811187207a469584c31a31035e06b83230297019c031825081af132442f8ced0fbe1e9440e84dd117a208431e90a11a52035ca10941e81af20840a5814d23ae211467687e70f3e1f743be87230fbe1e243968719103a0b8c405863d2142035c06980590a2e504c41f867525d2122c761835910524104294852b0fa6131423383bb260e40d4645821501e60a74022867ea8431324034806707da5084425853d0a7e162c428541fa3ae2074850941f1052492e1bb86729a53475c264885f19da1f743be87df0e321e94410881d05c6137431e90a11a520d6433a84fb098e) (ReplayFast.packedGroup 6 0x1fc15180708deb03bca624233a98a1bd405b8c9f054608cc65394cf29311bd62b892af1962420c00086f4a55f404c65581b1081232a401e8fd90106532a809c0b7193e4abc64b81d5194e0a8c65781c9193603cc8098c8529a31184a558004a02732bc23092af192e073c64c807f036202dc64f805f0392326c07981d5194e0a8c3588f9303ae32cc80984b919614abe6578461016e327c0d892af193603cc2618cb303b2074c6538c9922aa0a8c189807f1f01404e2078cb5202632a2957c1cd255d533e7b58074a10702dc64f94cd196601d434c9083194e075425e8c968deb02dc64f805f03623dec03f8c99039e074437a54cd816e327c0d881d703b2325c8da8ca68deb1bd465354cba7fe32b205bd4c9016e03b607694c5a97a321205bcca5048e321465a94cb0d3a1c4ca668ca7016e325c0e48c9b071e531465b54cd83aa325c05bc0b7196d531614d94c4a9975324a5dc0ed00e952660ea81d12996325a05bd499039602dc64d5499a976533403f8c99038e526464d54cd990a329ca4c8c9b29820734659846f054e01740d88f7b01da5326a638ca2a933532465a40b7a9760764659846f03a232640d88c8501d6526405b8cb4a9973de464c54c9996e32140758ca7298e328c2ec87cd0e221a647ed8c9ca98f090c65254c58bb20b02a4cc4c3298a32aa05bc0d9190a02dc15082a71942329c10e81d503b2325c6598c9d00763ff434e87b90482130c2b884bd195632c42049499172e1662a62c07f1fb212f401e8cb1081232a2386c0690122037c8ac829305660ab46508c9f1946085c91082370dee1ce48214503854a117423a84710ba632cc6578cad01de1c342818480a98713b48b054c180763272a5fc1011fdd109622f83b50849528612294a1194552f6a5394bb848e3292a5cc40d1955529ea5c8cb5081632bca538caaa97332d464f8cb7297232d42ec94a4a9733274a4c93e08f571eac2cd54b7992e32cc25e94b5881a32c2910c575196d3e1e2ed9220857b032c203425d852a09d415e8f8704b952ce03a8c84a963119465754af80c603fc06f54ad81020a7c35854ab8aee32d29d8c1c3037e4ec464b54a9807603bc7fe51c3a3860ffaa53ccb7001e529665182491949528e07a85dd090152860078cb4a3871eac2cc507d8102470a823cca1229a3262449c0f5054a224a073c001001a039a386c08308be01c237ac6f5192d14061a481ae86cf199c28d41e3a08e08da007c70d214615cc14d8461001e0ffc3ac879720f9003e00785db053603d42b9846100c230840f1876b0f7e1ac424085d30a0218d41b38f9c83c7003c2ed829b01ea15cc230806118421edc2cd907d0e721d6c35b87670902078c28084cf024d1c3614d870d0eb641f2a4fcca3196a15cc2ed846101ea327401d8ffd0d3a1a7c3dc876f0b364cbc240547788da32da9d8d14f19314eb62ed93ac972f175c6574b69a1f2504259dc355013a06ba57fc95112aa13444ae4afd95fe2dbc1ad8b3a95db2cd45cb835b16d129be5378afd06d62d1a537c36506be2bb252dcaff06ca0d7c5774a5994b62964533835b14dd4eb607a870ea44b39049d689ca9c8348944d24af395e63902914caf324520d7c5758365276148a65a184d1168b2bec1b58b449aaf03ac0f64cbf868e48a265dccbb04f209d465f4cbb997609dc6ab51a5a34a27a29e4c96b128a04a44b051fd88c247f2994c1071f014ba62868670a513320c638857b18ad051e028814698e7014c311862518e5475621e8c5923aa1da2639c3bf28ed316621e92e88ff703bc3fd848098ab31542ba857718e5315662c857318a93efe7df847e82ef05dc00352798c8236aa914cf1703a20ce2912d3c913254696914898e95d70d7c1b28aea9707046c0bd4b5d963a2d741ad8b82a20304a493c8f089e5f04ec7974f338e8a3f12797c35308d53bb630c81269bdf121c9444dd58116022404383410c2613e2690c2b90e75216e2de8dd4909f3b3c7978ec884b702140448d208123216c048808904b6213a42ac4d50a75213e42794450b2621526eac3f308b1361e26a91009a6718ac76c4ccd89aa12ca42dc09104b6213c2cb885a9103033c066838b008121a64408cc6804716d4332401b80460214015801b005237ba421c5b90bc920f61e982d2906709e413b8d32905b0d0c6ea48258b760b442f344e98b823bb21c4cf3309d10c9e886832681230e240488862902b022c0448cea8713218c40a80cf019a0214013801b010e0e2441e8d87034e0d2409081450702345c666883310d220b440f8843104a3ecc28292250e2d333649c949f23a120f640a883d04b23cb2424c2e5265120f606680c309b6082a1c4c815019a030c1018388902b033c0668089010e1954020860d0c7e47b21c4c01b004e04fc40a91a509b20e2240ac01b004e04fc41e83899272033c0668085010e20544349133104a0e244198365199920f640f84d909b620f442491410ef61c844368824a93f03440668d1709ae145a84dc61f1de10106020909aa93b0ddc166808ea937033c066808f0701482e306920a81230c7c0485499993a157c654476186d63e72213c761084d525e04580890b5952560c481eea7bf03449ef509ba92a426c04754958112021ca4a509b869a426a020c089010e0104a4ac343067944360448087068a4432a49c6431bb5)))) (q (q (q (ReplayFast.packedGroup 6 0x1c4073c08100fe411a038ca31192e000c0808c9b036a01b607094bd190a016c81340059462325c00180e1297a321465381c1023a5324a5e8c85298228c464b8ca7038252f4642805b000603847bd8c9d056a52f41278003194e01b464d831b010232847628571297a32140058a31192e070400180e11fb6001434a869d0eb61c4c65b8cb50bb201c4851406da97a321403f8c99010632b40008a31192e070400180e100de017c1c7806d1fb6061434a869b02f633bc39b86e7064a32cc0f984ff06e1003e2988680800b053c7b58fda8007003c6558003000a11d49d88cb2800b003c65580031462325c0e08ca709de017c37b400389de000c0028c9f052e52f464280ed00b608cc3588cb7047215c40734239800a327c6108852846752f46428239000500d60da8c9a801f32bc0018005193e0a5ca5e8c8501da5342002c005055e328465b800301da32d42ec907319390016657806700060ad402f8cb50122037c15194bd190a32d400180ed00de017c0078cab08ea11c465b8cb3195a08f40a980050069003e001800f196d00160e18c968007328c65a9083244252f4642800300ce01a47e08c9f1956327401d8ffd0d2a08ec65b4003a10632dc04894bd00be001435680df1942000c3768f770d2a168a002c2a5297a321422e8fc1000a32ac65785d70dea08ca2d1d4bd29650c4e23090108547328c2ee80ed0482087464e9073194100d602d8083053611747c38fd922de00d41de8f0c84773ddc3a98e3d002a454a11cc0ed1f05085e8bf8c98800732145188c9701da328c1558c9f055a329c1898cb70aea0aa465086ed1eee1a5437986c9016a053c001807282e316d4148411da36a327a037c06f195651dc7e0806f195628c464b84bf19621b2c64f823b1966047464c8025004e085c0da81c11936329ca5e8531190a32dc0b88caf1126328c8bc839f1be905c629880c901ba3fe4781837902e2461210bc6cb193e01bc6558239194e0a8c15682b11946328465b8081042e4002151c2a30b4632da151c6cb193e01bc65594ab0d96327c15187f30deb084464e42399462325c3658c9f062632dc11c86cb193e01bc65582a30af61fb42d1c06f19561b2c64f857b047632cc08e8c99004a009c02f80810106214c6508cad08e613c406f93670b4648fa11cc6cb193e08ec659811d193201bc655805f01ba08e40408083194232b42788cb70a3a168c2bd923f10a508e63658c9f1462325c02e82a30d621bc465b806f19560a8c2bd82388d9732dc65786cb190a01bc65594c7293d1b2e03794a119551a06239947e823b047465b423b80de32ac51884c3192d04767e08a31192e047464f806f195611b40dd82a300fe017435a8f610af639ac64e411d805a047411d80ed1946160e1558240847708ec5188c97037601fc0378cab054632dc65282470b0508ee0379477195504760378cab28ee3f042b88a31192e06ec03f806f19560a8c65282470d023212038c3650ba501be5188c9700ba13bc611806f00e2327c08e8c9903760a8c03f8fc10d6a1e5c65a8cb70ae22e5c2e7411d823604742814071a97a32140378571047628c464b831300e2329c65280b5036a06ec64d8c99073a453465086ed1eee405a038ca31192e08ec1898ca7054601bc2b884ef297a321465286cb19460e6c65786f520fa32848a68c9900fe01c2365d4bd190a13bc0378571054603b4073807080df00bc037840686cf1a6c03a406f995e1bd45188c9700ba117423a8cb303860a8c2388cad01061e8434a84bd196210242068ca900de321211dca31192e0174151823b08ba11d42388cb3195a32bc65b81c301061bd435b876f097a32c42048ca9196a175c62c423b86ce1b2434d94bd190a08ec65180ed00e908ee11d84efa96232da1b3ca31192e017c3658ca7202602d405f81c3036a32cc64d84ef193e0d9c18d86f78e1a32da1b3c23b19460a8c017805f080e15c411c8cb70dee176c3b787390902174c28f836689df0acc27750139462325c082814e8d9728c464b81050382053a11dca31192e041480982ab055a0aa465b8c9f194e328465a857504763d843659078a02728c464b82a3020a0094013805f01be52bc0708101190a326c0da814f1f021b24000869b1ff913be013802500be037c5188c97005e308c0e181b5037632cc64d8c9909de046c8095083a98e327a809c503080d1c363868cb49f831bd46574c218aea32d2518c05f1f15160e64286810ae632d2281c5810b061852151ccb705460a6ca6442a3993e0a861528cb6846715d415282370dee1dbc39c850283ab03ac7fe40b78542097a02fccaf0dea017c2318cb3016e533464240b7a02632aca5a80b7193e32bc02f84631966076465381d7192e0c4c0e68c9b03a6455437a8527255e3f0202fc05f194e07540ec8c97196608cc25e8cb08467308464290132971017e65786f50466308464292072106326c05b8c9f00be06c415180c10dce28c464b81d7196614940f992af871e5292518c0b7193e32bc37a920703620a8c5185207a02632ac03f8c99039e074ca5b4c21995e1bd405b8c9f184201fc000800b1932073c0e88c97194e481c83c4c21a106326c65786f5046602dc64f81b1184253340388cb305460a5c29280750d361b9c77881f2a10732bc37a8233016e327c0d894a7038e072c6428c99194e) (ReplayFast.packedGroup 6 0x1a0c0e588330a16503a419c6830cca0d241c145a3800601fc64288330b4606ec69d8d371a7a11947c34d0582b2018c07e91a31bd246ac04581cb01be3414a0783790a3538fe75c85d91cb1302e6058c0d0b223012682c1592346018c6f4808b0b4e198c33e81cb086e07fc285838325de44b2387c0e904ee1c3c9d685dd1d091bbe73c8d051c7e383c7268e770aea09dc37751ab886a37a28d1cbb5086a142427c860f0c26123c24b86f50b4a198c2da867d2612504c5a98df48a13142427b51a186ee01c28cfc613052d12a61e984a91c01359e25c84bd1acd467630d865ca32718343088586a30b115c8f18452a2ff14f46f251778196036c101516f886200d28b4c493027d4556a2e860f25b5035e0ac80d6a2970d544ae4cb386b632cc1c95145a34246a289fc1d302fd448630c91ba8dd7186494a422f8cf61bac11740d781ae0e4a7dec4fb1f7939860ad8e609f7b07744344daf87263ef47dc493b927650aa51cc2e3280d287e50f8a219b5e28e41b58a20a23f27740948982a05340a48d4511b93ce2574094898c953f0d941af8a9e956b4f5c55a50f1823e153a734ce1f0dde391a730d0231f55371e1ad942a9b5f0d7c1ad8a2e9b5336bc6d485d91b8d36be2ee85d71b5d2ade30e861f156d392e7308e4b0bb639a2528cbf523922942867d3a105f5428e762814ca107061c9e14aed94922b745e0926f180129be5378aeca0fb0d7ca08507986d63d22832c6350c7a2d0282bcbd517d13f060d98fc099fb153467e47b38b221eca405c1b31015148e01e8522a08f03cc8fe50278c6a4aaa020d49d0081405e1a394489aaf06d46ab5013869e487a7f3c4671fcd109621e8424976b018c5da501188ea3fe2800c03728811df60c3877c8f2f067c3cb47c9832a1f227fac5af2111379630e8de49bef0d246fb4eef9dde4eba765c61f1d953f6607c908c9f9703e48ee437189e20dc27e0c0e529293ebe09f814300aa44aa04ac27701293e0e02e81c10d693dee09c81330a9d2cee24487d9256e1e3c59d84e29eef4c7427146fb8df60cba7b5c53f267e16449208e00924f249c30586529c6313fc7184f67899e1c127b0c53f0a864c327a3c5c323393c0e1a782d71cd707ec1d842dd85ba447a3b0c4ff0ec139063168d849c7b106c80c84189c770d3c8384e35839a3fd21fdc3d107f61042718c1e910d137ce31a835f1f8a45143364119821e04642594cd799ae3dbc2594ded82b63b926f5d1690c95378e2cb93189bbb188c8d14dd987a649b492085609a330f4c68c4d5d996e3b1419c4d55845a3ad25f3cbe702b6294a68dcd0101be144ca1e4d018a2219c267ed0890b5a16d413f4cbd8862442c24b814100aa014446847b38a7e48bc3d990b2854b170c1524cbb83420e8c10346fb81021bea642cc85197632f267ac23123e933861378226996f0acc1204cb58a7e3802659cf47062d32c63188caf8c323eea656c47b223532ae2d8856e99530ba43e94ca788c211fa652c4cb227d328e02183d72842025a650c14f0c1e4f9264fc4cf19d90bd61af8fae843f087c17a4c9d85ae0ec264dc487232532660da81ee8bff14fc31c85fe992f190c97443e987d2510a642c08d1976355413d8d5c98b3023413b88fc984f007c016814098470acc8294c218192415a5fcc1370262153a5e9c95913c604a44c44bd181f202c25dac0fd12412ec63218674972f157c03991ab07b52cee21e8d728a47148c7d281d4961f40ac7b3901e8d0f04243434a31835601440d448938b6a49523f9c34d0fdb16ec83847e3822205f23e4c111038e05f23cbc0f90e730144056473781ba0aa48b0439586b63b2439583948e1b2f545fc46f797622ed48e38b0e8deb16cc8d846f38c023f2a376c59707090a3e2da8269068e0a3a2efc47b0bbd0fd61fa84b48d970b3c12746c986aa06a2340c08b08e645da2d1c5a304ee09e46f584431bd9168e2d1827b1c62110c71a45a39bb2110c6ee406f80de3404670827519e913be02e80611a350eb633183a8873713fc5e8438f97a613fc5f3431b863627f426589e686e3074c993431b899e4d8218cc34f21e10abe6139234854b164429f87c8853b0a7483e42a38c4e4fc2150c3e7096d0a5e1a990ce84bb16d42d2423b8d7a04ba11cc5b104de221c2b74235863212f47a44233899a49b210bc1d90a3508462da82690b5507ce09e8004829f10c482f411d869241c2076c5c12765039e720922506ca0dac4d34071869e0eb2037c06f1c7609e46f9406f84f609dc6f1406d81e6419202fc05319f900d62d990888007017c64f94c7000600d4651405f8542000a01ac29b196d000e2778002800b0bac8cf40039462325c0368035000601b408e86950df228c464b81bb193200140738c9f01da01c465180e1019252f4642806f00be07cc650814f193907ce8bf81fb2299053e109825c80db00140738c9f01da01b400140ed80060324037805f1846020403f8ca11932087419b917f229616d459d86830701039e0028a31192e000c07080c9297a3214037805f193a084408e86950d361be43738ca501da328c12e8ca101ce0e341ce8c9b036a355c3f1818500fe085a073d4bd190a017c64e8211000603840648005023a1a547bb82350df203b4651825d194208dc5188c9701ce453489081bb1931047600180e10b4503b60028ca50736)) (q (ReplayFast.packedGroup 6 0x4e42158c6270cc9089615882251072088a42bc0fb035501a682d806927f10b1e00c867306f6395c1638e6a90a3524c919884b975233f241cc60b09da19c2410c3d328e920761a38e5e902f09a496482108af3206c6554567a7aa03ec16f43378ace0cdc9f245678b6610c42d4445180320d140b9800521d604dc746436f8032322c1b78032874318540a5c019200d0316285867080d3154c83f4067813e115a032d3c5035d018e0e381950405016619b817e804b006409b93be8033019400c83210295006600c8e4100ca009402c8839028901660328059069e019c16680c50032159c97c814b0ace01a4031806500b20d3c03381af08a20e822b3ce4100ca01640ff84dd210d01a60338065059a018c311862707a20b6442f8857102e212c2b3881c80c701a403184148247165c20f405990be048c02c806700ca0b3403480630c5e205c4108f61103a0b8c00c8025027e4a742bc8cc28247019418e834b02460c3a41cc31d0295048e091885e88270ecc1eb4123804a00640a08d410992048c4258413193d1fde1d987f680cf019c031824e8eaf0d3c3ab482f899e3bca414ce930619204609d8f8881a7034c18645799096361c61c412380d2018c09140d38c2612ca032c065198a191c069832281ab188ca1d40d39c8220e424388110242331484384c9105e4ff4428862d0c9a1fa43a287dd0e461f7c396861901aa034c034806305ee33b44108829070250141ad8ca91b8e0e4c2bc87c5191d20466629087099220bc9fe88510c5a19343ef872d1022034c6f783531042219441c84d502764bb46768d4e9bdf331484384c91f6e2074491883899db20441a482eb0619331642f90871c5a0192432d087108b121c26491249023204401280191c82050484384c9105e418442284db10be20e467687df0fd21cb43b987451bde30e44108865030e371c002882890cb20bc1c9924d06b20d6c4328829198a001a830d08700ca147c02c831f09b939069fe8851210e136442f9087099239027c4c2971d27184c25a4e2d863e3e22710cea71c4215dc7494d6b86b638b47644cfb8e4233ea682cd051ad53e1e2678eec927f14fc8cc441380d2018c209893e9b630f4465547ad899a43822b1c62f195d156629f87ad0ac508362ac92a280cb01a4031820d1072019426a84171f0e217c106883907a20fb4425893f193f4ff4428406581a603141058845041a20e47c3885f105e016464f87df0e5a2084032813b06a606a48f08d4f82b2371c41440659f0e217c4228c9f0fce1e7c267882f102207a403292d6841b3e1c106885e998b035406290610ced0836662882080cb01a4032820d1a9e130c6d850bb837207ba7dbc4d500b11a3e326868f1bdd3e5609d8353096a184c1844f8989b601627c3c8cb0cb650344224f61899210627afc3ed19553b5e2a6923e9d7318b42ca8cae9d5b1bd430790c49d5315047b04d7b898635ea6b4cd051ad1158629f85910ac13a363098c8b1cff09bc19f4e7780aa4c5272fc5b521e643da72cc61b2461395e9f586729c731c9ca024df18c1613648614de98bae177472f4de1810e483a6c1c6050c0e047a66cc093000509d613a8cd89aa3110c02183b3062651e41ec4d139a263ab42208ea89a9301fc7c444ed89da11cc9e34d4782b63eda2e9c4650536176c2e946c58d8a1d2c1ec4d3f8c3618745e14d3d89aa12da69dcecd096934e61d98cf29a6f12fc25e8e569a0b341426184bd1d19341674784bf1d3933fe20192b099e701842368f9499bf1854645c497092a00ca5dac60f21e12e0e2e0845a946719cc28e4a2188ca176c2404a1f92724a5c26484fb088d20ce29d81cd0a651c3e5fa84cb17911bbe5fb8c0d15ce437c5e542678b6a155413385a68d071a0c0dd81b50382360a341c683036606f46a846839a92351a33ecec50b4d168e7fe90010072000a2cfc351061d163e26689e48a1301fc7af433583a20cd45c144ef943e288451943998a0a2fba1c5c343067109de7678ed70cd5083e031804d248d054e02783f880df072c07e867d040a056413b84fb23f219f44198fa701fa072c031838b09ee13d45da808b086e10c4305860f0c26125c6cd80df0b4e0a4c159814d0cc616d418481530a663d34207908500c610342c7806f2792000c03b820e80df42141cc8cb922362f4c2c9806e8733421427785a2841f00cc10786ef1a721c3c69f427b9d0a322c70a42778cfa03f40e5806302b20814101839904f60e2c13b837301be45c430993e6871710d4284427b86f238a4691860b1a3509de0ac80fd039619f41018399073e20cc7d383590716037415882b31942053484286830b6a16bc2cf85ad086e3414309848f29860c246a293c904ee33cc71c827b1bc109de13b8cff04ea337a13bc27704f237c2682c15901fa13d47fd84b300ee3412683c95b0252262a682d08522660fe420884070b0e18a46828d370dde1334683459f8c1e167c27c468385621a0a419cfa701fa072c031804d04060e7c41984f909ea1a04159824c8d0742ec3414d079cfe341c73e87fd0bae2a6a682cd0513d227949c489e09a6f18747ce8a129a0b2f349988bc2990b265c26689a29067123c24b81408cfb03f40e5806302b2468c8d58de9011610dc06f82b3106613d49cb860f0c26169c331867d044e00ca419c159234637a468286030b3e) (ReplayFast.packedGroup 6 0x489c4de4549827204cc2a446c982b21b22683cd0713c94ed64198202a53303cc975525fa532251a4abc95724be270a0bac02702e94a5679793b4a3770ddc8dd4451919e1142510c0f5144141963179064812b038c04a43cb88e60f2a824c0f320910cd6306833480b3074402c4817868e205a69fc6191a7d0f8e24883e2846b18d411a51d58c3e4a528acc45f23a92e5e01d8b96a1e702148ac4239811208e22ffc61b0bfd316615a8c5880db06e403643cb8796530a6eacdd521e5514e2da948aa5934b2450552f581f2514a954c61f255141262309048a1e34bd487852c1868e4b02a4fc0552099527626689aaa2f71704050917aa58332fc96043358c260cd47145499878601541fc54959f1206a22a7c6430a9d523e309830aa91b38fc643547f99623212936c0a500ad153e2a7926ca76f0d4c9db50af8c961fa43a282b9215d51e690f830ea8ef132429d831a9227186479d87df1226463431889a4a8eb0dfc1be8fb6a8cf176c74d545d863a0d2c30983069c7f0fbc1ef921f1d9a33326f4cde91c7d4f6e0ff93db022250daa26c23d049a094411382a900f20b7a5b2cb6b0b262d92a24c403241548d614b881111820bb41f792349ef7024426a8f7b0c864fcc76454439806164c604544189aa0ba2a1ec61105da0bbc443856a992f0c7464b543b8a9e49725cccb930b262e6208cc11902a950869128d84a81b39844f84c9da8ce280a64bc643192e327256bd2171301291e56b8595148d45b6267899a95af293c2c98a4887b745b456b4017802e1d441ed53fd9662164c59b53018c5e0fb49659300a7f7133c59553f1899a2f029f6c2e315e14fae503899d06ca270a9f3c4cf13ed4f668ed85970b1d4f5e58c859716294f1e1f3845aa78b0e0c10381daa78704fc01983df1a754efe2c98a5aa77b13fc1cc53bb8c6218b45974b178832106c20183f882eb0d1c017801d21e24184131817501bd2bf6678912c94b7296c57e4b0b864609522facd850bea18c43168b1716164ae4597439b8a0a0e6a9dac31d276905260a48308a76b04ec1a98f9506124ece1f783df210d4ec61a99067061e04dc843517985da45e2865c34321954ebe1718631275b186432e872105f2156c9d68ee28a2f101428b53ad890a47ca9d1c3f328854e468859112866b142c19a8674a71313f45ee453586ca14d29b9c3d10f594d9e06291b4a6c31c5c3918bac993b19cc72b90e119394d0e2a78586a64f01e471e4ddd86aa377298ad40f27c606ba989c0cb05bd4c369d18140a60b1354980c56b0c1e12c297cc95903d227e297bc4fd17e54bbe982851aa5af186479e481b90364f8c20d52c9899a278a957cfed049d4aae1689032a4fb499c8c2526f93ee13444f050c387be430a1ccc399179d442e247910aa4db3b3430a5267818e4c4a92ec625091e185292ac3ef0836013425b5109a212200290fc13d243d3dee3078f7b09654946a2684b2a49b13344c05247899a27a2920c4cf13fd48e620280dea46b0f7c019418182220602106c4870419489626789faa4434cbc56c4b8da65e2e3290fc1350065476e26689e09bdb122c2828dec9f63103429d473f9f621cfc7e24cf3877233ca3cec4ff23b6175c3ce46cb80f21b2a907d267140d481e15c93d8a3fb07a411251f5868e4fea8f1c2011939467e0888140a197413c87847618c6e1d823e5c1cb0f96081249dc15b091624ea811c34b24f914d679e81dd0a693eae8118dc68fff1ffc25e8f4085d304ec1744535a68614d23dec50509161ef2715c1871f551ef63de855b1e811b260ee86c885d3467c259407183fe01c214ec4cd1c5509de1b582e90c5609dc76792510fbe1f743f490cb03721cb4391874508de0ca418b8fc501e20a72799c2b91e6547862ae8ee2a3a700ec8e94ddb9bb611c484442af83d2024c1574f618c363602034c5af00d219ca112c4cf1ec101a61128068a3bb142c2995077891e444c714850b20ed2e765ce8fae859f0b1416780dea0c7418c33b51c98b6a0a8a8e3c39f0ce546eea4d90eaa36b4f2c0c1850f0ce9019603281aca363060ca1b51678c7e459a8d5c4fd0841468e0b9881c90730d5441c5179984e0c328b8c50b24713a3607d80b0803300647464d3b803234ea6f0c0191bc1395e00c8e5699bf006466f4c8b8032322a5dac01917693dee00c8f7a9a37006468d4fed80323fb211cc01904711a0600c868099930064664454f8032153a5fcc01917f1017e00c805ea2b30064a4750f3803252322a4c0190a91369e00c8da6a1e3006498050eb80324faa870c01927d937de00c8df6a1a700649dd504f8032413a861c0192769421e00c93bca0eb0064977506180324bda82dc01924b9221e00c88869243006449046ad80321ab2816c01922f1401e00c91589f6f00648b84d9b8032366a7c4c01921a5037e00c80de806700640194ecd80323b327b1d10d0a1611427b0c4fd1dd93d760f4933c9de7142c8624ec980324dca749c6770ce2182c30484f5229a4fe2735c62706a6434272fc53f0c723d8a720d07509ed38b63fa8f37267d32866e38ec902b2095c6504def8722095c15a828c9b0f00643218c972879353e2e0925499db183430882ed0ce63c849fc4cc5869e3d72661c2570b4d32a61ad902c993f0d6c8b54c8f8a1a22b261cc5b3056121962cb856290bf128478448398b82))) (q (q (ReplayFast.packedGroup 6 0x2f7e6fc8e870abe3a7a5aecb6718022e54602939917f9293e5278b6b17be398459b4b43a7562f22574cb5d16860d7c1b28ae88b0709542c182509cbb14542af83991d11367e2d985a4863b345c18e947882933c3c6cf865b19020522605d3b50a750526a5a814897c741049c6856ba2d6283a165d38d190a0d9492342ab97c6302a0a4c1f901ce0b2c1838611293e15ac69f8e5d00ee0c3c3098eb722f2095412882b5279e0c24155814905be032c8b084f509f6469c0738ef11395393e6108ef904a9392e2d9845a9883081c6204b538a2a2d4a724c40d241538fe07383831af12fd65e4913717e9389e2c88a0e9bff165c64e4d9f85960c1ca4f8d9e9883186c4ab8c409b6f40140c0851527890ebe79d87f510023cdc8be83ae9b3f18442b581f91e1e0e0c30682071b3e4cdc073831b1bf23a1c6db8e9f0abe255a6cfc60d1e9a13726bcc31b1cc5354610193dc9a133b34a464c978c1e525c7664c8f94de4efc57948c18c4e487c440c5530b124e9a165c30705963c3c0fc860d266e0e0c9c193b30122399c2b18af285970c1c308830f095e15ac8e4830f027a23041658881191e09142f54c8f860e0bb4787824d279e16bca5248818596103418781f909aa13642648f0f060e18443068613192e0914684907b0f9614541c18585110229bc5798a5b0b26323a684c2ed019a036490f8cff0481325e183830f09aa07e4165840d00f21a1478784af0706184c126830905be41ec06e87cb0a36039c9d48e991d12343c6fd8ea31d1e3b1c2af8d5085970c3c257830705da0b2c06180c9243e1054128840304810b2e787830705da325c128825504fe0b2ca228240992f07e4128825505560b7a647c70515e53206313802297e34d244ba4b539cce0e6473248819c960e3c732475781ba4c4a1a5d1e7210d0c9e30d8f8e863b00bc440420f81ce083a184c0d9018e0b7a16cc17d2259097697c89c4841f14549d48e9c83f307e41a5831d064e0b648f1820f0632323c875420f84ba07e418e834b064e0b6464b8627061e2d4c306861105da19cc1078379296d09760fc831d06960c9c16c91e3006200bc010875702820c24306825c886727f44f38a05141627647b58a0e84bb154c0188e5717e210cc12e4bf1a49619cc72b8f2117e12ffe7d483f897e710dc8854bf18866292a5f1d4430b2a165c5ff4bdd9f8e2f721ccc399071d2f8613885a683f30c740fc90fe910310dca1447579c7e517464341f985b20c743138b531e1e184c306861105da2204a468757261a01dc0fc831d04a907e618e8f0f03f20e7c7f581d90a6e0b625ead12313cd07e618e834b05b23c3c440862716a6184430982ed291a18343ab930d00ee0b2475d91e3075607e406f8415080a52da3abc3190eae07fc7f581d90a6d2f1e1df8414966710bc82f4a4b8aa616b2484c40f04a51f2e97f84f489c7100c20843af97c246a45e34375880a15348b0400786ea001a1ccc3990736164427f938887370e6c27e8be287330eb42c88398875b0e6c5f942d9863a0d2c313830f12120c9c306861105da4c3c10783ad05b2408c1268cff196d0eb618e834b061e242430682ed064e4c3c03c8f0f09c60eb43398e5707623c440cf81711e422cca1d6c4e30c4e0c741a5830f1212183430882ed064e4c3c107807700f23d341778f0f075a09343e592950b6a486c145819f1d8a0ebca5581d906de137418d8a4b1cf91c3638684fd20ad292e7398e7b1c9e17741c747cb863a1f2a1d6c31d1e1e138c126827f14962424987807705da0bbc5ea8cb7075a52925eac31d1e1e0934313834b061e2424306861105da0c9c1078079295607d41d84a4b863a138c3e5c34b1e1e1f2a271c4e3252a0c74484930f0c4e0d2c187860d0c220bb4193820f29623c3c16482cd04e23d3426e85ef0b591b1e7138e491af2367c3638e9e8bdf4ffc1df841089c70c74787890905da0b2416682710c1a0c9c987807909c62ccc72b44e3863a0c9c987807712120d2c187904d2766184c258831d121218347a68327261e01dc1a5830f209a4ecc16686850c4e1844176820f29623c3c1648271287a184c264840d079e107421b85151a1235046058a0f0c6a2f542718359075607745f88c811d5637fc2af8a4a89c73bbc7ce88010c3617bc3c484e317b534263828d0912e952c620194b0a61f0c7412a831d12120c9c16494b9252a4ec4a5b860d1e9a100c26e841897e32f542e18bfd261e2fc2a5cc31d121218347a6831d069652e426e949f083552e618e82c9296e24241768327069651e49d9840308292cce308860d0ce211cc2d64a4b94962f6c5b38e61166552de484825105da0902a5ac62721a11ade3098491243e0c32213c4270d6d52ce4f9850514253c4678883b0a96309149054e71a96215d42bb8e70a963382c2b98e16a95708fc06f843319f9529e11f90890866037aa52c5a70b52022c0a54ebb80aa4c3275bc02f0042050272ed04d061d337e313910d05d6337a3e5c3b10f960ea25f2cbe50a0a30326f4cde91d7639742ed8eb6a943130c738438fa9420e3aa13cf8d284e19d21c7cbf70a0a0e3aa50c4fd071d3e7e06e8f9ea93f527c18744a98b2214fc254530587da4c12841c3e7220d3cfe83e90831f6517e679f853a894f17e42534149a0f605225d2c4cf1749033e06180cf05bd522e98c89b8a44f) (ReplayFast.packedGroup 6 0x7e41e78383060a0c7c31384150836132426a84ab2802140c31486651f52093c2da830902f61f2c5f18c411b0a27f43868a0f08422762106cbf30419326e57487ad15e52fce0158eb700aa0fe4489c627060a3ea21d7c3af1cd1083601583050c4e008c106484f909e165c731420d80560c7c20a841b09920f3c0fc89131a822bcc1068a129227189c0158305063e3ea485081f9079e0e0c4898af317e5244e20d84c912252ffe2a68f051752140c64d43cf80560c141808627221a0f3c02a8c9719ae3adc5ff4cd787be487a64bc54d192d0f3e1e784148bfb163c50743cf8806367ca0e812103f200ac18f841b099213541e78f1b1bbe35044ec8a13041a335c41e89e6841b106c264802b060204840fc831f0c4e37ec281824f056a18d469f82d11de217f45c0820d172937ee090848505a1377e6cf841b09aa13240158121063e244c5ea4db7a6ea41a21e7c02b060a0c040fc86271e0a140c1278309079d367e0158301063e44342a68627082a106c20184dd0956487c2818ce09af3052c9d34d118b6a52220b8c35102e10d2e177861106a611ac6cf84310695343e1a98c8097c32a3c5f08cd7a4e22e5265ec3510045326e2d693cf049d325e11e8ce0991f284c4d1919113912fce73d89d897c330048b58b94971f41945a9ca1312ba26dc4e489f32966056c7e1480f941e45ac4e4464595e617d674b89fc86970d4c1a5805300c91466886921f00091346313846d868a3ea21e7c7e322590ebe8d98e468057475c015421d8392335a015c3cf17e607e40158353043a0ebc236835116a6309c2688e4f0a750f3e10e83ef17e600ac1d7865b0cc6189c1e78b5288db01e42078c0a875f08740158351068a198c1d78f4d1dfa18242078be0875f0ebc2368b5289a3103c2c1446d80560d4c268834524123adc10e805507f232f40fc83af01ce11b2268c4d1075e2d4a268c02b043a0ebc1f786630c4e0f3e1818135095a19121d7c1f900560ebc1e7834507062e3a1e7c1f9068a039a1d7c02b06a208741ef8663101e15349d981f90616513490f421d843a00ac7a6860906a2198c1a28be100f207e4688421d97e62d4c5f984d103f200ac3318519068a0d441a9821d0d0a01e422d83af1a7e17d479d8801141627244db8a0f2732284a1d7c4d5181508760158bf306a6343c0158bf309a20d441a983450cc607e426a813d026a12c489583af0c1e124410e85a5079e10e25f9c02b06a2198c5f981f90a9a01e41a28d1097e700ac3318351068a15345f0c25104fe169a460c13d1a11134646084d116a72d4c18544d1918207e401586630a320d141c1812117c22fcc6bc8ae915e6323c268922916c12fce5f0802b1182198c0fc834506a204f4258912b200a183c2488c9717e601e46884bf38706145410e80e72752101c6824be1805623045f984dc875f0ebc5f04c8f95d2323c64d8af29a2334442d3827f04992fce18186630c4e04f409a84ab0c8b19141d78614918300ac0fc834511822fcc25b8e3e97e7230452584dc918300ac181866306a20d140fc880f0a9a51344608bf31c7d34469ea82de97e704f46d348c189ba00ac1a881f906061534a268663101e0d4c1a2813d1d9a487c2018bf31b6e105403c94a711812f8e6c28af297c32f849ea8be29a1f309c2c14be38cfa092a1e7c5a704fe0f3c1254b5380560d441a286630c220bb45f093d50cfa0932525d48f096911b61c18b52841f0e0c10743cfa59a116a1d7c14b0112529210ec0dd0196169c16f821d049500ae31390d100550526525806480573c3c0a490670c1a3d343089497287a0c3c0a4846d0c22525c9d882ed0c2600ac2c183af086e13e40ca94231f620f3a1d7c14908da1844a4b93b123ce4edc0fc830f0c4e008c69f85f515e62f8c5798d3f02420e0c2f78e67075e0aaa2fac5f505962eba5e3ca0b0b86284a5d7d2c90b1e491c2e1840086970bbc032834b2612292e05780c70305139624584e50f163cdc25289e6921b4dd49ab80af248517be8918bc888db05242369066892b2bcc90b8ae888db052467f8815276110062c791db0dda491a165c2cb15e50f266a08af280573c3c01543ad82e6125421b84f88733170c973438f81ba495a168d12513cd00ae0a481f91ce60524015934b004200bc01881f923ce16bc2a985a5294a10dc1c793f505a2099467f824104990e3e057827101b20eb2015d1e703f205241c7890d07921004010802f005600c42d28a4b0b6a09c406480d907310e6e2ba85731c310e3e010802f005600c40a481f90aa60e3c2d28a4b0b6a09c406480d901ba0e6605783ad0a360dba1c7c5531cfa48ac2f781490aa639f49158bc7086e14541df8cab1f2a008401781f9070606142648155073616d4a528ec5049a0a14073838f07323a647528dfb1c3a175c72e93e0873714540fc8383030a4f8c03281211bbe0e3c1cc8e8f1d323a247528d0f0ae6175c2218bae871f14547538e911d363a2c6888ea31ada0184236807d01d23b841cd838f03861a842e287a09cfb0efc2088149077e3e5426e4e7b9a223a6c2218e8a9ce74bcc9d8490d81160f149d842d38fae0b4c95187a912192e3e26e8d7896c32d845c7835b16590f3e3098611079e525c9d84ddfa2462ba21d6c20b1bbd0e6e1cd83ac9ccb4f5c58d484f96ae2dec4278b149cc74f5c5ac873b16fd)) (q (ReplayFast.packedGroup 6 0xb2c02bc00503f200ac18f820d00be083c1628d3f0036189c090883f00ad0b2e5408bc916364d8c5c042c59a7e2f8215ec2eb068a05cc57e8450841f006c317802b063e34fc107823f85563eea107c1f900560c7c00d93191bfe485c1074233951a2fec5c89363165d083e69f8e6516862efc9b28b7a841b0bac0fc807784d240cc16292c080bf07e4015801b063e01dc02f8005091e07cc175910d00560c7c31381351af1017e02f800482e318bc3e58d8480bf0bac1a2910d0c4e04d409e82d90296021c137805e80ef01dc00240cd855632ba04ccb9f167a294493f407785d60d1400d802b063e07e42688099024234fc03b89e717c2121c02b877516a102666138d5d1d6e093c6db833b0672467c136805505be0af420a40778c5e01dc8cf833b06b22ebc6c2405f9d9a4e9a02bc7f500ae1e9c6038cb51765015e3f787f51daa1e9c79b80570dee0f4c2538e0080af2e6c5bb802587a648c200dd1c9003600941a9846b061a015c9d9881080af00941a9801b061a11ac015805f00ae091c7244057803600941a9846b061a015c67f908680af006c012835308d6017c18680cd00560c7c010860d08d615342c392b109ba08fc13f8405081252541ba805702da026406f405f804a0d4c00d830d0056017c03b82472892421a02fc025003603340b88b1700560d4c186817105de0bb418f81f90c1a15342c392b1048608fc13f84050b5a106c73b805f1a1606bc66481dd063633746f48a5915162a6c6528a7e82e30d4c18682ef05da479c235834b006601dc9364025a39200940b880cd0036153440a820d04fe169c331830d276620a2106c5870b12182c20484b482e3006c01280cd0a9a20540b8823d04fe169c33186b7096505c68e6858682d715348ab827f0b0d0096066802500560c7c2a684dd02d6132440a81f9003605c42d38663061a4ac467f90870812103402b8bd10a6e13ec0738d3f1a82469c5094171819a0094015831f0a9a13740fc801b04fe464c2c48587061a10343148663049e0ad49ea8ef90a6e13ec0738d3f17c505ae2a681f90b66455c13f8589081210347258567049d009640a81f9019a0e0c00d802b063e05ac40d817119fe464c8438243048e09fc012805707a214ec64d8c0b03ba03841069041190a4e342fe8cdb08020ae41ca89b6841b37a47298df920e639120b8c16b0a9a033400d802b063e07e418686630b4e09fc2c4820d00f209242058c0b06360e0c6f483c902e1083613f824f27a22c5a0b5c0cd0a9a1bd48ab825704fe36ac2c4862900560c7c0fc86450b6605ac342840b08b505ae2d9824f27aa3be429d820e819b006c00240878672074419f40259a7e0c6c6a08a0f12ba27f4a4290f51391006e8e4802b010e006c1238b528037021c10680cd00560c7c0fc801b099204ec69f81211a822bcc4e485ef22d629ec540883d151d006e066801b047a0f3c11f802b0486021c264820d063e04ec69f8137060a0c0409081f90c4e443416583ad09ba4de4486833b02b2066c0b58103082a037c1e183bf08ee18a427d8d85004a4e0496840259a7e13948d38be88037021c106802b063e033409d81370602189c00d83f907821024440401b819a00ac18f80870276189c18084dd0a3e093c264820d03f2105420182cb04662ffc01288cf0a62006a119d0051b6e0ad409d8185060a0c04090854d044e09ac12b91831df206ac0ac85870c5208cc579868f15d108ce69f8309046619747788735065a2d32119c64d0fbe1fa439687730e8a08ca184cc911b7637f48e98d6c8467213c1968391169e08cc5a342cba21a325c0124087841a03340158301063e07e418484e300f2092412393e30bea0e0c09d85710822100c2029005092a021c04480910d8e0b2c1d7449582761534012822704d6037c24a8833063512561c18de9092a05c2271c13702762c5a1e7c403102a0092184c20d019a04dc09d802b0612091c58b4309819a44340158301192e00942018588841b244c01541719d423a7c6fc8e1b17be4f82066c02b041a091c5a9802b060208341238171063e0c1461c83cf049201e403b81f90612039c2fa8411080a44ac1c1854d09c6146406688c1044e095c5c7456ba6922e8a28cc20713fa14546da44e3882210148958383026a138c64380cd0c164d0a271d22527ce49042cb86ed1d36176c72a4309a10a17d4895841117520c221e7d10d192e335c271851882e300ac1068247049201dc1828301063e07e48cf83cf210a05c45a990851a7e2fcc1c18bf505964104642938d19b610042b54bf59a8237a45074bf3824244b419d8cf106b23e9c29c831b1bd235045fa43cf8056083412383cf0beb102c2c443cf8c4e00ac2a6820d00ee4c34305919f27ca18a4123824900f20c7c0fc83cf283a344412b86450bea2d4e20685888c8b0e0c1658c85271a2d4c200d49d0b1e4f6420094670e7517d66f483831406039c5ef43cf8156392a066c0cd1aa10c261c18d4115e627647438e9508823432106c1f9079e00ac180854d063e189c1068135027a0c241ef83e7095e12b468186150a0618a41278815056a00cc113826b04ce0b7c77c85f50c8a480427d8c8f01ce18645f1cef11f3a272a322c38324ce19143e5d22510ca4f9a2fac2b50bea480427d8d85191d17d61c1926717c636142fa430980561534180820d026a) (ReplayFast.packedGroup 6 0x14034414180ca052498b40b3a54e24bc48d8265070101a600d802503f20d2a012c025063e232c00d40258c4e0094236862700d20d4476d802480d3475c0fc80d3241227242728a0e804b01a4012402ba71638f2012c0b3005600941a9862721a248240c0814101a6052a0c0c0b300560094059836f0c4e0d4c33285b5030204c409b83070c26183430882ed044646d4200820f03560c1433885ad175250c4208420fa7c60a24125418186a60c3a0a0c02501664eda043cbc7141d0096012806981663c3a012c0b300560094059808705da0bbc0a08068810f050401280b301a6167c6768087066a48240a5d3250865050601282ed0c2602cc0a0831d1a2e0c0c9d98a4a828302cc46580250c4e021c1818023010e07e406980250242218c1768300810f009417686110c1a02cc2cf8451061e198c2d34069828201342c14025a64a009410780d30302009405993f501a607e41208121214204d409e80870c7e0b1415740258482052c9048627184e02cc9fa806901a6232c012414b848204f409a80b327ea189c1658efb0c7e12ac30a814b29363cd2180d0a111820aba165d1d703f2034c120812110c602cc9fa90a1055e02cc18393f5026a04f40a580b31182198c0188385294a3b14135824d074a4fda120c30b0167475c05982410596034c18f9209027610ca120c01b01660c347b180b31cd6034c18f80b3059604ec9048d3f06a60c34180812103f209045ea84a928ed0c360598d0f23ae034c18f80b3059604ec09081f9241209045078d3f079e0774a3b8477224645ac5ad8b1a859702cc1a98c81016613440fc8353092a11ac00d831f01a60c34309860d05da0ebc1659209262a10cc6808401255d125626880b306a6006c002830d0a164e5c309860d092913460598353003600141868ced01a60c7c05984d10596482421944d1800a02cc1a9801b061a183417791b500ca06a498b93e3060a106a200ccb70ce502ce8e491d701650c162988670848310045cf40b3863e034c0598181a412009669f8a0f13b2282c4f38025140902ce1208121016607e418f80d303020abe10389c912ea27644ae82af13f9060600d818109aa47720c0c241060a482409e830101660c7c06981f90302443402b826f1a1106060c08a0f09c61344272ca0507822fc2271d46114150906069831f241207e450789751392281415c861b1de200141e040b39d1a1a1405880b3049e032400f824089a329dc51b8b7717162d340ad809319a10e062878380895307743e490ef1e79129e0e58674892b4d9c714447794f62a5454084a9151d11461388f2101b203745198678882b4f2c0c181d30ced0f3e69f83cf08032e549c68b9b16ee12a45c043cf8cba3cf43a2839714da0d6c53243c987de441a1e3c5a70b52154c21c43c382fe07440e98674878326dc1ad89a2875f144c9e04395a8a6014414740d3a412034a1c2d07f0b49034e8eb80d280d316bc03485e90c124f3c9fc40879a2e021a184c53f0afd034e0698f0f06110dbe2858d23272e4ec4018802106dd0c260fc801b06120d2e321854d0b0e190c4978c230ce50cb65988595165d0ba65cc85970b2a2e4215ed20516c9088e111867281a7475c069420f8036338c0fc8e930a26144410740d3847e006c15e8d4109920ba40b891dd065a44341a282eb01a6015c13788c0865b13248ee8851061318bc16fc2df28de32ba16fc62f1bfe32ba16cc62f0c910526029814885973cbc408813b06a64ecc18642c589aa41da15ec23f1a8213243138fa9060a0a82034c0690ce108fe8eb823e852f476c6a0425ba13a163c323859728fd05ae321816a847f350431793d9195d08ce2a68f30841f3fb446a420d8aa6190c1e38584803319bc0b980190c29033616289a28037475c00d409996c22bac5a240878296497202bc33f010e1f8a00dd209003607e4015831f00ae0e0c10780cd15e608341a885b504b648d411f8c41136e0b7c1198098847f16d412d8351047d08ce11989b7140a186c79d82c5100245f459c423397362e545818b4d0b86186ca2b420d84663004606861b041908ce5798233180a15ac54e4233841a186c5ae8b67151e2e547998808819b015c00d802b063e07e406683510b6a08ca11fc4d501a6099c4604233846628441398a0905960af4501859324ee0e148e08daf0fbe1fa42e585cd136a06e43968745072215a407888d711b23d6a119c62f0c3208fc317861925c608cc6f18619165e0b145b14233916a2e42066c01b0c5e07e4015831f052e03341198a030b264c62165cb99241a2e4a14bc1f900560c7c00d8eb904670a5c1198a08852f18bc06642338c32378c119420f80ae006c0fc802b063e34fc14b83510b6a083c16582d916ea0b7e5d182c516810b6657983510b6a34fc16c8b9f167a0b145b842d99a7e1a4a165c5b51a7e2e6c59c8b6d058b3cec32e873d0e6a15a215ec35f06ca2bc214bc02b063e34fc02b801b03f2083c5798fb51a7e08365798be105b23cec3fa865d0c661c9439e88010f4e1cd476c917d15322e7c59e8b71280a35ac2ba914280bf13ec756405785d6083402f8297003600ac18f820f057a0aac02b8bcc857b083402f81f9057a083c015831f1a7e006c16282cb05b216443198b9f167a0d945f28f9c85b32e6c6038b3926c62a52165c1f900560c7c106820f1a7e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x74c977431f8fae19743d4872107450b5e76586190fea3c9494593fa84470b949f641e591be294a00dc01903ca0d4c11182d72412006c3178caf265e2c9c5e782e309160dbc8cc8bef0a7a475c5f68595026e2faa16bc2232412006c31781e50c321fd490b932f1b0a3c945dd92c7164d088e904801b07b607961a9801b05ae4824317837503ca0de487391d7065a0dfc50380910c5e186466a87f525e2132479281210446333425b83ef1d9a51bc11e92328447186418f8595177e02cc48d933b04450c16178830486ff0d4c0f2862f23ae32c4196c2d70036482430c8b31166a32bc19680b312364cec530437983ca482416b801b06a618645538adf23ae2b746588adb0166246c99d8a5483cb482400d835303ca26721bad20900360d4c50d801b241228ac17182d70c320dbc5268cb123ae292452380b312364cec50a436f8c32443c1b282350fdd0d4e16b92090036270a11aced50e4608d218fc64727e22bb2112d0ab1ea240ca0fcc2b9195902cea0e80b283cb18c46c284c90c3214d200dd1d7003607942cb89d683cb006c0f2801906fe07e46588b09144607a486f837922422c141e88121220e089458341f985ae32c457a401b85ae07948eb8019003607e418f8353275e0b5c904859703f20dbc17186310c8e0e549678375147207a43778b4314fe48cca0e823119662d621bad28f147d0dbe3188597148a28e41b78bbc86a7165c4d0431f85ae165c5c641f98b26165c9bf8aab11722b6450e8abd1176077c0f48ae7099e3e1c8b284fb06b22ec200dccb123ae0b5c0f2837907a60f4498c801906a60e1420f9121024207e48ea801b074a07a41ba854d063e441c09b431f963245b418f437586ea2cda1d2ca5f16262ca409d910710a1006e514801b144a441c51341f983f22c721c2c01915562a9450c81e906eb133c18f435396022a8457d8af708f644840909107105e2be20fcc121220e2cb451791fd164907968eb801903ca07e42cb8ac10b2e2c3451d90e7275e2e9a0fcc1e506ea00641c283a5083e32c416b8a5d027607e498c8352874b07941c291211962288c0948b04870b079400c837f99622a8a0fcc2d706fd07961ba80190ac6482431782d7070a07e41d2836f09aa165c16b8b0103ca2cfa1d2c5970c5e0b5c30c8f3b0fea1fbc1b7873d1e4a1e9c7d08b01145a3cfc578813b14c608b41d1c2ff05f204842fd85651a7907e626a859705ae15c450e8aab157a22ec45c81df15ce079648d853b06b2077496b41df8c3249fc1b28ef103be07940fc8f55053611bc66543858b2e18bc30c8385072a0e049eb8bcb05c6246c919835904623dfa1cac5970c32443c79d87f50e4a20047928f37072a2dfc9eb836505c608d21cac3d3228e440424e8a2d2332156c945438595920e061e987ac86ff04ec05943798c3219242f98d8086eb0064904864705b2165c9fe8adb148e18bc51c8b4306df0b8c9d6435395862c445bc8a3d16aa18c4171835b21aa1fac0c38f52864f14fc19342d785ae0d169048171a3ae05c219ac5930b2e2b6c9fe929d15250c9e1168326863f186499e431d8b2e443c187ca9b253a2cfa135c26b044d0c3691784b921650c2e9dd8cae857f176c15f42d78032237c904856305ae0c2c186859509aa28044c3899d012218643fa8f2510da47cc0908493096e0fbc9e1823d28a90c369048a02861708cc164859713424b3c4b942d791be48242b193d9061632e416b89868617237c2b1920927b2165c68382d7059101a648d9493246601a41bb884a85af46e449193d68593165c4c5404185ae0b2402080de860f4e1c8ed841f24990c162aa8ce0860715348ab43018c1e0f2a177c55316650bb66f8865285d718d43ce42c7869a0b1a168c61b1cbd0b2e1da9158858b06ec6a442af81f643ca144cb9d22250526134901724d104ee134945302920e5400e91072172184409d90f6848318c458e42338c4a4e3a111ca7d14aa2854a0a8a60841f524468f420d8c1e152425a4065803a04e4032420183fe4f6c8d841f98c3234ca0f9c3a30cc9060613790d282ef4444657414b82b62b4a0a4d45300a60a3a09ec92f09da33aa002c395000904ee65f817c80af190c497867300ae407209bc643125e19cc2c281d90a2d04d61bc891a80d3348c0344131899e26ba069c611176901a628593e90402361a02bc54d080a11cc67e923e804b100c1ba401b945a288c23d882e8033006c9928025003601a41758345221a189c0a4805717f204dc00c862700d2009400d864305d60524886805717f21854098813b093201a417580250c4e083202bc01b0292015c0128643026a07cc26e81f9027a01a40bb82eb27ea44340698181041e243c131814a841f0df40a540d3804a034c034801b0292015c0f98643026a0bac0908627041e185209ec0252896190c09a8c271d6e01a41a28055027a0df46ea417786fe05da107c48506360b420fcc1f901a6009400d86430292015c09a81f3184e0484034854d19be1bd402882ae83e7009432180c4826b01a4175910d004a07cc09a943a8303091c2c0841682971b2c91c8588827b01a417593f5004a190c1a2862700aa52648cf917b06760dfc7db84050b12091c20c405780d20bac0a48057004a189c00d86431d6e08ca02bc627004a01a4886834505d6006c0a4813d026a153c13780568293) (ReplayFast.packedGroup 6 0xf9c394853b05423ea47258533211e06841ab8287060113be3a287210e6a3cfa272d0750681138e71184bd1ab506be2c883d8835706bc0d581112825050688984b3096e124c0a044d180320c8a262c37723e90a36146922e8957202417a44a987a64402167c4870c6613fc2659027059e19a44008803100e1dcc3bf879f2282131429580470f820ff4362449d845a415224cc61f23c9125610692d8890b0d3c7d4447789aa0a82236c4431dee0c4a22ac455211e3ffc0d480aa88d7117c21e87da88a34ef45ee44339cb634dc6b084b91abd10ae0e581cd23a1105e6b38d0488073cd4611929688031c842ff43eba8d625d21edcda91b8a373c2ed8dac879f1324795831a8797521450743c98c4213a20d2c1a5235d0ebe9ff90d8874325d44ec8143223602c466c895c872b122495b8ee707a24c7219ac4ff06690e1630e861f15910cd62949139245d0cb630e861f15890c7620e85aa86330f9c8d7430f89fe18d493590951f390b4e30d82d285fb0bf4667430d8b66032c2159184827304e41e443078c362082177c61b1dbd0b4611682d085b32b942c88ae2859f442481342ab890e18e46f2428d9f36158211ec61b1f31087ea0d8985088e25fa051c4cd1749019605180648403029c1f58b8283cb1ebc400830c83bf430c6d340ed8e5245a4150409d94f201d2038c8430b66028404e835520e2028404e81e51c5e00648d780ed085606940fb8070834b02a41aa911505de06aa04ec0a10b6602746a084c907ce0a8422d81a520e104f60529214813b35042ab93d91a8200642ab830680e33e241678265051901a62d9834925060802020c01911be0b6402082330aae4f64050813d00820b642cb82cd00e20d642da921b013a01a4317834f20de07fc048821f1bb6413c4c5864d0fbe1c6439682af1369010646f80a1027a01042648f2a80830104034813d05b202840ef84d51e55077e2cb81df15822b2468c8ae683bf165c0ef89a080d30b642ab813d0082165c0348c9c827b04f4a0181e4843f191c2ab910f055504f646f82d90b2e489416c859701420244020830f063215341a78643026a524c09b92330ce6346c11e837703f63c842d3813d0cbe140c7d1821e86330c74910430f8aae0cd2020c0a10586210c16c859713160cb405082d90aae22b427d834f0b6641c49ec8597008241bc7918335061e1ff41ac831900e2090c2c3437b8abe4922196d29f03cb0b642cb92252139077e2cb929d12e5060e1a785b320de38ec0c1924b238e07ec0f285b3069e3c8c0ef83a883cb16cc1a78f2320de079472b41838b660d3c1d58f230305087e10f8614863f3b341d042ef8222390a0c1c37706f6060c04f81e52375060e1a78183035d0b5e8f3915704de00ca100c43126f5060ea1b81111c8623440c14041814207fc2d98eeb1de622b4286850f008201c48dd91a1013e0802161c0a90b82486a157cfb32622504213bc2c31bed07962d9948083bf3e7c490915681430064050414b9d2215ec70f40a18296006c0ef80a104ee07942b183cf03be165c1579233046225cc94687170e460b261ba9306855f164c2cb838484ef158c1e782c883cb158c0a583cf0aae165c1d78a2d27fa0b5ca0e8a6283bf158c1e781e50296006c13b831f05de0abc2cb93590b26165c19692cf113622740ef432da59e285a177c31f04ee158c2cb83cf0b260bba18fc563079e07942cb814b00360ebc51682d7055e298a16bc5970aae186c116929b05ae0c7c9eb42ef9176287445c81df15cd0ba689784d5065909de2b183cf0296165c0f2801b157a2c0496782af14e9052e2b181e5079e052c1a5946882970f3c177856303ca165c00d861b0796052c2a6827722de0ba41ca8be71f550e562cb861b28190ba62c9859716e623a447581de84ef186c5a58ba11cc21bd45c4414b83ca0f2c1e7814b05de158c2c985970036155c1748c0916d60e5413b8ca10862132439793911e4a50545e243cf9086006a177c2ef0ac50f2e0a5856305de0b8c31885570b2e079400d861b09de210c5238a53146a153437a87bd14850bbe2cb91d71341052e2b1859703ca006c17783af0c620f2c421937f157a2acc0a592330e5e08c471c43cb803607942b18597075e0bbc1e58843157a2acc5738ad306b6351a1e5c59308620f2c01a937e879710c42d98ff51fa6114c9b98ac6875f475c55542efa3ae28720a5cabd156632840a58dc6814316cc1a38269051e029c05082ef010a41d48789475085616a21d2c25723ed0abe1a3826920660a3c1778085014e41d4878838f055d0e8e170822480bf017c66342d58a7e4aa2161c26f21e1079600c862f0036158c2cb81e505aa0b0c16a859728410e562cb85930c36293c60442c3869a09cc2d9838d0876147c11986650286341c61882cd185a03d4161871509050b5616a8ff283cb006c2b1839503c904de2a68136872b164c2cb91d706de05ac50441e58ac6165c00d81e510860e545fb8ae7099e0c3a1cac1e50ac6165c00d8843244a443a1c2d2cf1525079600d85b303ca0f9c26a8d3d0bf2116a0f2c5630b2e006c1c281e5253e2b9c59f8a3917950e1646f85630aae4cb43ef93d921c50dfe669864a86f31704789860321710dd61ac891a86df0d0c7d4860124950d4e3a38fce866f10c410888170c1e0cda196c4310b66123c1f390d927ca)) (q (ReplayFast.packedGroup 6 0x9cc1269181002e374470183d307aa084c1174017a302374470180490abe084c00b41038886328a07fce0b1c2e39c48a985d70f55009e0aa801d081a382c0308e0f08c203cc70a802f004e00b42078e091b1634d408481870366384c29280c319ca03fc7c68e0681ff01fc1ac8ef51eea381470182a9050a521c6fb827081f300640a140e180320512061c443269e3b82060c40d1c1502f60b1810b1ab101667ee8c888003016407080c30196000406480bd1b4640b470280c11912383c800869f0ede29a470b40f788be3832070c0c30196000406480bd1b4640b470280c1191201f402d84fb1c1e0384628843b087e110c7068e09077e154c6c58e1708ca0a6c2ed90010d2a1d6c3d085d10b9e06f48b140bd8182322401b80bd1c220004707852703aa1a5c34d869f0d461b9c3b78fc11b1603dc70480f9087610fc1ae40f99c1e03840638ce7012e11f469a845f0be903de0608c89017a384401b81d50d3e1dbc34b86a31c1e149c00080c708863b842358ce70bf1030605e8e110002383c07080c701ee03f46728da30a4e0304704844301f206140c681891a6a362c2e587e31c1a137c22f835319ed03e607b8ce51c1e03047048443017a384407e8da30a4e03fc70280e11dc21aac3b785ff09050306060840b1c15030607b8ce500fa03f46d180ff1c0a02f470880011c1e038407c8e09020610ec21f8e0d077e50c42a984df1b1606240d980c102c604140858fd51ab1030623080610a4e1b5436986cd0ede03043709047056e07c2081ce0f01fa368c07b8ce5017a384406390490ed21a8c6738d35097e3dbc6ac40f981fa368c07b8ce51c1e0384221804320921dac3b4874d0d4612fc2098651012e356424d8d35030a47ea05ece0f01c2171470580f919ca02f407f8e05020638242218e150bba329c3b58f9302cb39c41894103881e02f607c8ce51c1e171470584610002032c06480c3191202f46d1902d1c0a11b400080f919ca383c2218e090186032c06485c51c1602f46d1902d121102f66728c89006e383c23084c901c2077405e81030d4a1b44372875f0ed60ad480086950ba638240b2847d1f8210ec21f85fb9b160d76a1a8e0c82cb01f4707846100c20384628851f1e2a137c2fd843f1c1a13c46c58189036607b40b287a106ba3bc22fdc0e1018e339c04b8fe70bf1174e80086970e9600dc2218ce72246104a07cc0f701f232246d18fdd1c1e00042e28e0b01f2368c07d8e0508c2038406586950d3a1a7c3ad87130ede17ec240851f1c2a1f3470382170cce385c73885d28bf703ec70285ff1c1d17162e2805980b233922e2ce150812382470780e10886171470280ff191217ec288ce1708ca14422e2c4091c12383c221840d191211b42e0c4651c2d11b670780e11c2a40042ee915a800300047078e130a4a368c07e810104a5000670980011c1601646728e0f08c6038470b86151c0a03fc644846d1c1a10fc2fd847c88db385c30a8e0501fe32240808da300c2383c2e0846d0bf61f52236c6151c0a04046d181b901fe3224707846301c2032c2e285c908da382405e876b0f2a11f4283843b09be363a2e0cda300fa383c03686950b81185603e80611c1e118c070829b14421d9c3d08509038617ba2ffc5dd1c29016607d80f704a50006000805919ca03ec2ff40599c26000402c8c8901fe17fe702829b1c2d17ee3b580bd8d32400202cc0591c1a02f4707846301c2400434a869f0f261dbc23e848108762ea426f85070b92385a14ac1891b15016670784630bf61dac3b486990eba1a8c02c8e0501f603fc2e08ce480b3383c14c82951c0e380c2ff8ce500b2382480084e18816322202cccf71dc2137c270818500b2362a2ffc0f7297632222fdce0f01c211f421f8ce501f617fc70240019c1e384c23185fb19ca03dc07d80f91c0a17fc6448da31c1e038402d876b0ece1a6403680011ff917ee7078e1308c6038403e85fb1ab201740e187a10ece11f42218e09097a102470845fb9c1e384c23180e10196032406185fb1b4603f4a5f8c891c0a00dc7fe869f0ede17fea518e148bf701f47078e1308c617ec036805b00f232222fdce0f01c21a543b3847d08863824205902f191117e669a85f58b9638322f7cd8b0b9b453c6ac45cb830a06246c5811123b117068008c888b5318fc94b90530ce51626310883e835b06b412b90a88a27322c9dc8032880724e494b8f3508061624289915d081a093a2d2c2b9257d047e8bb8c211bc23fbc08f459fa00e28ca2c7cdb124f50abe1aa861f0fde3cf432e8fa103ba0aba06bc0d702423ecc38b87191f421cf46f7903481af02a41aa9115035a077406b42af8e420aba2c2c4ef0cb9160654a801915c6187c59c92090b01160e0ee933c8653330c1944581a5aa2ff22bdc4fd0fb2049c3c781dd268115ae0758f708ad33a0ca508d64882f105c6b445679336265423d89a08acb276c508847b13fd154e278907e8a9f12bc7214549805614ca152c987131e0a944c5453789962612196c61b065914d64c389890b22262a294d25f0eed0b6616c8019130d146632380410645145e2eb91530ae6470c3ac80410f72166a288c5d708fd143637186cf0216058c281c4df0a290fde4518ba923fd0d5e1fb8caa844308847d943178c6e0c5c9d28f4881ab0d3c06a430189724712143c4d50c4a) (ReplayFast.packedGroup 6 0xde0358e09006e383c0268c890b820162026c04d003204fa01ec03d03a901ae0358e0b000e059207cc47320fe375c21d8ce501d211f2035c06b09c103de2e0847c81c3102c64480ef06d1001e00384d5018700dc07c4059806e001c28f81af28e629e43ed4037800e147c0c2803719ca01440cf819b1b46362c03f81b300b2382470780f303de1b9434c94731912030c708840d01c2382c6ac806107661184085824c8187001c01b8ce5033e132429d4059806e33940cf8da30336362c0d98185000e147c70780f303de1b9434c80590186382c01b8ce5033e001c2078e110a7212fc1bd40c389c200dc672819f1b46066c6c581b3000e147c0c28e0f01e640ea021c43b089a03dc23e4037800e061428f80431c12030c64480371b46383c087c0e3200208bc34d8e130dce42ea04ace03012a381201bc0c3008638240c28007032a362c14a8c890a3e383c70a81bb006e038c05e9001087610fc34a869f1c1a1b343b7943909be363c22e80ff9c2e175c24040c3808638242078e110186368c2058e0b20160f52061c00700863824207937c8087010c0748e0e80870614003851f0086384407f840d1c1e382c23080c281ff06146448d911c1d038626a80e0808713240218d5901fe043c644811901c1043e6c580070a3e400434d86e71f82402c6d140ff8b9a010e2648043030a001c28f84bf097a382c70980ff032a368c64c86e30d46025c21d84411a16383207fc043030a001c28f8c5301fe10ec04b86a70dce32646d181a11f5103fe6c580071e56010c0c2851f18a203fc04b86a50d421a9c7c286cd0dce3de40b08c99232e26ea07fc4431c1d02f680080e31f9901ce14980de80ab01cc6444007800e384407f8e0f00aa149c6d181c91c26073405e800106ce106207fce0f00aa001c70885271b46072470980bd08ea05547fb405580aa402c6ac81c91c26015407f8e09000e384425f8e0b077a11d482283311fed01560e48e13017a368c02a80e1036a356202ace0f1b4603fc7048055191208141c3810f19c90e1e07980010e720da621d844d1c1a117c81f42059912383c6d181c91c2603fc7048185045e0814672422f81e600dc80086970d361a8c373809722be3f0421d85fa840b061464480071c22383c0cd8d8b036640f20e4c0071c22383c05e81c9030a08146ac80e119120da41178da286d3081414ad00b1ab108be0dc903c840b001c11741c9800e384407f8e0900aa02f477f835c821f02f48cf829512a90276079809c81ff001c7088e0f017a03fc709852108c6043c6d184bd1ab2038464494730a461a7c0c2876f035e1f6a087c0ff1c26001c7088e0f06ba02f400081c901c2043a07fc0071c2202f400080ff1b46073410283679cde082c89983ce840b000407f8da3039a383c087cc89075e081207fc3d1000e02f407f8d5908360386087804d01c103fe07f8c89036b06d40038e111c1e02f400c814328260614088902b1b1614340aacefb063503fe70780071c22149c07980bd28e61a6c3738c99030a03e2003ce0f017a001c0aa8e0900d632242068e0b1c2a0ecc26e864701fd09360798c9901861ba4672876f002e11f20d7c0010876110c39c8ce480d701ac12841559b4606bc1268d5900320552126c4091c16103c64480f3017a130c26e8e1311960d9c28a84df036a061436986e72872355c6c5838d02e60e1c0738e06835f02f407c40079c1e02f400080071c12015420784091c1606bc7fd8eff049a384a0d7ce150122383c64480ef1c1606140cf819519ca362c01b90010d2a1a5c36686a3012e457c21d8e0d077e4ec42a78155020a35640dd84c302c650cc7094007817a001c644840d1c16385400c83b308c2050c0c2819f19ca010c2218ee10092164c35283130e9a06ba003c0bd0002016c07794730d2a1b0c36683af1ff6050c10382051c2606c40e481c70396118c6ac8d8b000e381c0858f790a120da44d784fd02d10ebe0c2819f1b223392154c2e326c221b20b2c4131c2102f670a8091017a3844707800102ca0aa41f6846d08160ebc2418405095e149c2908da31c2607341058ff70c86395a257c9f713fa165c8eb92248907384471e802b01b6384c7b7835c875f3bec32c848300560eba236c0bd08d90dee7eb8d58855338447078e09225610445d48e0d087a274429385211b462eac70941659c2a02f4708872907ce455492a860b1c12195c00c82a9235e37442af93e707d502f6707849b095e382405e843b06f632242068e0b1c2a05942c9c3b30eaa1d2c8f48dd08a231444a368a048a23164c713437b807a51cc34b874b07ba38542af8dd0817b132470784d9017a2764317864d0fbe1c642578e090242385400c897f195626541bd89d2817b12bc70480bd1c160ecc03080010886339402887390336362c03f8017021640146ac40bd895e3824000840d1912385407794730d2a1a7c366876f0a22110c21e8ce51c1a1e5c39c8ba91b4606140cd813309be362c8fc8fd5036602f22e5ce131c16171625c8e10890714549d48e1288db38447058413897e12e46ac8fd71c250f5625f8d5886bb12f46ac43538972382a15bc4b91c250aa60a1813f022a12c2142cd9b04a509c60ab8d58849b130c6ac422f897a38420f8c1571b450556087854e828b3b4477e870e809303a47df8096802f3854000843b015e))) (q (q (ReplayFast.packedGroup 6 0x1af4024812f1c120614a3d404980021a0402480071a6a002c6c58109012a3394708901f030a02fc64480c3a8e6383a05fc08b00961a148428263085a41d478b4073839a0004340804909be0c940038d350016362c084816902ce02fc0dd81bd030a356470382ad06e6385c7028f070412383c644851f0bb61fea024c32508e6002c6c5809519ca38440038d350002375c7048047094201b46d180490d0101b60848187239e4022024c0071a6a384404a8ce508e6375c70484a1008e002c6c5810904da380c024812f0d721be403682131ba1012604a8ce50002061402480ad004241fa024c00b012a33940c2808b085e012430890750e6e012c125404984da0d0487b82ad0d0a092a00ac01d05e643dc055400b812a339404580011c1e002c709847309e2074c06f8293002a0614677817f003a046c05680ab215610ec13982ad1c2e381423282be802b383c708809519ca002c709847309e2375c70480071a6a128402381d30002022c06f80491ab2041c80f86b90d821be43a884bf1c162ea421d83d7002a01b489f81971b46149c94c406d85260c9413682611c0501260058e13022e3f52005ce0f012a3394708803f0186040c0cb8da301ee12f46ac81cf022e002c704844d011603e2005c0f30a4206e40f786e50d7a1b84045841d000e34d4000901f0012002c024807300d9040e061809519ca383c01f8e11000e34d4842844d1c1212dc2508950818702546728e0f007e38442908463000e34d40c290850876113470480470942030c23e876b0e9a1e141ee80a109a5030e7078e11030a00fc0798da301860d7201fcc8901de00fa07cc04b27c6099c01940f7878a0d4a04ac0071a6a025404b8da2812b001c69a809501c7362c0c58012812b038c04a8e131c2203dc7058013030a1aec1ea40f781c6025470981cd00021a042398c890116001c1e280f71b1613c400981851da605f40bf801d023609b4865811e81ef0f140038d35031606d2071c0e30816023470880071a6a004c0c2818b1b16030c6ac84bd1c26392c68540e39c1638440038d35002606140c58d8b07aa030e35d85331e0102f60038d35012f063400940959912038c01f406f88ea0f145d4843b0002411403781150dd21dbc07b8e0e80df153428e9157200e246a024ce0d08e20d4a01fcc891c22383c0038d3500723ff434f876f0a42118c0614013800e34d408182510026102c00980951c2203e40038d35007e382c04b843b009204bc35c86cd056e0efc0038d350aa650c46c584df0efa36246d181bd00de381a024c0970876383c70584610026025470880f9077e022c02480010936054c2ab8e15017a12e425f84cd1c26356423981d70b62151c06f93d51c0a528c2ee876b0f6e167205ec49b1c22147c23d8144812f383c7058461012a384407480071a6a00fc04b86a50d561af43b780bd025d03e604a8e0f01d2001c69a803f1c1a10fc04b86a50d7a04bc0038d35007e383c7088e0d087e03a404b86ab0ede117c05ec4cb08f9025670780e9000e34d401f8165191202547068f6d22bd02560b28c890992004c70780e9000e34d401f808d0812382c2d180bd0f861a5434b869f04e61b347b2876f025e043c6d18155035e001c074808d0812382c2d1869f0ede11841df808b0a6203e41b8809482ab368c2048e0b099211ec0b08e131dda38542398ff91dae232c7388580821f383c0038d3500260f440aa810f1c26147c1b892b70efa362a0b2c40f0027383c7048ee10d4a1af46c88c89000e34d401f81651c22004c24f819f025a030477086a50e9a3e4c350844300fa01840ca83b306260f6433d863904561644173823c833f001c69a8103820e04242f740139dc21a9435e80e9007e040c009812e82cb3b8435286bd01d2128480f80130205012670780e9000e34d401f81651c22012470484a11dc2040c3528013047501262ea8e0f000e34d401f819f1c1a10fc22f8048833f067c0b28e110baa383c0038d35007e0724709852108c61fec27041c9833e05947088e0f0392368c293810f09c107260cf83bd09c206d604580071a6a00fc80080bd08762ea42a9809589be02546c5419f82ca38442ea8e0f01d2001c69a803f011a382c2308049087610fc706808b077e067c6d181b50aa613b4a188d8b0966137c0e48c89012a168a0e4c3bf1232054a0dace0b035f384c2618270833f11840038d35007e012421f8e0d087603a429390470eda1b9c0f78fc10372362c2a98e12832b11840cf416582ca03042ea8e0f000e34d401f8461032a38240cfc4430091065620781658baa383c07480071a6a00fc6448d911c12400405e86950d3e10ec21f86cd0ede383404584091c161184240851f02c2384c1b894311b16137c3be80951b4505863ea84c304e2368a0aac0071a6a0634292810e812b001c69a818b02121a5434b86cd0d46058c0038d35031600040df81bd1c26381c23989211b36025208cc0f11fd103fe26185cc806f00dc2058e0f191203bc0038d350072147c7fe8e150d3e1dbc2e080fe822b001c69a81d7039a074c6ac8da31b16061c64c4037806e1034128410ba8e603bc34f876f018712040268e1480d751cc53c846a80b311d49ff84f124661472026c5d71c2d00de7048e11000e34d42508e151dfa279c65591d7269a2782003c037000e01ac08a84b10185) (ReplayFast.packedGroup 6 0x34d4000840b191240e40708016801f00240098e09001e1712009c00b1c1a0024707852500d6004a00bc1852119004e644800909f6001c25c80ff0986009c708400980163834004845f1c1d002670b8009017a3392004c0171c0e0a9c0db800b1c1a020c0038d350012322402d80391ef900260048e09002e381c15380131c22102c70580611c1e06dc0058e0d010600040798527287e3dc43b7818500864232004c0131c22002c70680071a6a1284010805d0012356401b843d1c1d00de0058e0d076a001c69a804707ae1d243a787470d7e108c09784df030a061c91e8d8a8043004c70880171c0e00840798e0e8043002c7068083036e0a9c00e8c89076a001c69a84a1008e1ac435790910d7a1d347cb86e107ae10ec2208ce5009642149f1818504e6046480f8e050022460405b8e02803b016c0758f590079005e0098e11001638340038d350002383c05e80f30a4e339470b8017191200e403581d50ff6382434a869f0bb6014c37c876f1c0a010c057918104e6380c6e88213016d005e0098e111c1e384c05e8ce51c2e03cc00b8e0b001638341dc8e150bae454c7c9876b208d005e00080851c2e07640058e0d08ea037c1568e050bb60b2c01b40138026003e0058e0d001e382c1dc8467000e34d42078e0f1912385407980391ffa1a543a980168027003c7048e0b1c2a002c7068e0f087a001c69a804708ce37442af8e32801f002c70684091c120ed4707845f087a1034644947323be1a52005c0071a6a003c6d1800b012e3392005c0211c1e003c6d1801d1c26149423180131c1603cc21d800b08fa103404e8c88803b004c705800f1b46383c079800b000e34d400e840d27fe362c644880b09be01bc28f92330a2900760e980588027001c69a800f1b4600746c581870366042403f803f00920084707843b00263824045800118a201cc14980df03b20154703407388c20ecc03080f3008e1e843588fe30cfe1ae43a48f93025a0f64189822b1e150076010844f18a606740248001011600fc0e980df09e233bc89f801d015605d41be851c807f383c0078da301e6001c69a8e13007e06e429281ef030e03fc6c540498042383c0078da301e6001c69a84730852384c01f81b90a4a07bc0c281871b16130c91e8d588043003c6d180131c12001c69a80011c1e03cc01080db08ba11c42398e0b1c2600fc70b81b90a4a07bc0c28187210a02b46c58c89003a51cc75e809d02fa1a543ea84df0f26170c28340218092003c6d1800b000e34d40108e0b1752342c26f840d1b16202c644402198a60084644908500da4f8a010ce0f08c2004c70483b300c2012427d800f1b4603cc0038d35008e107462894731d7a1a5436686390042147c1b88d8b00fe04240d981870f8a058c804867b1d82122c17285431e4d008670780131c1251cc34d86e708c20184024800f1b4603cc04580071a6a000408a80df052601cc6c584f10aa614740178021079a105485c80ae80e701fc0d981870ad501260078da31c1e03cc70984630372149401f81ef030a42146448e0f0026042c704403f8026382400586e50d3251cc64480c100263824372869928e63224709800f1b46002c00380ff0986009e0138d58801f004c704808b0002383c0078c8900b603bca398695007e382c238804901be1a046f081cb1c26362c70384630a1201561538e168093022c707800f007e382c23881571ab2004c7048c8928e61a6406c8e0f191203bc02d8001050a381c0e082530b821ab4a568e02807f09c4230800b002638240078c8928e61a64077805b0002130c709853106e21a046c5829300fe06ec358400f80263824005840d1c1638541d98461001e164c00bce7107fd003e005800f19ca012c2068e0b002638241d98061000e34d421d8fcb1b1601fc0848016801f001c69a80e3001605446ac800f1c26070c0038d3500ba01f40098e09008e000470780e90986118c70584711bc210341498f5900a9004e00580071a6a00fc67284091c16004c0c6818b1b46362c0a88d590986003c709403f80021134039400b807e02c4005803788163822005c037030a002c6c580491c2606fc0038d350212384425e8d591c1e2c3c0f8403781620254672803f00960124709800b1b1638440038d35000202b422684b71c1e382429084a1016a134c25e8647006e356457f8f01030e368a05ac52108c6012c00080ad0876001c69a81090f061e147b2876b203e12f423e81871ab203d46d190591c0902c602485ca807f0124709803f1c1d0126058809519ca001c69a8e11089a38242508047089e10ec024800b1b1604246e880b5203e1b043a88e150abe0f7205ac0071a6a37447088e09094212dc70a856f0abe2d5c0ad8f1b176d02c623980071a6a002c6c58109012a33947088001017e382406180b1015e4f8c0c280211912407c34384390d7202d426f90368187001c69a80bf1c1211cc0058d8b012a3394000827301ee008402584391912374426f880b1b461a0414982651c06084c12f86fd0d32030a07bc09519ca0004056835518a6008a05fc09519ca0004039cc5323124234036c35500450126005809519ca38440038d35000201cc02484a100d901ce005809519ca001c69a8001008e01b6704844d103a4622024c325000e34d40058d8b02120254672800100da368c03986d10d32)) (q (ReplayFast.packedGroup 6 0x12e29980fd09b6006458580499a46142c02493e921c219da024d3e901b6142c8b881ff086a390201fd1d70032502426c803f13b213544fe8a0f099200840258447230e1e6a01fc03f2812136443183e700921254502404989b2135401f83e700320084025940913fa13242ab861b009227cc245831907d63b9c32e841d0e42423c17f81210af5013626c94090916012c26a89fd141e13243c7879f088e27641f385b31eed012ea0484d9141e132426a89fd007e061427d84fd13e600640108891136e187c86c841d23f2056424790c513b24cf445087ef0fae42c432e83d11f421d8c39084b528224264090829f01ca1aa417f403fa812136450784d513fa1324312895d007e281430d804b091e013427d8019013e16d48628f1313b23d744e4409f8042281430d83eb013e4ddc841409f92ea257486c841d141e186c4fe90db13b10136025940909b200fc26a84c9009a281430d89fd0fea35cc79283cb2106048400c802107d60bfa026c04b2812136401f8a050c3613544fe84c90b6a35cc1e583e71e31012ea0484d913e6502426c84d513fa122c27e803f140a186c2648ee71ae610741e583e70b66114a01fd40909b213544fe8a0f099200fc4f9848b09fa0064010861f084227640268ee68087187c3ec403f87da502426c91070242268c00c92f1004100f62a3940a804f0064010c017004202d40134037802e008405580279eae263200bc0270096005c4c6843b015602944c34017804200dc1768016806f008400b802112fa009c49c84db008602a2013c021004e005e00b8986804f009c4c682ed12fe009c4c680370042232c190897d007e24e201bd2930041009e7af8ad6804300dc05b898f004e25fc90489870156263401080b0804f511c4c780b7131618d4013898d013e49348564027931e009c9b5921909b6262427d803d016e262c4c7922f10021e943d983fb0ac102de4218037131e02dc904802700430084057c4db226500de4c780c1006e26340558f5f130d00de17684d9130e02fc01b80ae8183249c4c680ab2746261a05fd133004102f62a390fa816f263405ac0ab2412261a054d4470151009e4c094470a6e121c0138919130e463c1e9884312fd00e63b98db12329009e4c58027007a02ac01c898c807b0fa44c34027930214dc333898512fe087c3cd8773267e009c8ca40398aae2604a2389850cce262c058897f283618d429b848700721f3c4c4853512f214fc2e192dd0cd2200440187d30f620c441844039930214dc333941b288e26144be9223128e00f44be8981288e45ac652803912c102c64c5898508f6155c333898107a60a944c480af0f9e00f44be40af8c6a199ca0d9330806f02ac4c6897906ca44cc4be402192fa261c010898f12fe4dac4c484db006e2604056898b0cb622542a440ad87a614fc2c885611bb21e940f24037930e00844c79369115e3ef44bc40219eae008200bc0ab131a3d5c01080ab131a18fc79684c9015626344be84d9006e005c4bf40aba3ae21944c5404991a2123c883804927c90086055898912fa459c01040aba526186c3f89277131902a62948984814b25fc04f88c9131218b48c692fd260a493204fc5950b2e26244648986813b0e9c268409793b250b44ae40959ce209ea039d04f071501be3308607067d01ae21885b908ae0cdc2dc806b1afa46142dc806b0cca03ec995406b8b72115c302937b066e16e47f0918480b70e7ca0b4059a5b60fcc42d820c80ab18d427f848709961874935912326361f649738f9d036e03cc3c08465054e4ca42634053a7c606aa026c41d1e3d012e8eb898a80930144088819b027d005e4c2897d288e005c2c4852880874b7c00b403f899200da01ec36512f1005e4be801712f5008679a8359252e13ec310936b119626144c0853700423d2a01bc985006e4cbc4c64037a88e260401b8487130a506c21092b9131624644c340378c422614a2388cb00421dda013c3d1004d008600b897b288e260440f81dd24be00841a489830cca39b40b99245264628c401694510b42144a00bc985288e26043f78f3b1daa1f7c00b82f5131e24e401b87768043261429b8020802f440c00b403983ba069201bd4471302497c26481dd0fb21de4010919513060f4478d897f07a6009e655898680431f643c78779256e46a41e8812109fa3f247618d7302b2107421e81a712fe029404f8454802f263476789788027311c3bb400f86aa02a40d6883880170ff42a0857c80132b6c16c400781923f92000c0091b46005c21d80131c120004707800b1c1a10fc6728fd9077a014c0078c89000e34d401c80ef1ffa1a5c7b281851f96362c084812f09364bd41fc4017801e32240038d350072383c0778ffd0d3e1dbc0058e0d08be3854026847e8027001c69a80131c2212840078c89001638341da8e15172e3742009c00f191200040058e0d0812383c0098e08801f000420580171c22383c0058e0d000e34d47048047076a10f425083d7001e1d2200bc40d000300246d181570016383470583b908ce00246d180011ab2130c25f8e131c220734298820b1c1e385428b8e16802751cc34a800f8e8e1092004c0091c1e1494079800b1c1a11a40038d35001e382c0098e09008e0ed421e806b08fa32243b5840d0e9a0edc7084013801e382c05e8ce50012383c29281b9000e) (ReplayFast.packedGroup 6 0x210409784d9107504be010808300fe424c3c887350f1a1d8c89984c909460f443c790e509121874310807d02521f844158813107e208c41b92bd2132213442c91ad0a7a1f42083d0f90fc101ee03d8847025e00643108145020e3ba440941458686063c8388021107601fc03e8f38825f00648998621025e051426c88e4828b22a403f807d224e063c7748870825f04e401041078032063a03dc019117e04bc4428929028a01a4481818f00f6249449e407b82e60d3c03d807f010601f449a92850c0e30ec61284731fc2041a0a2c1451266006445f88ed0fc23e848534145825e22142db893d003222fc30f8929010601f409c88ed00d24374481413980fe0204858412f825e04c600c88be825f01fc03e861f025e227c32e87d9224e1b7c38587651222064408f9418825f187c93189110ff224a4041807d0fe624f484c890300fe020419b812da16223b208fc3d1010601f40408281126611241f9890280cb183c249848f0922099c85c80650065046e08d932f1335046e99786310aae191c6c284af196103861a492f301c1028e038811b0146350208dc619070234c44ef40ff8b2e03fa070c139075a05cc0709075067d04666188c2d0bb630ca08bc0211f66002a08ad0cf0041043e17c8020821b00cc979813e821730bc33241099112494492984b2820f413c19d41058042088400541039b3619ca07fc019131503a65a1945f28c503162888a091402165c50540618a1e129c9f7405d81be19cc15685e8803b10aca07401189fe031423d851f0c6a03a42e385c900c210847ce87610a5a0db43f78fa10fb21d940f390a50cce170c36e805d030a0c9400e8093031236748408d771f063e0437f8011021a097c197401d8876112c68a801d210a325202ec43b030a0c94933805d0a3611cc23a80ff0312112c1e8801d1a72344c8428c9281ff03fc08190811b3233cc6cb41039aea33cc6b740ff897e3e046cb810502f5017621d81d303ae03fc6a5805d26523e040c88011021a024c37d40ff830a061c0c482c51a3a1ce46604061818a11ec07485c90b8e147c33380ff0a2a137c08181e703c2018410b851b18d6074c0eb836b187a0b1461b406188e611d463a8c6f010601841dc84268207199c28f80ff018a11ec0c28e35188503fe062847b09fe31da074c4ff0c6a31ec97340c581d2040c07f8185018a042c08381090b66199c28f843105d23c6c37a83d10c1e431493e8d4f26062df2083c10b01d2040c07f866705ea44f4400932d020e0ba45df410b81fe45bc07f854d0206042c0ad8d8d0f221e1c39a915704ae0cbc2f887ee821727b430d876113310426500861b1bda27ba083c0e902061e249968d8d17ad031607f80e9018a282c081916f140a186c6f689f281d3040c07f85c325ba0bbc40088070e5a1dcc3c4879f1b1a03a44f6866705d22782081c3e901ff03fc27f899520f2200499689d281ff03fc08388370205041e17689cc820713fc95d880120f2015207fc9d9018b03147b340e989fe132c24382cf094a38ac29540a58c820fda023c61d122e3bc2005c0471362002c07c87cf134e4cb44008107020626bc00989b9105603a401f89aa808f002c08189af014a03e42a28047135203fc4da80190042187c3e7939b134e07e44b240ffa7a6002a023c8c9001726cc07f8103135e004c4dc84ff002626e42e18633020e132408189af014a20ac413922f1002200c40288070ee61dfc3d8868d0f3e177c01f89ab0c3a45042958487232a002c24680470cd23aa43e9857f04320c4447f410781f2041c89989a6820f264408189af002626e400c80210c3e4a92081c0f909b644cc00c89a701f2136c00989b9004248244d88103136a14cc4c884fb104a3d041168964820703e49b589b3002626e44d3810326ca2642009c013135e4a4c07c41038c3e009a009c1031296147c05280f9020e269c10381e90025041e7ab80f88207475c4da8103136603e40528107135233141f483c9134e00644d8896500420ae41168558820f040c4d980f9020e4d1c4d541079ed626c42a385b10ada0f44222841d1145040e99980f881f700fc0ef40a581f203ec00c80210c3e00fc80689391dfa26444d989b90642269c0739259135a444c09082a9014a21b207dc0fb01ff475c4da40fba41226c44d580f90b2226cc3e7936b01f626e4201813681f703e44d9936b135e1f3c4d3861d10563cec40080e881f326dc8eb89b501f6165c07c40fb936e522c07bc0f701f348244d840f7936e18bc00c802101ee04c466a40f78c5e01244d6848b004218644c882e31dc632c43fa855b258503be30f909b0cba0ad439a8d4d051502fe79d88010e7a1fd43938365258a0e4c15d80be81d34a8402a40e5914e1272071d14510d9002e31c800a80e720b4039406586aa0192070c0890301031626782ea8187187c3bb40c186920ce205fc2e30cd6331c9568bad08de06e486340b782b60e2488240b5a3ee507413285a88163190493c85af250d02ae2d891b681531f9411682b90506187c38d82ff031a4cd2052c7170aea4e1204fc1c50bc101269f4850b009219da025d11b014232e2024c0a50a16012c0e580a5013e0acc285929700320124a2d409f8a1603143058e290092348c04f80de814b012408080a522ea072c062866f040502962858676813f03748bb817320c5)))) (q (q (q (ReplayFast.packedGroup 6 0x50c696406b8c3e3fc2007c121001d003600c8021010228140358a0f010625740548975001a03e430f833713b21fd479b84a90276279a041c08100d6283c00680f9003200848d1897507d616944d14081801a03e49ca806b141e25d415c808107220d944d1408180324ce4010406b9232003407c806b13b20064010861f140a02044ba8347234625743fa8f3709521fb44f34081940a0064010807f845a01be037928b134501be00c87410041003600c8021001a01bc507891907d62032037c9750032008415c873f24120faa008d209140900361af801900420b94008806f13ce00342dd8019004201ee1aa80ee80df004431291bf0032008430f858512b9004600c8021141e00444ae84ef10124e64505944b00bf4674502401186be00641578020801b501c4ae4005a41201bc006800500f600443ef86310c961654429859700be507444b406f801a0014037807b00221f7c318864b0b2a214c2cb873d05724dc41c883592412246c49b407b801a017c0378019114a01ec469939510ee222a03dc019114a003400887df000a01bc1c6811b24ee165c4958853083e2374059888a801b00348eb88d8801b004440087df000a01bc1c686470c62192c03f83650cd6331c00685710aea01ec0a68ec509a20002006c0110fbe00147678725001a02ec05c85cf0f7e1bc411b84bd062901ee00280110fbe18c4325872524ee15d4983807a80ff475c00280110fbe01fc4299277241224c203fc00500221c948eb8941003248cc4c582310591017e002806f00fe017c46280110fbe18c432588ef0e7a02041c8835912364824429927711cd02060378005056a235447582b90b2e22349ce88e680bf00443ef8725000a01bc04080830c62501439d864b04620ad409c805f0032235491988bb0b2a214a041c019114a1f8439a9209233a234a03fc0110fbe00140418fb9016e01fc040806f000a18ac8a880110e7a3f1415a85d911aa236205bc07f010201bc002862b22a200443ef8725001a02ec05c94050e7604bc7dc4083800a191c07c407d8c260b8417d812107c60fd483a407b803222da037c00500de010403d406f825a231c03e888f00de020a03ec2f700fa020e90488f880fb0014463863100fa23ec03f80830142165c32587df0e5a1e2409891a3218223d203ed20911f2006445588c700de209444740118d120016002801110310016002882300f601be03e80812005001600c8005002d008e3958fc48023047c0418011003202dc037802310f621f44358ec3031e1e4439a87e1249e21c2011c011108200144188023016e2184423807f0106425c0f486d70dba1e1c3a190bf09cd02de430801100fe020c03784d70a6613ec05b879109ce210205bc0230032063c430862121ae1cd400987e1004101be03f808300de1b6436b8f250f0e430400c8011023e21ec4588907025221b4466406f8032047c409806f1075008e43380111082041c4308621004601fc04184eb0f221cd4245800501020d441a38131016e002a098c8ab0fc22382083c1070f1e04c2083c011023e041c43d41318b6a2184399922d0289041e03f808309d50046013886105ee0044310818f21ae002a008c11f0022006409c886a8023004443086210262051c0a8892d225204840838cbd118505460248846828f04c403f807d028e00640248021217a277a0a3c01100fe01f448a81470e661b74864805e828f00443f0805e8263054484b86d71f421f84013405f8032230a008c11f000a051c02f887302a623ec098833700222382098c05f000a054c47d814711e242943b1813082a7001402f814702c216d4430862120e23ea447988f102a6246447c4153810601f4459405f828e218403f808102aa425c36b86df1f42441402f919d02ca054c0b188e682a7051c0aa939502a5059647593951261017e03f8081028e055484b86d71f42441476a86db0ec61b7c041807d213246740b2833700be23120b2c8e3272a24020aac147023e020c03e8155066e4e5443a887f0c36059486e888282cb21840b1c62125a5055608f8155028d058608f834702a2054c0aac871028a1cd4255415380fe020484b86d71f4244144154151800a20c20a3c5b510c2188408f800500fe01f40a3887311ee435c15188e111561f8439986dd2192054447941478b6a218491685b510c2047c0a38871135e0a8c454861f00fe01f43ec91270dba23940a8c191024244a20a3c07f010244147d09131004d051608f800500fe0204438910510e504c688e812c823f047c430412fa08615d40f1412d803222aa08fd41f0032008408f834900fa020440c882b0fc21cc4383828100f74824426400580f602bc002411f831e4082037c07f00fa43240104005826204b44428005113e01fc03e808105ee063c037834311da1f8439887330e0e1d8c36e8281219224cc488811f195501be002889f0cca01f404086270cbe18943308623117e244449981450e120a02002c12d110a01f4040834d046616d448881450e6604bc476837904d20014332862700de30a445f8179028e04a46154005910a01fc041807d123e424c3c886df2192001445f4145825a221403f807d0dba432415888be825b01fc0408145003222fc9c78603217204b20a2c89f00fa020406a8933003222fc80188da825f1f84098407b80f6211c43080192266) (ReplayFast.packedGroup 6 0x7a44f5402583a2074c8e840138026475c4f84013804a4e744fa8025002601ac02f807b13ea01bc2cb862f06fd01be059806e80f7046c9978bce80d74e74034c04113d9004e4fa801313e500964fa80252412004c544805f17b64b3c591402593ea0094034805f12da048c9048b85163e0ae4035859517ae01c6919823106ea4174983406b800a18c415c8123123a0c94692868b237a192c6f585e304520a9c1b181210fbe1fa423287030e8a0e5c0ee80f30d6a1bfc13090cd011a06342808a4080d3004c02f806924122a245ed8b5f171608b415c8ca9164501a602f920900d2048c2b1859506962f5a034ca8300e21bac4288a84804b27d402f8013241227d40348bdb13ea01ac2ca802517ad01be5eb859500d732c458f406980822c8c1718a89045a3ad450580258c8648cca498673004a0ddc13f405f8032004c56a805f0032165c2ca8acf15a2232432183f680bf004c00c8ad50c5e00640098caf15a9004e9a3863f0caa26fc31f92910032004c01389ed13ba27ac4cc82e32426019409b89ef1aaa3dac4b683c9139d004e00c80210c7e4a4449c84c90032187c02f801313ba27ac4cc83bb06b601948b5896d0b7e01ea02fd2910caa152c02f812100ca32ac9cf83e107e2221c83a92fa80cb447c4a9405fa2462772026c8fd18b209e46f34043808639442ee8e788087175c2ec8e4c807b00849d0810e806b046c050851f1ee50046002857708c2431a006c011001a272400c80210c3e155c0218a13009a268c01a80f906860ddc0a483eb250100d64d1804d12ba010c509803d141e017c49786430ce60d6401a806513b100d60218a1300be190c3398359125e13ec026895d00320084181916f006a095c4f9841d206a056c85b406589f60064010806513fa012449d89f280cb187c23d852d233646740c387352855017e4d18a0b007a006401082e3009a2574507800d139235544ba834d0b6a006401082e320e2279ca0a84870801013600c8021009a002c172800d13920d3c0218a130aae00f4507886300be01941f5818313b201a450580c505fa0c1c09089e7007e0502034c05f009a00344e480431426218c2a6892f0c8619cc78190eb0d6611cc67e406580be00344e480431426218c2da8065125e190ca2c82c680cb00344e485b52616279c2ab803d1416031418382c313b1017e4d18019004201340218a13001a272401e8a0f10c6017c4ba85b52616279c16189d907a6019450585610a7e1e8c24392a880cb16d409a864310a2404c68d405f93460064010804d00160b940218a13001a272401e8a0f251a355438e871714161d8c7d0892f0c8619cc1ac839d282240d40ac8257060647dc67589d90cbe513c20e820f011a41fc84c804913f901360218a13001a27242ab803d141e0064010837713460b8c26283eb1d6a246c50540438032008402185b50aae0fac03740439346001401e8a0f0cce155c00680190042187c42e932d0f8e2004021854d14160314043922f22fa3d1c193809e8087467439a80430652002a021c0190aae00344e480431a520faa021c019256a008201ec019004201344ba803d00fe281201ec5472736010c00689c905ba00f400c85b70741013600694031391010e006929f1391003600689f30086017c07c806900d6482450589d90032008430f8a0f0fea1e9c3ec8863140a03147858e59196a0fac1e889e7009a04ec03284b080d700442a680190042187c006804300d2283c32e870b0fea3c9402f80f9071a155c0358ba9042225d41f5880f1d7e02a417c835904ae257417080c080d700142b880190042187ca498a13017e268a034c05f01f20064010861f00d250744ba87f51e4a4f4c0358a0480d3282c02f80f92556010c90489750032008430f89d90fea1e9c50283eb093a12641e883d30242279c01f84b680bf00640109209101a0fac034805f104a283a034c0190042482440683eb0b6a187c034914b019901a600c9209001a008440683eb0b6a27cc0ad83a52161017e2ea80190042003402189d9241228148cd81210c3e27cc3fa87a70fb2282c0628e59196a0f444f3804d096d010e021800b00d20f0400689f312ba056c00c802105ca2da4195812122361cd48e5805e80d3010c42183c100160064010838d0c3e035c4078974808700641c680690692010c5078dd300fa09a41f590d109a2312a03ec0690086283c8ab8603263d010e03483490b6600344f98019004201f44f38081008620e44ba40438c3e45ac02183590f1e0cf419c81590c220c74849408180d20d2400c80210c3e218c12b826912ea0ae413e916b07d60d64655835707ca09da03ec0690b660472034c0190042218c4ae806913ce02045078083140a02a48ce89750e8a1c8403e8224810701a49d189e6810301a44f386250032008430f92d312ea02f4502865d0e4201ae94689a280d3257400c802100d2281494d92bb12ea1cf41d1940680d3006401081290b1d0036008800d142601244fe80190042187c03489d900d638b44f3406b801a284c024838d00320084247806b007e12cc090919b01c203da035c03f12ba01a40068a13009227f400c802122260a2408481211f5e42d40c98113012e43dc8cd800a80d301a401f912e80d30034509804913fa0064010838d13ce45bc18d84dd1416121c29f863900d603dc034895d040e)) (q (ReplayFast.packedGroup 6 0x1944b6822d00d200ec05889ef011e2662034c9f10b4a266201dd1d70075010e003883e807700ec00680192412010c5c48bd915a60194543822d1642004c3ff929c80870034021931900250196003806d0005017e003806c808700349048597163e0064567803b00ca2e1201dc00d00d20354001c0190076005c4df800312da010c02f800d00d627b448c89f112a6266403889f51272135c4ee80972799000e021800d00d627b41768953016e273c049806b13da09cc00c8143223e15e400140b78086017c006806b13da254c00c80b713ba447c4228043001a01ac4f685bd223102de26b915480d700ec00c801713324b3c03589f1104a25b2035c0190076005c4df899900cb01ac03889f480bf01ac4a989990076017c4fa8065275221a204ec08f0145019601d89be80af48244f6404b816e492a01dc03b0087482405089ec8077003489984d909b6004c3338515003201940a1832113d613fc6a2402d8aaa00b413782f100ae053c932403580322b7a003c043006a132433086210c4a189c003814326de104401d8405017251dc7c4831a8077010c01a84c90c4a001c2088627248a188418d90450a65001e01d80070c42189432f85e9006a17f408c946509920c6c299883300f2010c311841108ea037c05c80c51906012c62e40438076102c95980070cbe179c01a86210c4a17f4964809d048e010c6334035800e197c2f3803b0c46180c3008621006a31fc63182470b0e031201ac0350076103495986230c4203146334035807610342078035017a320a01ac03b081a4acc01a40bd807631c46368c4d048e1fdc62b40b98c0618049f9407d93be47bc010403b8076001c2f6404b8bb631e201dc007049e02f403e804b017231e46418c4d0076188431385db13160a6c31186251d66422c116869f18022f043b7862f23e2288205cc04b183d01f6025800718b9012e03e80070096304462d8571189252a434e82550f7202e203ec0070096316c2eb8c5e8097012c2ec85dd18f9012e03e857100960a6c05f80b9000e51f43dd869f1fb6313a05fc04b053631a2025c57100fa001c12a800728fa188402580b98b361664313851880971edc388804b058101f63138c1b0bba262c07a85710462188c31280bf0172012431780c10b322cc460187b70c9a1c443ee87e91daa1c8c03e930705320b02060c041202a304a05ccc1d1836177400386230cc2188432f86270b3630043da8753181e02e49b684090522305c639942f183102fe31086250bf902f6301865f0cf902ee250919a8173303c2af8c14816b2a442cb8a9a813b315494440358c4618840624007800e022432f8603011616aa003c035000d012e1c684d0806b1894310800d0092189c31186170a32476c8254007813a18843118625187e001c0d880b5182603ac0068fdd00921a6c02586e7030a07b401a81ef071a4fac90740b58c42189c63386230c0618043128245000202d463085770b16282c4a1802114020a744f140b58c421894206947718c5001e63380070c4618848eb80c4800f02743108c3f000e304c075800d00ea1a6c7c5862f00961b9c61a81851afe3262003c0070c061804122935d295d027604e80b90c02181406d81cd038e040c63284f5009607dc05a40b98c06197c9ea8621013a319c08086230c02037c8eb8ddb01890276310809c816b188c310870d02361142025c6230cc21884312865f0c4e050c02540078c06180406e80068097012c08540b386ca0b8c24382fb0e2e1c7c11a87790949028e79d865d100201f2047c61b1e76200439286330a7e466487e84c1198d01fe1da807e80e3187c9b2800480c316d405a405d8112022c82f405785e239fa024c04901464824317808e8093015c030804900ba01c4036864709a2319a038c05701663774a38405da42e48240248057016e00644de862f00ba2c5453e8bc1158a0ae48578647009201c4074405d8092006465793d70b2e262c9678a7e8093018405b92e90092015c3398ce30b5e017433883c70a1e45342cf81fd206217a41a4885680c3028405c829680bb16cc7f9806105b6017205cc3e9003502de05c80b7099a02ec05c40b7a41202dc02480190c7e48443218629017a282c5dc8acb163648dc5e140bd8c5232bc321863f23ae03a205bc0b9016e02ee00c863f2422427a05cc63f001902de31f831a809b23f4026827519f1015e904932f016e010402b8b270c6232bc8eb8bed0b2a04dc5f5408fa4de361202bc0570c5e4b2c79540578032237c02080bb016e199c009862f00ae0d3411985b504ce050c8ed808f23ce38bc37982010cca0f0ca138d830065023e323801900961c1442880b915b640a415e40578036015c05d808f008218bc00c88df016e191c2d9830d02d602f429d88330a664384519860b0c021ca40f9804b0286476c6a140bd8032199c00986470992135402580b923521dec3bc87210fce498456d864e8173191c05c4057a3ae02ec05b805700824eec16f40bb86de006a05cc0e9231902de0249209008202a69f38d40813f12e46bd4087810e388204bc3d124e901f63358cc708de0d9417187450e421a441c8839325162eb407881b900f9021e1cd814a81070d2413b408190be3d82002c005017d0156002805480ff001433f407d800a431a03dc38f042d01be30d876080d7199c009405f937e) (ReplayFast.packedGroup 6 0x1c000802d09f6000a016c02d002e001c02581ff10f218d4013861f073227e2016c00710f218d400b8001009607fc02181fb069e44cc264805309f600b2029c0070002012c43c801703fe010c0fd834f2266132402d802d1cea18cc029405b800e0004001c505006a4c84001402d83ba14ac89d879906b23b54917802d1cea014e23d89d4805b019c28180350676184c0394017817e237c4f2800700023d34306804b03fe010c46f834f005a09541cf833b067205bc02982390f163cdc00b402d800e012c0008f4d0c1a07fc02188df2266103c65580170ee21e1c029805b000e00047a6860d009600b40fa834f075234ac8f6405382b200d47e48f430a0a2fda00bc0072266132405f920323290006000804b03fe0d3c06640018002121c00b800b000e237c0258f4d0c12224c43c8ec5004e014c172815703fe07ec0ee861f2266132403590a30b5a031c9ff80670ad201d43b085c313f501d650382d11421014e003804b03fe0d3c013861f226613244d2830f1335005e0038879009607fc00580270c3e27e4057899e8003001c43c804b03fe237c013861f2266000403a801700a6404404a89f9133e002c057c7611419005e003804b1e9a182c43c81ff09f6005c9ff8095017501d60038879009607fc46f85030172014e7408e751d06175ca12404b8096014c035834f1e062412029c34f2269012e1a783b1059a001c0678035017e012c8a780af00d60d3c0c28019071a014c28180b9191a36cc6b180eb00ea3e946ab40cf869e0eac1d882ad000e232c7d640cd800e02fc013861f226613244ef830f13d103263e78006818f25cc4b7933d12d1031643c8006818313f44fd40bf800e136489940bd92c608b44ce40bb93f213fc50640b98a0a13f44ff40b7816a086c2ec8d531b9612fc6e040b59b7e373425c8dc880ef19c403b900f20d502c677e80068153076404240898c6a19b427d85050091008e6f9802309f614140ac804880cf02a4340404d8b66022402c804d00ce037a054c0d91e89026630f8098813740943648f3c811b4a8402a40818102107484c88a1011a02ec2c181a680ef19cc28140418a0a4bda006c2690b6a462c1a380770c220bcc2d580a9067a0a3c00680c701363f7c0209074815309a403b86110b6a16ac9ba828f001b16d409d842f0019029e15c87450e16452475f40a582223f7a050c0af000d027e00c80650041027600484b281230ccc039408b8012005a044c0590101021626f851c800713d4001408189ee000a039c4f900050166218800280af10d4001404d82da000a020c437000500ee0bc8002806b05cc0014033892e000a008c0f500210076949801c805b032402b401b805a00cc00d8d70806715cc180402d813e35c425e8eb08037138c25e85751d5d005602c802080274a4c003400d868e00b404580a7089a00cc02081110029001e0068007003500262478002800f017c05080130152475c026809d00260064050864700e6001c558898b007600d41a58009061500ee009801914aa18649034007810200ec050809d0026013426a86470c321fd479284d124c204846668d3d028218bc305860f0c26124c1f78663195e169c04880c504fe001c2a8840b04a101ce04e80131385013604e801301420d24039804d014a270a026c09d0032004c3238089010a226406783230099029605080130032261c0508081069201cc00986470c321fd479d87271002029405880b5057229845488cb11ef6031205ac0a10026280a058c013133a4c64956866b05c601c49f08bac814b004c050861901023cec39e84d521360d640528a0726e22672052c3491d924b84136890a81433d7c040409d81020d1426a8f2b0037020401d801a8103482411f405781ba015a009c0a100be004a020c4591a75005e27980028027010400991d7002e048c1168081044633ec17c4049a3f2000a00bd1d701fe158a009c0170236475c2ab80130092165c05a80a514c5012600b8caf0c5618c45334017823602848eb80170091004e05080ff002651040bb40138aae1a243ef80190025020608d80a1069201cc2b185970032262c04e808126b62684052c065259e29d204ec0a1069201cc12d408181420d2403485af002f155c00c80170102107c0918f7b193902064b1935112e5004e024864f0c963ee400985f30bee18c459a80811559026679d865d101a1cf439a8d6a812f39b400140478572011a011c02320f9024e11680e4800f001c18f408f800e4142039c00721a101be00384e880db001c0d1403b924e00ea02ccb69135d01461c184170132296c27e8e2480770034980803b02e2003201dc5b308ee4f1c02884d500760064076403b8076016426a8f2b28820a1a035c00709090166006811b00b202a2034c0070cc9015e1368072807700fc2d983e708b60f9c25884930c1e0a842d9845900a20b5a009c0491f7209043254003802600ec001805700d23e4489984db007644cc264803b123227ac4f889cf08f60cd405289ee80af00ec035865b003200ec03584db2266015c55c936b13da2be4171806d24322254015406d80ae2e1c01d800317123554a0f8a7080d7266401d8069226613644f6801313d600ec89984c913ba01ac037800a80d7001c2438003107e4ae44e74069937e015e02b8026806f006401b40658c3e027202bc01300ae))) (q (q (ReplayFast.packedGroup 6 0xc079804d1ebe005401283db152600849af80548037009c02688d5004600fc25880f300f612cc9288029004e0064929804900b60d64802804d0816005400d8e25004a02dc5088c4524b1006e01f80f3005201ec01184b324a2009c258801924a6012402d90050816006c0204029804e00141a480ff0052013c01f81df00b60c12014c023007e12c2013c0270046001401f80e901e612c492884b30c1a0f7c71e80d101b604b404180a501ee43a401f80f301d204b406d860d000a00cc1a0805322e5009e013808b27fe00fc20c4027807e00aa011c60b0201007e005801d813225ca004d1870f360472002c04b002a039c01f80050a3e0074281809d02423d7c004800b0192466c01b4009800a007401f851f0a060274090800924a24f7c077800b0032045c08280e900561c5c38c82570c1a182402d8ed50e7a089c17a839301f6044200ec00501b2039c01f8e96800b039c0024015807e007401484b0800b0054011806b000a14cc09b801f0821008e00a80d9007e087400e800509620024085850300ee105a00ac02710aa26bc06c849b05ee4e84011803f00a20054018815b02ba057c4ff850501123a746dc8e9910021c6401e8115008a38dc81540319b263654a088505097612f43978f291659005642a8159002a0484018405190aa012404e815902420052011c0bf135e4e8427d82f7093627fc31a80230cda200440487190e8a13bc01e81150726011407892eb117a266a01dc3db004a396408f40159d2e005201cd2e5014d007600e8031896600a630580e8803f0074259860b021100761ef8005003a101c82288af021500761ef900b095a04841f783ed07a20014674804d00b6007407e801900c6017401c81a1026600a4457810d0076007c028402989f607342818031010a03b4084806920c23c3430685eb044e095c2da800503ba01b4014808700e62bbc033886916dd00a608c811b012600a2039c08704422b845548d21017101b600281dd0226021c54b807514ae2124535405d809201cc0e684731fee1a0406780ed0212416c306826a80072254001405b848e000a026c249000500e60668039115d0016072800502120332002c0e50212017c02d803f021604d405584c903ba00140548ff700da027c2a6805d009a0064196923a80db000c02d815701ca16e40478ff300da04f46938cbb0332090c9a9840901a6162a054c005008605aa002c05b003202ac01f832d099207748eb8005125e13ec0938330800b006401f832d099215c4002809f803202a404f4005800a3d3a054c0bf0042187405489fb00e227fa054cb2b266a297a051c4cb015d027e075803f13bd01560548bec80670d1c07b4003a41200cc09c80c50006027c02a899a813f006401080b1065a132417180a301aa027c050853f01ba0aac1e985e50b72032a06ac01902760082051c0190042028c06a81410275035600c8021018603544fd41418b22170c74240a38032008405180a0827703244fb80d589fe035209cc03f0161000e00c8021016200fc001813913d2281c4d284870c7624fa09cc003018a283202ac055132d03561718365232233d418b4005865a035423d856501960084002856681ab00845088567065a028c06140afa1da4652054c0d514922cc47188c02806703ac0584031825a02a2014c033156a02ba00fc0310052007c041413788ea01de2039019092212c2000c00100ed0036000800c80a30004028402580020972003c025000d01ee000807a826b000490e410d8002043200ec001003a001a030c00700020182098c42b000d04be0008ab6825b00041c741238002489a08fc00112ad018e0008062823b287c003411b800229ba08cc00114b5039e00080e68227000452c411180024d52087c777000d042e0008df482134a440034107a6d6001a081d369000d0406329800681ff000497940f980024bb207bc001225903d690c800681e724e400340efa01a001a076cf1d000d03ae26d800681d33cb400340e58c82001a070c63f000d037600089bc81b300041c140d580022e4a067c001040503360008206819700044dd40c98002270a063c0011299030e00089c6817f00044e040bb8002272a05cc001157502be0008abe814300044e240958002264a048c00112cd01d60008a7280d7135c003406780022d2202dcfd1000d015e9789273132d014e0008756802f005c4a8403b800241b2019c001153e2aba017c02f007600cc83084e500ae0242025d347000d00e60009177039a021200bc017007200044de89df1c62265a01cc01900420004003801713d226f44ef81e90185005e0039293002e2c7400c8acd05c64694784402d800e136c9b580cb264d005e00089bd002e2464013899700ca278200bc019004227944cb800100e226f2000c007064200b40508001004e187c00b89550b1a266a00bc02d0002006405f80c90006009c2438017234a269450691410ee20b549048a06802f001c01680c9000244cc2648019017e005c5e99122802f005c013861f1dbd00b600b80bf0142032400180270c3e277c4f18edf13d1005e46f80bf13ca02840008027003202fc68389a1242627ea001c8cb000d00060038f57000e005c016800310f2012c0ff8001008602fc0ee88df226613244f4856513b628342978f6b0f3600e4503402d8006012c0ff89fe8007) (ReplayFast.packedGroup 5 0x16cc844886f12b100260018011012a02fc0919212800f03cc26480070242000c00c80570041001e001801901e6511c01080010992001c00582e50012037404a863d090e005406592b925463b8c38080c8802b0064010806f0122203411683e90191002600180f30002001c0058019000a511c01084c9001201bc00a835b0c7a45ac4b58487000625ac4069199254615741f48970802b0b944b1901b07d22672004c003000a03cc000800700160064a2380210992004c00a89950012266a00ac35b22d6026c001896f12d225ac21087d9204a13ec3b2815901010016001801901e6008400084c9002627944fd80c31342121c31e921305c60484683800513ae001c00592b91406003400e40078026025c01a8349026203e2002c0c313420064010806f0086007a000c00301e613240098019000a008400389e5018227ec4d092130002341a003c003003203cc01080050992004c00380dd012a02fc27e80010246038a003c003003203cca238021000a1324009800713be266c071807d00de010c00a896e800f000c00c80f3288e00142648007132e13f4000925b1291000600c80210086000400581212051001e0018019288e001c008806f008625ac00acc9f001500460018016800f000c00c802105c6511c24480e3024204a427e863d0002001c9ce8cb9256e47849564007800600844a292cf07d232e2000c0030032511c00980e10086000409880070352198c1ca400581e613240098019000a000c1c289e5018227ec59d89d6800b000c07984c900260064002812f019646ac05f4005800a00440018019002600844ef84890c3a03cc264833113f2266c31d82e31dc61c0495b40118006006407984c9000a0084a23848b09fa46ac4e68835132a038c31e82e3024a04ac006896922d6043c9568d731dce3b9495b8ee3037a0d840f5821508f201fa006d3cd27360f448bf40058032008400180f30992001400c832d0026003400891ab1399004624492b72572265431e92ad0aba4662006c00313be122495c89d0800b004c4fb800300320cb48d589d2800703bc00a88550052009c00a8023000a00fc07984b124a212cc205804d200a006c00180d10032016c929813f0d0600bc281800d004a010421980b51b42370c6de80111b49003601f80f3004e008c259804d09620f7c928801b000a00a400c925320c24cac074860d1ed204841e88f5f002a00ec0184003803200fc079800501d23d7c01480270006003412c80230966006c802804d024212c41e8860d24a200549298079068209b406f81db09f600ac01883db02220a3408f4031804201540498972805700a401f8023004e)) (q (ReplayFast.packedGroup 4 0x1600180010012001400c944700420254006800b0fde4bc47d0800e8003001c00480050002006401080110016039c06b4011800e003600293930011001e0018007000a000400c94470042003400583490022004c50392cf1349004e03887f50cba3c9405e8038802325c44bb806512c50036010880d017a01c404c89768013001c002800100320084004800d0022004c038899c8027004c4ca83651dba017c4b44013800601c44cb80ad020e267a008c9a5140e017c9678976801b00040068a0713fe000c4f4934513b50036001801900420004003800900e244c44cb899b1daa0232004c00301ba02ec06480cb07a6002405f847b0145002600180dd015a041c0504007800200640108a111342280c03280c2800b006400280010006004401081290286001c50380c901662672003c011025249d400380cd23d64bc42af8095133607a46974007820603d401681cd019d00164ad800112be031c00c802100e22522000c00301e6132400c8021000a001c00892730252520c171863d090e00044a780151972003400c80f3002613240108011001249cc09480e1008e251200ac003002200640108129002601f407984c907a63dac1698959045a01849e44001800603cc00380110032008426492730252121ca41863d05c600041f48cb900b2) (ReplayFast.packedGroup 0 0x11d72412000c00c94470042000406480050122197411691170129))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28655 : (runProg 6 (evenMask 217) (s28655,get4 s28655 0) p28655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h64 h76 h82 h84 h91 h100 h104 h107 h110 h116 h117 h119 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28655 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z804,(R (R Z4889 u12 12) u76 76),Z804,Z804⟩,⟨(R u100 Z1792 100),Z5860,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u121 Z2949 121),Z7567,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4100,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5275,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2055 u36 36),(R Z6705 u119 119),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3322,(R (R Z7766 u28 28) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z368 71),Z4531,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1317,(R Z5440 u91 91),Z1317,Z1317⟩,⟨(R u43 Z2408 43),(R Z6990 u116 116),(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3527⟩,⟨⟨Z650,(R (R Z4789 u12 12) u76 76),Z650,Z650⟩,⟨(R Z1600 u91 91),Z5615,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2655,Z7295,Z2655,Z2655⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z3990 u12 12) u76 76) u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R Z4953 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1876,Z6029,Z1876,Z1876⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7604 u119 119),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z289,Z4248,Z289,Z289⟩,⟨(R u7 Z1145 7),(R Z5314 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2151,Z6889,Z2151,Z2151⟩,⟨Z3372,(R Z7793 u119 119),Z3372,Z3372⟩⟩,⟨⟨Z440,Z4644,Z440,Z440⟩,⟨(R u84 Z1438 84),(R Z5485 u91 91),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2459,Z7055,Z2459,Z2459⟩,Z3570⟩,⟨⟨Z690,(R (R (R Z4810 u12 12) u76 76) u91 91),Z690,Z690⟩,⟨Z1643,Z5651,Z1643,Z1643⟩,⟨(R u117 Z2755 117),(R Z7408 u82 82),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4019 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z969 u91 91),Z5030,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1931,Z6313,Z1931,Z1931⟩,⟨(R u121 Z3046 121),(R Z7648 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4308,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1207 u20 20),Z5370,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u43 Z2202 43),(R Z6912 u104 104),(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3420⟩,⟨⟨(R Z488 u76 76),Z4727,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1499 u125 125),(R Z5508 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 Z2521 57),Z7119,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3617⟩,⟨⟨(R u7 Z722 7),(R (R Z4831 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),Z5776,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2818 126),(R Z7473 u119 119),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4043 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1049 u53 53),(R Z5216 u91 91),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1984 7),(R Z6542 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3206 126),(R (R Z7736 u28 28) u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z334,Z4371,Z334,Z334⟩,⟨Z1235,Z5409,Z1235,Z1235⟩,⟨Z2310,(R (R Z6957 u82 82) u116 116),Z2310,Z2310⟩,Z3469⟩,⟨⟨Z620,(R (R Z4768 u12 12) u76 76),Z620,Z620⟩,⟨Z1558,Z5571,Z1558,Z1558⟩,⟨(R Z2581 u54 54),Z7245,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3670⟩,⟨⟨Z762,(R (R Z4862 u12 12) u76 76),Z762,Z762⟩,⟨(R u100 Z1741 100),Z5830,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7509 u82 82),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3886,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z808,(R (R Z4895 u12 12) u76 76),Z808,Z808⟩,⟨(R u100 Z1846 100),Z5867,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2955 121),(R Z7589 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4191,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,Z5290,Z1118,Z1118⟩,⟨(R u57 Z2089 57),(R Z6808 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3331,Z7773,Z3331,Z3331⟩⟩,⟨⟨(R u1 Z392 1),Z4560,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1337,(R Z5457 u91 91),Z1337,Z1337⟩,⟨Z2429,(R (R Z6999 u28 28) u116 116),Z2429,Z2429⟩,Z3533⟩,⟨⟨Z654,(R (R Z4794 u12 12) u76 76),Z654,Z654⟩,⟨(R Z1604 u91 91),Z5629,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2662 u116 116) u119 119),(R (R Z7310 u28 28) u82 82),(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3994 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z869,(R Z4959 u91 91),Z869,Z869⟩,⟨Z1899,Z6054,Z1899,Z1899⟩,⟨Z3018,(R Z7630 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z293,Z4259,Z293,Z293⟩,⟨(R u71 Z1158 71),(R Z5322 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2162 u46 46),Z6893,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3378,(R Z7798 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z459,Z4667,Z459,Z459⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5489 u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7073,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3579⟩,⟨⟨(R Z701 u110 110),(R (R Z4815 u12 12) u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1654 u128 128),Z5738,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R (R u117 Z2769 117) u119 119) u125 125),(R Z7439 u104 104),(R (R (R u117 Z2769 117) u119 119) u125 125),(R (R (R u117 Z2769 117) u119 119) u125 125)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4024 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1013 84),Z5044,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6358 u82 82),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z3092 u64 64),(R Z7683 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4328 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1213 84),Z5379,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2242,Z6921,Z2242,Z2242⟩,Z3427⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4736 u12 12) u76 76) u91 91),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u126 Z1536 126),Z5516,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2541 121),Z7179,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3632⟩,⟨⟨(R u71 Z736 71),(R (R Z4836 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1701 65),Z5786,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2834,(R Z7484 u116 116),Z2834,Z2834⟩,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4048 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1058 117),Z5222,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1992 7),(R (R Z6566 u28 28) u119 119),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7740 u28 28) u119 119),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4409,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R Z5421 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6972 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3475⟩,⟨⟨Z625,(R (R Z4773 u12 12) u76 76),Z625,Z625⟩,⟨Z1564,Z5576,Z1564,Z1564⟩,⟨(R (R Z2608 u82 82) u116 116),Z7261,(R (R Z2608 u82 82) u116 116),(R (R Z2608 u82 82) u116 116)⟩,Z3690⟩,⟨⟨Z774,(R (R Z4867 u12 12) u76 76),Z774,Z774⟩,⟨(R u100 Z1750 100),Z5837,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R (R Z2928 u104 104) u119 119) u128 128),(R Z7513 u82 82),(R (R (R Z2928 u104 104) u119 119) u128 128),(R (R (R Z2928 u104 104) u119 119) u128 128)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3974 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R (R Z4902 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5986,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u121 Z2962 121),(R Z7593 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z266,Z4211,Z266,Z266⟩,⟨(R Z1128 u82 82),Z5302,(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨(R u121 Z2117 121),(R Z6854 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3339,(R Z7780 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z418 65),Z4583,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,(R Z5463 u91 91),Z1355,Z1355⟩,⟨Z2441,(R Z7007 u116 116),Z2441,Z2441⟩,Z3547⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4799 u12 12) u76 76) u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5638,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2667,Z7347,Z2667,Z2667⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3999 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,Z4966,Z917,Z917⟩,⟨(R u117 Z1905 117),(R Z6150 u104 104),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z3022 57),Z7635,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z297,Z4283,Z297,Z297⟩,⟨(R u71 Z1169 71),Z5334,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2183 u110 110),Z6897,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3385,(R Z7829 u119 119),Z3385,Z3385⟩⟩,⟨⟨Z472,Z4683,Z472,Z472⟩,⟨Z1475,(R Z5496 u91 91),Z1475,Z1475⟩,⟨Z2487,(R Z7083 u82 82),Z2487,Z2487⟩,Z3594⟩,⟨⟨Z705,(R (R Z4820 u12 12) u76 76),Z705,Z705⟩,⟨(R Z1658 u128 128),Z5745,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7446 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4030 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),Z5054,(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z1969,(R Z6409 u28 28),Z1969,Z1969⟩,⟨Z3107,(R (R Z7696 u28 28) u119 119),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z326 71),(R Z4344 u91 91),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1221 84),Z5392,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2254,(R Z6930 u116 116),Z2254,Z2254⟩,Z3445⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z4741 u12 12) u76 76),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u126 Z1544 126),Z5539,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2548 121),Z7193,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3641⟩,⟨⟨(R u71 Z745 71),(R (R Z4852 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,Z5818,Z1712,Z1712⟩,⟨(R Z2849 u53 53),(R (R Z7491 u28 28) u82 82),(R Z2849 u53 53),(R Z2849 u53 53)⟩,Z3833⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4067,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1070,Z5239,Z1070,Z1070⟩,⟨(R u71 Z2016 71),(R Z6646 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R Z7753 u28 28) u119 119),(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4427,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R Z5428 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,Z6978,Z2336,Z2336⟩,Z3501⟩,⟨⟨Z632,(R (R Z4778 u12 12) u76 76),Z632,Z632⟩,⟨Z1577,Z5584,Z1577,Z1577⟩,⟨Z2613,(R Z7276 u116 116),Z2613,Z2613⟩,Z3707⟩,⟨⟨Z782,(R (R Z4880 u12 12) u76 76),Z782,Z782⟩,⟨(R u100 Z1754 100),Z5845,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2937 57),(R Z7519 u82 82),(R u57 Z2937 57),(R u57 Z2937 57)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3983 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),(R Z4937 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z6006,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7598,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z284,Z4232,Z284,Z284⟩,⟨(R u7 Z1137 7),Z5310,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2131 u107 107),Z6885,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3353,(R Z7788 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z428 65),Z4623,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),(R Z5470 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2450 u107 107),Z7038,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3564⟩,⟨⟨Z681,(R (R (R Z4805 u12 12) u76 76) u91 91),Z681,Z681⟩,⟨Z1635,Z5644,Z1635,Z1635⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7383 u104 104),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4010 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z942 u20 20),Z4990,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1919,Z6245,Z1919,Z1919⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7640,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4301,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1197,Z5344,Z1197,Z1197⟩,⟨(R u43 Z2194 43),Z6901,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3412,(R (R Z7845 u104 104) u119 119),Z3412,Z3412⟩⟩,⟨⟨Z484,Z4700,Z484,Z484⟩,⟨(R Z1495 u125 125),(R Z5501 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z7108 u28 28),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3613⟩,⟨⟨(R u7 Z714 7),(R (R Z4825 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),Z5766,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2812 126),Z7458,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3799⟩⟩,⟨⟨⟨Z88,(R (R Z4039 u12 12) u76 76),Z88,Z88⟩,⟨Z1025,(R Z5208 u91 91),Z1025,Z1025⟩,⟨(R Z1975 u110 110),(R Z6446 u119 119),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3121 u116 116),(R Z7723 u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4359 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1226 84),Z5400,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u100 Z2282 100),(R (R Z6949 u28 28) u82 82),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3454⟩,⟨⟨Z599,(R (R Z4746 u12 12) u76 76),Z599,Z599⟩,⟨Z1553,Z5548,Z1553,Z1553⟩,⟨Z2563,(R Z7217 u28 28),Z2563,Z2563⟩,Z3649⟩,⟨⟨(R u71 Z751 71),(R (R Z4857 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1735 u36 36),Z5825,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2885,(R Z7504 u82 82),Z2885,Z2885⟩,Z3841⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4084,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1082,Z5246,Z1082,Z1082⟩,⟨Z2038,(R (R Z6682 u104 104) u116 116),Z2038,Z2038⟩,⟨(R (R Z3263 u119 119) u125 125),(R (R (R Z7762 u28 28) u104 104) u119 119),(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4447,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5435 u91 91),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6982 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3517⟩,⟨⟨Z644,(R (R (R Z4784 u12 12) u76 76) u91 91),Z644,Z644⟩,⟨Z1588,Z5607,Z1588,Z1588⟩,⟨Z2629,(R Z7288 u116 116),Z2629,Z2629⟩,Z3713⟩,⟨⟨Z794,(R (R Z4884 u12 12) u76 76),Z794,Z794⟩,⟨Z1763,Z5852,Z1763,Z1763⟩,⟨(R u57 Z2945 57),(R Z7535 u82 82),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z805 u76 76),(R (R Z4891 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u100 Z1794 100),Z5861,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2951 121),(R Z7568 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4111,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5286,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2056 u36 36),(R (R Z6710 u116 116) u119 119),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z3323,(R (R Z7767 u28 28) u119 119),Z3323,Z3323⟩⟩,⟨⟨(R Z386 u104 104),Z4547,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1320,(R Z5441 u91 91),Z1320,Z1320⟩,⟨Z2411,(R Z6993 u28 28),Z2411,Z2411⟩,Z3528⟩,⟨⟨Z651,(R (R Z4791 u12 12) u76 76),Z651,Z651⟩,⟨(R Z1601 u91 91),Z5616,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2659,Z7298,Z2659,Z2659⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z3991 u12 12) u76 76) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),(R Z4955 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,Z6030,Z1893,Z1893⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7614,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z290,Z4251,Z290,Z290⟩,⟨(R u7 Z1146 7),(R Z5316 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2157 u46 46),Z6890,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3373,(R Z7794 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z447,Z4648,Z447,Z447⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5486 u91 91),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2461,Z7056,Z2461,Z2461⟩,Z3572⟩,⟨⟨Z692,(R (R (R Z4811 u12 12) u76 76) u91 91),Z692,Z692⟩,⟨Z1644,Z5652,Z1644,Z1644⟩,⟨(R u117 Z2764 117),(R Z7413 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4020 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1001 84),Z5033,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1937,(R Z6329 u104 104),Z1937,Z1937⟩,⟨(R u121 Z3055 121),(R (R Z7650 u28 28) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4311,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1208 u20 20),Z5372,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u43 Z2207 43),(R Z6918 u82 82),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3422⟩,⟨⟨(R Z489 u76 76),Z4732,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u126 Z1530 126),Z5511,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u57 Z2522 57),(R Z7133 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3618⟩,⟨⟨(R u7 Z723 7),(R (R Z4832 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z5777,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2830,(R Z7480 u104 104),Z2830,Z2830⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4044 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,(R Z5219 u91 91),Z1051,Z1051⟩,⟨(R u7 Z1986 7),(R Z6554 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3208 126),(R Z7737 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4379,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),Z5410,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6959,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3470⟩,⟨⟨Z621,(R (R (R Z4769 u12 12) u76 76) u91 91),Z621,Z621⟩,⟨Z1559,Z5572,Z1559,Z1559⟩,⟨(R Z2582 u54 54),(R Z7254 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3675⟩,⟨⟨Z768,(R (R Z4863 u12 12) u76 76),Z768,Z768⟩,⟨Z1743,Z5831,Z1743,Z1743⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7510 u82 82) u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3895 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z809 u76 76),(R (R Z4896 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1848 100),Z5868,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2956 121),(R Z7590 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4195 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u82 82),Z5295,(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6818,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3333,(R Z7774 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z398 1),Z4563,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1338 u82 82),(R Z5459 u91 91),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2430,Z7001,Z2430,Z2430⟩,Z3534⟩,⟨⟨Z657,(R (R Z4796 u12 12) u76 76),Z657,Z657⟩,⟨(R Z1605 u91 91),Z5630,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2663 u116 116),(R Z7322 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3995 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z873,(R Z4960 u91 91),Z873,Z873⟩,⟨(R u117 Z1900 117),Z6122,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z3019 57),(R Z7631 u119 119),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z294,Z4263,Z294,Z294⟩,⟨(R u71 Z1161 71),(R Z5324 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2166,Z6894,Z2166,Z2166⟩,⟨Z3380,(R Z7816 u119 119),Z3380,Z3380⟩⟩,⟨⟨Z460,Z4668,Z460,Z460⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5491 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7075,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3589⟩,⟨⟨(R Z702 u110 110),(R (R Z4816 u12 12) u76 76),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1655 u128 128),Z5740,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7441,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4026 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 (R Z1017 u82 82) 84),Z5045,(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z6362 u28 28) u82 82),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7688 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4332 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1215 84),Z5380,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u43 Z2243 43),(R Z6922 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3428⟩,⟨⟨(R u43 Z509 43),(R (R Z4737 u12 12) u76 76),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R u126 Z1539 126),Z5518,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2542 121),(R Z7183 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3633⟩,⟨⟨(R u71 Z739 71),(R (R Z4837 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1703 65),Z5787,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2842,(R Z7485 u119 119),Z2842,Z2842⟩,Z3829⟩⟩,⟨⟨⟨Z141,Z4059,Z141,Z141⟩,⟨(R u117 Z1062 117),Z5230,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1993 7),(R Z6581 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7743 u28 28) u104 104),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4411,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1268 121),(R Z5424 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2321 u61 61),Z6973,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3488⟩,⟨⟨Z628,(R (R Z4774 u12 12) u76 76),Z628,Z628⟩,⟨Z1566,Z5578,Z1566,Z1566⟩,⟨(R (R Z2610 u82 82) u116 116),Z7262,(R (R Z2610 u82 82) u116 116),(R (R Z2610 u82 82) u116 116)⟩,Z3691⟩,⟨⟨Z778,(R (R Z4876 u12 12) u76 76),Z778,Z778⟩,⟨(R u100 Z1751 100),Z5838,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R (R (R Z2929 u104 104) u116 116) u119 119) u128 128),(R Z7514 u82 82),(R (R (R (R Z2929 u104 104) u116 116) u119 119) u128 128),(R (R (R (R Z2929 u104 104) u116 116) u119 119) u128 128)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3975 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R (R Z4903 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5990 u28 28),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u121 Z2963 121),(R Z7594 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z267,Z4215,Z267,Z267⟩,⟨Z1129,Z5304,Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z6864 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3341,(R Z7781 u119 119),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z421 65),Z4584,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z5466 u91 91),Z1358,Z1358⟩,⟨Z2443,(R Z7017 u104 104),Z2443,Z2443⟩,Z3550⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4800 u12 12) u76 76) u91 91),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5640,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2668,Z7366,Z2668,Z2668⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4000 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,Z4978,Z935,Z935⟩,⟨(R u117 Z1909 117),(R Z6166 u119 119),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z3029 57),Z7637,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z298,Z4287,Z298,Z298⟩,⟨(R u71 Z1172 71),Z5337,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2185 u110 110),Z6898,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3386,(R Z7830 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z473,Z4687,Z473,Z473⟩,⟨Z1481,(R Z5497 u91 91),Z1481,Z1481⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z7084 u82 82),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3595⟩,⟨⟨(R u7 Z707 7),(R (R Z4821 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z5750,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7450 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4031 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5055,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6410 u28 28),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7701,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4347 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1222,Z5394,Z1222,Z1222⟩,⟨(R (R Z2268 u12 12) u36 36),Z6934,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,Z3446⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4743 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1545 126),Z5540,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7201 u119 119),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3642⟩,⟨⟨(R u71 Z746 71),(R (R Z4853 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,Z5820,Z1729,Z1729⟩,⟨Z2850,(R Z7501 u82 82),Z2850,Z2850⟩,Z3835⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4071,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1076,Z5242,Z1076,Z1076⟩,⟨(R u71 Z2018 71),(R Z6650 u119 119),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R Z7759 u28 28) u104 104),(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4431,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),(R Z5429 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6979,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3503⟩,⟨⟨Z635,(R (R Z4781 u12 12) u76 76),Z635,Z635⟩,⟨Z1581,Z5585,Z1581,Z1581⟩,⟨Z2619,(R Z7277 u119 119),Z2619,Z2619⟩,Z3708⟩,⟨⟨(R Z783 u12 12),(R (R Z4881 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1755,Z5846,Z1755,Z1755⟩,⟨(R u57 Z2939 57),(R (R Z7520 u82 82) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3984 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z827 1),Z4946,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z6010 u104 104),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7601,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z285,Z4241,Z285,Z285⟩,⟨(R u7 Z1139 7),Z5311,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z6886,Z2136,Z2136⟩,⟨Z3355,(R (R Z7789 u104 104) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z430 65),Z4624,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1366 u28 28),(R Z5471 u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2452 u107 107),Z7046,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3566⟩,⟨⟨Z683,(R (R (R Z4806 u12 12) u76 76) u91 91),Z683,Z683⟩,⟨Z1637,Z5645,Z1637,Z1637⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7387 u119 119),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4011 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,Z5009,Z943,Z943⟩,⟨Z1924,Z6270,Z1924,Z1924⟩,⟨(R u57 Z3033 57),(R Z7641 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4303,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1202,Z5347,Z1202,Z1202⟩,⟨(R u43 Z2195 43),(R Z6903 u82 82),(R u43 Z2195 43),(R u43 Z2195 43)⟩,⟨Z3413,(R (R Z7851 u116 116) u119 119),Z3413,Z3413⟩⟩,⟨⟨Z485,Z4704,Z485,Z485⟩,⟨(R Z1496 u125 125),(R Z5502 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z7113 u104 104),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3614⟩,⟨⟨(R u7 Z716 7),(R (R Z4827 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1678 1),Z5768,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2813 126),(R Z7459 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4040 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1028,(R Z5209 u91 91),Z1028,Z1028⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6514 u104 104),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7727,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4363 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1227 84),Z5403,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u100 Z2285 100),(R Z6950 u82 82),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3455⟩,⟨⟨Z609,(R (R Z4748 u12 12) u76 76),Z609,Z609⟩,⟨Z1554,Z5549,Z1554,Z1554⟩,⟨Z2564,Z7220,Z2564,Z2564⟩,Z3661⟩,⟨⟨Z754,(R (R Z4858 u12 12) u76 76),Z754,Z754⟩,⟨(R Z1736 u36 36),Z5826,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2888,(R Z7506 u82 82),Z2888,Z2888⟩,Z3854⟩⟩,⟨⟨⟨Z194,Z4091,Z194,Z194⟩,⟨Z1088,Z5266,Z1088,Z1088⟩,⟨Z2044,(R (R Z6685 u104 104) u119 119),Z2044,Z2044⟩,⟨Z3317,(R Z7763 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z363 71),Z4459,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5436 u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2401,Z6983,Z2401,Z2401⟩,Z3519⟩,⟨⟨Z646,(R (R Z4785 u12 12) u76 76),Z646,Z646⟩,⟨Z1589,Z5611,Z1589,Z1589⟩,⟨Z2632,(R Z7289 u119 119),Z2632,Z2632⟩,Z3715⟩,⟨⟨Z798,(R (R Z4886 u12 12) u76 76),Z798,Z798⟩,⟨Z1765,Z5854,Z1765,Z1765⟩,⟨(R u57 Z2946 57),(R Z7536 u82 82),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3884,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z806 u76 76),(R (R Z4892 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u100 Z1797 100),Z5862,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 Z2952 121),(R Z7578 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4115,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,Z5287,Z1105,Z1105⟩,⟨Z2083,Z6713,Z2083,Z2083⟩,⟨Z3326,(R (R (R Z7768 u28 28) u116 116) u119 119),Z3326,Z3326⟩⟩,⟨⟨Z387,Z4548,Z387,Z387⟩,⟨Z1326,(R Z5454 u91 91),Z1326,Z1326⟩,⟨(R u43 Z2413 43),(R (R Z6996 u28 28) u104 104),(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3530⟩,⟨⟨Z652,(R (R Z4792 u12 12) u76 76),Z652,Z652⟩,⟨(R Z1602 u91 91),Z5626,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R Z2660 u116 116) u119 119),(R Z7308 u82 82),(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z3992 u12 12) u76 76) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z4956 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1894 u53 53),Z6038,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7615,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z291,(R Z4255 u91 91),Z291,Z291⟩,⟨(R u7 Z1148 7),(R Z5320 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2159 u46 46),(R Z6891 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3375,(R Z7795 u119 119),Z3375,Z3375⟩⟩,⟨⟨Z450,Z4651,Z450,Z450⟩,⟨Z1447,(R Z5487 u91 91),Z1447,Z1447⟩,⟨Z2463,Z7059,Z2463,Z2463⟩,Z3574⟩,⟨⟨Z695,(R (R (R Z4812 u12 12) u76 76) u91 91),Z695,Z695⟩,⟨Z1646,Z5710,Z1646,Z1646⟩,⟨(R (R (R u117 Z2766 117) u119 119) u125 125),Z7420,(R (R (R u117 Z2766 117) u119 119) u125 125),(R (R (R u117 Z2766 117) u119 119) u125 125)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4022 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1002 84),Z5039,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6337,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z3069 u91 91) u107 107),Z7656,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4315 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1209 84),Z5376,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u43 Z2210 43),Z6919,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3424⟩,⟨⟨(R Z490 u76 76),(R (R Z4734 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u126 Z1533 126),Z5514,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u121 Z2535 121),(R Z7134 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3619⟩,⟨⟨(R u7 Z725 7),(R (R Z4833 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),Z5780,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2832,(R (R Z7481 u104 104) u116 116),Z2832,Z2832⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4046 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1053 117),(R Z5220 u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1987 7),(R Z6558 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z7738 u28 28),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4383,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),Z5415,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6961 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3471⟩,⟨⟨Z623,(R (R Z4770 u12 12) u76 76),Z623,Z623⟩,⟨Z1560,Z5574,Z1560,Z1560⟩,⟨(R Z2585 u54 54),(R (R Z7256 u28 28) u119 119),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3677⟩,⟨⟨Z772,(R (R Z4865 u12 12) u76 76),Z772,Z772⟩,⟨Z1744,Z5835,Z1744,Z1744⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u119 119) u128 128),(R (R Z7511 u82 82) u119 119),(R (R (R (R Z2925 u104 104) u116 116) u119 119) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u119 119) u128 128)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3914 u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z810 u76 76),(R (R Z4897 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u100 Z1853 100),Z5872,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2957 121),(R Z7591 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z247,Z4199,Z247,Z247⟩,⟨Z1126,Z5298,Z1126,Z1126⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z6845 u28 28),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3335,Z7778,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z401 1),Z4564,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1339 u82 82),(R Z5461 u91 91),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2435,Z7005,Z2435,Z2435⟩,Z3545⟩,⟨⟨Z663,(R (R Z4797 u12 12) u76 76),Z663,Z663⟩,⟨Z1606,Z5635,Z1606,Z1606⟩,⟨(R (R Z2664 u116 116) u119 119),Z7332,(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3996 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,(R Z4963 u91 91),Z882,Z882⟩,⟨Z1902,Z6126,Z1902,Z1902⟩,⟨(R u57 Z3020 57),(R Z7633 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z295,Z4271,Z295,Z295⟩,⟨(R u71 Z1163 71),(R Z5326 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,Z6895,Z2171,Z2171⟩,⟨Z3382,(R Z7818 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z461 u12 12),Z4671,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5493 u91 91),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7078,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3591⟩,⟨⟨(R Z703 u110 110),(R (R Z4818 u12 12) u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1656 u128 128),Z5741,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R (R u117 Z2771 117) u119 119) u125 125),(R Z7442 u116 116),(R (R (R u117 Z2771 117) u119 119) u125 125),(R (R (R u117 Z2771 117) u119 119) u125 125)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4027 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),Z5046,(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨Z1957,(R (R Z6394 u82 82) u116 116),Z1957,Z1957⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7692 u28 28) u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4339 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1219 84),Z5381,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u43 Z2245 43),Z6923,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3441⟩,⟨⟨(R u43 Z512 43),(R (R Z4738 u12 12) u76 76),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R u126 Z1541 126),Z5519,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7191,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3635⟩,⟨⟨(R u71 Z740 71),(R (R Z4849 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1704 65),Z5788,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2843,(R Z7486 u116 116),Z2843,Z2843⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4060,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u117 Z1064 117),Z5233,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1996 7),(R Z6622 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7751 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4415,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1270 121),(R Z5425 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2332,Z6976,Z2332,Z2332⟩,Z3498⟩,⟨⟨Z629,(R (R Z4776 u12 12) u76 76),Z629,Z629⟩,⟨Z1569,Z5579,Z1569,Z1569⟩,⟨(R Z2611 u82 82),(R Z7263 u116 116),(R Z2611 u82 82),(R Z2611 u82 82)⟩,Z3692⟩,⟨⟨(R Z779 u12 12),(R (R Z4877 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u100 Z1752 100),Z5840,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z7517 u82 82) u104 104),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3976 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z821 1),Z4931,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5998,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7595 u28 28) u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z268,Z4227,Z268,Z268⟩,⟨(R u7 Z1132 7),Z5305,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),(R Z6875 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,Z7783,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z422 65),Z4587,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1362 u28 28),(R Z5467 u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2448 u107 107),(R Z7028 u104 104),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3551⟩,⟨⟨Z679,(R (R (R Z4802 u12 12) u76 76) u91 91),Z679,Z679⟩,⟨(R (R Z1630 u30 30) u64 64),Z5641,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2671,Z7367,Z2671,Z2671⟩,Z3753⟩⟩,⟨⟨⟨Z35,(R (R Z4005 u12 12) u76 76),Z35,Z35⟩,⟨(R Z938 u20 20),Z4988,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u117 Z1911 117),(R Z6194 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z7638 u104 104),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4288,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,Z5339,Z1182,Z1182⟩,⟨(R Z2187 u110 110),(R Z6899 u116 116),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3388,(R Z7831 u119 119),Z3388,Z3388⟩⟩,⟨⟨Z476,Z4688,Z476,Z476⟩,⟨Z1485,(R Z5498 u91 91),Z1485,Z1485⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7097 u28 28),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3596⟩,⟨⟨(R u7 Z710 7),(R (R Z4823 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z5752,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7456 u104 104),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4032 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),Z5202,(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6422,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7703 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4352 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1223,Z5395,Z1223,Z1223⟩,⟨(R u100 Z2279 100),Z6937,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3449⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4744 u12 12) u76 76),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u126 Z1546 126),Z5541,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7203 u82 82),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3644⟩,⟨⟨(R u71 Z748 71),(R (R Z4854 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1730,Z5821,Z1730,Z1730⟩,⟨Z2878,(R (R Z7502 u28 28) u82 82),Z2878,Z2878⟩,Z3837⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4079,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1077,Z5244,Z1077,Z1077⟩,⟨(R u71 Z2021 71),(R Z6653 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7760 u28 28) u104 104),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4439,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1282 u91 91),(R Z5432 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6980 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3505⟩,⟨⟨Z637,(R (R Z4782 u12 12) u76 76),Z637,Z637⟩,⟨Z1582,Z5586,Z1582,Z1582⟩,⟨Z2620,(R Z7278 u104 104),Z2620,Z2620⟩,Z3710⟩,⟨⟨Z787,(R (R Z4882 u12 12) u76 76),Z787,Z787⟩,⟨Z1756,Z5850,Z1756,Z1756⟩,⟨(R u57 Z2940 57),(R (R Z7525 u28 28) u82 82),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3986 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4949,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z6014,Z1871,Z1871⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7602,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z287,Z4243,Z287,Z287⟩,⟨(R u7 Z1141 7),Z5312,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2140,(R Z6887 u82 82),Z2140,Z2140⟩,⟨Z3357,Z7791,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z431 65),Z4625,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1431 84),(R Z5472 u91 91),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2453 u107 107),(R Z7048 u104 104),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3568⟩,⟨⟨Z686,(R (R (R Z4807 u12 12) u76 76) u91 91),Z686,Z686⟩,⟨Z1638,Z5646,Z1638,Z1638⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z7389 u104 104),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4012 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z947 84),Z5011,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1925,(R Z6273 u104 104),Z1925,Z1925⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z7642 u119 119),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4306,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1203 u20 20),Z5349,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u43 Z2196 43),Z6905,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3415,(R (R Z7852 u116 116) u119 119),Z3415,Z3415⟩⟩,⟨⟨Z486,Z4723,Z486,Z486⟩,⟨(R Z1497 u125 125),(R Z5506 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2507,(R Z7117 u119 119),Z2507,Z2507⟩,Z3615⟩,⟨⟨(R u7 Z719 7),(R (R Z4828 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),Z5771,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2815 126),Z7471,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4041 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1044,(R Z5211 u91 91),Z1044,Z1044⟩,⟨Z1977,(R Z6526 u116 116),Z1977,Z1977⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7728 u116 116),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4367 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1228,Z5405,Z1228,Z1228⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6955 u82 82),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3456⟩,⟨⟨Z615,(R (R Z4749 u12 12) u76 76),Z615,Z615⟩,⟨Z1555,Z5550,Z1555,Z1555⟩,⟨Z2570,Z7227,Z2570,Z2570⟩,Z3663⟩,⟨⟨Z758,(R (R Z4860 u12 12) u76 76),Z758,Z758⟩,⟨(R Z1738 u36 36),Z5827,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2897,(R (R Z7507 u82 82) u104 104),Z2897,Z2897⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4095,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5271,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2052 u36 36),(R (R Z6686 u104 104) u119 119),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3318,(R (R Z7764 u28 28) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z365 71),Z4516,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1312 u28 28),(R Z5437 u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u43 Z2402 43),Z6988,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3521⟩,⟨⟨Z647,(R (R Z4786 u12 12) u76 76),Z647,Z647⟩,⟨Z1594,Z5612,Z1594,Z1594⟩,⟨Z2634,(R Z7293 u82 82),Z2634,Z2634⟩,Z3716⟩,⟨⟨Z799,(R (R Z4887 u12 12) u76 76),Z799,Z799⟩,⟨(R u43 Z1779 43),Z5855,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u57 Z2947 57),(R (R Z7537 u82 82) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3885,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z807 u76 76),(R (R Z4893 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1817 u107 107),Z5866,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2953 121),(R Z7588 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4116,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1110,Z5289,Z1110,Z1110⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6719,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3327,Z7772,Z3327,Z3327⟩⟩,⟨⟨(R u1 Z389 1),Z4559,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1336 u82 82),(R Z5456 u91 91),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2425,(R Z6997 u28 28),Z2425,Z2425⟩,Z3531⟩,⟨⟨Z653,(R (R Z4793 u12 12) u76 76),Z653,Z653⟩,⟨Z1603,Z5627,Z1603,Z1603⟩,⟨(R (R Z2661 u116 116) u119 119),(R Z7309 u82 82),(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3993 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z859 u82 82),(R Z4958 u91 91),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R Z1897 u53 53),Z6041,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7628 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z292,(R Z4256 u91 91),Z292,Z292⟩,⟨(R u7 Z1149 7),(R Z5321 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2161 u46 46),Z6892,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3376,(R (R Z7796 u116 116) u119 119),Z3376,Z3376⟩⟩,⟨⟨Z458,Z4652,Z458,Z458⟩,⟨Z1461,(R Z5488 u91 91),Z1461,Z1461⟩,⟨Z2472,Z7070,Z2472,Z2472⟩,Z3575⟩,⟨⟨(R Z700 u110 110),(R (R Z4813 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1649,Z5714,Z1649,Z1649⟩,⟨(R (R (R u117 Z2767 117) u119 119) u125 125),Z7437,(R (R (R u117 Z2767 117) u119 119) u125 125),(R (R (R u117 Z2767 117) u119 119) u125 125)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4023 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1004 84),Z5042,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6341 u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3071,(R Z7658 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z320 71),(R Z4319 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,Z5377,Z1210,Z1210⟩,⟨(R u43 Z2212 43),Z6920,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3425⟩,⟨⟨Z491,(R (R Z4735 u12 12) u76 76),Z491,Z491⟩,⟨(R u126 Z1535 126),Z5515,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7173,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3620⟩,⟨⟨(R u71 Z733 71),(R (R Z4835 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1700 65),Z5781,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2833,(R (R Z7482 u104 104) u119 119),Z2833,Z2833⟩,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4047 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1056 117),(R Z5221 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1990 7),(R (R Z6562 u28 28) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3211,(R (R Z7739 u28 28) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z337 7),Z4399,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1244 57),Z5416,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6971,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3472⟩,⟨⟨Z624,(R (R Z4771 u12 12) u76 76),Z624,Z624⟩,⟨Z1563,Z5575,Z1563,Z1563⟩,⟨(R Z2586 u54 54),Z7258,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3689⟩,⟨⟨Z773,(R (R Z4866 u12 12) u76 76),Z773,Z773⟩,⟨(R u100 Z1749 100),Z5836,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R (R Z2926 u116 116) u119 119) u128 128),(R (R Z7512 u28 28) u82 82),(R (R (R Z2926 u116 116) u119 119) u128 128),(R (R (R Z2926 u116 116) u119 119) u128 128)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3966,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,(R (R Z4901 u12 12) u76 76),Z811,Z811⟩,⟨(R u100 Z1859 100),(R Z5974 u82 82),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2961 121),(R (R Z7592 u28 28) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z263,Z4203,Z263,Z263⟩,⟨(R Z1127 u82 82),Z5301,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u121 Z2115 121),Z6849,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3337,Z7779,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z415 65),Z4567,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1340 u82 82),(R Z5462 u91 91),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2437,Z7006,Z2437,Z2437⟩,Z3546⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4798 u12 12) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1614,Z5637,Z1614,Z1614⟩,⟨(R Z2665 u119 119),(R Z7333 u28 28),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3998 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z887 u20 20),(R Z4965 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u117 Z1903 117),(R Z6130 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7634,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z296,Z4275,Z296,Z296⟩,⟨(R u71 Z1167 71),Z5327,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,(R Z6896 u104 104),Z2177,Z2177⟩,⟨Z3384,(R Z7828 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z462 u12 12),Z4672,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5494 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7080 u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3593⟩,⟨⟨(R Z704 u110 110),(R (R Z4819 u12 12) u76 76),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1657 u128 128),Z5744,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7443 u119 119),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4028 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),Z5048,(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨Z1960,(R (R Z6398 u82 82) u119 119),Z1960,Z1960⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7693 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4340 u91 91),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1220 84),Z5391,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u43 Z2248 43),Z6926,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3443⟩,⟨⟨(R Z514 u12 12),(R (R Z4740 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 Z1542 126),Z5536,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2547 121),(R Z7192 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3637⟩,⟨⟨(R u71 Z742 71),(R (R Z4851 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1706,Z5817,Z1706,Z1706⟩,⟨(R Z2848 u53 53),(R (R Z7488 u116 116) u119 119),(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z3832⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4064 u91 91),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u117 Z1067 117),Z5234,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1997 7),(R Z6633 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3256,(R (R Z7752 u28 28) u116 116),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z341 7),Z4419,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1271 121),(R Z5426 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2334,(R Z6977 u104 104),Z2334,Z2334⟩,Z3500⟩,⟨⟨Z631,(R (R Z4777 u12 12) u76 76),Z631,Z631⟩,⟨Z1571,Z5580,Z1571,Z1571⟩,⟨(R (R Z2612 u82 82) u116 116),(R Z7273 u104 104),(R (R Z2612 u82 82) u116 116),(R (R Z2612 u82 82) u116 116)⟩,Z3696⟩,⟨⟨(R Z780 u12 12),(R (R Z4878 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u100 Z1753 100),Z5842,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2936 57),(R Z7518 u82 82),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3982 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z4934,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6002,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2965,(R (R Z7596 u28 28) u119 119),Z2965,Z2965⟩⟩,⟨⟨Z269,Z4231,Z269,Z269⟩,⟨(R u7 Z1135 7),Z5306,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z6884,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3352,(R Z7787 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z424 65),Z4588,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),(R Z5468 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2449 u107 107),Z7037,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3563⟩,⟨⟨Z680,(R (R (R Z4803 u12 12) u76 76) u91 91),Z680,Z680⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5642,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2677,(R Z7378 u104 104),Z2677,Z2677⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4007 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),Z4989,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u117 Z1914 117),(R Z6213 u104 104),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z3031 57),Z7639,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4291,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1191,Z5342,Z1191,Z1191⟩,⟨(R Z2188 u110 110),(R Z6900 u119 119),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3390,(R (R Z7844 u104 104) u116 116),Z3390,Z3390⟩⟩,⟨⟨Z483,Z4691,Z483,Z483⟩,⟨Z1487,(R Z5500 u91 91),Z1487,Z1487⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z7107,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3606⟩,⟨⟨(R u7 Z713 7),(R (R Z4824 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1669 1),Z5762,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u126 Z2809 126),Z7457,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3795⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4038 u12 12) u76 76),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1023,Z5203,Z1023,Z1023⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6442 u116 116),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R Z3120 u128 128),Z7715,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4357 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1225 84),Z5397,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2280,(R Z6947 u82 82),Z2280,Z2280⟩,Z3451⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4745 u12 12) u76 76),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1547,Z5545,Z1547,Z1547⟩,⟨Z2560,(R Z7204 u82 82),Z2560,Z2560⟩,Z3645⟩,⟨⟨(R u71 Z749 71),(R (R Z4856 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1734 u36 36),Z5823,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2884,(R Z7503 u82 82),Z2884,Z2884⟩,Z3840⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4083,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1079,Z5245,Z1079,Z1079⟩,⟨(R (R Z2024 u104 104) u119 119),(R Z6677 u104 104),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4443,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,(R Z5433 u91 91),Z1288,Z1288⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6981 u119 119),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3506⟩,⟨⟨Z641,(R (R Z4783 u12 12) u76 76),Z641,Z641⟩,⟨Z1583,Z5606,Z1583,Z1583⟩,⟨Z2623,(R Z7284 u104 104),Z2623,Z2623⟩,Z3712⟩,⟨⟨Z788,(R (R Z4883 u12 12) u76 76),Z788,Z788⟩,⟨Z1757,Z5851,Z1757,Z1757⟩,⟨(R u57 Z2941 57),(R (R (R Z7529 u28 28) u82 82) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3988 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z4952 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1873,(R Z6022 u116 116),Z1873,Z1873⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7603 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z288,Z4247,Z288,Z288⟩,⟨(R u7 Z1143 7),(R Z5313 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2145,Z6888,Z2145,Z2145⟩,⟨Z3359,(R Z7792 u116 116),Z3359,Z3359⟩⟩,⟨⟨Z436,Z4643,Z436,Z436⟩,⟨(R u84 Z1435 84),(R Z5482 u91 91),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2454,(R Z7054 u82 82),Z2454,Z2454⟩,Z3569⟩,⟨⟨Z689,(R (R (R Z4808 u12 12) u76 76) u91 91),Z689,Z689⟩,⟨Z1640,Z5650,Z1640,Z1640⟩,⟨(R u117 Z2751 117),(R Z7393 u116 116),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4018 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z950 84),Z5018,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1928,(R Z6310 u28 28),Z1928,Z1928⟩,⟨(R u121 Z3045 121),(R (R Z7647 u28 28) u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4307,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1205 u20 20),Z5351,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u43 Z2198 43),Z6906,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3417⟩,⟨⟨(R Z487 u76 76),Z4724,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1498 u125 125),(R Z5507 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 Z2509 57),(R Z7118 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3616⟩,⟨⟨(R u7 Z720 7),(R (R Z4830 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),Z5774,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2816 126),(R Z7472 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4042 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1046 u53 53),(R Z5215 u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1981 7),(R Z6530 u119 119),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3204 126),(R Z7729 u119 119),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4368 u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1232,Z5407,Z1232,Z1232⟩,⟨Z2295,(R Z6956 u82 82),Z2295,Z2295⟩,Z3458⟩,⟨⟨Z618,(R (R Z4750 u12 12) u76 76),Z618,Z618⟩,⟨Z1557,Z5564,Z1557,Z1557⟩,⟨Z2576,Z7241,Z2576,Z2576⟩,Z3665⟩,⟨⟨Z761,(R (R Z4861 u12 12) u76 76),Z761,Z761⟩,⟨(R u100 Z1740 100),Z5829,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7508 u82 82),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4099,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5274,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2053 u36 36),(R Z6694 u116 116),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3319,(R (R Z7765 u28 28) u119 119),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z366 71),Z4528,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5438 u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u43 Z2407 43),Z6989,(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3524⟩,⟨⟨Z649,(R (R Z4788 u12 12) u76 76),Z649,Z649⟩,⟨Z1595,Z5614,Z1595,Z1595⟩,⟨Z2635,Z7294,Z2635,Z2635⟩,Z3719⟩,⟨⟨Z800,(R (R Z4888 u12 12) u76 76),Z800,Z800⟩,⟨(R Z1788 u36 36),Z5856,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7565 u82 82) u119 119),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28655 ok28655)
