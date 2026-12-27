import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s25905 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8412724189696705167388) (lf 57349) (lf 57349)) (node (lf 15503581351) (lf 8486511185782886891584) (lf 15503581351) (lf 15503581351)) (node (lf 119860593516738) (lf 1130534359360454692) (lf 119860593516738) (lf 119860593516738)) (lf 8121147495)) (node (node (lf 918820095555379332) (lf 8486529189186280128556) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16174686383) (lf 1117009263874359380) (lf 16174686383) (lf 16174686383)) (node (lf 46734747664404) (lf 1130534361642156102) (lf 46734747664404) (lf 46734747664404)) (lf 3162383)) (node (node (lf 14295670933) (lf 8486529193584326639668) (lf 14295670933) (lf 14295670933)) (node (lf 136902151184567) (lf 16443179016) (lf 136902151184567) (lf 136902151184567)) (node (lf 141302345490593) (lf 8191246172719034187814) (lf 141302345490593) (lf 141302345490593)) (lf 1080949679992307723)) (node (node (lf 999903581619609750) (lf 9150620988537844842550) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1153027619828400288) (lf 1130512368188047382) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 16175177933) (lf 16644104312))) (node (node (node (lf 1335431) (lf 810742498040643628) (lf 1335431) (lf 1335431)) (node (lf 12550791331) (lf 8412670172889455689804) (lf 12550791331) (lf 12550791331)) (node (lf 8707854107422429315212) (lf 134702523875376) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141303956054201)) (node (node (lf 1433735) (lf 8855256909476329340980) (lf 1433735) (lf 1433735)) (node (lf 3557187619) (lf 136354743648356) (lf 3557187619) (lf 3557187619)) (node (lf 16711885013) (lf 666609712007053320) (lf 16711885013) (lf 16711885013)) (lf 3211553)) (node (node (lf 12416458903) (lf 9150422830154240180278) (lf 12416458903) (lf 12416458903)) (node (lf 4161232946) (lf 1130485979237498892) (lf 4161232946) (lf 4161232946)) (node (lf 1876069) (lf 1071961172301643838) (lf 1876069) (lf 1876069)) (lf 1116991671687872523)) (node (node (lf 106113677893777) (lf 8855392020763685584954) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042021443) (lf 134702925594650) (lf 55531042021443) (lf 55531042021443)) (lf 7449927759) (lf 1117024657037197323))) (node (node (node (lf 10000375941) (lf 7822284272944942678060) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 9150593979034708475980) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 134703463465030) (lf 16040714439) (lf 16040714439)) (lf 1941725)) (node (node (lf 11879587985) (lf 112162266251316) (lf 11879587985) (lf 11879587985)) (node (lf 29140413874196) (lf 8855473103149164445786) (lf 29140413874196) (lf 29140413874196)) (node (lf 1126021967399051466) (lf 7453151215494289850380) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3195205)) (node (node (lf 85232590957989897410068490) (lf 8855355989767643299894) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691405495) (lf 1103500665357533196) (lf 106115691405495) (lf 106115691405495)) (lf 57731273482279) (lf 105560230330379)) (node (node (lf 1466531) (lf 9150611983537613340730) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 1130494776672829472) (lf 125908377247941) (lf 125908377247941)) (lf 17248952559) (lf 7084369465202851627036))) (node (node (node (lf 145136138895364) (lf 8855392013067104190508) (lf 145136138895364) (lf 145136138895364)) (node (lf 12819226791) (lf 8412697198885266473044) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069697327248) (lf 1130525565012131902) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3187075)) (node (node (lf 29139004465157) (lf 125356405981236) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015777091735) (lf 8855473108646722584676) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376087631) (lf 8191210134026410508308) (lf 6376087631) (lf 6376087631)) (lf 3285391)) (node (node (lf 2214846491) (lf 8265123229802647207990) (lf 2214846491) (lf 2214846491)) (node (lf 4362584112) (lf 1103492969312894996) (lf 4362584112) (lf 4362584112)) (lf 1071983720075411622) (lf 1026937269984591883)) (node (node (lf 15369281669) (lf 8855392024062220468288) (lf 15369281669) (lf 15369281669)) (node (lf 1777861) (lf 1130534359092019232) (lf 1777861) (lf 1777861)) (lf 2023651) (lf 9150449837458353291292)))) (node (node (node (node (lf 548869) (lf 1026906484061798428) (lf 548869) (lf 548869)) (node (lf 11879637157) (lf 8486529200181396406336) (lf 11879637157) (lf 11879637157)) (node (lf 5167988748) (lf 1103486373450989606) (lf 5167988748) (lf 5167988748)) (lf 7986798647)) (node (node (lf 253969) (lf 1035922479409578028) (lf 253969) (lf 253969)) (node (lf 16174686381) (lf 126458467762266) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834406036) (lf 134703731245130) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293455)) (node (node (lf 117110136283269) (lf 8855473082258443518004) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526453) (lf 134703328296968) (lf 12953526453) (lf 12953526453)) (node (lf 1859683) (lf 8781650074967428808752) (lf 1859683) (lf 1859683)) (lf 94565113888779)) (node (node (lf 10625612834976808796176) (lf 7822284280641524072506) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033746499) (lf 1130525562327777302) (lf 5033746499) (lf 5033746499)) (lf 15906480301) (lf 1035947770123173978))) (node (node (node (lf 1597603) (lf 7084369473998944649260) (lf 1597603) (lf 1597603)) (node (lf 12483657890) (lf 9150539935839179931724) (lf 12483657890) (lf 12483657890)) (node (lf 7449731147) (lf 1103490772168654896) (lf 7449731147) (lf 7449731147)) (lf 1121531563521802424)) (node (node (lf 1695919) (lf 8412553066105004310580) (lf 1695919) (lf 1695919)) (node (lf 12282405043) (lf 16107044970) (lf 12282405043) (lf 12282405043)) (node (lf 2040025) (lf 999903577189629960) (lf 2040025) (lf 2040025)) (lf 3195173)) (node (node (lf 14563942549) (lf 8043645207327418089526) (lf 14563942549) (lf 14563942549)) (node (lf 12819325107) (lf 1130491476795719692) (lf 12819325107) (lf 12819325107)) (node (lf 57731139018789) (lf 1071978764487688286) (lf 57731139018789) (lf 57731139018789)) (lf 1026920777309929483)) (node (node (lf 15101075617) (lf 126456320278586) (lf 15101075617) (lf 15101075617)) (node (lf 11953868503918561476612) (lf 134703462531098) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 132507192058031) (lf 774704904928591900))) (node (node (node (lf 13221666949) (lf 864785693569187884) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 9150611993433217990732) (lf 4228259887) (lf 4228259887)) (node (lf 1843407) (lf 134705074077790) (lf 1843407) (lf 1843407)) (lf 7919747166)) (node (node (lf 1543675923) (lf 918833287144243252) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319140) (lf 9150666044325327929434) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853205) (lf 8781316788803793485836) (lf 14832853205) (lf 14832853205)) (lf 3260743)) (node (node (lf 15944730714125) (lf 8412670160794827784246) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372703) (lf 1103512759985618956) (lf 106115691372703) (lf 106115691372703)) (lf 61029808365607) (lf 981896874993221643)) (node (node (lf 55528894275619) (lf 1116994970223198266) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412670172895966150788) (lf 138001058627616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 974931) (lf 8412535038512355262492))) (node (node (node (lf 614411) (lf 125355869110316) (lf 614411) (lf 614411)) (node (lf 35737416622125) (lf 8486511196778003169364) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698586323) (lf 1103490773510832196) (lf 14698586323) (lf 14698586323)) (lf 3318163)) (node (node (lf 10182981046450943836164) (lf 136351522422836) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968320663) (lf 1117019159479009382) (lf 135801968320663) (lf 135801968320663)) (node (lf 123160269373598) (lf 999903577189629978) (lf 123160269373598) (lf 123160269373598)) (lf 3219847)) (node (node (lf 2080595991) (lf 9150566945342316298294) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389105) (lf 137998775828502) (lf 106115691389105) (lf 106115691389105)) (lf 62129454243941) (lf 1117009263874179083)) (node (node (lf 125906229436549) (lf 125357211287616) (lf 125906229436549) (lf 125906229436549)) (node (lf 50032947060803) (lf 138001058660388) (lf 50032947060803) (lf 50032947060803)) (lf 2056403) (lf 8412670146501176623132)))) (node (node (node (node (lf 548883) (lf 9150620974244193681436) (lf 548883) (lf 548883)) (node (lf 101166882275492) (lf 1035933474525855808) (lf 101166882275492) (lf 101166882275492)) (node (lf 14832738507) (lf 1130512369261789222) (lf 14832738507) (lf 14832738507)) (lf 136356019617974)) (node (node (lf 647199) (lf 9150666019036560490540) (lf 647199) (lf 647199)) (node (lf 12953460881) (lf 125359358771296) (lf 12953460881) (lf 12953460881)) (node (lf 1777753) (lf 134704670769240) (lf 1777753) (lf 1777753)) (lf 3227927)) (node (node (lf 1252017190627065862) (lf 9150666023434607001652) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 16711622837) (lf 134704670638088) (lf 16711622837) (lf 16711622837)) (node (lf 7181492323) (lf 999910180299456586) (lf 7181492323) (lf 7181492323)) (lf 12080021515)) (node (node (lf 10805829789) (lf 8412580091001303466042) (lf 10805829789) (lf 10805829789)) (node (lf 15235326147) (lf 134700912082970) (lf 15235326147) (lf 15235326147)) (lf 7584211051) (lf 123152416636939))) (node (node (node (lf 1409359877) (lf 8264961094718503436332) (lf 1409359877) (lf 1409359877)) (node (lf 3221594148) (lf 13691076684) (lf 3221594148) (lf 3221594148)) (node (lf 1695947) (lf 1103500667773452336) (lf 1695947) (lf 1695947)) (lf 2105595)) (node (node (lf 2214731789) (lf 105565196386356) (lf 2214731789) (lf 2214731789)) (node (lf 12550856883) (lf 1008926170412744794) (lf 12550856883) (lf 12550856883)) (node (lf 50033349713947) (lf 5903624713299868942348) (lf 50033349713947) (lf 50033349713947)) (lf 3309863)) (node (node (lf 118757994446996) (lf 864791191127326774) (lf 118757994446996) (lf 118757994446996)) (node (lf 35738356244527) (lf 1130500272888872972) (lf 35738356244527) (lf 35738356244527)) (lf 57181383196708) (lf 102261695397899)) (node (node (lf 3422871587) (lf 8412697184591615311930) (lf 3422871587) (lf 3422871587)) (node (lf 117111747289283) (lf 134704670638106) (lf 117111747289283) (lf 117111747289283)) (lf 131957436039342) (lf 7822230220953321111580))) (node (node (node (lf 319495) (lf 918828889097732140) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 9150666036628746534988) (lf 7449600047) (lf 7449600047)) (node (lf 1974477) (lf 138004682702958) (lf 1974477) (lf 1974477)) (lf 17249018097)) (node (node (lf 10134659219) (lf 8265096207105371308084) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296204436) (lf 9150612004428334268512) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15101304989) (lf 909804095509053452) (lf 15101304989) (lf 15101304989)) (lf 3195211)) (node (node (lf 17594132365324) (lf 9150539923744552026166) (lf 17594132365324) (lf 17594132365324)) (node (lf 864796144299327662) (lf 1130494775867523092) (lf 864796144299327662) (lf 864796144299327662)) (lf 131407143526567) (lf 1080976068271767563)) (node (node (lf 12148056227) (lf 8412634137495366893632) (lf 12148056227) (lf 12148056227)) (node (lf 1468229558850871302) (lf 1103490771094913056) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 679987) (lf 9150404801462079504412))) (node (node (node (lf 81000833945388945089052676) (lf 8265123224305089069100) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62126769446929) (lf 8486529211176512684116) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698569875) (lf 1130534361507938372) (lf 14698569875) (lf 14698569875)) (lf 3260681)) (node (node (lf 99516339626131) (lf 981883681927544884) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 134700106678280) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 8781505953182282924068) (lf 1843297) (lf 1843297)) (lf 864776894657298443)) (node (node (lf 6375596055) (lf 8855446061760190873654) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744817) (lf 1130494776001740822) (lf 141300197744817) (lf 141300197744817)) (lf 1621357445551800420) (lf 15033171979)) (node (node (lf 10846928735012479320070) (lf 136352327729216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291179273090748661770) (lf 1103490771363348516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1728691) (lf 123155772080156)))) (node (node (node (node (lf 1204357) (lf 7822230229749414133804) (lf 1204357) (lf 1204357)) (node (lf 12349472934) (lf 1116998268758081600) (lf 12349472934) (lf 12349472934)) (node (lf 14832738501) (lf 1130525563401519142) (lf 14832738501) (lf 14832738501)) (lf 8121139304)) (node (node (lf 1302673) (lf 8264961099116549947444) (lf 1302673) (lf 1302673)) (node (lf 8855301943827497320592) (lf 136354475212896) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 136904298930389) (lf 1103512765488545886) (lf 136904298930389) (lf 136904298930389)) (lf 3195163)) (node (node (lf 819742003734659206) (lf 8264979114614571089974) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711688377) (lf 134706147213320) (lf 16711688377) (lf 16711688377)) (node (lf 15369789603) (lf 7969885257028256448574) (lf 15369789603) (lf 15369789603)) (lf 98963160465419)) (node (node (lf 15100813471) (lf 9150503897146556252218) (lf 15100813471) (lf 15100813471)) (node (lf 14161633475) (lf 134701985955866) (lf 14161633475) (lf 14161633475)) (lf 7449960551) (lf 1080989262411497483))) (node (node (node (lf 4630618117) (lf 8855256905078282829868) (lf 4630618117) (lf 4630618117)) (node (lf 11879686309) (lf 9150566957436944203852) (lf 11879686309) (lf 11879686309)) (node (lf 13893198023) (lf 1130534360165761072) (lf 13893198023) (lf 13893198023)) (lf 2105581)) (node (node (lf 3288604689) (lf 864790091615698996) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 1026940568922259546) (lf 12550824083) (lf 12550824083)) (node (lf 50033282596890) (lf 828743704692031500) (lf 50033282596890) (lf 50033282596890)) (lf 3244337)) (node (node (lf 50029725442067) (lf 8265060179407863906358) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362592287) (lf 1103490769752735756) (lf 4362592287) (lf 4362592287)) (lf 1099004218327990436) (lf 12885426187)) (node (node (lf 12013838499) (lf 8486511182484352008250) (lf 12013838499) (lf 12013838499)) (node (lf 15369609413) (lf 16845176858) (lf 15369609413) (lf 15369609413)) (lf 62129856913457) (lf 810733701947621404))) (node (node (node (lf 1630343) (lf 8265096202707324796972) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 126458065109076) (lf 16040468655) (lf 16040468655)) (node (lf 1974497) (lf 1130512370872401982) (lf 1974497) (lf 1974497)) (lf 17248952513)) (node (node (lf 945853788350218387) (lf 8855392017465150701620) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 531458844581576742) (lf 1080987063388291168) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1826911) (lf 855785093665898508) (lf 1826911) (lf 1826911)) (lf 3211625)) (node (node (lf 120957017759884) (lf 126456051843126) (lf 120957017759884) (lf 120957017759884)) (node (lf 860289795624386718) (lf 1103486372243030036) (lf 860289795624386718) (lf 860289795624386718)) (lf 131407143297191) (lf 14227767307)) (node (node (lf 11611185285) (lf 8265096213702441074752) (lf 11611185285) (lf 11611185285)) (node (lf 15503843527) (lf 1103500666699710496) (lf 15503843527) (lf 15503843527)) (lf 2007267) (lf 7822284264148849655836))) (node (node (node (lf 95118293049477) (lf 8412724198492798189612) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124835161333678096) (lf 1035944469642133588) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 46734814781461) (lf 1103503967784779846) (lf 46734814781461) (lf 46734814781461)) (lf 3195149)) (node (node (lf 12147990677) (lf 8486511179185817124916) (lf 12147990677) (lf 12147990677)) (node (lf 12416639157) (lf 134700912082952) (lf 12416639157) (lf 12416639157)) (node (lf 6510329888) (lf 7969849215037097885734) (lf 6510329888) (lf 6510329888)) (lf 981870486713761803)) (node (node (lf 14966595743) (lf 8855464076158700388406) (lf 14966595743) (lf 14966595743)) (node (lf 869299194036617376) (lf 1103486372377247766) (lf 869299194036617376) (lf 869299194036617376)) (lf 7382851682) (lf 1106026)) (node (node (lf 88859811120685952352403462) (lf 981890278997311552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982156300482) (lf 1103503965503078436) (lf 981897982156300482) (lf 981897982156300482)) (lf 2007253) (lf 131951865233436))))) (node (node (node (node (node (lf 90117) (lf 8855446047466539712540) (lf 90117) (lf 90117)) (node (lf 15503646887) (lf 1008911876761583680) (lf 15503646887) (lf 15503646887)) (node (lf 1679437) (lf 1103478676869480486) (lf 1679437) (lf 1679437)) (lf 8121147447)) (node (node (lf 918828891648401540) (lf 1026915280154820652) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132504104607919) (lf 9150666041026793046100) (lf 132504104607919) (lf 132504104607919)) (node (lf 48384216432660) (lf 1103500669518282826) (lf 48384216432660) (lf 48384216432660)) (lf 3211535)) (node (node (lf 99516339626117) (lf 1026919678201331764) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515703) (lf 16845832200) (lf 1515703) (lf 1515703)) (node (lf 15101304993) (lf 999890383721447462) (lf 15101304993) (lf 15101304993)) (lf 1116978478555529244)) (node (node (lf 1318945) (lf 1080963973644107830) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 1130514567211335702) (lf 1597507) (lf 1597507)) (lf 16175177901) (lf 16643981323))) (node (node (node (lf 1597575) (lf 8855247897879028072492) (lf 1597575) (lf 1597575)) (node (lf 102266259734690) (lf 8486457149184428113996) (lf 102266259734690) (lf 102266259734690)) (node (lf 1695823) (lf 1103486374122078256) (lf 1695823) (lf 1695823)) (lf 1153058410315284696)) (node (node (lf 1695879) (lf 9150404814656219037748) (lf 1695879) (lf 1695879)) (node (lf 3557187603) (lf 15435907174) (lf 3557187603) (lf 3557187603)) (node (lf 16711950553) (lf 101164465094664) (lf 16711950553) (lf 16711950553)) (lf 3244321)) (node (node (lf 14563942551) (lf 7527136373262611120182) (lf 14563942551) (lf 14563942551)) (node (lf 34088820293658) (lf 134699569856524) (lf 34088820293658) (lf 34088820293658)) (node (lf 57731139264581) (lf 999907975907491910) (lf 57731139264581) (lf 57731139264581)) (lf 12214919222)) (node (node (lf 123705863938193) (lf 9150539925943575281722) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042086981) (lf 138001460477978) (lf 55531042086981) (lf 55531042086981)) (lf 7449927727) (lf 7822194192156302082076))) (node (node (node (lf 11074117765) (lf 8043645201829859950636) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693858444) (lf 8486529206778466173004) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 138001998348358) (lf 16040845519) (lf 16040845519)) (lf 1153058959936815324)) (node (node (lf 1319057) (lf 8265060178308352278580) (lf 1319057) (lf 1319057)) (node (lf 3557064724) (lf 9150621008329054142554) (lf 3557064724) (lf 3557064724)) (node (lf 1126020867820241098) (lf 7969660049559096819724) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3162439)) (node (node (lf 1286173) (lf 9150503894947532996662) (lf 1286173) (lf 1286173)) (node (lf 106115691405487) (lf 1103503963892465676) (lf 106115691405487) (lf 106115691405487)) (lf 61029942616135) (lf 1080969471201902603)) (node (node (lf 1859747) (lf 1035930175990972474) (lf 1859747) (lf 1859747)) (node (lf 117111747289221) (lf 1103478676466827296) (lf 117111747289221) (lf 117111747289221)) (lf 16175194289) (lf 7822239228152575868956))) (node (node (node (lf 145136608681990) (lf 9150539918246993887276) (lf 145136608681990) (lf 145136608681990)) (node (lf 16040452263) (lf 981901274113589332) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 134702925938750) (lf 1728595) (lf 1728595)) (lf 3195139)) (node (node (lf 46732801187861) (lf 126455917625396) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107859607) (lf 9150621013826612281444) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195727) (lf 855785094336987158) (lf 123710025195727) (lf 123710025195727)) (lf 3309935)) (node (node (lf 2214846487) (lf 8486484158687564480566) (lf 2214846487) (lf 2214846487)) (node (lf 4362584096) (lf 1103503964429336596) (lf 4362584096) (lf 4362584096)) (lf 1108012517094375590) (lf 1080980467862077524)) (node (node (lf 99517413499013) (lf 9150539929242110165056) (lf 99517413499013) (lf 99517413499013)) (node (lf 14497136836) (lf 1130494776941264932) (lf 14497136836) (lf 14497136836)) (lf 2023635) (lf 112160655638556)))) (node (node (node (node (lf 286731) (lf 8855464061865049227292) (lf 286731) (lf 286731)) (node (lf 12416508069) (lf 1026926275271098432) (lf 12416508069) (lf 12416508069)) (node (lf 42336164282380) (lf 1130507971215212582) (lf 42336164282380) (lf 42336164282380)) (lf 16712130791)) (node (node (lf 385041) (lf 9150620983040286703660) (lf 385041) (lf 385041)) (node (lf 106114751766673) (lf 14630600794) (lf 106114751766673) (lf 106114751766673)) (node (lf 9002984002601856041108) (lf 1103512764146368586) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326223)) (node (node (lf 7822230220957683957892) (lf 9150620987438333214772) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 134703462531080) (lf 12953526453) (lf 12953526453)) (node (lf 6913040483) (lf 891817192172601406) (lf 6913040483) (lf 6913040483)) (lf 1116987274648551468)) (node (node (lf 10625756950164884652048) (lf 105565599039546) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13356277955) (lf 134700241584150) (lf 13356277955) (lf 13356277955)) (lf 1080994217999302828) (lf 1080983764853276683))) (node (node (node (lf 873787397950718084) (lf 7822239236948668891180) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12483674274) (lf 119860458373196) (lf 12483674274) (lf 12483674274)) (node (lf 6375989319) (lf 1130512369932877872) (lf 6375989319) (lf 6375989319)) (lf 1153058410180837560)) (node (node (lf 927837191354318982) (lf 837768493851426868) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12550840499) (lf 16643981418) (lf 12550840499) (lf 12550840499)) (node (lf 1794139) (lf 1071961172301299720) (lf 1794139) (lf 1794139)) (lf 3162407)) (node (node (lf 14564139157) (lf 8265006136212335362102) (lf 14564139157) (lf 14564139157)) (node (lf 137451705688242) (lf 1103472078054785036) (lf 137451705688242) (lf 137451705688242)) (lf 57181383442500) (lf 1116992772206690358)) (node (node (lf 8265006124671624773776) (lf 12483117114) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11953940565911115702276) (lf 138001997414426) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 131957436235982) (lf 8855211860285916020764))) (node (node (node (lf 13221798021) (lf 8855301941074556616748) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 8855473095452583051340) (lf 7449485359) (lf 7449485359)) (node (lf 1974479) (lf 138003608961118) (lf 1974479) (lf 1974479)) (lf 7919747134)) (node (node (lf 1812111379) (lf 8855355988668131672116) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319124) (lf 8486529217773582450784) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14832853197) (lf 101164465209356) (lf 14832853197) (lf 14832853197)) (lf 3293511)) (node (node (lf 18143888187405) (lf 8486457137089800208438) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309487) (lf 1130534357749841932) (lf 105015911309487) (lf 105015911309487)) (lf 65428391780391) (lf 1008918473160097803)) (node (node (lf 55528894341157) (lf 9150666026733141884986) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1103486373048336416) (lf 1630279) (lf 1630279)) (lf 974899) (lf 8486322014807327686684))) (node (node (node (lf 1155085) (lf 126455380754476) (lf 1155085) (lf 1155085)) (node (lf 35737416605713) (lf 1008922871877861460) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916739) (lf 1103503967650562116) (lf 14295916739) (lf 14295916739)) (lf 3178761)) (node (node (lf 10537312403) (lf 8265123228703135580212) (lf 10537312403) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 9150666050922397696102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008928926708908190) (lf 8191093047033168429088) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 774704900767711243)) (node (node (lf 4228112411) (lf 8412724203990356328502) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389089) (lf 1103469879702585366) (lf 106115691389089) (lf 106115691389089)) (lf 66527500755045) (lf 14630838362)) (node (node (lf 8412526040113556504708) (lf 126456722931776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979623499) (lf 1103486373316771876) (lf 58829979623499) (lf 58829979623499)) (lf 2056371) (lf 8486457122796149047324)))) (node (node (node (node (lf 548899) (lf 1116978477548781596) (lf 548899) (lf 548899)) (node (lf 101166882275492) (lf 8855473088855513284672) (lf 101166882275492) (lf 101166882275492)) (node (lf 13758980237) (lf 1130514568285077542) (lf 13758980237) (lf 13758980237)) (lf 2039929)) (node (node (lf 647215) (lf 7084369478396991160372) (lf 647215) (lf 647215)) (node (lf 16174817457) (lf 126458870415456) (lf 16174817457) (lf 16174817457)) (node (lf 66526963769429) (lf 1103512765085892696) (lf 66526963769429) (lf 66526963769429)) (lf 3277079)) (node (node (lf 1252030385236402182) (lf 7822257256844736544822) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 16711622837) (lf 134705073340424) (lf 16711622837) (lf 16711622837)) (node (lf 7181459523) (lf 999917876880851032) (lf 7181459523) (lf 7181459523)) (lf 1008905281637974068)) (node (node (lf 106113677910173) (lf 8486367067296275890234) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624729795) (lf 137999446966298) (lf 13624729795) (lf 13624729795)) (lf 62129856929871) (lf 1080987063388209163))) (node (node (node (lf 2483101701) (lf 8412535047308448284716) (lf 2483101701) (lf 2483101701)) (node (lf 3221594124) (lf 131955086458956) (lf 3221594124) (lf 3221594124)) (node (lf 1695943) (lf 1103503966308384816) (lf 1695943) (lf 1695943)) (lf 2056429)) (node (node (lf 3288473613) (lf 8265006135112823734324) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 8855446081551400173658) (lf 12282388643) (lf 12282388643)) (node (lf 51683154083914) (lf 6051198665889813790732) (lf 51683154083914) (lf 51683154083914)) (lf 3326247)) (node (node (lf 118759605059732) (lf 9150449851752004452406) (lf 118759605059732) (lf 118759605059732)) (node (lf 4362592315) (lf 134702523580428) (lf 4362592315) (lf 4362592315)) (lf 130307497435301) (lf 1080966172666970123)) (node (node (lf 6644097059) (lf 8486484160886587736122) (lf 6644097059) (lf 6644097059)) (node (lf 125907840311491) (lf 134705073340442) (lf 125907840311491) (lf 125907840311491)) (lf 1080995317645164718) (lf 98966515908636))) (node (node (node (lf 581639) (lf 8855355984270085161004) (lf 581639) (lf 581639)) (node (lf 1450159) (lf 119860995244116) (lf 1450159) (lf 1450159)) (node (lf 1679505) (lf 1103489673596534846) (lf 1679505) (lf 1679505)) (lf 17249018081)) (node (node (lf 14161191059) (lf 8412670159695316156468) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 1035951066711900256) (lf 1499191) (lf 1499191)) (node (lf 14832804045) (lf 999876089398640652) (lf 14832804045) (lf 14832804045)) (lf 3293515)) (node (node (lf 88521223348365) (lf 119858981978166) (lf 88521223348365) (lf 88521223348365)) (node (lf 864796144299327646) (lf 1103478675661520916) (lf 864796144299327646) (lf 864796144299327646)) (lf 127008828350631) (lf 1117004866834595916)) (node (node (lf 15369281699) (lf 8486421113790339317824) (lf 15369281699) (lf 15369281699)) (node (lf 12027736546106338197510) (lf 1130512368859136032) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 64877763379250) (lf 7084387479601361141788))) (node (node (node (lf 81000834017446539126980612) (lf 981879283881033772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215908654132681342992) (lf 1026937270387376212) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 981901281160872082) (lf 1103492972668338246) (lf 981901281160872082) (lf 981901281160872082)) (lf 3293449)) (node (node (lf 117108525670547) (lf 8855419039062914973748) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 134700240912392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690018337) (lf 855785095410728998) (lf 53332690018337) (lf 53332690018337)) (lf 918820090991050763)) (node (node (lf 6375858207) (lf 9150593966940080570422) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744801) (lf 1103478675795738646) (lf 141300197744801) (lf 141300197744801)) (lf 1621361843598311524) (lf 15301927012)) (node (node (lf 10847144907794593103878) (lf 8265123235300205346880) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416455883) (lf 1103492970386636836) (lf 120410416455883) (lf 120410416455883)) (lf 9224480056518695862450) (lf 125354795368476)))) (node (node (node (node (lf 1335429) (lf 98967589650476) (lf 1335429) (lf 1335429)) (node (lf 12349472932) (lf 9150666030031676768320) (lf 12349472932) (lf 12349472932)) (node (lf 15906480325) (lf 134701315325990) (lf 15906480325) (lf 15906480325)) (lf 8121139288)) (node (node (lf 1433745) (lf 8412535051706494795828) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 126459138850916) (lf 1466419) (lf 1466419)) (node (lf 15101272277) (lf 1130534363252768862) (lf 15101272277) (lf 15101272277)) (lf 3244315)) (node (node (lf 10805764245) (lf 8412553067204515938358) (lf 10805764245) (lf 10805764245)) (node (lf 2039993) (lf 138004682096648) (lf 2039993) (lf 2039993)) (node (lf 15504007363) (lf 891817186803892286) (lf 15504007363) (lf 15504007363)) (lf 1080962875676033076)) (node (node (lf 10805813393) (lf 116560715481146) (lf 10805813393) (lf 10805813393)) (node (lf 15235375299) (lf 138000520839194) (lf 15235375299) (lf 15235375299)) (lf 61030076833871) (lf 1117018059967332363))) (node (node (node (lf 2483200005) (lf 9150404810258172526636) (lf 2483200005) (lf 2483200005)) (node (lf 11879686285) (lf 8412724216084984234060) (lf 11879686285) (lf 11879686285)) (node (lf 14966972619) (lf 134702926594110) (lf 14966972619) (lf 14966972619)) (lf 2105565)) (node (node (lf 10805715085) (lf 8855301945472603127860) (lf 10805715085) (lf 10805715085)) (node (lf 1482805) (lf 8855464095949909688410) (lf 1482805) (lf 1482805)) (node (lf 121510733439179) (lf 7010429357724455305228) (lf 121510733439179) (lf 121510733439179)) (lf 3260721)) (node (node (lf 50031738724379) (lf 8412634131997808754742) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148527) (lf 1130512367516958732) (lf 34638576148527) (lf 34638576148527)) (lf 9003074083391570215076) (lf 981890277923356679)) (node (node (lf 15235063971) (lf 1008908578226700346) (lf 15235063971) (lf 15235063971)) (node (lf 15369674949) (lf 138004682096666) (lf 15369674949) (lf 15369674949)) (lf 7584202856) (lf 8855247889082935050268))) (node (node (node (lf 1188959098322862084) (lf 8412670155297269645356) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1433767) (lf 14227947604) (lf 1433767) (lf 1433767)) (node (lf 1843345) (lf 1130514569895690302) (lf 1843345) (lf 1843345)) (lf 17248821441)) (node (node (lf 1220629) (lf 9150539922645040398388) (lf 1220629) (lf 1220629)) (node (lf 531458844581576726) (lf 1117015860944126048) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 6510338139) (lf 1071957875780075532) (lf 6510338139) (lf 6510338139)) (lf 3228009)) (node (node (lf 120956816359564) (lf 12214681654) (lf 120956816359564) (lf 120956816359564)) (node (lf 1581121) (lf 1130507970007253012) (lf 1581121) (lf 1581121)) (lf 135805189808295) (lf 981901273039798283)) (node (node (lf 15369347237) (lf 8412670166292385923136) (lf 15369347237) (lf 15369347237)) (node (lf 1035941177349128326) (lf 1103503965234642976) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2007251) (lf 105563585773596))) (node (node (node (lf 112710479093893) (lf 1008900881645305900) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702701) (lf 8855473099850629562452) (lf 11879702701) (lf 11879702701)) (node (lf 48933972254741) (lf 1130525565549002822) (lf 48933972254741) (lf 48933972254741)) (lf 3244301)) (node (node (lf 14295474325) (lf 1008905279691817012) (lf 14295474325) (lf 14295474325)) (node (lf 12416639157) (lf 134701180551176) (lf 12416639157) (lf 12416639157)) (node (lf 6510280736) (lf 8191210143922015158310) (lf 6510280736) (lf 6510280736)) (lf 1008892084880637963)) (node (node (lf 12819095703) (lf 9150611981338590085174) (lf 12819095703) (lf 12819095703)) (node (lf 1153027620231119024) (lf 1130507970141470742) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7382851658) (lf 868363)) (node (node (lf 12282290339) (lf 8855419045659984740416) (lf 12282290339) (lf 12282290339)) (node (lf 113263389532354) (lf 1130525563267301412) (lf 113263389532354) (lf 113263389532354)) (lf 2007221) (lf 136349911810076))))) (node (node (node (node (node (lf 155653) (lf 9150593952646429409308) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 8855446067257749012544) (lf 127005875298467) (lf 127005875298467)) (node (lf 42336231399437) (lf 1130500274633703462) (lf 42336231399437) (lf 42336231399437)) (lf 974951)) (node (node (lf 918828892453732493) (lf 8855464070661142249516) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12953460909) (lf 123159932829786) (lf 12953460909) (lf 12953460909)) (node (lf 119311307530437) (lf 1103503968053215306) (lf 119311307530437) (lf 119311307530437)) (lf 3244303)) (node (node (lf 117108525670533) (lf 8855464075059188760628) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622839) (lf 134702925594632) (lf 16711622839) (lf 16711622839)) (node (lf 17248821409) (lf 8781650069469870669862) (lf 17248821409) (lf 17248821409)) (lf 1116978477548142603)) (node (node (lf 53330676293661) (lf 1116992771199942710) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 1103500666028621846) (lf 4765294659) (lf 4765294659)) (lf 15906676941) (lf 1008926169741606923))) (node (node (node (lf 1335443) (lf 9150395803058917769260) (lf 1335443) (lf 1335443)) (node (lf 11678351522) (lf 954875278302806092) (lf 11678351522) (lf 11678351522)) (node (lf 5302214727) (lf 1130507971886301232) (lf 5302214727) (lf 5302214727)) (lf 1153058410315284664)) (node (node (lf 1433759) (lf 7527109350565335220276) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 131956831289446) (lf 3959873587) (lf 3959873587)) (node (lf 1843417) (lf 999889283538255880) (lf 1843417) (lf 1843417)) (lf 3277089)) (node (node (lf 14564139159) (lf 7822284278442500816950) (lf 14564139159) (lf 14564139159)) (node (lf 4161232922) (lf 137998104739852) (lf 4161232922) (lf 4161232922)) (node (lf 57731139264549) (lf 8781650087062056714310) (lf 57731139264549) (lf 57731139264549)) (lf 1008906378532012043)) (node (node (lf 123708011454621) (lf 123157785346106) (lf 123708011454621) (lf 123708011454621)) (node (lf 55530505150469) (lf 134703328296986) (lf 55530505150469) (lf 55530505150469)) (lf 110620845065368920025317422) (lf 94568469331996))) (node (node (node (lf 13221601413) (lf 8265006130714777223212) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 1026932872340865100) (lf 1433647) (lf 1433647)) (node (lf 1695949) (lf 134703731900490) (lf 1695949) (lf 1695949)) (lf 7986864191)) (node (node (lf 1450129) (lf 8412634130898297126964) (lf 1450129) (lf 1450129)) (node (lf 99517816152213) (lf 1080983764853407834) (lf 99517816152213) (lf 99517816152213)) (node (lf 1126021967331868874) (lf 8191020978444014092300) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3211591)) (node (node (lf 18143888236565) (lf 116560447045686) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405471) (lf 1130525561656688652) (lf 106115691405471) (lf 106115691405471)) (lf 61029942616103) (lf 1116998269764829248)) (node (node (lf 1351717) (lf 9150620990736868098106) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 1130500274231050272) (lf 125907840311429) (lf 125907840311429)) (lf 1153054011731837104) (lf 100066027552796))) (node (node (node (lf 106507) (lf 119858310889516) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 9150566961834990714964) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 138001460822078) (lf 6107603027) (lf 6107603027)) (lf 3252619)) (node (node (lf 46732801122309) (lf 12080463924) (lf 46732801122309) (lf 46732801122309)) (node (lf 100617327796375) (lf 1117018059967381604) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025195679) (lf 999900282413105174) (lf 123710025195679) (lf 123710025195679)) (lf 3252619)) (node (node (lf 4228128799) (lf 981884781439172662) (lf 4228128799) (lf 4228128799)) (node (lf 35738289045536) (lf 134700107366420) (lf 35738289045536) (lf 35738289045536)) (lf 1108016365720617126) (lf 1080980466318344203)) (node (node (lf 125906229502117) (lf 119859653066816) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 1103478676735262756) (lf 1663051) (lf 1663051)) (lf 2023603) (lf 9150503880653881835548)))) (node (node (node (node (lf 548875) (lf 9150611967044938924060) (lf 548875) (lf 548875)) (node (lf 12416589991) (lf 8855464081656258527296) (lf 12416589991) (lf 12416589991)) (node (lf 5167939596) (lf 1103489671985922086) (lf 5167939596) (lf 5167939596)) (lf 16712130743)) (node (node (lf 647185) (lf 1080958476085968940) (lf 647185) (lf 647185)) (node (lf 132504104607917) (lf 131956025983066) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002017000365523092) (lf 1130534361910591562) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195157)) (node (node (lf 1237015) (lf 1080962874132480052) (lf 1237015) (lf 1237015)) (node (lf 136902151184565) (lf 134703730999304) (lf 136902151184565) (lf 136902151184565)) (node (lf 7181475939) (lf 999903583229689918) (lf 7181475939) (lf 7181475939)) (lf 1116987273641295883)) (node (node (lf 87046201075363972919820304) (lf 8043645209526441345082) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624713411) (lf 137998776467478) (lf 13624713411) (lf 13624713411)) (lf 1957999) (lf 1117012563415990362))) (node (node (node (lf 1089541) (lf 100067101294636) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 123158993305676) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 1103492971191943216) (lf 7449731143) (lf 7449731143)) (lf 2056411)) (node (node (lf 1187857) (lf 9150422829054728552500) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 136355548954736) (lf 12148170915) (lf 12148170915)) (node (lf 52232909905995) (lf 5534689831825006821388) (lf 52232909905995) (lf 52232909905995)) (lf 3227943)) (node (node (lf 14564139169) (lf 8412580088802280210486) (lf 14564139169) (lf 14564139169)) (node (lf 1564735) (lf 1130494775330652172) (lf 1564735) (lf 1564735)) (lf 57181383442468) (lf 12483354682)) (node (node (lf 1335331) (lf 131953878499386) (lf 1335331) (lf 1335331)) (node (lf 14295802051) (lf 134703730999322) (lf 14295802051) (lf 14295802051)) (lf 131957436235950) (lf 9150359765465805717532))) (node (node (node (lf 73735) (lf 9150449846254446313516) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 9150621000632472748108) (lf 4228243495) (lf 4228243495)) (node (lf 16175079631) (lf 16443179112) (lf 16175079631) (lf 16175079631)) (lf 7919616062)) (node (node (lf 5570207763) (lf 9150503893848021368884) (lf 5570207763) (lf 5570207763)) (node (lf 9002839869819446395028) (lf 1026943867457142880) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853149) (lf 855760899175301132) (lf 14832853149) (lf 14832853149)) (lf 3342663)) (node (node (lf 17594132414476) (lf 954863183674900534) (lf 17594132414476) (lf 17594132414476)) (node (lf 105015911309471) (lf 137998641610772) (lf 105015911309471) (lf 105015911309471)) (lf 61029808136231) (lf 1026932871938015243)) (node (node (lf 10773132750418740527108) (lf 112163071557696) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1468216364241534982) (lf 1130507970812559392) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 811091) (lf 819740901202378780))) (node (node (node (lf 42334217805837) (lf 11543593004) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446957) (lf 8855446078252865290324) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 134703328591940) (lf 14295916691) (lf 14295916691)) (lf 3211529)) (node (node (lf 12147925139) (lf 8412697181293080428596) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925158) (lf 1117024657037197418) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160269275294) (lf 8191147092427720228900) (lf 123160269275294) (lf 123160269275294)) (lf 810733698323546123)) (node (node (lf 6375596059) (lf 8486511180285328752694) (lf 6375596059) (lf 6375596059)) (node (lf 141300197744825) (lf 1130491477466808342) (lf 141300197744825) (lf 141300197744825)) (lf 66528037642343) (lf 14630469643)) (node (node (lf 1368103) (lf 12885770304) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1130507971080994852) (lf 58829979639883) (lf 58829979639883)) (lf 1859795) (lf 954848890023739420)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150666010240467468316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11812520100) (lf 9150620994035402981440) (lf 11812520100) (lf 11812520100)) (node (lf 112713566560397) (lf 1103500667102363686) (lf 112713566560397) (lf 112713566560397)) (lf 66528440295513)) (node (node (lf 81605370723245044590002182) (lf 7527091336166825705524) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174686353) (lf 15033253984) (lf 16174686353) (lf 16174686353)) (node (lf 189122443157588) (lf 134705073422430) (lf 189122443157588) (lf 189122443157588)) (lf 3293463)) (node (node (lf 12282159251) (lf 102266795671606) (lf 12282159251) (lf 12282159251)) (node (lf 1581241) (lf 138003608223752) (lf 1581241) (lf 1581241)) (node (lf 15504023779) (lf 122058139566174) (lf 15504023779) (lf 15504023779)) (lf 1026919677798285323)) (node (node (lf 123705863954589) (lf 864793390150582330) (lf 123705863954589) (lf 123705863954589)) (node (lf 14161600707) (lf 137999715434522) (lf 14161600707) (lf 14161600707)) (lf 62129856929839) (lf 1117015861950873696))) (node (node (node (lf 4630585349) (lf 8486322023603420708908) (lf 4630585349) (lf 4630585349)) (node (lf 3020193804) (lf 136353133035596) (lf 3020193804) (lf 3020193804)) (node (lf 1827023) (lf 1130525564072607792) (lf 1827023) (lf 1827023)) (lf 2056413)) (node (node (lf 2214731785) (lf 8412580087702768582708) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 9150593986731289870426) (lf 12282388627) (lf 12282388627)) (node (lf 51683154083866) (lf 6124985642184786214924) (lf 51683154083866) (lf 51683154083866)) (lf 3178801)) (node (node (lf 118759605141654) (lf 7822338321638029361206) (lf 118759605141654) (lf 118759605141654)) (node (lf 4362592311) (lf 1130507969470382092) (lf 4362592311) (lf 4362592311)) (lf 1099008066820260036) (lf 1116994970222805003)) (node (node (lf 11208532131) (lf 981886980462428218) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 138003608223770) (lf 125908377182403) (lf 125908377182403)) (lf 131407076245678) (lf 8264952078723155656732))) (node (node (node (lf 1237127) (lf 9150503889449974857772) (lf 1237127) (lf 1237127)) (node (lf 11879702695) (lf 123159530176596) (lf 11879702695) (lf 11879702695)) (node (lf 16175079629) (lf 1130511271360757822) (lf 16175079629) (lf 16175079629)) (lf 17249018049)) (node (node (lf 12013723795) (lf 8486457135990288580660) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680295) (lf 8855473106447699329120) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832803997) (lf 1071933684510310412) (lf 14832803997) (lf 14832803997)) (lf 3277145)) (node (node (lf 87971467526284) (lf 123157516910646) (lf 87971467526284) (lf 87971467526284)) (node (lf 864796144299262110) (lf 134702523645972) (lf 864796144299262110) (lf 864796144299262110)) (lf 135805726941383) (lf 1117004865827602443)) (node (node (lf 125905692565667) (lf 9150503900445091135552) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893165251) (lf 1103492970118201376) (lf 13893165251) (lf 13893165251)) (lf 2023669) (lf 8264979100320919928860))) (node (node (node (lf 95118293082253) (lf 8855419034664868462636) (lf 95118293082253) (lf 95118293082253)) (node (lf 11216124826914795126800) (lf 8855464092651374805076) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1744981) (lf 1130514570432561222) (lf 1744981) (lf 1744981)) (lf 3326217)) (node (node (lf 117110136283283) (lf 9150566944242804670516) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653868811560468630) (lf 16441884680) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510329944) (lf 999900283486847014) (lf 6510329944) (lf 6510329944)) (lf 10470088732)) (node (node (lf 10805829783) (lf 8486529194683838267446) (lf 10805829783) (lf 10805829783)) (node (lf 106115288670369) (lf 1130500273559961622) (lf 106115288670369) (lf 106115288670369)) (lf 1621361844068098150) (lf 15436144742)) (node (node (lf 10847144912192639614982) (lf 8412697187890150195264) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410282221763) (lf 1130514568150859812) (lf 120410282221763) (lf 120410282221763)) (lf 2040053) (lf 126454307012636)))) (node (node (node (node (lf 1597573) (lf 8264952087519248678956) (lf 1597573) (lf 1597573)) (node (lf 12550791341) (lf 116561923440716) (lf 12550791341) (lf 12550791341)) (node (lf 13758931085) (lf 1103512761730449446) (lf 13758931085) (lf 13758931085)) (lf 8121024600)) (node (node (lf 1695889) (lf 8486322028001467220020) (lf 1695889) (lf 1695889)) (node (lf 3691421747) (lf 15301689444) (lf 3691421747) (lf 3691421747)) (node (lf 16711885013) (lf 134706147213416) (lf 16711885013) (lf 16711885013)) (lf 3277083)) (node (node (lf 12416376981) (lf 8486340043499488362550) (lf 12416376981) (lf 12416376981)) (node (lf 1531963) (lf 1103463281961631756) (lf 1531963) (lf 1531963)) (node (lf 15504007331) (lf 8781541996272953114686) (lf 15504007331) (lf 15504007331)) (lf 1080962874132037643)) (node (node (lf 12953329821) (lf 8412670162993851039802) (lf 12953329821) (lf 12953329821)) (node (lf 8338874188302428700867) (lf 16443179034) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7449960527) (lf 131948912394251))) (node (node (node (lf 4630683653) (lf 837764095804915756) (lf 4630683653) (lf 4630683653)) (node (lf 11611185293) (lf 1008918473831350348) (lf 11611185293) (lf 11611185293)) (node (lf 16040714443) (lf 138001461477438) (lf 16040714443) (lf 16040714443)) (lf 2007277)) (node (node (lf 11879456909) (lf 9150449850652492824628) (lf 11879456909) (lf 11879456909)) (node (lf 3557179428) (lf 9150612001129799385178) (lf 3557179428) (lf 3557179428)) (node (lf 9224371956933029675210) (lf 7231790286609372577804) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3309873)) (node (node (lf 85231410240267290920763402) (lf 8486421108292781178934) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228341815) (lf 1103492968776024076) (lf 4228341815) (lf 4228341815)) (lf 1099008066820014244) (lf 981890277923356683)) (node (node (lf 1368227) (lf 1026922976736215098) (lf 1368227) (lf 1368227)) (node (lf 14295801989) (lf 1103472079396962336) (lf 14295801989) (lf 14295801989)) (lf 62129789796400) (lf 9150395794262824747036))) (node (node (node (lf 1188959098322862084) (lf 8486457131592242069548) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1564847) (lf 131955623329876) (lf 1564847) (lf 1564847)) (node (lf 1974417) (lf 1103500668712976446) (lf 1974417) (lf 1974417)) (lf 1157561459784024256)) (node (node (lf 29139004465171) (lf 119858847760436) (lf 29139004465171) (lf 29139004465171)) (node (lf 531454995955236886) (lf 9150666047623862812768) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 6510338127) (lf 8191210129628363997196) (lf 6510338127) (lf 6510338127)) (lf 3309929)) (node (node (lf 990879889489035404) (lf 131953610063926) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 35738356162593) (lf 1103489670777962516) (lf 35738356162593) (lf 35738356162593)) (lf 1108016365720846534) (lf 1008922871206674439)) (node (node (lf 12148056197) (lf 8486457142587358347328) (lf 12148056197) (lf 12148056197)) (node (lf 1630405) (lf 1130525562998865952) (lf 1630405) (lf 1630405)) (lf 2007219) (lf 8265006121918684200988))) (node (node (node (lf 112711552966797) (lf 8855446056262632734764) (lf 112711552966797) (lf 112711552966797)) (node (lf 132503030849709) (lf 9150621005030519259220) (lf 132503030849709) (lf 132503030849709)) (node (lf 48384216547396) (lf 134703462809670) (lf 48384216547396) (lf 48384216547396)) (lf 3260685)) (node (node (lf 12147925125) (lf 8855446060660679245876) (lf 12147925125) (lf 12147925125)) (node (lf 12953526455) (lf 134701314785288) (lf 12953526455) (lf 12953526455)) (node (lf 15101321433) (lf 855775195645329446) (lf 15101321433) (lf 15101321433)) (lf 1026906483658555403)) (node (node (lf 14966579351) (lf 1035927976967716918) (lf 14966579351) (lf 14966579351)) (node (lf 1153027620231119008) (lf 1103489670912180246) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 7181451338) (lf 16107233392)) (node (node (lf 15503515811) (lf 9150566950839874437184) (lf 15503515811) (lf 15503515811)) (node (lf 119860593524939) (lf 134701181108260) (lf 119860593524939) (lf 119860593524939)) (lf 2023543) (lf 8412697168098940895260))))) (node (node (node (node (node (lf 286725) (lf 8486529180390187106332) (lf 286725) (lf 286725)) (node (lf 8486322024707295297670) (lf 9150593972437638709312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5167988804) (lf 138001058676774) (lf 5167988804) (lf 5167988804)) (lf 974903)) (node (node (lf 918828892453707908) (lf 9150611975841031946284) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879686289) (lf 125358956118106) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 1130525565817438282) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260687)) (node (node (lf 117110136348821) (lf 9150611980239078457396) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622839) (lf 138001460477960) (lf 16711622839) (lf 16711622839)) (node (lf 9445746397716005191840) (lf 8191210149419573297200) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 1008900880973791243)) (node (node (lf 53330676293649) (lf 9150666024534118629430) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033730115) (lf 1103503964563554326) (lf 5033730115) (lf 5033730115)) (lf 15906676909) (lf 1026940568519524363))) (node (node (node (lf 1597587) (lf 6863008545114027376684) (lf 1597587) (lf 1597587)) (node (lf 12483674284) (lf 8855392030659290234956) (lf 12483674284) (lf 12483674284)) (node (lf 6375989323) (lf 1103489672657010736) (lf 6375989323) (lf 6375989323)) (lf 9445854497302812229816)) (node (node (lf 1695903) (lf 8264979113515059462196) (lf 1695903) (lf 1695903)) (node (lf 3959840803) (lf 136354877866086) (lf 3959840803) (lf 3959840803)) (node (lf 16711950553) (lf 104465953177608) (lf 16711950553) (lf 16711950553)) (lf 3293473)) (node (node (lf 12416458901) (lf 105565330604086) (lf 12416458901) (lf 12416458901)) (node (lf 3959832602) (lf 1103469879031496716) (lf 3959832602) (lf 3959832602)) (node (lf 55531981545509) (lf 8781650096957661364312) (lf 55531981545509) (lf 55531981545509)) (lf 1026920777309929479)) (node (node (lf 12953329809) (lf 125356808634426) (lf 12953329809) (lf 12953329809)) (node (lf 55531042021381) (lf 138001863180314) (lf 55531042021381) (lf 55531042021381)) (lf 132507192058063) (lf 8412490002516081475612))) (node (node (node (lf 11074183301) (lf 8412580083304722071596) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 8855464088253328293964) (lf 3288719399) (lf 3288719399)) (node (lf 16174932173) (lf 134704671424600) (lf 16174932173) (lf 16174932173)) (lf 7449862207)) (node (node (lf 1204243) (lf 8486421107193269551156) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 1117012562409242714) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101305051) (lf 666609717644263436) (lf 15101305051) (lf 15101305051)) (lf 3227975)) (node (node (lf 18143888236557) (lf 8265096208204882935862) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372719) (lf 134699570495500) (lf 106115691372719) (lf 106115691372719)) (lf 57731273252903) (lf 954875280248963148)) (node (node (lf 29140078338083) (lf 1080966172667363386) (lf 29140078338083) (lf 29140078338083)) (node (lf 125908377182341) (lf 134702523744288) (lf 125908377182341) (lf 125908377182341)) (lf 974947) (lf 8264961085922410414108))) (node (node (node (lf 221195) (lf 123156845821996) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 8412724220483030745172) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 1130534361105285182) (lf 6107586627) (lf 6107586627)) (lf 3260675)) (node (node (lf 10182836931262867980292) (lf 131953475846196) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802505322663) (lf 9150666049822886068324) (lf 135802505322663) (lf 135802505322663)) (node (lf 123160269373646) (lf 882793492458504218) (lf 123160269373646) (lf 123160269373646)) (lf 3187075)) (node (node (lf 6375612447) (lf 8855419040162426601526) (lf 6375612447) (lf 6375612447)) (node (lf 4362469408) (lf 137998642249748) (lf 4362469408) (lf 4362469408)) (lf 9076870067985174806694) (lf 1117009264881107028)) (node (node (lf 125905692565637) (lf 123158187999296) (lf 125905692565637) (lf 125905692565637)) (node (lf 50033081294923) (lf 1130500274499485732) (lf 50033081294923) (lf 50033081294923)) (lf 2056419) (lf 116558702215196)))) (node (node (node (node (lf 286739) (lf 1035913683316555804) (lf 286739) (lf 286739)) (node (lf 12416589989) (lf 9150611986836148224064) (lf 12416589989) (lf 12416589989)) (node (lf 13758980293) (lf 1103490771497566246) (lf 13758980293) (lf 13758980293)) (lf 16577781943)) (node (node (lf 385055) (lf 1116987273641803820) (lf 385055) (lf 385055)) (node (lf 132503030833297) (lf 136354072559706) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834291348) (lf 1103503968992739416) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3162391)) (node (node (lf 10256632915856606773254) (lf 1116991671688314932) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1515701) (lf 138002265882632) (lf 1515701) (lf 1515701)) (node (lf 6778806339) (lf 999907981276201030) (lf 6778806339) (lf 6778806339)) (lf 12080701492)) (node (node (lf 10625756967207516225552) (lf 8265006138411358617658) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161584323) (lf 1130534358420930582) (lf 14161584323) (lf 14161584323)) (lf 62129856929895) (lf 1026943867054456843))) (node (node (node (lf 872488965) (lf 8043600165833586163756) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 125358016593996) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 1130514568956166192) (lf 7449862223) (lf 7449862223)) (lf 2056379)) (node (node (lf 1140957193) (lf 7822284277342989189172) (lf 1140957193) (lf 1140957193)) (node (lf 12148170899) (lf 8412724223781565628506) (lf 12148170899) (lf 12148170899)) (node (lf 52232909840411) (lf 666609712409772044) (lf 52232909840411) (lf 52232909840411)) (lf 3260711)) (node (node (lf 101165808402580) (lf 8486367065097252634678) (lf 101165808402580) (lf 101165808402580)) (node (lf 35738356244535) (lf 1103478675124649996) (lf 35738356244535) (lf 35738356244535)) (lf 55531914428452) (lf 12482723851)) (node (node (lf 2617548835) (lf 136351925076026) (lf 2617548835) (lf 2617548835)) (node (lf 15369543875) (lf 138002265882650) (lf 15369543875) (lf 15369543875)) (lf 1080995317645164718) (lf 6715425576528734748700))) (node (node (node (lf 188423) (lf 112161729380396) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 1117004865827848268) (lf 7449468967) (lf 7449468967)) (node (lf 1843405) (lf 134706147819630) (lf 1843405) (lf 1843405)) (lf 7382745150)) (node (node (lf 1812127763) (lf 116560312827956) (lf 1812127763) (lf 1812127763)) (node (lf 1098977826827436180) (lf 8855464099248444571744) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305045) (lf 882782497342177292) (lf 15101305045) (lf 15101305045)) (lf 3162443)) (node (node (lf 15944663597068) (lf 8855392018564662329398) (lf 15944663597068) (lf 15944663597068)) (node (lf 7084410014100092207262) (lf 1103472078591655956) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 131407143526599) (lf 112157300195339)) (node (node (lf 11611185315) (lf 8265060184905422045248) (lf 11611185315) (lf 11611185315)) (node (lf 12027736546106338197510) (lf 1103489671583268896) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 811059) (lf 8855256896282189807644))) (node (node (node (lf 80999653353768227677749252) (lf 136350985551916) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695672337) (lf 9150593983432754987092) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569923) (lf 1103512763743715396) (lf 14698569923) (lf 14698569923)) (lf 3227913)) (node (node (lf 14295408787) (lf 8486484157588052852788) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 134699569741832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610177917086) (lf 8191210142822503530532) (lf 122610177917086) (lf 122610177917086)) (lf 819740897712504843)) (node (node (lf 4228112407) (lf 1008906379203444790) (lf 4228112407) (lf 4228112407)) (node (lf 106115691323553) (lf 1103473178237517846) (lf 106115691323553) (lf 106115691323553)) (lf 66528037642341) (lf 15033491552)) (node (node (lf 56628540203047) (lf 131954281152576) (lf 56628540203047) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 1103489671851704356) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1859763) (lf 8855392004271011168284)))) (node (node (node (node (lf 1106053) (lf 6715425585324827770924) (lf 1106053) (lf 1106053)) (node (lf 12349391012) (lf 1080969471202246720) (lf 12349391012) (lf 12349391012)) (node (lf 130305886871693) (lf 1103503965637296166) (lf 130305886871693) (lf 130305886871693)) (lf 66528373178456)) (node (node (lf 1187975) (lf 100067638165556) (lf 1187975) (lf 1187975)) (node (lf 132504104607889) (lf 131956428636256) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101272277) (lf 138003608305758) (lf 15101272277) (lf 15101272277)) (lf 3162395)) (node (node (lf 12282224791) (lf 8043618185729653817398) (lf 12282224791) (lf 12282224791)) (node (lf 16711688377) (lf 16442523656) (lf 16711688377) (lf 16711688377)) (node (lf 15369789635) (lf 1071978769453793374) (lf 15369789635) (lf 15369789635)) (lf 98965107064884)) (node (node (lf 12953329823) (lf 9150449853951027707962) (lf 12953329823) (lf 12953329823)) (node (lf 15235342531) (lf 137999849668634) (lf 15235342531) (lf 15235342531)) (lf 7584211047) (lf 125351439925259))) (node (node (node (lf 2483134469) (lf 819749697295401004) (lf 2483134469) (lf 2483134469)) (node (lf 26391299260428) (lf 8265123241897275113548) (lf 26391299260428) (lf 26391299260428)) (node (lf 1958095) (lf 134701986414640) (lf 1958095) (lf 1958095)) (lf 2105589)) (node (node (lf 3288473609) (lf 8486367063997741006900) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 8486529214475047567450) (lf 12550824099) (lf 12550824099)) (node (lf 51683154018330) (lf 6493920523659648335884) (lf 51683154018330) (lf 51683154018330)) (lf 3211569)) (node (node (lf 118759605141652) (lf 112162400469046) (lf 118759605141652) (lf 118759605141652)) (node (lf 4362592303) (lf 1103489670241091596) (lf 4362592303) (lf 4362592303)) (lf 1099008066820260004) (lf 12886007872)) (node (node (lf 1351843) (lf 8412724206189379584058) (lf 1351843) (lf 1351843)) (node (lf 14295867589) (lf 16442523674) (lf 14295867589) (lf 14295867589)) (lf 1974385) (lf 8412526031313100505116))) (node (node (node (lf 1368199) (lf 116559775957036) (lf 1368199) (lf 1368199)) (node (lf 12819243183) (lf 125358553464916) (lf 12819243183) (lf 12819243183)) (node (lf 16174915729) (lf 1103490773108179006) (lf 16174915729) (lf 16174915729)) (lf 17248952545)) (node (node (lf 14161207443) (lf 954862084163272756) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 9150621011627589025888) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832738461) (lf 7231844329804901122060) (lf 14832738461) (lf 14832738461)) (lf 3318163)) (node (node (lf 120957017759892) (lf 125356540198966) (lf 120957017759892) (lf 120957017759892)) (node (lf 864796144030826654) (lf 138001058529300) (lf 864796144030826654) (lf 864796144030826654)) (lf 135805726941351) (lf 14228185172)) (node (node (lf 12148121765) (lf 116561118134336) (lf 12148121765) (lf 12148121765)) (node (lf 15503777987) (lf 1130514567882424352) (lf 15503777987) (lf 15503777987)) (lf 2056437) (lf 9150422815860589019164))) (node (node (node (lf 112710479126669) (lf 9150566939844758159404) (lf 112710479126669) (lf 112710479126669)) (node (lf 91882494649641645491191824) (lf 9150611997831264501844) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48933972369429) (lf 1103500669249847366) (lf 48933972369429) (lf 48933972369429)) (lf 3178765)) (node (node (lf 10537312389) (lf 8412724202890844700724) (lf 10537312389) (lf 10537312389)) (node (lf 106115288719541) (lf 16844537864) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332622901280) (lf 7305766428382346068006) (lf 53332622901280) (lf 53332622901280)) (lf 10469212171)) (node (node (lf 12819112095) (lf 1026920777712959542) (lf 12819112095) (lf 12819112095)) (node (lf 141300197630113) (lf 134702523662358) (lf 141300197630113) (lf 141300197630113)) (lf 60480320979018) (lf 15435874315)) (node (node (lf 10847144912193109417990) (lf 8486484164185122619456) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410416439491) (lf 1103500666968145956) (lf 120410416439491) (lf 120410416439491)) (lf 2007269) (lf 10469851164)))) (node (node (node (node (lf 1204359) (lf 8412526040109193527340) (lf 1204359) (lf 1204359)) (node (lf 12550774947) (lf 8265096220299510841420) (lf 12550774947) (lf 12550774947)) (node (lf 15906480269) (lf 1130534359494672422) (lf 15906480269) (lf 15906480269)) (lf 141303956299993)) (node (node (lf 1302663) (lf 819754095341912116) (lf 1302663) (lf 1302663)) (node (lf 3959857203) (lf 131956697071716) (lf 3959857203) (lf 3959857203)) (node (lf 1777877) (lf 138004682096744) (lf 1777877) (lf 1777877)) (lf 3178785)) (node (node (lf 14563860629) (lf 837769593363054646) (lf 14563860629) (lf 14563860629)) (node (lf 34638576115739) (lf 1130484879725854732) (lf 34638576115739) (lf 34638576115739)) (node (lf 1035953273856082082) (lf 972881980096708670) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1116991672695062580)) (node (node (lf 15100813469) (lf 954865382698156090) (lf 15100813469) (lf 15100813469)) (node (lf 1613893) (lf 16845832218) (lf 1613893) (lf 1613893)) (lf 7449960495) (lf 136347495776267))) (node (node (node (lf 4630814725) (lf 9150422824656682041388) (lf 4630814725) (lf 4630814725)) (node (lf 15906218125) (lf 8855446073854818779212) (lf 15906218125) (lf 15906218125)) (node (lf 14966972615) (lf 134703329247300) (lf 14966972615) (lf 14966972615)) (lf 2007261)) (node (node (lf 1187981) (lf 7822338320538517733428) (lf 1187981) (lf 1187981)) (node (lf 3557179412) (lf 1035947768177016922) (lf 3557179412) (lf 3557179412)) (node (lf 1126021967399051474) (lf 7305577262904345001996) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3350935)) (node (node (lf 85232590831888008332066826) (lf 918834386655871030) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228309039) (lf 1130514566540247052) (lf 4228309039) (lf 4228309039)) (lf 1892455) (lf 1026926274868150283)) (node (node (lf 12013854883) (lf 8855464078357723643962) (lf 12013854883) (lf 12013854883)) (node (lf 15369543813) (lf 1103473178908606496) (lf 15369543813) (lf 15369543813)) (lf 7584202800) (lf 6863008536317934354460))) (node (node (node (lf 1188959098322862084) (lf 954857686116761644) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1958063) (lf 136353669906516) (lf 1958063) (lf 1958063)) (node (lf 16175079569) (lf 1103503967247908926) (lf 16175079569) (lf 16175079569)) (lf 3162371)) (node (node (lf 46732801122323) (lf 123157382692916) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015777091751) (lf 1035953265735155812) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338079) (lf 8191093040436098662420) (lf 6510338079) (lf 6510338079)) (lf 3342697)) (node (node (lf 1302559) (lf 136351656640566) (lf 1302559) (lf 1302559)) (node (lf 35738289045536) (lf 1103490770289606676) (lf 35738289045536) (lf 35738289045536)) (lf 1108016365720846502) (lf 1008922873824018516)) (node (node (lf 15369412773) (lf 954868681233039424) (lf 15369412773) (lf 15369412773)) (node (lf 1777863) (lf 134700912672800) (lf 1777863) (lf 1777863)) (lf 2056439) (lf 8486367050803601473564))) (node (node (node (lf 774704907479523460) (lf 9150593961442522431532) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12953460911) (lf 1080980466318524500) (lf 12953460911) (lf 12953460911)) (node (lf 48384216547348) (lf 1103512763877933126) (lf 48384216547348) (lf 48384216547348)) (lf 3293453)) (node (node (lf 14295408773) (lf 9150593965840568942644) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 134701985955848) (lf 12953526455) (lf 12953526455)) (node (lf 15101321377) (lf 8781505954281794551846) (lf 15101321377) (lf 15101321377)) (lf 85769020735499)) (node (node (lf 14966841503) (lf 8855473083357955145782) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620231053472) (lf 1103490770423824406) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 16175177957) (lf 16643981319)) (node (node (lf 12282355879) (lf 8412724209487914467392) (lf 12282355879) (lf 12282355879)) (node (lf 119860459299010) (lf 1103512761596231716) (lf 119860459299010) (lf 119860459299010)) (lf 991351) (lf 981870487788011548))))))
set_option maxRecDepth 524288 in
private def p25905 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2234176820904062ee429b88890ad2220a508c33d066624c24e3c5e70bae083c3198537138e08342ef884914160a2413d8a170ad2387c50849c7850a0c5c149888d110615bc447483d8c5e20f41448285138e26543698e189c3f157c2b184410b6138662eb85e70c6618bc5d18335123e2e7c1078305177214dc4e4856f13790a9e3698e19054e175c2f585e70c6618bc5d18b9f041e2e5429b89bd039622ac6ab82f9132a387619a891e9c370cd41b04e1997360a9c3698ba30c5e08b431686311c32026c05280a91c362e541178b250452097c00d8bbb010601fc3238bb509d611544e3826d132a06941bf4e1b8c5e08b47094e198c5e385e11682269c2b316c2148c669c2706dc11446d39be62e7a1f8c31506f50a9e19382a7054a08b4316862f0452089c00d8029036e06f404d80a9048a094c12f8401172a2e5c5cd8bbb175e08bc02881f100d210a459286b101061b5c20186d307e20e1c20e8ba69c2300d402f4e0f86062e7a706c25705c10c8e152833d0645370e05d8dc28d1b1a34374866c9c170a7c1914b0f88ca174a57bcb0f15ed382621b80aa9bf710ac2138dfa9c0f02646ca4e05853e0af259dcb3b1c0700bc02d4e018dca1ab26ffc6a31bfb1b943374df580a237d26fdcc131ab230426e8c04f1ba137de0678b9685c30b846e48df31bed37e60538358967718b46ac83fd08262cea6eaca110b2e37526f9c62f062a37ca6fbcde904ba36e26fac03100b537ce18183509b7318bc2f585df02ee36e4178835885c3372417046798dd219e26cccd9904e937c63168b97175e15346ac8baa9ba7010c03f4dcd9ba61ab26d3c43f1bc10b86317825d044e0b846e24c758862369a334c429085a31d2330c6ab0d621984334866b0d9637326f7c68501290b860bd862f04ba089c1ac823d05c1199604a86810d0a1984332866b0d8e37366e6805e9bdb1b9436342e185c2084a6f5c4351bc1369e3168da69b9f07c40678dcf0d5d37a6318862f0bd6177c178838106a1379e1c483d29bcb06b41154c2b8c5a10a42168c2f1ab230aa6f1cd431789378631684ee9bbf356463d4ddd975635645d74ddb80b60014087427784ee025235bc06f04e619e437486b69bb310c40554dd19ba202526ebc6e50d21375650b85991425374e37286849ba31a1c6e7cd51021d09de34482770d7b19a435e4dcd80120f3a6e4c2610161370e0a98d949b3b1b9c3474d9780b60254628cd970cd51a76370869c816318bc058408f8c5e023c13080b1837a08aa047cdcd1802307c0d780511b3e08b431780b10112023c0af8d9d17c236ec61c825d06b20d54169835b1b9102c60588d9f18a208ec61c4c519b9a300460f81af1b3e08b412e8bbb00ce370c6e780b917c236e46284dc38c5e097411580211b86108c6c980ab02fe326a6e7c24700a218bc04a8d9b0d0a0d6c33283510d5a0b4c0f84dcd816208f46cf4dad9b5a1aaa6e5c169021d37261398d5503e1371e37386aa9b571ba434c40b19696367c6e28dbb17c202c46ce825700ca08b4317862d047208ac6008029006e2eec0a3806f0cee198434b8dab06aa029c0bf817b0802326c5c78c8d019e12bc09f4dab9b3e36ac6e2c6330c5e090c12e8dc09b87367c319862f0132026c1aa828b017e090c6e0c1b7045536fe21d84ee8d871b9c3614dbd8dd21a0a6ddc1770c5e095c1b7c36f06a91a7e34f818a9b1f17ac2ef805500ae0bc46c74db98c5e05dc1b583549b6f02543428db58cca1a440884db38d261b843574db1821e016c6d7c68f1b5b1b9c3354dab86d231426cfc62f1b3d36a621a80aa9b4f104c1fe4da58cd21ac26d1c50d0aed368635880950cd21a226cfc25d044d36760b08bba9b3709cc6ccc0950d6a365e37386809b2b010403f4d938c5a10ac2138d91990235646464d8f8c5e027c05083589b1b18143254d8b83be355a6c4c43f09dd0d4e2ff861886a30d4c05283509b0f17e41db84d3090d359e26b8d669b0b17fc3264d7f8bf635fa6c1c26706c1360606181aa9aff0aa41654d7d8bea194431246238bea19443114d7b8bea0c1c3144d79837200aa189c0f90bea0aac18982ca9aef066c07d81569aeb06141b14d738c0e19326b8c5f9055604041654d6f8bea0c5c3134d6d81860e026b5c5f50c450a5e317832b056e0892141c297050602aa6b4c4d700ee068c0ac4d67834201dc0ac4d658bce176469f4d6384b608926b0c5f70a6a19042434d5f8c0e0cd416c4d5d865606dc6adc25d04490fe61c983f89ab310e41c984009aaf17ec18482c89497355c52585690ade2932525ca510ad6292a6abca49148e15b4521462b8ca618aa000c0070002091c0f982751aab1aac37386b49aa71b246a8c6e10d25353e15582c88377028c01541b9837206ec2f94d4d888602aa6a5c6550c55352630586289a8f025c04f81aa9a8b17d43154505814a06aa1fcc43907f1140e28285030c852c3e58784af162935062fd81df0a7913a61c68d4089cf13a405384e69a8705e427f843509d53506207843107f117a62c485e90bb634fe26b86429a7b0fac2594223837a088a69dc3eb097134e62ac8d2c9a6f112422d80aa9a6b178c2ed8653060e129c3134d33952e124c52e4d318c06186a697c46b08da00aa2cac61b0b960af22c9c5930b2a0252197c2a5065e0c82696c1bd04b6081a695c26d0461) (q (ReplayFast.packedGroup 6 0x1b9435a86ad04f207cc2db858f0a7e37521bacba300ce38f40af80a5009a18bc1ba8dd7016e091c48b8c67085e385c6cd4917848e029c05285b50b6214fc2db81f31aaa09e234ac0a5021a01746dc8b93122e2f241b482e086bf017408680a50d2a24541af8ba31b722e4a48ac17902fe2f321afc0a5021a017434a86af06b609dc053862f122e26341af8247049e24546eb435f9c7a01345a881f30d621b5c3658b5b18b6109c1af4b5b814e18b46ac840118b20e0c21583d296a3029c052853f0b6a319c50bc54518c90d7e033815f009a1a2404a80b706bd263671e815f009a373c05380a50c5e091c1278c25122b319c48a8226922f09dc02e810d014e02943178db906a20b4c3498247049e2f145f08d9f122b0a242d846af98c236e45ee469584ee04342f585df065a0bd434a469382be013470e86930dc21abc2eb46a1976a05e45c9469585ae0ccc317891484ef017408680a7014a18b42f585df0c5e2e5c5e08db902f20bd46058c1904ee0cc42578c130d1f1004014822a8cfb0cd448a4331866a245a13bc05d178205e460c8dfb014a04346dc8c0b0bd6177c17a8b9700ce057c053804d0c5a18bc1988c1f0b6216dc1158227005208b42008c13095e197c1468c05016e092413b465f8c5a18bc494833d13190cc602e8bc102f23064052810d1b7207d63238c0a80bb01740fa865f06620b4c50b8c068663197c198805d03ea37dc5cb80a51c1e051c7148b2c8cbf01740c1810d1be637a20fac6310c5e07d416983510306197c6f983808cbf07d416980b502be013450b8b9f019e38945f4833b0cd61b9c34781108677013434d405d866202d40af804d0676197c71b867d174630940678e1d1c1e1a3c0a181470dce2cd4335805d1b9200cc5f6467d82be0cec32f80b51bb5197e19d8331016a02945cb8c0b019e19f4707869516590cee0c1810d03020cc405a80a50cbe2e5c605867d165a0cec34ac143028a2d44703822d009a38a411e8c0517c60924019827300b619be6fe86b8867719f45968b97066202d40af80a50c5e062433786a506761b8435d82271c5208b41398c048cfb2e5c0338331016a057c052862f028e062435286e10cfa089c116802f00dd19be06780670d4204f232fc0b502be013416b8ba3019e197c0a18db50311197e16b865e866318bc1ad833105a60d4434a82d71c06197e71e8ba3019e019c0c1810d030202d4053804d0c5a2d6c02e866b0dce197c00a83830802139c62d84f10cdd2d6e04c802d005e00d459a8e3b18a919be5d18067016a057c026805d0cd619bc37386e50cbe1a8c00a818b070e2d6c62a4e3d814a18bc6f24b5b813205140a38b5b166a010471dc41d0101380e31782d306a20b5c5d180cf016a057c02681431c06062c6dacdb50d45380e0c1862f05a60d4408681810c5a380a71cc0b500c7013403146a18c5a1a6437486a10316380e27884e68d2b0d6c317833105a60d4419a8c0a866302d40af804d066207d45cb8e1d0d1e1b9c335869517cf2f8c34dc03300b51a5605a8099009a016c016802f165a08f403f4691805e1a6a0fac15f1c6e1a445cd81f51c4a2e520fac0b502be029c052804d035e36c434a824f0dae2eec35881f48d23057c71b8691016a013470e868f0dce19ac5f38e03166138de05a82471b612f9e026815f1c3a1a4c37086af0d1e1b9c33580b5014e02946d8805b049e001c019863503eb07d429f85b48d37051c03746359c4a3002198c3310c6a060c0ac8691809a057c3488e1d0d1e1b9c33580b502be02940268db100b6091c0198e2917cd1a4605a815f014a36c41238e2917350cc631a818302b2050c05a810d02be01345cb8067019e387434986910dc21b94343869b027a04fc1988c7518250cc6033815f0bd6177c2578c1902fe0bd460582a706620fb404a4e35809a365a719c04d1c2137ee3168dfa9c630d7413c4ddb849a36c22ebc0a50bad36c602686950dae1ac40f8800f000e36c234ac04d0ce61a546ed4dcd885e364a5ebcdcd03ed245e316862f0666245a5e9cbd71ab22f4a717cbb9171d38b67148b209c5718b4213842b170635645c04dd7984a0b5c5ba4dc19bae1a6a6dec015012a36f43314be78c5e37045f34e25836e3892366c6bf0d9938a6317823b044d389e341809481cf00c402680b5028a017434680e69c4b18bc11c82289c4737fc0c44e21809a02bc037805d1c3f37f433d4e1d819e043a55bcab707d6290a70cc62f1b89383e02680b502c606240878dd70d45374e24885069b9302f41208dd29b8b06f412d822a98a3314402e4bb98b8616c250bc62f06d20d42508c689012926566dd8dc48da70a7c15f42a786b618bc4ca40b18da618bc5d180b1054e0d6c4caca111c390a9e31882a70da62e8c05883f1123f18bc4ca40b181621b4c2f585df03fe271a058c0b1123e2e5a4caca111329247e15386d30c6207b41f886d3174618bc50b8995066a383c48f4a178da62e8c2f585df1422271e18182ec907b01442ebc62f1bca07c2153c2a70bae18bc41e835111130da45cf483d854e175c41e82851b3d20f615385d71c1a17ac2ef862f06aa05ec6e48df305e1175e41e8ba3066620f45d185d7050a284413d82890bd6177c444820305da271c5dc48898b5a37545dd45d7974620f42eb85eb0bce177c3198333067a212441b829305fa) (ReplayFast.packedGroup 6 0x4e641e8669193618b409c8d5918f610b40338e191832093c2a6854904a231840b584b08a9319a409c80b71676094c61a44b18c5a35643328c7a827319a409c80b7015e30d45a282d584a638a209cc669190e04e4630866905c201743178257131a0d52128c06700ba01343178e1904ba367c60c822b06b20d54116824f035a0b4c1ad81f10d621aac36b86e70d121ad404a827302c230d46dd8bdc827338643348c19107a326c214806702d601341288095096204e461a82d50b72325a16ac251012a1a1437286ad0c5e36641168229035a0dd40f8854b0a920b5209cc6830dd2198c34086e70cee19a4033804d0c5e094c714822704562d1411681ad005e2cc403783e90272005233fc62d0862031448b84008cd3386441e8669123e37340b680670cfe091412e82530d26302c612854d16a302dc332467f8cfe18b43178b3f845600a4590c4310801247e0478c668cd319fc59080a9048a094c3348c75123d19a641e862d0cfe10041c68dcd02da019c026866901292c8633f8b3b1c322c8259dc05d0c5e02b411580211bb12c8641e832d06be19fc6e6816d00ce013404a86810dce19dc3238b20966300bc0394b2180ce18b43178227045608b401481b707fe30042018413006601cc5a5467f895e2c8459884af107a19fa590c83d095e32346e6816d00ce2c8405b80af185e38a459f4b319c1a316a590c04d0c5e38641158c13036e093c5fa80950066314250bc0b7084a19924c6c3691895247e05b80af16611abe05b842b0a8e1992319c62f04560084319862f044e08ac05581b70d5d20f648f80a11079247e317883d004208aa48bc0230155245601080a1045520f602e86330c5e097c113822b036e10dc2d880ab0b861abe05f82428d4318bc12f822b005218b421e84008d37002402f468b8d16025234ac62d1b211a4e3168c5918c235642578c5a8d23013408841f5812a1a04373866b03e919fe3238c8c8cd319a43238c708cd31a04373866b1c65017670c805c8ccb013433245d79ab2321a1f6c6691902109464642a78d0202520fac00700bd01760af80a7014a0134153805d02f605d40fa85b10b6e0fb42eb8b971782302c60c8dfb00ce02d404a86810dce1ad433f8e31180919fe05380a5177207d22ebc0a503ea01740ba82a7009a18bc2eb867f17ba02d434a8c3506ba379448b467f87da029c05281f50b6a14fc02e817502be0134316862f0cfe2e4c05a8691045600a40d6840106ea01a45d746918c5a109c2158ddc8cff0fb405380a503ea16d429f85b100ba05d40af804d0c5a019c33f8e3d0d220dd4213842b17a51a4605b85c3178919fe03385d707da029c05281f50b6a14fc2d8815f009a18b42f385df0c5e02d42b18d591bca16dc1ba81f3084e1aac37385c30d6a38c461745d787da029c05281f50b6a14fc02e817502f60a9c0af804d17462f3471e8c6100ce02d41ba862d084e10ac62d859b9ab231621f6c0a7014a07d42d8805d02f618bc1f6824d048e2d6c61243ed814e02940fa85b100ba05ec3178c0b04922d6c60241f580ba05ec0fa835f86be093c1288c0a86bf307c1268c6683eb0d7c153815f014a013431781f51776326c6c98067012a1a04373866b045606dc34d8c0083eb0d7c15381f507d9164e6ef8c8687db2ed4033815f014e0294026862d0c5e08ac01481b708022fec64380330852365a0fac35f00ba05ec1f681f51c7a10bc0af804d00ce05ec1ba854d0c8e14fc05380a5013e18bc62c822b00520f6a1f6c05d02f6191c5d143cf8dca1b1c1e742d585aa174a1afc05d02ea029405a80b7015e2f147148b2880bb0a9c02e815f014a01343178b6916e22e240338e3d1c5608ac014835f171e093c1f68375016e02bc7168b7487db029c04f853f0a9a0f6c5c0435f80ba2da41538b89014e18bc0528b71044e38ac71e806702be01342da85b10a7e0d7c1ba824705122dd21bacda103e50d7e05b85c316e90a9e02e817d16e205fc5bd817916da17ac2ef82f5014e02941af835d054e0cc45ba8e2f1c7a2da4033824d016a057c053804d06ea1ac436b86890ce602541f6842d16762e0a1bac24d03e615145c6435f80ba05f45b88e3d16d2019c0bf8b7b049a05e45b680b50bd6177c17a815f014e0294026862d06be07cc29f85930b6a2dd45c7854d170235645c18429012a1a04373867706e9164e71e8b6900ce2db405a8b7b02be0134318826706fe247c48b8b8f0b362d421afc04d00ba05f40bf8b7b16d22dc40bc8b6d016a0d7c033824d0bd6177c17a815f014e029431886b10d561b5c37386890d6a175c6eb837f04f2247c2db85930b622e3a2ebc05d0d621b5c33f837582fa2da4033817916da02d4052862f044e38a4116869116410d7e033824d02be029c052862d0c5e175c35886ab0dae1b9c34486b5012a08ac1138029045a10041398b8316ea10a4717427785ae376a02ec05d04ee0d7c1ba824d05ae1a4c12680a7014a1a8441e86ab0dce1ad43238bbb0b6216dc34a8b9b016e09e234ac0a7014a2ee21bac695174601745e682771c7a043405289150d5e0d7c026898d187a0dd450b8c67173e375c05b8916973f029c05285b10c5e2d6e1448226942f2e8c0338e3d021a057c052804d049e10bc5a88dd7142e07cc35886d70d1202540578e2916692d46127804d016e025434086850dce))) (q (q (ReplayFast.packedGroup 6 0x18962fa86248c5317d431446278bea189a262c62d09891ac630586228d5b17ec6a746ab80ae34b234cc05d16291a5e1328e088d2b18242e9405b9c46016a349c0670196051409e46898cba190a343c24901720d74139468582d6014416b8e1c87b701641ed468382f213b2340c63b06f519fe373869680df0194059822f006e01ba334c0c9021d197e01383c88c670174581459382ea02aa2a4c029079112c630385d287db097c2da43cf80ba2c6a0f9c05103e50256343809486bf017458342e1818a0b5621980aa84a303146d441398f7e0cd43e940b184fe02aa02fc2810155017602e82e101610176058805f00ba18bc12b888906a902c602f8ba31c3218b4058805f00ba09446df813884a318b40588d5900be2eac12880b10a921a841f2805f009a2eec5cd8b971be210b405b8b7b0cc2002c0f940b19c320b541e7825106be017c02e8bbb17362ebc5d58b9700d210a40588da7027102c605b805f0162013431780950d021a1437386e50cd61ab41f68b6905ae166c0f8858f035a1a221f6c0b700be0fb40688df516990fb602c805f009a0cec02d8b95005a00d40db802b07162e9a16ace1905a906261ae818885ab09441e7835f07960fb402f862d17762ebc5cb82d50a9a01a402f8b5117350f3e12884b085ab059409c8d431725094602f8ba304a2017431684ef079e164a128ce1900be10d4128843317550946054805d0cfe017c09c83cf06be108c054805f0c5e2eec5cb8baf00d20b541158b25035a02bc128459380be2eec3238bb489d71b0c33543cf886e26ca09cc1731769017e09c82e10272017c05a86b08273017c05b883d016a04e459486328273017c0578b351c32017c0578b2d016a263441e891700ba04e41e784eb16b601645b844eb8c5a179c2ef83cb0a9a159c3c48b70879f04e441e85e70bbe10cc2b38b5b0a9a18b455f8591089613aa047cdab0d89017e04782e100be023c09c805d0da23734334865f085a10a41e7862d0b25197e31685eb0bbe18c448f8c9b1c32350c1bf8be106ba271c32f4669985630e202fc08f05c2017a198c4370b61017e70c805e844f00140fcc04d00b5017e11381f900ce0134368835f012a1a04373866b0d8e089c368805f183e1a4c5c6405f844e07e4033804d0da20d7c04a86810dce1ad433481390662017c316862f0b32165c34c89b480bf19a4033804d012a1a04373866b0d2a1a0c02f4331812a1a0437386b50c5e166c1ba82d3035a0cc4114822d04e5089e2ef86d10bce0f2c2b3835f03f219a409c8067009a18b431782271816247c2a68abf06ea06b42c88689845208b46cc42278da207e4033804d06be02541138c1f0d121aac5c6468981521a22113c1390da207e4033804d06be025434286e50d5a1a0437386b50cd218bc1138b4b0b6e366413c822d066208a416981ad03e12d2e2ef85e70796159c09c862d169615345c184ea9697019c33486ab19361abc64f42278da207e41af86690c5e02a41158b4b044d1b1e62c83dd1c2231520fcc16b02c21b1c0fc4b4b835a08b45c44669811e0b8404786d10cd218ca368c08f096310dc2584699866609e2341c067009a025434186e90da21a6409c802d00120014003802f07de04fc5c48b4b0806050c1168086971b191c60c4b8980ce013404a86850dca1ab409c8d9b03e20b4c19844b180ba12c25c1c591157d2db633580628c67309461c8647186913ae3168ac50b322b02047ce19011d0f3e6d384ea83f305ac0b68c60811f01740fc83cf0c66095c0478dcd085219fc1f68da7190d0f3e1e781f90c5e095c02e835506d2363c2ebc0c501550f3e0fc8dbb0bae10d41e745d783f218bc12b805d06aa0da42eb843318851ac602e82570c5e0d541b48dbb1791175e21b81f9011e18bc12b805d06aa0da4603805d03f2095c317835905a6019c026824f0a9a166e5eb8094879f05b40b08bdc83f304e402e862d03f203141e78423136638542eb859a879f07e402e862d079e18d463043cf83f2031409c805d02da0f3c4d985d718b201645c045d7923e302c31685e70bbe0f2c2a685670f122e021e7c1f91816019c0268431086610dc62d8c5906be247c1c4854d012a0f3c34241f980ba18b40fc842309de175a275c62d0846017427586b107d9175e31686331b9a326c21684290bae2d6a319c423136507e633481f913662db40b58067009a07e44d9835f012a18cc02c805d16e303145c046338272017431685e70bbe159c5ad86330a9a1e2455f859116e22b024d9c259177107e621b835f03f210cc5ad41f98bce177c1e5856716da05ac033804d012a1a1437286ad015204e4316862f170615344d9833d1bca07e25c1c16b00ce013431980949703094c0554b7184a62dc25bdc04d16eb025434086e70cd6017c003837496e318bc113828f851e02aa5b6cc190c8e307a5adcc7b0c8e3202596c2d516592cd616a8b348d8f18b45ad469b812a1a0434286e70dca19ac363869b07992d6e6a18bcc968b18b42004b3b80ae09540554b298c5a378a4c6c62d1a860b54594491785aa2d2a358c44f07f91aae02e8de0827319a409c469380ba18b46c48c108d131a04373866b009a18bc11581b717cd094602682508cd301746f54635886a13ba319c6810dce19ac19d86348a970b5c6d845498492093460244b184be18ca128c54d06e9) (ReplayFast.packedGroup 6 0x28404f805700aa0bac30682f11cae0ac41aa4eab866a35ca754c26704293a9e26686429d4b015c02a82a905e13a8e2c3853c9d43016402b8e9f8a2a158a74ec24706e9198633081f29d370ac41954e99835e3a5e12781f29d2b027404d85b49d2712bc0a04e91873617ca747c1bd04493a3606b81189d1710f41cd83fa9d1301b40a84e878c5e190a742c56f06a53a0e32d86429d03285c1f14e7f8c1a0c143134e7d893a361a73dc2fb1afd39e60bb8de09cef39bc2e685769ceb17fc30b4e738c8205640ab8041010539c628a85349cdf136c2594e6d875e0efc0154e6b861e04ca32fc0190cbd39a619a83629ccf195425086269ccb15b430c4e6387760f8a342c68503f1398625386d09cbf182428885d29cbb036c23f4e5b899a1302592c1611649396618a8e578caa189272ac1a90701394e1528e51867a0c82727c1a906f939361d1852a9c9715fc3214e49833a0562723c58d0c95391624b84869c87180c30c4dbd853a0afa1f4c0db02b50f9e1f383e91b793906286852c9c7f06940ac4e3d8926314271dc3eb0aed38c62648e309c6f036c15f4e3387d615f2718c469098538be0178bcd884a2f32716c46509b634f2715c60305b538a626d84b48dbb00bc0fc8e1f0db938960ce837c9c43134470ec19f02b1385e2498d309c2b099c2df4e11808a020a707c1c11c1b070c2f94e0789da02642304e03818a11826fdc069084e0a9a6fbc24d02e637ba0e6c1af039937d607e82d09be703046f8c177015537ae0bc80aa9bd315bc2984de78a1a14ba6f2c26d06c1378e5cf83cc9bc309740554ddf899a056a074c47b01d207e2346c0c9019e32ba074c68d01d136de0278db69b8305a409e8dc102213776025802a9bb7146c30785f29baf10b42a183d29ba701b420644e189c216743244dcf89ae01f40ae4b3196620e026e6c4a70c55372e28585d29b7f142c2964dbb850a0e02368c3170da136e607c82ca9b6b075c1644da782020c2c1654da18caa190a6cfc5910c95366e2f685349b33019c03484b69b2711a46c34d9184ba0d5a6c7c4e307f5362623484869aef02fc2304d5d8c5a190a6aac6510c85354e0328d4f839608d26a6c5cf0a5d352e05f80829a9335ac2f085369a87132423484889a7311a42464d2d80ca306264fc4cb00fa056a64dc6590526171264bc4930c3532361dd848e990f17fc6174c818cae190a63dc29d066a0b6a63ac5910af531c632d81a506f9319e26684be98cb146401544b789b612da630c5ff0c35316e32c82930701316612e835498ab19643214c5188fe172430d4c4b8a32145c0154c43830613ea61ec469097930e618a8378851f01a42bd427d84fa0a3a61ac1831ba5068e0d18195015530be248861a9857041c1674c258922307e07d8488983309b41194c1381c6053a608c1df0591302e1968362980f0a7c1934c05893a188a600c1b704492fee034806508112fd60348be097db0c241684be98bfa186a5f3c06700ca2f8e0c2814c97c314342be44b988ca12e25eec0510d9637b46d28def001607ca5ebc4cb09852f4e02280809697030c5a54bcd87122e8a5e4c179018636a25e2c04f0dca354c0874bc1806a2ee605b81f8807302cc202803900e52ed6268815c974f00d45d1c3d3173f13ac0fc4b9b84b2170c21b85ae972b16242104b93813a026c2d84b8f8da218ac0d54b8d86ba059402d4b89860604625c1c16f05ae043a2aac43509d9153e2a785550be50e5e26a8642872b0e5c1ca85f286ef106c1bb4b698a8e0184342cdad03e507c616b86851b6607c21bbc3770c852d6e15482c896a301540bd80aa8b2701542c94b07815e2c1a5a6c4ab02812d2e27f81aa966b0d140554b3184ae05fc1284b1b82fe2c6a596c38507992ca606881188d2f05ec02a8696964b00bc0a3805a8b67110c2d94b1b84ca353258acdff03152c1e01781f896070a7c1904af7813602641aa469f854e1a7a2d9c2650b652afe18e834e837306e40f54a1788660f6a4d9c441015526366ce87d2923f37f40314917817e1074041488987220e3c2f9483d853a0af235bc6511a890bce0598037045e1ada175c2eb0bca0bca35bc0650d6d0dd602883748b3701442cd46e980d2285a357c2470d5d198602986608dcf092471846e5884e379a073c0cb01cd1b8e0328e208dc318bc6ae466982c619a2170c05905c11a460b186908dbf058c71b46dd80ca2cc202ec05d15ed01860268060827b019c09e41f180a207c2039c06500e504fe033813e8283019c0a043cd80a60f321e9c05307a50f4602983d083ef01440fb4111809e0442089c04f0225043e027810e87df01a41f7407180ca01c236dc6e50db50a9e37382a68d9f1b9c36746bf8d7e1b7a36bc6d70dc51b5636b86dc8d831b8436a46a58dc21a92331c6e90cc51aa637486c08ccf1ba435440158cce0052331c6630029016e05a804d00b51f4e067804f1b951efe26a8d768d270584349462b8bea18aa3c4c5f51a911b462fa8d4a8a6f17dc29b42cd8bf60b32167c5fb059d1b1e02b8d38840f015c103432b8c5e0caa244c5f9091112fe31684be898318b426044c38c5a130a25ec62d0979046602a81188a6b17dc29a453d8bee14f229cc5f70a7114ee2fb853a891f17e4247448b8bf2122a243c5f9090d12362fc848c859717ec16542d18bf60b42164c5fb0591)) (q (ReplayFast.packedGroup 6 0x3d3e19a889e9e9b325c46f4f33871a14d23bcc23908a20f9479987789e9710f42d84f499aba2b1a7a1cbe10afa20342e38c96847310c411c4f09830a054234ac2851e11188647d88d71aba23c230fc29d0d2908e606984511e8610041c6839b07321c6c10f821d1ab23d047a482390c42187c2fa862f0be60ac410382189e9318847a4861f8c3e0f8a7a4c5f50c5e17cc1588207042d188631083e29e8f0d341774f438bea18bc20886429e83182c2ae4f3f8b22166456a4f3d8b22166453d4f3789b6294a791c5910b322422742c3e51c533cf44724da189b63aaa6aec4651cdd35560718150993f277c5f089da98ab17d46aa471788ca38a2069c0d30e2d2456249848281a70fd41f984cb00fa034c0ad8159097e11c448a8243036e011c79b4915922a03040c88b8096532ca409a428b922a0974145819383260562145c22b015606dc14582428bd317d46d040d380fa132c1f983f5043e327c0ac84bf01b6034c0c185f10bd20cac196837318aa1c3c78f824304ce0d9439b4c55805636fc023824295c32f844ce471789960f9425f85db0bda11c438b8ae118aa35747918e8507ea0f9479f8f0c9e470f947a08f0d14b5357646b8c7511b131561fa83e51aba31547918be114ad315631684cb18aa3a164cf8f3b13bd35761f28f3f1d252b8638b8dc5099612fc23885ed0bc6176c1f983f507ca35747a18e850e363cfc5704f45866626b2794c5911d652b865f0855f18ea3bac5704e8587ea3a14791cf291e463cda742c62d099631541f28be113d2269c1998e849e870f942288c7511cd3c8e0db8f229e7b2f844704e859606269a6aec4cb097e176c2f684710e2e23946ae8e851e793cfe79487631e6d3cf6265862d1e7a3a0c4f64f3d9e7a27b432a8f3f1e830fd47948f37036e14ec20a828504853cfe5548a9515562a74788c4931e213cf632c8e8513d935762ed84cb1ab93cee1998b029e730ccc4dd4f37845602840154e8593560ccc7424f3581c638f2742cb0313551d8e0db85368e2f132c25f84710be217b419587630e2d1de65558a9d1d0a2aa23b1c21f08a20fd41f2877914b63c34794802b18ea1d8a3bcc45107e60fd41f287791e663ca40158c750ef93cce5f08c75153d1de63bc87f701c63cc41a684531bc13cc66de895a9e5f038c6de4f2d81c611fa38bc4cb097e087c23885ed08a20fd41f2871700563ca44728f2b97c215ec2c889049e530f140f3853a9e4f038c2be8f258b9e0afa791c40f0a753c862cb8d8c9e3f07141614a6797c215f453388010b9e3c7607182be9e3714242be4f1981c60b0a78bc1851e2b0ccc1b14f139e1611fa788c56f1ce93c3e0ed853c9e1b2f8463a8a749e1717342be4f0983b6090a783c31504313c1612f85c49e0717543214f0187be1582765c0e309053a4e4698be111ad39de23f8e678ba20afa38dc25f0b610c9e2be85cf0a1a0c9c45447178e2e31d438d4e45892623a270cc56b1d9537de0288df69c0f02d40c54bc5886a381a0f8c171178901ce12681f0806f00dc0394df38b2239da6e0c16d1d25073601981cc9b7f095c6f94d53819e3702373c0b90dcd1b9602986e49777133c7224baf89923b3a5d5c3191ccd2e5e2b48dbe969705e45a54669809e19a2350c0670c5a01a45d78d59175638645cb86a11776179c2ef8d5280bb027c31680a300ba13bc34c4e7b81f239ea111c25b04453bfe7768ef701053bf602181ea9df70ff41fd8469071a123277cc3fd07f60e6425f4ef78036007477ac22501520fea779c54d0cc13bc621883fa9ddf019c6034eed81360274112802907f53bae288857c9aa715342b387768e2b03ec24647098e121c523cbc1a90a0d1d461d1840a8e132fec384474f81b60b0a384c0690e1215fc2c2874d8e9e31d43a847098e121d342c087990f2e1c660348c748e13354c38485890e313ba615882ec8e3b0c6c6a2470997ea1c2238ccbf50e9d1c56774871d0afe1c645fa87149dd301a463a87189dcf182c18d86249dcb182c72c469b8d36000c0068de29dc717bc2b14ee1816e198276fcdaf03f13b760188b8c9db70aac1954b29965204da042c0bf01092e8e21e825f0b5d19865d186609db3011c0854ed78746379a76ac3a31ba509062678488817b02f412082989da729f41d18a4c8dc700bc3714ed19b66044a767c469097d3b3628e802a9ac706f46b14eb989a2195c75c45ad836a081a2d5c5ab015216b2765c6010c313b263ab84930edd3b1e14e85d29d2f153474b4db782c602e46db4ec5866a1c8a761c31b0f013b060b88110968b05bc13b4b1582c602d458a44fd89fa04c202ec4d90146008c3168b4500ba1daa36fc2d70dbd2c5658a81f880e708bc0394ebf8afe39c275ec597066a363227dc18509f5089e05b8247054e36dc33582269d77072c1614eb98b06190a75bc5cb057d3ad627e84ec836706cc0d885d28e8b145429b4187830e0dd2381c703030a1d122b2c6591d0d15862b285e10ac13ace2ff86489d3b06bc74e447d88ca11f25d1c013000e2e8a758c57f0a693abe30683011cad34962c38642974f0e145d34d238cde09d2682c31b1d5e340c6824d158c0a165c3244d0580b2015c6878cf50c52182c3ba85471a29340e051809f09d934066918d031a02150c6824d239d62348c2a28d249d63151c2a68d289d5f124427a876e9d5b) (ReplayFast.packedGroup 6 0x245621e80aa8d630f944108ab107ca15ec2be8be10b1a14245708f41120d188632c8d6315620f9431086b101c60f944418a45098e26fc1d18dbd14ce24544b74a6785620d0419549bf8c2626fc6284a618c1e3ba2522ce870bb612fa441c883148a270e03684088d63038c358490383963b5a358c65917c215f42e6847f0922124c54884c70f2d1886410857b17c216342b08ae082a3034c4648e211dfe358c55883e50d62054445486211026293c57284cd02b60e8c25f80db08c61202310cbe10afa15ec40685090a221634266862115c522a606988c91c42270c63046218ace178c25f415181a61ac44648e2107ca240c0a88a1917c2283a0a8c0d312061ac44648e2115620f94310815109751ac6328843107f600a445482248977223c5278e4915c905460a183e502a212ec2638a668977038c31783e518aa2f845688e670cae30d4789415187ca2f84071818514c218fc25d8e671cee3bac78984910d62054403688809cef2f843178dbd127615f4158860d0a1217ca733c8871d122922530cd6307ca2f8455884bf0bc617b41cc8a6107f610f42b346218c4220845f0857b0afa2b842c685091e8139260e58dcf80da08d2481c0d31192388448180e318a2270e1f289c292070f945588dcf1ac618bc4108be111ee131c5f0857b0afa23dc570858d0a12195c7818566919300940138ef49043208448188c91c7f0e8c714c06d0815388677b88ab07f61d8c0dd4dcf9e6a38a26bdc043010135be14e8d5c9acb061473446018c02186a669cdbd12e52cfe0718a309407174424048018b32368a28fc6b1092239da1cdc39b0a3d034e06988011406087c6698289167d280e0698a029abb071415e4a038c76280a669ccd3004e3bc2669c5150a6e14d40f3838d03760fea64fc471097d310e1f28be0967f171421883ec95c3240c7758900947b01ac4d84a319cce12024dfca4f092628f2400c3e51002295c5f08a5a90033a1406989bf07ca200451884910d6229845f087f70c47124407186230c1a3cc2530ca9b1dd62a72518ca6117c21fdc5f080e315c228c2530ca9d0fe6038c78948019d0a034c4df83e510022f845308aab138711644e14a6197c229840718c51149e2b861d1848294c3318440948019d0a034c4df83e51002131c5304abb81c61fca400ca9d1002270c550480190022ae455048019e86200255cc0e318a12ac61c9843907f52abe2f8832a94c3034c501c4bf07323bc24e1c493152a2f8454849bf899a12fc2388399043e0fec0dd807901ee056a4ddcccd19aa191c669499f80ce0194609499589a6103c218848708d611a420047fd8c16159a347c46b13290f3e24f821f079e1ff44cf8d2f09a6121c3478488936b18346bd499f803a2c824cac44708011a3e1c680ef005508e61c68238879f134c767432788d2134c20782388517128424442398942121a069c0d307ca0c9c11c828b079e296c7828f0c879f26fc530807d079e1a3c71083e5132a35744cf49959e0a2aba347c07d09ae39222efc0a5014e1a3a1e7cf330bbe26d41e789c91e7628621e7c07d09ae3d5c0ac89950d320f3c323835e936b270c7b1499f9376280c79c8b028bbf01f426b8e3f1e6637146ac83e51eba01f44da85df133e3d2456d499f8caa182c6b285668bbf11944cf85df1e91267e4dd8acd15a60a7c28586050ba5177e26b85e90bbe267c32a84911add26d626b89b502b6036c3694aaf958a2ac47888ab8937f239478283e51e55267e6218dce8c43267c487428b81a608e4193807d07ca0a2c31089bf1e0a2abc5708f3b193d2abe55d8a62937f0f947828e928c43034c193823908aa18844df8f0507ca17fc7aa8aae937f3c141f284550c4226fc5f08b3f1aba2b424dfcf0507ca2cfc7a946218c420f947b289bf15623d9e2ff8c969ecb0a2c7b183e5167e357456d4f63936a3cec4fc462187ca1154310428b80fa135c1468659088e0a2c0ce837e9cbb124c5484a6180fa135c1f2857d0b9e29826e7c4651cba373a7b0c29d05813d7e22980aa9ebb01f434a47fd80461ff27adc32d0c993d660c183629eaf17d432986429eab35745f0845515212abe1f28be1192e2aba7a9cbe115792aee26b8abb08aa29aa55dce6f0ba2298671b815a93870f944dfcd5d152926c614482429357181c19a864a933f2f84483499d832202aa407c2030ac11ffe0cd81588ffb028c200477981d6056a193c0d304720f9419387fd0ffe203c7828be118ea29d44058779137d203e1f28f0517c231d455d47ff84720c9c3ff87f7137a26aa3ffc0d304721ffc19347fd87ca3c144078be10ffa267c4ce89bd0fd1267e782880f07ca2f843fe8f331b8a35644cf8eeb0ac2201a4cfc3e517c21de41f28d5d08aa26da3feca610ffa3d4c4d8480f8ffe203c4cf87ed137b04ec603480f9e0a1ffc7998dc51ab22cfc4de880910260d4c2b58561101d26f61f287791ab227244de83530ad615844e14b3f8ca23ccc2e28253167d1ffe4da87ff14c63d4e07186d29e6710f412f868e864f034c11c83271e0b1d8c11580a9080222ae1cd8f329153094c782476383861d8a193c3e51d2622ac5f08327115223b409d87b6915722ac47887b90ef304ec25c423988a208e43bc83e51ea63d5463a8f51154615b41a94f5587ca2aa47a88eeb15493d4e1f28aad18ea2aaa7a8c3b91ce1)))) (q (q (ReplayFast.packedGroup 6 0x2aa7c9cd310e453e461dd8f6a9f1f05747c6c06b081923c626d88f09f171d8c6ad4f898a22163c2bc4f87887613b27c2c5630aba08042d84f8389b62372486c8cb11e63dcc4864f8185561b827bfcf7b06553df66ad8f7b856e0ae40154f7981f613540ad8d5b0f7e006c0414b21964210827bbc1e10a713dd62c886070c913dce1f58e6e9ee317dc31782b70a3217ca7b7c3eb1be5353626a8d4c9d6f135475b4f6d8a2216642bc4f6b89aa03ec24f848e9ed3183c10185150abd3d0e23185d11e853d961f58eea890b178c2428d6a9ec726ac4b04a038682280a7b0c9cf135624e27aec58515c314d4570853c9eab0fac2034f5387d631d27a8c0a502fe0a5a7a4c5851ea13c2e2fb858510a139be7858e6e9e8738dc24647b98c1a358c3dc4d4d894235322bbc5910aee171c325485d84da21727a0c439156201dc05543e9858208d403583e89e73036c0c181569e6312a43c44f2b8bda157a793c1c50a713c4e13685be9e1b145429c4c35899a05442c28c349deb08bc16143ff871a0ffa778c4db1a293ade2488d4c9bd3072c6f44e918b0a14d211ccf030472034a742c4db0c991a3e403896e84730c9c4728327010e3c0c11c8aab0d1e134c75b4d4d81f6123a669c5831d0d25a644783cf900e2612193c3cf010e0c9c11c80d28fd7136c543423989a610c4200839904710c9e043846909920f3c19382391de10c9e0438327079d1ee61838ee8879f3c0c3f58f03079e034a274c1cb1d090f3e74888e9079e021c78184e88c4325a4403887689f7183c28e85f2879f021c7488f030f720f3c34784fb081e134c243848d01b61884669849109b613d2310cdbd12d113ee1f28da30b1a356427d839f1bce072c407862089f70ac478684d30c5e121c24885f907ca10c42008ddb1dea353427d87fa9e23136c54c47b99d223c0c3dc8aa08e2b135438a42058bda178c1024d5b9ab60caa274c4d3086213a420083990e293c362fc858109a61592782c5e506553a467818e9101a5081610285669d23021c7488c609d6f103c243848d0922036c75b4f03975e021a77cc4c9097d3a161608e850a5d3bde06d8dbc9deb3bac50a4eb79d6e186a773c51903aa14da767c39f1bcd2f8e0368be29d770c0c4004e9189222652744c38d1de13a161cf80db091938fe462806d103d35367758ad69a7f127c2444a619b7a34c406d8491091128ee26484690096011c246488b8bea18bc158860d0be51ee62bf87b8910f14347638830910711ec436cd4d057921463178d3e9043166430286489003080c53047eb886211541fe440b8292102a3dcc8ab164115ee2ea85d90ab9021e043845101a512ee2f285ef0ab9034e21883fc810f12ec06985810b060f947448087144a1fb44e1885e810f021c06985830b023a2425d857b0afe1fa41f28da30f7216643f547b98afe1fa42c187a303960f946d1858d107a3a143e1457b8af6034c25d857f0c720f946218a771dd63b9c538457b810e12ec06985810afe160c3dc857b15620f942ff86190ad621423dcc5830afe16042bd8ab107ca368c400858d1de915ee55883e510b63bac428408781a6160c2c08e890976206445f87b100da160404388be8a3f38fc44744bb81a616042c183e51d1212ec3fb85810afe160c441882101c63aec43644bb81a615fc2c185811d1212ec1f287b8897712ec445851e8977034c2c185811d1212ec2c087e289773a4428f80d30b0215fc53980e307ca3bac25d857a9103174416047a7874628c228fcc4301a6160c2c08e891d2222042bf87a701c628ec28f88869477116451d488187ca310c440430185620d0430683011ac60bb2440c57f0b063bac4404e9181a6160c2c08e890afe0f947488be11d9d3bd66b185609d9f23143db806d08122312749c4a90da13a46069858307ca15fc5f0881e9d1319040a84e858b022ac44074c65892623e242ec36710ba08da1e2c53d0a6e0f146324e77865a360a42ec14b0585200642d880110b9399e149837a9c431b6c6f74c3589960fcc25f85ed0be21b84195853b04ba1054112815900ee008473c4ae18bde1b823ffc60f05e101de03b87fe94e7072c78c4a438ca226fa069c45101a528ee79a8a9080bf0a5402f4a0385fe3ba24dfc60d11930c1431248a983960af2445c06d010f0f9420440438086021a428c9c31442288c0e58da3057a163414e8561040624d2404c29d0961201e0e5883c8f732f843f947a983963aec630847b1bcd1ac62f28e588c470e6474846219dd6222a2bdca490a3e290a25dc45901c63cd416181cb147507061a982c3057e14a4501415191923bdc77f8d631df2056405480a707ee06ec25f815b052e07042f1811b024e0674178835681a7034c4648e2102a212ec52d83e50af619643108be10fd115ee1f28be11dfe1fa44ed84cd1df20564054818306c60cb414b44bb82a2034c4648e210c4615ec6b18ab107ca12ea311c3e501a6232471081511d2515ee42f8a251c9229ca25dcbe11dd615ec538858d0ac1054606988c91c422ac41f281510cb212ec31088a90c461ee43d488090396299c41e87cc8c471964310862317c215f42bd8eeb0a1216347a088068c472f844064621899a291225dc15101a6232471086210d622b8407183e50976220c53388510746188c241485190a226fc49f4ae187ca3c9a4dfc1cb1ec1) (q (ReplayFast.packedGroup 6 0xc4c7c1862f09ae258c502832d06560adc112825304be224c7a789f9066a259a449c8b911263dd445d4a05862627ec7c1864c93f7181c44b49f99d56205a4fbc1cb07d10a2e07d828a8f7f0ac430683070f721b842f4834b1ac61efc14c82109367136c4f24967914216441368d0892c7160462a4961899a24342f185f11ab6006c6b18f9f02a23d44276897d013a0c1c04182f10236056249cc62f1c1a356a494cc43098123c647884cd121a17c40d9cd5b0656006c010825d036605462668151098124362668c6709863d447c348f1895226d4478407b81ee01ec0ad48f1899a23c42f8897d03223d440ac8413098120be266897d03223d4441748f197ae319c1f98f5109d920be260841702b11e5628685788f1b047409081568ecf0edc7b5475f888a3d7a3a9c059136517a63178d5b004a17a239dc39507b517a601484731c1d13de1d1847c861b0e7c758429785560c340f441b39a962f240ac40159eba13dc00a84cd121a3d4414b81b312fa17c41b5cf8709850a5e4868a5b099a18bc2f486551ea213b4054809d08760a5c73984c306d6178c31244f7855613da1b6c4cd068a0db41b58e871ce6027477684ed1cb51c4e70186b1818a02a414c44f78dc203e416744df814e118201dc5ff1a66186a00ac03b0c26005423fc2ab037b0c3c6dc403b807606f423f88fb06262b6a23fc1bd155600ec23f88f11d2600ec45c8eab12c2227a0dec1bd09be005443b878d09ee1d7c56444f7855616447898d8b13f9137e01d847f11b906f67ae81bd09be29043ca875f1ea62b7226fc03b08fe1c4a0dec1bd09be00541558d8a89bf3a4c0decf5d1f22137c0de8a290ece0fac6f9875f150506f626f84db08ca06f427b875f1a7a1d4a0dec4df002a136c6f983eb037913de2328d3d14a1137e01d8f9108fe29a423284db1a7a230223fc2ab08fd0ff621d83fc88ff0c44608428f83be14e20f4c6e1059106f64ea8eab1cf6250a081c10303d20b3a01dc2bb14b600ec72c83170bca1b846ad81bd042d09be18b8c5a830f01140ad403b94b6061c48684d91ea234147ae81b312fa179401d86391c4218940968d6a8367296c266890d1eba0ac43068d5b1f16006c31c8e211f3e049c31241878d62296c7c884f71c5a24e429f85150c1625847a486130a4211fc0c38591051e20bc42189290e76181c7ba864b09be13742dd85bf067e09bc0d9482f93563c4c417418792ce21d43c589fb053a061c41e447f9cde136c1f5847f144e3dd449a49399c5a13dc3588a5b1eba287c49c8f6d12c527ce736853492c72b044b189f713a716444d549399cde136c1f5882113a63aac49e459f8416158a0c3c9ab1d56357c73481c70b3e167426f818689ef1ac452d8f911c5a24e44b0860b0a2a27cc23f8ac513f221cc502896488ff119426d8d5d0c7219046b5849108fe3ce427b4961943e296a49cce2d143e24e44b08ac513f221cc7cb8a0584da28124b0c4db12c1287e7c88f7093e7298c4ef8da11299260e4be809902ee39ca4becd91065516f613685bc92c325843038eab1baa19224b0c9831a2a25f249cc96513063bc44be43bf877e14e2358ca5b13e61ac456a8301147e164449c8f5312c2243426c85c692c3258430383190c96395c1968f0492733e4452d89f30caa3c2c3588ad5147e0c0450f89391eea13644868a371a7612bc63a4a3f94b627cc32a8f0b0d622b547728a3e95ab2b6472c85e50c160cac569832d1e4128fe51f8ad51f3a2432358c57f0d623e2a502c29d107a0d9c15f81c50306036c29b864102ad27ce7ae8a5b152a38b44f9890d09b2208450285910b8f19242e38578940b13646828a0515aa00ec755860b0c7223244b849f39f223d8c2c88f711ec23d4c4f94f71856218346ad80291ee13d8e7168a96956709ac1348094947f2acc51f8f6515a938b67cb857f1abb3e2c29b829b1ab934ee2328d3b145927ce7b189f29c433d44739809d09d9296e7ae801514b62f144864d5386ae0a5a61ac26d0b2216fa52dc4cd14b52b8621d83fa94b73e5c2bf8eb11f160efc1d785f1056e0ae40dd83fb098524362668c350981005600a88dd002a23a47ae80151f22237c52d8a6909262b842f784db08fa0e7c7588f2912192b867c88f5d002a3e8c534cf73117d296e7b388d68e2723ec38988c31ea623f43afc57f00773e2c57082b7057239b200acf5d002a00ec54741b39c4215ca09ec1fd0ac500ee01d8aab08ca04f47168a34827b29047888d3c80773e4452f4015802a2a147b38f9114a500567ae813d1ece2a543af8a2d08ca34ec0a1831d1aa634ec0338143063a17fc4aa829d05ba0af415f8051036600ec00a475f85622a5451683eb0afa173c3af4a238afe1d123afcd5b00360afc06d8fa11f151d1e2bf853c8a270c5409b413d827a144c7c88f7314b504f62898f910e8e28942ff84db0c9220842c88a23027a289a289cf910ebe287a00acd3d0ba634ec0b68513019600523afcf9114d60fac3af8f531dd629b4534813d8afe3afc3a283bf075e3df200ac13d0d3a00527d1c46508fa11fc1cf80db1f2e1b846ad853b00363e863208f9f82ae056c05d80829f3b13644104f9b83c214f27bec1b71ef93e6614e860305b13e5e2f785191ab52ad655a846514dd3c0e7818f511f2b3e1c7814f5d87723d727b8c02508e63dc2110c0210442) (ReplayFast.packedGroup 6 0x21e0a883ef010e1b3c63042138cb2399a043c3ef037a299c370832b1ab6008420b808709261a244038944810f24342ed808714ce34c473a856f042620e2043cd63068a0d0c196890d0bda178c04343cf9c8a233a0a8c15107d2219433b81cb02a20fa454583cf1bcd05461f785ff0cee0544349861b0d9f124c529469387de06f4486832b1ab6178c2f6832d06960d340108d63010e3184344c49310ad159e1818216810f072c26685ff13ee19342e784d90a5a192c260856b0ade16340438f410ace2a9233bc1bd11ba0fbc0de832b082f0cb42668d8509b224a44724151882e19dc20b81bd02a2172a20bc1bd082e0fa446e4417837a23740a8c07b0c5e1334486832b12fa176c7a88177098205440ac8087082e1a2233bc3e90b97219440389528b3b072c16182bd01b6173c425848c87df0fbc03884d500f606f447484db06560cb4326886f0b9627da23fc39f091d0fbe038807b151e0fa6234890c879f0e7c7b543a183a20774015436d8c1e080c28d83d70ac5084e6b1887305260db4109407180e20c9e03d8015154101c6193807b00e211fc47f8adb0a1a0e8455a88091eda25cc56b860f074f358c50143a180f621fc0e58a6707d225ca193c07b00e221fc23f88ff03962b6c3fe8143140e390476b8f6d1bce0e9c43e407180e201ec43740718ffa11fc03882b1053617c4454807b121e228c2868607121a2c3c47a4077862a316a038c0770ffa11fc03d832700e22b1c26d8a6706560f3c4c2407180f6050c18e85c7105e072c6f383a7074214345f085791a9e08c42ce80b300e219dc33f86cf07de136c38b84f90d260b0a2e3c07b11d10f3e1968d72864f299c193890f130a072c1f4432786560cb426688e913ee2f842e583e512cd01de03d886f00ee01ec3fe847f064e0a6c15883cf0f721194286874f0ba6135c30389f711450c9e03d8aab00f61ff423f80771eda20bc193874f147229342e3860f0b1a358c2af81c31ab521f60e58d4f1a5608c42ba80b300e219e436c432780f611fc03b8326905f3dcc76b81cb11e91d3e3dc84f50e9d0c9e195832d09ae2a3c26d864d0b9627dc474407780ee08862f8890c80ef01ec5558d5b00360cac196807b0ffa133403b81511f3e136406d8a35074619342e4848080ef01ec23f832b1ab600842668077064e0d3411083f317ae396c58d843f0f2a08142cc8aa6864f133403d897d105e3d442608a45064e19721f4c4cd053a0fa2439c659052d1ff603d8a5e85b30b641b081ed1d510f3e1e7890e8f73188447a474f919a12164038942863334c444f43078396379c23d82c2860320f44a242978b022142112c3eb1a2101ee03d8015152201ec54a822500f60a5c54284f514590a5e03d8225052e0c0418984d70c5e258c542850d12aa237c54b8607053a16447ba85d3095a368a14bc22500f60c4c14b83070c1a2a1443388df145a072c7a98ed7152e301452a430780f6219c03d831311be072c41e8954852f01ec18984d7052e1ee419684d70c5e258c4f38a971bca219a14bc62f12c6279c14b887d13a620c214bc2970b2226ac4aa429792e2201c47e428b900e251a112c4cd00f617d400a82250caa0a5c7438307121a162c2f685f11ace0cac6ad83450686358c01080ab07e6396c221843f0ffa0a2a112c4cd00f618bc48689610be2258c1958d5b04ba01dc1128d5304420fcc72d8443087e0814145cf3f0f2908962668f51125101ee00a807b06020a2c46482250fd62732145c07b1366232414584850602195443984db06321d3a439c965100e21ca242c3010c5e27e424289fb1ee6213c403893693f721945298903145527e6286830113f220a452e895d08ca20224fcc865151a072c7728b9715110c1e48685f106560d142fa8655099a3a1c3178f95090a396c18384ec8517135414549b380f60c4c4d98f83060227ec4e6c6550c9a0c661968318936701ec180831313f6005448685f10656356c196802113663c0c4b349b3868a0cb42fa8655099a3a1c2c58d671bc20fcc4b3ce5b11e3136432648c980f624342f18e5891770ae46ad428b9756178c145474f9ae6256a242c4d712c50c6618c8e24860f067404e8e7280f723c400a807b060e2a1c5178f7315390c1e03d8307090a1d3c45d84db1ee63aac4ad8a43155122ee3a784db1d5624dc3068a330ca223223a7c9cd1ee627b2242c313060e01ec478886514562a343288a8b0e9e294c26a8d4d090a0a2a3a7ced70396237227ac3eb17c10c1e45d874f09b620a47558d1509ea12444ad8aa3060e1e223a7c8f111761d3c43248bb905227b22e3c4db0b8d22e62c8857886230c443144893863618a2425c39f0a5d1d3e61a8a8a8bd3136c546407b80f60054434801511e218bc26b896300f61fac4f485e9044a1d3c32687bf866a25da2f4c62f09ae258c4f485f5056218342f480fb02b601ac60c8a9e8e9f1fac112864d066a19242c88978844b181c4ab407b91e218bc26b89630bea1efc47884e7044a135c317896300f60cb4195829b0e9e0cd44fb8837107220a62c887948e9f26cc4fb882910963dd4424407b91e2139c00a807b11e21d3c326860710591d3e26d886480f7089426b807b0626072c3a782b703d6224c1948cee9127136c41e89528e9f072c26b897d03221d3c0ab42258bea0894158860d060e17a42508628844b))) (q (q (ReplayFast.packedGroup 6 0x2b0626a8c1e956b31845314a6989aa03ec69f477380b2124476483e3077638643b94a6580aa0b5c6724a639d261e023b5c76f09b61daa52dc3bb1d61294e02b80550bde1784178428d8b06196414685c4949b02041214a458c1e3a9251fc57f14730eec738441b80fa106a51bc5871e1d00de05980369457133464f4a1f8b0e3b9a502c4c91b110f9e03483e69407058c44749fb9dea0d9a4fcc28903ae086a4fbc1db0e892736100855e936714d43b18e6c933b046415782ca9313030c704479789361e5a4c1c2b50566183c750851506da39b47bb880892d3136c6b94967814a029c2d849658666192a4b0c11505e1251e2f185e501b10ed628b83b50a6924de2f785e105dd24c631d8f9e925303ac0aa49179b5619b2489c5ff0b1d155e2ab85f2921f0c0c10d490d82fe0d52484c60f0ac5240e34480148f533dec3d448fb98b205dc0ac47a989aa34bc3d4802a91eb16a411548eb82ee25f246bc2a91bb51a263178688919315fc29b48c182fe0caa454c0f702a9227e15582ca890b2a3c2428aaa91330e34015488f81920442445cf11151d221e11c839c860f0264183487d81f204ca43dc2650b6921de3038c7a90e713342388c6715c2130a110c221151d1ea634780f301b2048c0ab44a389461ea2438c2550abd219e01881f890cb0bc406b85f281e314dc2f785170a320b3c078802a90b30ab4157802a90130acc4044837808a245a418c17d0269202615a802a8f7319243278605138a0ccc50a422780a2089a3d4c997067a24ca3a7cf3714a91b86199864c8d9f24c42cc892e8d3727242cc89c48d1f1354697802b01e61222344c4d1190119f60c881808cef03e416846218be20bb22e5c3330cf91676249891289ef18144c0405380a61a6a256c989067a2492251c335066624821e7c5ff079d11fe0cd899c889b05dc1aa441b89ae2e521f4c3331e410c9e03a8158852f0d0c59a41c3802e008c02c83c907c506ce0e1862f002a13440d985f90cb6190c14b83e90b150a5e317801509a217e432d8643034a0c9a0e1cc6103850a2e2b5856f1211070e0d9801509a2128c25681b30bf200540e18657052e0a2c251819f002a195c26885071ea21134277428b802a11a46ad802909ed070e00a84d1036611fc25181c3051617c414d84891c6e23a2145c1b309463de4145801509a203ec247841d02b9070e25181b3002a13443178f570b16070c2f8841b090d070e00a8653094639fc00a81b30ca613443178f570b1617e40e1458f8c0a2a9a27bc4d1175e363c26144e9813602641ab44b1839621ba0e1c01509a218bc4be8195038512b62f88c1e8947005424d81b288bf113422f8de088ff11fc0d9448587d628d223fc2ab020e1b84167447d84ae0d5a0d9cc610365107e1d082c884df02d40fc41c3883e05620d9c01509a218bc0d985dd038611fc32b82970c8609bc1f4c1a508be39ca137c62f002a13442ee86570c860a5c15882ab04de0fa425689690a1a1214232847d101220ea242c877120628e223ec47d0746121223fc1b303860ac415585dd05360054268862f0632162c32184a308fe12b4310846508fa0e8c52789430a1a12c2256c8cd121e13d447a44a3802a196c15885f109a2319c26184e509c614041fd81591aa6007404d808288ff2a044a88a8314ca143425885911b4612b47ba441f89a2107c32143e990c6236c40389508517067c00a426f856217c400a8c6709ca354c04d819f1ce5070e00a85e5051506ce18c81c314be06cc54784f7146906ce00a84d10365070e00a84d10c5e3d5c2c581c3034a09ba0e1c01509a218bc7ab832b1ab6260c0e18d3511150f3e303895e864f107c0ac4319889e0052183c09d09dd0a2e32984a31ad508862328a5e80f7163c3ca407183da043416e401580e20054548807b00e2005454e4151873e0f8a03dc15107d201ec0388015150e136c7b98f29145e114454f415180f601c400a8c61010f397452b407b864e01c603d8087055601c447d887b05621a3a038c0870be201c426a8c2518c211fa038c1510f7201c403d8087056208841458859106221c43018465110d0a2e183828a82a301c4286807b010e0ac4155829b113223443018221161e23aa03dc0870be20f3c26a8c25010e054418c807b05620a6c15e81cb0ced01ee18c815100f6223c1e784d5010e17c42ce431982a2021c155807b0632243a1e7c151010e0ac415580710f72124c46b894d100e217a18cc2b106310e9e0ce807682a305441e784d5044211fc286808705620a6c2f885cb09d21d3c1d34151810e0aac23f8221079e23740a88c60879f0f3c23f808705620a6c4548689074d0f3e23f8087055601ec1e78c608b8f124469842218442021a23fc07b10de11fc03884d50a1a021c14d85f109d111fe04382ab0b8d021e0438a95010e219c41b86cf0f52135423f8c609097146c766483780f6021c54c47a9810e1ea454a482f833a1ff618a81348f53021c36787a900e104f628e813c8f5329543d488668f73318403846cf810e06f446f43ef87621232043c3ef010e136c367474f8d121d9c7b9884e8d9f17fc3268693865a0caa23fc49103960b0c6f380db08fd19de6988836874f34c441641519d6e1d9c1cf8f551181021e0a883ef037a021c26a83e911ba3184248886501f6201c24489530bc60e9a20bc2fd0425) (ReplayFast.packedGroup 6 0x150c6074e1982562c02706c8c1047137a600883cc9bb70664283491986660cd448c471d8ca21c726eac3a1059914462888e3a9b430c54149821a9b2314942e94ccf999e04da6c7c2030431362e1dc8e909a6b0ee469a4d8989ae05626b9c2fb055230426b7c3dd0ab935561818203042d34660368d54999f0c0c08c81308d2b161c34a48938c1612a44494c7b8512171262ac4a913692f5e2f28ee297a732cc2948cbc94f713b4480c4c709851b9610185630bde0bb2047c6e5011e37021e2c58507891bd60eb86768d83160c62a453188de2f5a151c2a301ba0afa145c28b120215b4482452b8b9e0af2287c1a50a0d13ae0d780e5848e07ca029c05301c9039e275806081cb039c5ef80e5028a2eda20ac415079112561f181c9817e10745e940e581ce2c5c01880610ce21a940738bdf162e036c2fc8d19092a1f9c5db849302c2381a06fc3dd18d9014e2fa805301ce17dc2fd86c10dea11ec2498e450efe1e0c55080df01ca14c429581c90a1e198c3368061162d1bd607385f50bf2297c62683031c862512360c0e70bea0d4c54c405389fe014a24ac5f50bf629ea029c6f5048a067c22d80e7089e12541ee8bd3162e31f45a38c95085602bc029816d176d1256073849508f631b224ac4f101ce1254360867118da2c5c01e80608deb067c0cc86f51a6d2aee0d4807694f723a42fa85f914be038c3fd4a77900a038c5374a718bee17d42fc8a3d94ee2a0c2b48a7c85b30a743038335107a071416c49cd833a144a438c1c51c0911de2fb85f908ee163e2b6856f14e111de2fb85f9060329d42b58a7a8503200c24987ee81cf036c2fb85d90baa17d42fc85fb01ce23a452f8aa10f02038c23d84770ff634640c88281155a15a4553830108fe0f644c4855c860317d42fd88e90bb217542ee82010abe099412c89c7042a35bc4af42818bea34643c085f7154217ec47485d50bba18dc31e844b08fe0a0443885c5154e0994131850b0b1e271c763895e83370a040ff821881cf036c180849308f6124431f85f70c6e17e40cd89cd026e04c418181571ae6141c22d844f02fa046400c865f01022c245e78ba5199e2cdc37180e70ff237a43f949cd8bee036c18084930bf627342b78e5d11c2067c55d49cd952e239c0cf80e30ff1066e06d8301092628f422c85f70bb21754548876f1ae615ac0c8819b1526112c6bb89cd015528f624980db08b234646b943018c2a12442fb85f914ae15bc2b58a5d14b20c042fc87570c7a17ec46785f714ae112c2288a1d18f636244cd8e05038a072c2068a3d10ad31ee2fc85fb119e01dc09b813113ae0c0c0868c7b12890c062fc87570bf6233c2fb8a57073e14a41f184331c0a266c6c4813706060c026c4c5dd0c6e18f46c485c51aee05dc1954d898bba36fc19548718bea1e0431e85d90baa18dc2258451146a36240c88d7708fe21c42e24d898c7e3e3a6bbc5a9131135ce2fc85fb0fe2237c0718a548deb17e42fd87570dea038c3874d6780ea090a1cbc5f9072d07960f287449abb076c6a9c5870a6d353626983c1090d351e1ae824905e5350632081589a13342419d4d3b8bf218b42648642972b13545ca49f78b0e27da69ac5850a7934ae26a848c96b70be45ad4d1f84be262268cc63f02ad264e12681f68c43178c310492f93260cf44974ce7885a3bca66bc25f04552e46269848e964f3d144f74b23964e2e440a58b22964f05240a28b26999f333c0a4814519ad333e667814b19cd1aee13285b0831b063435286ba9a23033c0884d0f881e3a22684c66f04e534162a386609a070e2421283d299f3196c267849b026e141c098848905fe05f47464cf58d7a1b9a672c5870a69327e5658a7109262b8a64dc43907260f6a5eec5451d321acc35f8570801b2f741e9800d06eb004c1ba4c81871a2b82633c57f19350b76027805105b9314608082d098870bf417682f104320d1c1488b50984b02dc69181f887230c3c1c84c1f90b200ac07682ca97d334bc5f44c05861e0b225f4c101093e122a1c8c57f03be1d8c6a08537059a0e4402480ed00552eae31684cd18a9235e2fd88d6972b34bc2434b35832e0d241bc4b0f83be2b6a1f8c2930cb20fc256ec55907c50bde17b8d7e95b70bdc5ad4ad98cb20dfa209c4131aed15962c18564922f091c770436f82ee0dba09fc0310196051405a813f122e07e256bc171111d2b56212838907992b1627981671c0d03a601880e88cd302d433480311dbd1dae0e282168147028c64387810952028e02a80a302663b0c3b58c6094cb3544088476b9d861dbc05180551d92350c3b5813114a7060c27c40a381461dbc06d87730eae38f444987808e5b31443c040a38146027c276877300ae2b143b58d050f021cb43918d8514a6299467a4a538e5a0c5455a472d80ae01545298d85065a0bd4158872d06660bfc39b4a5380b2015c6878cf514a60d4c2b185470ee92b1623480a3013e13b477c4a639b7a1c8a3b9c7731a0a1dac2f18d0318ce298c6a38773158a124402a831b02691dce5318ad51a8e2b143c0849100aa1c3c098877301b636f43ba860f0e452b5656287810bc612445608ec8958b298c5f487370142027c02c80570f02183430583570e461dd419a84a91a3233e42a38d1e956b3b1439b4a63956a1c3c53184910ee61dd43078723053a38dc02a83150265)) (q (ReplayFast.packedGroup 6 0xb820b6c20d1969035621f8439198a12bc660405181aa01440b5c25f1991014606a805101af094c65b405181ae32fc0288cb501aa02a4013820107b5035e0288cb51942013465780d504c232ec76f80d700ce09142168a110d7a05ac1ae827682d73b7c7668cc68017002c66340519dbe091400c802500a210b42ad8cbf0a7e0f7465e8ca1198e16e45e08bdd0ce61af436a82750ae208b42908cb9061e07aa028cedf1942035c0288caf00ce09146f780d50152009c0b58e01197d05ae1ed853f16f5035e06a80a9013632bc122801f011205b40b58cc519762c6c1308cc9194232d406b8ce7197d035e0078ec481ab007c00781b701560eac06b8cc10aae32bc0b080d5197e035c66082e30a7e326a171c2e3196a01446578067048a007c00781b7015602b404a869d01ae330427d8cbb018e009c2cd82d3169a0d6206ac0d51992007c00781b7015602b41718cb5195e09142a6842d0821035e22b8cbf01aa332421483e5003e003c0db80ab015a13ec65d82e3196a32bc06b8245018e009c1ed853f0aa229ec662445781aa33241718cb50a9a1aca06ac01f001e06dc05584fb1976035c06a8027163e2c7443d85b10a7e153c65f86b31982115c1fd46b3803e003c0db80ab015a0b8c65a8caf048a1094208c41100191546028806702da166c04a82d30d3a0d6418e8dc0836f15441718cb5195e035c33f8cc9086610d42188cbf198a1314660854d095e06dc54445518aa2264465c4551886232bc033824508460b8c65a8051012a1a742a88cc91bde37b40638025198208ac18e8dc1198a10fc65f854d07120f4a2a8c0c7004a110c21e8cc50aa23302348c4ab09dd19fe00f800f015a38221bac37507a5156e21684291d6913ee19680d5004a13ea2abc027003e003c211875f07f513ee195822a85c70b8c06b80d5004a2c7c58e820709f632fc2a9c5530ab617ca27dcb1d163e035c06a8025040e1004664853f195e13ec21680c7004a10c421a8cc1198a0e241e986c51b5615466e0831d045513ee650801f001e02ac0568b1d163e035c06a8025040e1004664842d0a7e32bc03382450cca007c00780ab082305841d5c0c3196109161d582451992092c77143cb998a37046604245886e0914012822b048a007c1d5802700322c7c58e8f7b079616d4200c5510aad0f2e013831d07560914063800f08e210046578cc10b6a14fc2ac8cbf011e13bc66243ab996a007c1c9c24f1992003c21b8b70856705c40b38cad04ef3a8465842058566081427d424d84b238220dbc58d07961582004c6b31b8e1b3433583d300120182039c2d71da2264a007cca1198e3a3c65a800f016a32c40ba8177195a32bc65d82d71dc201cc6a880070ce20182007c00f1d1e32d40af81b7197e151c006824d19763aa40fbcdaf00c506de0db8cc100d23a3c65a81f7198a003c031866b1bfa36746fb8ea9197506de7478cb503ee003c0af83dd197a018c01a866b0cda19cc33f86a90daa002c6648277048e32dc0db8b9a84ef3a3c65a805102be1a146cb400b849e002a0dbc53f07ba32f41ef8cc315623564201844f08223d2413b81b717a615cc72e83aa84ef12ac0af80a504560c7465784bf028217c4067832b02f632b2007c08d03ee33142158cbf001e2db20fbce8f196a057c0be817f195a09dc65d400f9b8e19fc6ce80931d1e32d4773853f03e607dc0d6800f072632b416b8cbb02ee1a44658439382be029c052817d195e33142138cc1072608ac5a6c401063a2d32773c08d1d1e32d40af8eed19763b9c662817d04ee32b2776c17f198a3b9e2138c9b19813a3e7478ee29dbf02dc6504e8f814a328477386730d7a3bc465d8edf195a05d46588e8f0d0d3b7e76f8cc51dda36743468ec09de33bb46ce8ea982be05ec7548cac9ddb19ac7738ca09d9b092c7664ee79dc63b9605b80629dc305d47708cac9dbf05fc0bc8edf19613b8e1068cb69dbf083476f4ee18fa632ba76fc0a51a1332dc6508cbb06ba092405a8e6919663424747c22d1d1d08361068cb89d9b16e413c4ec580b23782746c17f1d19378e049808b048a0e24762853f0b5a32cc0198de29d9305ec08c4ec581162f340198eb09d6f098c22085ae97bb32cc5e98bdc9d6b330464d8cbe94f729ec2774eb19972082c6594ea98d1a04426d9c011002604446d981f28d971b243658d511b4a044400781f29d33059412482a6999f3a646678ea1824232e274cc125197136b66d681f696e3091c5b88cb69d1b10dc75a4ccf822a045c6674ddd91123772745c547198d0b8e1718cb89d130b7c65c4e018a9a10b46f68e0107a6004c74b4e259a1e32f2342c067195d002e2a28e250007000c00586849cff13fc2764e6f80c632822a5c54b195939a61058cb89ccf10b46648b1b1d16115c5c94991931e0484658498f82c232ba0c6c68706ba05940c6492f854a0c8248dc91b125a0cf44c8491b866a0ccc48d491d925e0cd4199891c923316b410d459d894612b6256833312320cd42ce44ad895a124c495833d131d278e4f187e101c622f272dc841108a124c4264e59870a375a72bced315c5390e64e8c7d0a9a306a71dc04b07911b7605786dc882b01142fb85f9082938b6024810a882b0e3420a45498bee17e400d85489c4b093c5bd4a6582d22992710cc7700a62d7a63fce210a8a151c63f4e21983a) (ReplayFast.packedGroup 6 0x2b465082d3009e36c465a404f85a6024406c8cad001602b46508e6919661a34045400581b232b4005842b0186013c662400381aa023465a8685001e32dc06c8cad001602b4650804d1b2e00b400280350066374465e8cb305a6000a046c0d9195a002c34280c70119035600580d9195a031e0b183aa811b003c65b80d9195a089c6504003836a002c04d80971942000c103853f005622641c58cc10dd232fa045c10f1b5e0cea007c0c50015003624989d68017003465f8059001e10cc005825f0155002e664800d197e10cc063808b011a32d46508edf001e03540058cc70d723b1476683391975031e0068cbf00b2022c0468cb5048e328476f800f084603640638de119750366001800f02210036001800f01b202440068111999e046206ccca101163b7c0468cb5048e3a2c330400d8116023465a824719423b7c0078cad01b214fc0068cc9086e19842158cc51cfe013a006c08b011a32d41238edf085a003206cc08b011a32d41238ca11dbe013406c8cc90a9a10b43bb8b7481b332b4045808d196a091c650800f198e151c3bb89170dd21abc6608cc5009e347c5d1802308a22b82046c25b00ae003c6ec8cc101b2023465f40d980ae003c16a408d80ae003c0468da91989023602b8cc70116328400780ab086e33242a1824b05661ba2045ccb7198e05b4045800f0a8a151c6648cbf04b21d4a045cca1011a015402b8059011632d465f8cb9041e32cc0d7803303f219ac3618dc703e6024c1e8408d82da0364664800f1702093c650800f0152108c046866105c232fa046cca1011a022a06cc00f00a1035e0df82e5040d035676f891e818f32b40b7854a811b02d413b408b995a3b7c65b800f01ae0b8465f808d0112022c0638cc504a2015c65a85471b661b2c1e940c7995a3b7c65b800f01ae0b8465f808d01aa031c1e880570a8e32d206ac6c90d9a354433a80d51d81035e76f80d681ab001403040c7801e02b476f8cb7049a332417080ab197e10c46eb83891981023e1ee8cbd1942013402c800f196a0e4c0478cc1018e33240288cb704322f0433580d51976036468f8cb081b33b7c001800f02ca2e242a540d5801e01640288cb71dbe10cc132898901561d7c69b8cb108ba03545e28cc481ab059c6fd40c7811e330402c8cb5194210cc0078429018e02ac05680c30016263c65840c7996a10a4650800f01363b1465d8253196e086476f800b02de2644656408f80b232d41c983dd197a031c664808f01ae331c65082671dbe2f042dc82150ce6071435e823504e9023e02c800f011d031e02c800f04be023e3af8ab080a30314126404f8846003c276810d09f9000e0018cae801b15340064003800632fc0288cad009e0914033816901aa32d40478cb702d63b7c29f80c7198a10ac34586cd06e9031e0888cbb003e05ac06a8051128e000c65f80c7084a33047338562818f044465d808f196e036400f800f1dbe06dc0558051195a05a4033804f048a031c7138dab03e20b4c1ac831d028212ac18341f180ce035465a8051195a05a40478cb71dbe05ac29f82450b3504460478cb701aa32d40288cad05ae0442047c08f1992007c00782590bae06de0478437199105ae0478cc9086e003c0478cc901b2007c74a80aa8223036476f80d5196a0b8c0288cad003e003c21180ab0186328436f8cb081b305ac047c0d5196a0144656808f01b232dc76f81b705ae097465d40d984a6023e0018cbf01aa32d42a68051195a031c00f800f022207c40568edf01b202ac65b82d7086a10c465d8cb9198a33041b48abf011d07c60018cbf085a035465a8051195a05a4033804f048a28446d28e9703ea32820dbc003197e10b40288cad02d2091403380d5196a15342cd4111800632fc21680d5196a15340288cad02d2019c12282d30b3603660018cbf00a232b4063801f001e02b40558435086233140f88cc081ab000c65f8051195a031c00f8025001e035406c80ad1dbe32dc12a8b3b049a09441038431199233141698cc1198e150c0f840d981aa03640288cad02d2019c0018cbf048a04446648cc71942150c332411180ce01446568169048a013c06a80d9012a3544063802504c6081c169810e81b3000c65f8051003e00940078423085a10ac6648cc504c6081c05582b501b211c418340d5836e098406a8051195a05a406381111cdd035600180510cfe0352171c051195a019c0b480c7048a37420dbc00300a2007c00780d504c606dc21180ab018603146848cb0836f014400180d504c619fc29f8051195a05a40338003197e09143328ca081ab251c25d855d0bda0362001c051195a013c12281b705c610fc0018cb50ab233246638caf00ce05a41ab8a110d7a035465d820d196e0cd476640d580a232b4027843f163a2c7c1718003196a32bc0b4824500ce0d5c7138dab040206dc16980c7004e006400f800f06b20c747bd855308e2050406a8d5909de0f2a1abc2e3000632d4100801f001e02b416a400380a232b42088051195a06dc16b8cbb04ba0b4c0078cb9000632dc1b483568007328421f82e30a7e091476f800316f510fe650843f011a018a21fc0c70122014465681118cd6367408842e3804e285a0fbc1f7022106de1718d510ce232840db8cb71dbe018a171c051195a0b8c208c169195d0b8e0288cad018e043a0dbc253001e))))) (q (q (q (ReplayFast.packedGroup 6 0xc2c4c781350022017402c83e3038610641bb4017803e17f40088057002e0084142831503d6085a00fcc870046004402a801f002e0c543fe8991033a028c08540238022015c18580228cff0c2c32d8e4e8bfb004402b8f068a6716643ca4503899234e21a7c1d7185502866908cff0a8e3472008c01106060282051c059093e398a050c0a108b2004418780a281430284761801081431c8c30187370efa02843ba833500b2015c723856081431c8c3018e64811302240fc409f9b5e05a204bc0f9113d008e0ef8216802300440118757013e025c02a849f132204d407d81aa80471cdc02b8055094a04d40c189dd00460284252899101b6298a050c4a51322040438740238eae004643e873700aa004401180a1094a3d6409a40a18e6e21f4008872d0e3e008c02a80a101f23d6409740a190fa1dbc39b801100461c0c1b1402380ae015419682eb066a1caa008c5fd0ede11d43b584a5132219fc07c8055026a2ad402c805700aa008c6718d0b19e6329c24a8cd91696004468640238bf6028404f834f0d5a017402c8023002e0f8c22785030a660f223b5c0550bfa1dbc25284750cfe015c1758a45065a1dd479084590ef917f64d9872d0e1e3a942fe8c968e5b015415d872d01b6277c3b9813309221e047c9805700aa0bc414d876b057926ce4d98c9693bf036c25289908e5b0aec23a887d0e5a1e0471e876f0cff015433f478190fa1e0233fc67f02691cb6248872c93bb302c17549bf820e34ac2f882ca8cff067c33f487d9d5a26fc04f809700aa12a443e84fa937f3734051432783420c9a0c3c049030d26ce30187229363127c4c742db862a0b6a4c7c1010616263c4c8c0550265263e6d385f10616263c4c8499381520d6203bc18300ed264621f8c1f075a2fa24c7c2ad1b4d263626a848e928f3e0c46f492f80ca01a4668491f892e2466267848e922f0e8c206491595a22b9c5728df31579235e1eb84ba89170dd4245482f905e0bea43dc62d0be62146238885090cb067c268815690a311bc015482f8732235a3e0c17703551ee618583788f2f34cc5564753887a0fea000c247016e000461246f5816e348c5e041a78d020e040d3800e8dd308e42ad46df82ea0462365c42b165a00d407346858b0e1a1450f8e6c8d8b17c4235846d074230aa35cc5e50bde157a359c49f01b10c8e24f8d92827704ec19146af83b60a243a381c904851a1634285348d1b009c00e810a8cff005c00f867e8d0b312c0f3853c82df287c4f9413982de04e233fc10b026519de0e781d9005505be199833d0f8101ce0b780728ccb27742cc89de8cc3076c3a346198666382a2f5c5ef0bca17ac2f88e0f1b8a335c2af437581de03fc015416181860dd209fc161027d03a601a80e88a630fd42984521835233e20d9c521036510fe24f843e83df196c0f743d18cb60f4211ac6590469182e2ac8eb6800b031400243ef89a60fba2ebc30f0de911de23b8a7086df095c1b744138862104a2e1c43d0e35166e17f8b348ab7132461e40bb82a602ea2abceb30f71154615a88648a9f02dc5e6454b92320862295c0471af105a60b48d108a1f065c1bc42e985d20e5227ec25f1801041608280f3109513ee5c78b28872f160c1cb431d802a1624428428d863a0a32277c5f71c95129e2348a6888af12a438e443f81fe0ef424544298cb62cc46384423875a121a208c0db02ad0f46268850e8797165c2dd43bf8c1635aa1d5c4a7063618aa1c9c5f71a490dd621b800e83eb074c0fa436984c608620f7c4cf0f2d044e0898aeb0b322bb2089c5910b2e2ba2008c0af005e07e43358d9d0d860194026817108563b046cb8011022607bc1e942fb85f6307c07e8d7e86af01b411b431d886e084c62d80c3001d04362cb810c860f134c24342e584c2081a171c2090b890b862858e4c85b7069c13b42d79b0a318416ac4f306c50b3e41689bf10dd0b36295852c8567013c2af428385062b6213bc2910701058e0b1818a81d32b146ff826e8197032c074427582b201040ab4253973e2b52126c04d048e365a122c30f099e040424485f108d611b46ea42358b0634ea05dc0bb044f0104040420f8b96249a106c30f0ced07d6625853883e7160c0ec89b083e326cc3b18c4b1cda3e6a0f1c11705623d1a0dfc515077d06f615482fb01fa0b320dbc047026505b60eb8b5a82d7015c1318914822310ec6f5410f8c720dea086c5690b7503661db8b9081ab161c29d40c7861e27e2049c5e3012631842488ac08127024c06a89e7066a031c54889f7002a24bc4d240d5818e2a4406a89a513ee005206ac093067a0a942fe82db0c360434248882e818f024c2fe85e50c3618642b78d33037a237c1d382d913cd02b626a848907c234aa049c60f12a902460bf84ec811f078c08482ce811b02fc03f408b91161922027c5ef0bc20bb2007c2651be1002e0a58d46800b09642e182988007003c65a820d009e0b4c0078cb51942000c049800b015a32dc0028cbf0d56378c29f8cc1174e3892027c0d9195a328400580ad00c619ac4c68cae801f000c00580970725001600182491976092c6648247196a3a2436340038016030c0018cb1000a32fc0478eb11942002c056833b0ce61af40078cb7009e000c0028cbf001602b43638cc9198e16e476686e706b613a465d404f8006024406c8cad0016) (q (ReplayFast.packedGroup 6 0x35c5484259893e350c1598a0481af035c18182ed082e113407d852b09222b044c685e308d60ef412c81fb0bf914ae06b844d0606031424f84a709ce1fac689444d882e035c1818d7105da031402787f3030a13e426c86e90fd5105e176830301ae0314295804f082e03ec63084911a86269c27387eb066634340cd844d026d105e17680c50fe63c5c4d342ed818a14ac4f440d7818a035c043860081af031406b8a9a818b035c29580c50ad627ac54982b10d260b5a062c52b0ad6035c63089eb15260c0c3198491009e066c2b5852b01ae124c4d48a59066617e46ba87f501f63dac5348133026e0ef42f185f108da031422682ec86830d0420b452b809e0d1c295804f0b370a4c2cd82ff03361c3c1bc452b8a560d1c027455395221fac326452b85fa013c149810f8cb2043c2e2451d970e2c4c5fc877d17b50d1e1a483470831123624f855f0ac217b428e851b07ba122a239c49f077a0f8a21fc3ad073904162f6810501591066225845d01450f0e25e863f0be504261eb84730aa503d608480f48763134c1b2c3650912121c1d8837486cb134c235805906ea0f0c24742e98a3a17b428d83750911095e320863b0b8906e6295848c81af013c0dc845901ad06e617e843e81af035c1b682030c1e0c0c15a88990371035e1b682e901ae013c307820306060ad420c832d0336363c10b8267051207141d082571b920d943da88d1103a0d5c2d888c286cb0d940c287b285d30aec17481b9809e1064196830301ae183c101836d0336363c10b82670512071412b8dc918c206e43ee89d9108a0d5c4e785b18b020c8c1db84d3164106e62ff800d1d0a279423481b885d3013c20c832d06060ba206bc04f0606035c21fc2931b1d106618182030c1e271c37282eb0d72110408b805f1b1d035e06b804e85d3360c6c740d788ea0db4101860f06060ad40cd8d8f042e0a2414a83a101ae0cb412b8ed905d212443e0813685d3099c1748d8311610ba61b08ab90fb5095e307801506de0d5408b82f1025e03dc20c40d78606080c30786e505d60f644c440bd82fe028a027c0bd0ad615bc0278aa4818b07fc0fd80d700560eb417483e2809f183c101836d06060ad46c7821704ae19dc02780c50531013e30783030406363c21f85ef009e310c1a483d900a2203a2b3c39507c502f605e8a9e81eb03d401540bd8ada02f454d423185fa06a41184259843239dc77440bd817a0964307820305fa0ad40d4836d087e12942f685e70bb2085c295813684b3096405e42b3875a0dd212cc36d0406183c18182b51b1e085c33b825708b60a6212bc60f04ae096415942b5856a2582118c65b06fa0d241a3805c817b2a4454f82311cf602f42b682310ace2a6a0dcc5f90c5a28ec0dc45678406183c0ce82ff1b1e085c142843f0bda179c2ec851d03723bf4454443f85fe363c13f82030b6102f62b68a9b0606080c21f8231017a1884630849109262b0452b40bd8462080c1b68d8f042e2bdc12b836f053202f44948676887f10fc2b68566887f0c0c4258801065a080c4f4860f05620bc408a836d042e19dc6f28868846308c421f8acf0ada2b2c428885986820bf440048518ada2b2c18189ff0406183c1b682b110020bc41968115042e19dc6f28878887f10fc54f456786820bf44008a9a887f15b454d8303046220041a5860f0562080c1788115040616c42f68757087e2162118c7f310a2080c307836d046226dc2b388f705520be44b482f0846321ec17e82030c1e0db417b89a705fa080c4848d8f042e099c14281c50462207a4b4c1bd12d10bde15482f710fa034417849098406363c13f85b1009e0cb458145b18c1e157c48483d90b6125a64b481150055262608b80a292d307ec0e88216837b07740de48998742085a43ec3a115b521ee4d38f1713d1159e70281c50acd21667b38a5690a32a7c425c56d153520be320848687a30c541e84429862a10a2404c33d12d11ea60d48c388f0301f46c444298cb639521e8c1a508520f423bec03316290a3618a828c8eeb0cb41f84773872e0052122c49b04890a1e13d82870145141604d8504823304dc099819102311dbe07d819f02ad02c614880b08023004443d476b802221423afc011105d122e008848a834f00440d3452b802214aa362c0110d8919de008867686eb00441ba468580221a120b7c01102dd0416008810482c300440b042fb80220bea214c01108510a36008828c80bf004402f424580220912088c01102211d5e008884a85070044141473780223762396c0111bb901460088050801f0044007472b8022312a058c01101611c8e0088b948e3f00446bb470f802226221c8c01107211c2e0088c1e83e300440f8447f802211fa078c01101e11c0e00887a88d1f004444c429780220a5a2fec0110d1d117e0088858883f004422f4419802220221e2c0110ebd0e8600883a086ef00447bf431780220f12185c0111cd90c1e0088e78859b00445c0427d80223782128c0111b7d07d6008827c834700440d141c380222f22055c01104a1028e00880aa80bb004469b402b802200aa02cc0111a5d015e155830f1b6901560e582cc80470fac6d140218022107a00fc01103e9005e1d883068023004400b831710fa005e00b85fd00220a14385831500ae085c0e282670461005e2fe801100aa321c00f80170bf6) (ReplayFast.packedGroup 6 0x37422888b7046e1f7a141c0dd009e0a0c2b5813d0f9220cc4b5893b0fba1ca4393889b125a3bac4108f17030a2f8c19c82a3084e37041b3869d15650a0e4ba889d127a20d472487ca838325b42b5896a827304e40e0857f03e21d8c45d4269866a26ac2cc854504833e6447241c198c2043c09c804f01ba07042b58f6d027b04f43df8a0a8383184c64f81a1038209040d741c18c26201c16c8e5a835f319446a41a192da124c4a5413998c2184c087804f01ba17fc2ce864b027215ac2cc8545027a15fc0f881a11f320e4447241a1835e1f346ba896e827b1f7456682d5141504e630985ff0b3a192c08c81391aea25b419789b8823328042498664821f0374027831501c30a4c10d82190b5a098c130810e81bb038406e8f6b14d20ef42f1805907ba04f204dc015009e026c0d04107820e26fc16583bd075a117a07dc0fb093e29a42368118834313547b580fb033a0576708815c8317158455881a081c311640c580dd002a03820c5c04f01ba318413485b70382185400a81430a7e013c309859d1b0a192c1b18361085e13cc0b3824b0172062c35186a70db61b5c2b885a517ea0a0c34f81c50be61d72141c2671ac60852134c3a701b9071e149865904260e040bb8359040208620d0c4bd0bc63caa04dc09b013202740d08359050504e609c83630c9a13cc3e38e530fa9037606e81c704830c3c0d341c781ba038618780e083570c3c0d541c1835e180c006861a835f24ac7b389248357040424f8137026605d40d541a7855607a20a0c49f04ae122424782e90bc635ba070c5fb1c261ae206ec04f01ba3d2475f839f01c205040d384590c0628fc30d882f1095069e06e8a2318ce16a46004141912a1ebc6e9881681c3037451181c5009e038441e87c481c3037451181c51d7e0e7c7a48a3f107a07140278f191056374c49a40dd838203740a080e108b2069c4598e531d56229c26c82390ab6251a0d3c6030c360b54458414181ba1ecc06e8451103603840a0886b1b9d050672983f106862292070c04f112d037606e87f301ba038440387a481c3037402787c481bb05040e08451034e0a7429f85b7046e15c436c8d31057e124406d80dd01c20af46a18459048206bc0e38f99066a211a120c29d0c060b7416c8a0b0e7e27444fa89ff0cc60fac26d8467096508de403884f100e0a743018d31057e124406d82bd1a8614a429285d308c6090416c88451092210c1f5840b096d069e1498141029b0a7443c82bc8283069c228853f0b6e013c11b8571127620cc4bb87290e4e24b436c86bf0bfe0a8c0368dab0b2a0d9c78a8363029a09a41358339028213843454595830a11644b54237809e20b402784510382069c0e5859505860af424880db0b9e14bc1cf848f046e099c12b85a909220f8c2ac8c01042908de11b835702960d9c49141a7838211440278957009e069c4358e050f46209a0d3c04f0396069c6e7893e834f072c14986591bce0e7c161859501b6124424782570b4e0c540d347b1893e28123d1c34307e1070622881c10f46234c3d88819117e0d166e985291b9d0d0e1a2834308311e8e0e0804f10821f0c3f488070f4521060e084510a7e16dc02788410ae2288442d89490d7e01b414e8675057e0384042806105b2328c18a89da90830704228804f10f6220441e82d9108122064158e49126921ee0e0829310f220f4027894490f30714428486b838a3682428c315043520be24988de838307046308493105d07060e08c61092611643f841c19e5e038c02781c112ad210642081cb13b5212e45782d511a120be22c88de87230abc1c8481d853a397c2318a608d5f160c35742d59d560cd416a47b5893603ec3da898c9003077c10647f5833a055a3eec92d0f9235d44b547b792ce0d623dac19f106e2ed23bec39f1e191c3e07188811e591b9624180e3112d1ae62f582c88d2704a4095837c8c430ecc748460191ca14d42b688c707d623ba2f3c21b05be085224bc3bb099e125c295c52b0d26121a08ac1c50a55013e3008115009e179c310469388d611b40e946218776127c740851708d63582300c04f1ae61a4c30086210ada238a349c6930c4215b43008a588d27188430086930ada013c5518303046212942c889eb0d720e7c5188b3f01b61fd40cf81368d733a0428b8d5d1e2621aa349c6210c0217fc2b68c97152518ce2688e828c43180408a86211eda2aa2310c1151549180608a804f0bcf183c1018f691d3e110435d860f0406260c4e3459b8a1215e229ac8cb11ca0fac47941d383c2074c015452b8a7214f42f6882e82df161c0b743c7813602a423043b59c0635b4230411588b204520dcc019078e14ac1da85f70a6a17b42f385e103710a560798d2a822b0a54027857f03e20c0c08a80eb190e04ca14ac04f06060a5414481db04350d1e2498a2c852b0a54181819b18010a560278347060615fc0f881150a6e24dc6438294868f319c1a3859a89170eec24f848a8b2711741f08137026614142c945fd85fe0d2408b82ea8be7124c4d28e0511bd16c624987f11e32237a006c00d13cd122e1da85350bda1464245452b8a7a14dc1e3872a889b0f046cd8d4c852b086c09a82950f81105e04e80a7035505860b0813085db28244e889f51eca282a062ce3f0f6d013e027845901890ace55b8ade81af124c52c40c5818a))) (q (q (ReplayFast.packedGroup 6 0x36f406d84a50002017c0d485128103034c040800109a60edc02785ff12ba239c54f829d107a3d0c6c840d38002023c0698823119624141a287ba81a700040478081009e034c6988dbd107a124406d8d4301e614a454f40f381e6201c44688531eaa21d2079ca47029a202a069c83912f21f3c7248940810300040478081089e0462040c08101a6208c465890501e62362069c29d107a034c0e585290f562cfc4304081809e25e4027883901021f3c76a8940829b374c44240d99dee0362079ced50f75034e53a8f1d1015023e069808f050a10a2069c08f01a628dc0e4869481a7034c2b7856d0232023c000804f029a03cc54d414d978a2ebc0ab828511ee05344ab4157953a28bc7b78a8681a704640478001028203cc5e28baf01a62a5c5548a33151a0c542f4822482832a942b58a9e827b3cd43e741198002016463040ad877628da049c0010c26292c20380010126013c30082b30ade284c16c897e8127013c2b5856d015a2412047c093009e023c0ed811900d6099c000813d009e24742b68b268233023c51b8093143e0c2c0ed804f023201ac1968267027b00041b089eb0ada27ba09cc13701a204d2082c5e30bda3e12079c445093e1acc6c3846b0bc60dd40fe871b091902b650682d912f1024e4fb808f8002017a040c04f129e15bc4a4405f809e017c2b789ef12ba0b64473405f91c227a416c895680b334cc2b780868003017c14480810002013c04780c700d6073c02c8a68811f0204047844b07d9023e02f84510102117414480010b06013c12b806b02720764047408188a20202047c0590209020602f80810512000404780c7037217fc0e78059015a03cc33b83ad185e1c8a047c08100be1174000808f03b235ec0e780590125041669f849f08460dd2049c289027a095c6e285611e020f74243408f851206e2040c05f08ba0a2400085830126075c155808f04860d3c040409380be18bc225845d08b2000404980c7020a1dcc0c585c1043e1c0c02c83d7075a0e7425d8e0c8127000402f858308ba0a2409c809303b2112c0a08307043a2d4420c817f0472016424f813101de0dd43ab83d7087d05060ec8059023219dc3ab83d7075a0e7412c80d281270a242c18243042a020411384730ab20502000c451000100b63f58a908003017c01685d700be013c049845d0001024e14489f703b601aa000c05f051a11640008c61012606bc2b588f70926234a049c05f08b23184000804f051201ac0e2804f010e15ac41e81a080d71aac10a400198c2124402f844b005a031c14482690002133403581b9039e1dac261406b899a08340c5400180be318422c80870a7e0a2411685b7009e139c0358351037212b40e280010e9e124c1a38ed7152900066838d0d1952082c0008cfa80d7017c22c8c61089600b4027818b00d60714049858d1d66251c3a7883d0213124c4aa409383220a2412b823d02b101ae02f8459005a064431784e7001a021c24880c70512050c2c182150486086c0f6806b012615641f183c9071e04240ab832d02f60ca420082d70a39055e084819109ce050c195867d053604741208ca519be33bc6768edd19d504263a78917068d024e02f8459005a064431784e7018e0a242c1804f0b8a095c31b878d02ae19f407583290eae04242ae80930926251416c88ce8317087405140c780f207ca016c45d0896017c357805f08b20a242c1804f018e062c2288139043a00b41038215038a3184043856b0b622962016c05f08b2031c146804f005a07140e0858d18c2003404385b10f2a1fb44a68d6514d5070601681c500be0a340c585ff0512114410e80a308b2031c12b81c107f619dc1068119065a31842d8874f0c99070628d83d70d1a15742b084bb0bc6082c4608593110d00b602f828d031617fc2c1828908a2087405180c7042a090c0408019003a00b41fd82830ab20702141c05f0b060a24121806b042a116431785c504ae18dc10684e718c212440068087092a042414d832900be0a2410a81ed08b208b42db82410b621d3c6528cef19da0cdc6124241809e14a420683471abe24d2106c4c3098217c4460418b80be0a340c5805f08b217fc06382408317017c22c8451009e17fc14680c70512160c0dc8139038a23d41158dc504ae0294276818b18c216c43a784ad0c99070661784948373371410a413d8512160c12181cf11e904e600d81cf14990466013801906ed035e11c84c08137035c549405f8272017c04d810f8afe135452d83bb037217b414a872a8137116402f81391002026a06eca8909b62a4a04dc05f0bee04e42bf8903009e03742ff810f18c212b432581190b3215144728f990d9e0b5c4b7405f88b204e402f80dd18c2026c00a813d0bfe129c0e0855314d215ac4f586c5057d070602781c11d0a254a04dc05f08a2026c09c41c1809e070202fc139050608340ee845d061e114404182dd032203e4225841900be086413182571f3d0b7607c8154850704e422c801501ba17fc1d38241827a3184027864b023215ac2cc8545048225da08cc1a1057e0462134cab11a1e0f8a09ec04f123615ac48e413988b204e409e82378afe122a09ec45d0272043c0d5810f01ba04e42288c61050608dc027856b04d204f445a82ed0992207211bc0dd02721144630810f05060afc11b8a08857f0b5416c88f8846f) (ReplayFast.packedGroup 6 0x36c094818105ae0de4054839f041203641cc81f483b3139c04080fd00b200a41848d5703b209360e786bb11ae0b9410b41d986120b446ab80fd00b2060405483d5049a10dc25d40e184ee0762040c3090102038216cc88b05b10606094811f0f72060405841f18bde17941eb855d17ae07c4104837a85b30f3c32642d78906297a15fc88b0226349a159c1d10bf621f43968566852b0dac25f428387ae22241f1428194a22b9c57582e1150509ee09d824e84f320541ab8890827715a42b7881113022b0c09d89c484ef09dc06e85690fd509de06e8569152109664e58e53130d093e4068abd138204ec4bd4245848a2612126c2c9042e0ab410340f981f22732122c813139204ec563424189a61082113c4af150907f66bf81fc844b02dc13c866f03f1083601d8aaa83fb26740994115822a0df20fac51b0ac23d2c1ce41f38c1e271a0f8c2650f6d07b605a818e83d310d4283407f9b8609dc03f41d98bd22a5a0e7c0a91bf1071e0bf8993012107060618460837f07d46b380a283731e4c5f3870081e3077c2c385370bde03c2081c255040d03c608180f0835f17742f541a183420c5a0d5c02710e5068628b86208323019c497418d88d60fba0bac0b70499055e0678a6482ab00d4129414d80662e320a0c0b91d31041e05c818c820b093c67340f58cae334a079c7f109261f9a075c0f9001903661ce85e30ac5020e121827b0455012602483c881030c3c0e3407181ea0e84168405f886e3e1202cc30f08be055a01dc00106a500363fa84d701050006027803b0ada00044ac805f001a0164082819f1e9227dc43280eb03e2116c739405f809e016400080f318c101660068f9109160504038400d809e00ec2b789570003000402c80711ed60e7c0068767094e00ec2b78a9d145e3d545434059800204044d8849f00b20c3c735809b020e05d46c040598002133c122876f00e100060008d31001a01646988491010201c4006800107a2017a040c00d0002020406c409b861e04da040c00d029a00ea006c00d013628e432083bb03210036040809b13ee042403880151a620034729899a801b124c2488015105e26946de832f01b627340064083833a0554041893105b5026e084807101360eec26a81918b8e14aa04dc03b0ada020404d8d308283127c080864119190206084807109a200ec252819f10ca036c07581f10c72141c26c8dbd1e52239201dc001009e25740a081910076180c000808114d2118c473829d153e174c29282bc8283064401d814100020c3c08380d8832300ec7c8808182820004040403b828201c401d849f020226c418781ab018604da0abc70b004a00820a0c04f00022574000814100e2239c14e8e3710c905060a080f910c905060848245020a00040a0410983be30142f782ad055e0c2c147410580e204140844115826a04e4764410980e2042408a814d894a013c08c856f061e013c4ab89e9065e269c09ec2ab00ae07a208ac109094a013c038811502330c3c0d4867f165205ec3fe411580022a7c1878001009e257455489ef065e26b444f86ad01da07141d08de707ae0542084c0710232041628a830f020a0a3c60883af08bd00ee000803a81fb077407e8bec820b07840df40f392aa124c4a240d980b234c2062c5850899024e06d8502811f023c41788d0811f124c46740819a6634c2038c08100e216140478c870899023e040807107723a442848d35038a00042278f49009e023c2b6809311722392049c83d0f96252c0d0870e811f071404788e51e46166a047c08f0fde200c70b87ce811f20f44b8894f09261c3a038c001010201c406c808f0776031404988e51e52125c4a340c5892e013c4ad85ff0ada0eec79480dd14721904617852a811f0004040807101b2023c062882311961eec29a89c281b30eec2348baf17762f12062c0010776013c4ae80939a620a742488115057901c604980c500e2013c44b88e50b2216fc13388e50bfe367c196859113561ea445840c580e2024c2b6808f010217fc06280d91a6236f441e87f7038a16446cf85bf13560cfc13382f301e621443ec40f388f610343f140d9853a3c7441e81c501b229e4512885f0efa374a06cc5911b3e16fc4d5832d04ce1ea44eb40c5809e01c4049808f0f8a013c2ff895b009e16446cf85bf065a099c06c882b1e26031206ccf1d01a7173c45c40c58f522492038c0c500e2180c7a688ce80e30a743018d31107a36f424881c501b60b640068315042e01c409940c5809e225c049856d0102013c4a287c502121b94387839f038a3c344ac4093809e00040478081012611244ae88e71a6220f40e287f9092217dc3098f2f10c2289c7298dd313420e7c3178f0d0a720f8c30885ef0e75024e04283c70662024c06288d91c2e23f2062cd31050220f40e28d311e5e218453f8a2714da374c03682d5073e278478683151e7a336a049c8a112e204f44a74081809e02042b780d30126255c4708d3109220362049c0d3011e02042b7804f0126239444d88c5018a3dd420484d907d62ebc476409381a603cc2678449010215bc000804f12ae29846de846901b6247c1cf83dd0a42041404940f381a602042b78001178a2ebc0ab8a9081a7023c040856f009e0464069881f11ca226c30185911b3e3c4c2df832d116a099c3d440d3823202042b7804f12ae)) (q (ReplayFast.packedGroup 6 0x28720dfc04703d506f670f8b06835f2c443718b4083371044369418d9a36153467e418189a6127c1b2411583520c5432d84a5022904a618a81a9093604a40f74097899a025a00fc01b003d04ee18d813a802f11ac00b416d8c5a0f0a076ce3101da281209ec1ef1c6218d208fc1370dbe04ca08cc3a310d1040e04c84de81bb292455e83eb15c903664ea8a1907d627f2068c583037d01ee27b8609154d015e437806d14690086568880d030a283a002c5fb000a015c31782ab03020be430782030ffe35fc5ad80d103a21cb4010875f072a0362038ca6f0746290202bc00500ae0c3c0c082a90c1e080c3ff81f3037a0ad408b83550eae09942af4043808a020a002c00501ba0602008c49d13690016002818102da3e045ad4005802211440024011839a015c0fa81c503be044c03d801112262592008c9c513822e5c4e54005800a0c3c73d8042800b0c3c09e830f000a03740214005831a015c187804302da0aa40e681d701b60044320863b099235cc5ad81c503a201c455081f1073e07641f282fb0232040c1f18005023e0b8c17841198336117431d864107aa16d405182e304ae0f7c08b82eb06de04d2008c18d061e010c15485fb023207d40e881df03ba004208cc1cd061e010c0b6818d0bc6178426183e5035e0e34147811903b307645538eeb1502204c28f8a4e835f130c57084be80231dac0d7801082330634080811883b32b947758ae2831b0c3c021818d01bb183406e418d83ae036c02b81cd03b207d40e281df031a01c20fac30f16b6010a0ecc10103af0c3c6bf8042831b1164445818d1cae2084555418d83ae0632038c07103b207c629785cd0a16120453e41d99cae2e5c5768a511dae2a0a08cc4690992046428141d78a5e379c2858ae880f7286c507807b1429073e48684be839b06040e3c04f06a506be1cd84c2834f165c2de418d95ca29245718f6515790606187804280f701ec50c41198232130a0a4c03b094504ee25086b6825320c4594411987fe03b66408bae812f1dac25f40438086025c07641098a8a150c67b41038bc617841ce40fd8c5a3a9a076c0431b72175c156822881b3146c06c4005889600141b485b481d7083c19e85cb1315016646084ec808704f40218db500b2179406ec4a90621026e2c88a8280b3010c0eb80eb0086075c116805706a20aec01d84a300b206bc6da4059822616ac6788cab006601843368667039a1aac67f404380b21164021405980b2113c021405982120162038c9c115ce283c1f48ae280b3010c6e6805700b2246c01d807080b3010c02b80dd00b218ac01d811309463634076408186022a0a02cc0dd01fa010c02b83510bf61e2401d84a306be116c1348081038a026c02c828307ae178c1f18901073e379c12240dd894a010a04dc2c5013606640fe40818436037410b404380ae020402140fd83ba37d2040cf3109521c740408b29018613ea07cc21b0206085a021c05701f207440ee80430076128c07e82d881db00ec0898a1513562602021c05701f2077c021803b094601c40ee81c505b203b455585911bce166412c8ed300b20f5c0e881dd0ed603b41e7858d0c9a158426c820904ae12fa038c9c112f60a9403840fd8a621c2a07cc2c90536015c01d84a3064226ba038c3211381010e02b83510202314416581d10be21794157803b01fa128c038818d01f2010c44584e719d2338466e81490ff503f625084890c76189a07cc18d0992130c1fb8efa81db0f3c32540eb8512086a06ec25505310206052854b00bf029404c829880af015c1188057094a046202bc05f00ae0c240d3405f81fa0c2402f816d161e2d6c73d8d7f05523abc0e281d101da03ac316803b01ba04a407c876b0102044c52589130c960cb40f882670b7e09e207cc05f01fa2d6c0e883091afe03b4075812901ba3abc01d89b10c5a0aa45878081022603e2094c531005503e62dd828081d70c2402f8d7f01da3abc1548b5b09ce00ec445869901d602061498c5b0102084a075c05f1d5e00ec44584e7061203742d581131a2d0376184860f04060db417b4081843204a417382b280bf03f402c80eb00be14c4014876b01022f1413484c480bf020407586d11362042407c80fd00b2017c0e2818101ba0964122824f0276390206ec0010bfe185c3cb808701ba173c296418187ae00ec1f182451d9e093a02fc08101fa01640758d5700be0a6c36889b1021203e40c0800104f609620c0c1c70f2e037408985ba81bb021c2ff882903022a2c06e874f08ca372a0e3c4e70b5639d415f405f8bde17941eb805e83033ca468a8ad3092629e2075c0fd00b200a4040830901d61dac2988181038e073c25f863b0769060604084a9030203f402c80eb0922318412c80290ed60c240ec81131c2a07c6340850f0529076607e805900521dac040830907ae146c0ec82cb0bca235c0f88bd71f0a2e4c4b3816b088618ec26041d982521a4c1bc863b04fe0824261838d03e9060607e8059005203ac3b5808106120b446ab824d0a6204a434983790c76130c1fb8e0281d712a424881d903ae03ac0c08c61065a0b62075c0fd01d50606040810909ce12a424881810b56318412c888b022609ec69441818102076427380fd00b20c241eb851b03020b2c2f2805f80be235a0c0c4a9007603f402c851b07ae02044d884910612) (ReplayFast.packedGroup 6 0x74a021c18d02120282015c517143e161c0ea802b008614f2041c067010503460338a1f01a2029411540d180ce287c22c84ed015208aa033c1b900ce161c46086610512076c10e8243086a03440e441b98bde3572033cd5d0d5e019c28b80c706ed019e22585ef0a2a17842f682390c5e11642fb83ed0e7606e431d8651097a08cc033834b083108ce1f6834d00cf00ec3558066837314541f6858718f506360c681b9038e2a9a0dccc55031902e64d58eab085e0cd414e836106c620f46af80b902ce06e20c6c18d13d6256419a800511c60d841b180b904650636749818980762a9a084c109031902560b2824903121a9404a423586060bba032c06504e108ce03282aa828301940a0417580ca05d20f2c0651c6906e60328e9c835701946db409580ca02520c8c065054d04ee09d8c46829f110c048413b80a62d5207ec5b7012714fc000857480d320542c8881280cf222c6808aa680cb00ec0dc806900ce01940498be70e0d01960328c19012600140a780fd05a2237a07ec7830636024c03482330f2603f409d871d1afa201c52a84910bc23b2c186878e81fb1e4c521872481270eac3c14069829e01a437780930de2019c375878314860642034c14f000a1bb404986f100ce1bac07e883d04da1c0403481c503961bf44648f1b0dfd03f60a7806701fa1baa0c8cd2d0e01019e0d587710f06194c0c8806700d21dec63a8eeb0eee11641df878b093212e43b241ab8322053c0338069035612dc37c41ab97ce0644049806700d212dc39e41918f06053c3508191037206ac0f287190f22131c11a8f5683cb2fec5f386f2835706e43c1814f0d42079437f879d0d82131c0d541e584661e0c16b814f0d42019c034806505b21b042c184c709921bec52a8c1317c23bac46f878f03ca1dda16cc6a100d21e4c2638be107261e6216bc6510ca61e4a119c14f17ce1bda0dcc0930e7106463c186a1012601a4265896303221d0463a874283231e0c265814f0d4216247ab896303221c6437f81ab97ce1e420c8c1b9029f06443cf8191046606440a7819103561c340c880690f3e2f843cd81a117f61d520d5c19100ce0b5c16e419181260eac0c880150e5e0b7c033832483230b6c0c882d903563ccc1718c5905c20b6c033806513750b8e16c81ab0bbd0b860d584e685b30b6c16c84d70f02056c0338065024e332a16cc2d905b6064216cc31303560ff411c82d883570b6c26682e11bbe06440ac821f043a0b8c0d5847f01ee0fdc0dd42e3899a05641f9847e85c30b6c31684cd0d82133403380650322170c47d8cd5199a191c32282e30b220b843a142e38e621b843a042e186661cca16fc73906661cba16dc6a100fa019c03482df0ca2160c1cb8bab05c60b6c3a584b70e910b6e17082da85c719442c1823d1a920f8475142e180ce01a4170878509722952170c06900ca36643a8875a85b7019c16d878e85bf01f416ccbfb05b10b6e3b087170f0d0b66034874c8127024c730879f012608ce22c87190f4103f603282328127024c3c1876d0da21284033806909721d62049c093000a19542fa82d9046a03f437b42d98caa1c2469d8711133e1d6211ac0050e11024e002872105b61e7c00280930e0a13340338069002a087419387190f42159406b85dd175a230421d80a28127024c0a7c0050e41024e0338065046a1c346098769029e0b640494235933e1da403482350f4231d43cf42dd980e1cd216dceef0e690b661cf806900ca353c3cd8e2907821d5216bc22d00290b465f386ec85971f944ea818514810b264bd8ad1157a20244e042c796aa2d5c321428382f20a0a14bc297065507be6a08242827b38ec74040ed83de18d409e899501d90b161cf80db12310206040858f14790afe2b78aa6856b38144d242b385fe077a157ce0b028a1b4a138c3351c360d8c13882aa831305940c4407b8a2a354a012c5ff00f5007e012801e80ff00ec4884041808201fa041c57f0ec6076c33081c901050ab6518839f1e4e0b0a155c29d13563aac41e8d5f085e059c74e42a9832e1c7a0fac30503e90a961d78e708537164447242958396217202bc0570ff50a3e4fd8f0885170b1c76c426f843e00aa014c029003a07aa004c28b001102265768a511a7a2b2201ec03d165a1b243668d510cea022444741418dce050435a4189817206220eec03504dd023e04781dc8507110c05142818986139a13dcb6716ca190a13cc55f0ac6110438d424f8666093a13bc463098608820d0c27700fa135c3bc81a084ef0ecc28b8ce484b3087c18c419b87d615da0c1cf150306066a0f8cf250af1039e21a80bc80270b7c355400983e2241a003c42d0a9a002474b8013000e039c1e94231816a388c71c41e783e620920e8c31b03a107560f381d5005503ce07987fa809710ac11840438096010a12ac03b1115093e2c885770c9e12bc30c424d862a36ea120c3cf0c9108c605b82471a0908a66ce86c3085637a4760421391d60caa107c025003207aa06ec0dd1229068650f802b03ce0682104c5870a32075429d41fd87762eea0fac60d0c4a18e473887450c6214542fa82031d3e15441c581d283e7218c07187ac83e324442b4890a83bf080c6c785fd052609fc05883d90662203a0eec8ff1c8a236a0ecc117033204d20ebc63b06f90236046824083a312843c441cd868e)))) (q (q (ReplayFast.packedGroup 6 0x17d42fc85fb02ca0d743438b8d031e275c0a184930042072c45e403f816e17dc2fa85f9049205941ae8b8d031e275c059814309e2124c01f80210596149c726403f98a62cdc5c68687028608b40424039813a2c2401f8afa80170f740018041162e30dc5fe8c6318fa02dc0198007038613fc1e381f9080610743368b470cf200da003cb170066010461b82490c7e17dc31b85f90c7a2f7c0b28007084a322420a838d081e2d1c024800b04f5001e58b8041186e02dc0f2400380060f74054820b0bea17542ec856300762a9c2d58c7f1c85000e003800101520c0c18a8003065a17742fa8196800702a41058003000e02a401c8125008e017423b830300e63a040138ec880e7314c23d8c5c80bb048409280410c7e17642ea855f06061e3402e8c2318a631745e58ba1016e0514065405d8bee17d42fc85fb02f63b241328697041e017405f822d01922c8c07940478242049431f85f70bb217542fa85f916122be45828b1102f611ec040855f04ca1e3457a805d028a03ca01cc003000e00e406d80411806303457e8b6f18123b9433586c3008e11dc23d8c1507be303c1148e59182e16cc60e40478bb2175407240398006036c00385d90baa011c5bc80e500822dcc1238af300622de42fa847700720f7c5bf854716d22a9c08b81b11c55011e0018007015201042fb85d50bba17d42fd807305ea308c5828c531dca19ac6ce814b001211dc23d8c5d07be04b402380250c362a9a0a5c0db0bb217542b1855f07be04c412f8ad701860a0c62f40738006036c2ec85d500e603962b1855f07be0582039c003000e02a42fb85f50bf6002423b803907be04b40c480478a8e15045858c6917a211e430f86688073036c2fa83e3026210cc061800f00022a9c2a28c9308f631ba001c007000617d42fb85fb1e3e0022001c0070152010431f85f70bb2175431b85f50bf2052c1ef83d70416157c001811d024e00e457f8c3116e62f0c60180b5168a308c023850701ca30ca01cc0a9000e052c1ef83d70416000c093811d0bb217542af853f0c7e17dc31b85f50bf200e45888af900e6011c2838b1301cb1e5c04384f30ade2a62039cafd15e601cc582404784ca05fc02e814e807302a40a583df07ae082c00181270bb217542af858d0a7e0714772866b0ce2371c3528039045a08f418180c9008e13642fa8240808f18fc31b85f50bf217ec02340c997b206bc5a081471761011e28382c3011d00e605b8127023a011c2fb85f50bf217ec107830303d60a2c0d6814301ca30545b78bbf02c613c4047803b1b7a257a001c5d90baa157c0208af116a62d745e0866d0cf213f40208b53045a08f400186dd0072100c3a98b60800f02a4020863f0c6e18f400380df162e30dc01a80c904f62ee43358d9d023a05a65c58169176d032600383df00a63242003c0a90c7e18dc31e8b1707c604ac13d8007024a2e2a003cc7d0296001c1058c1a800f010461b80b710ce19ac1148c951b3a03240038b83193a16cc631414b8bb217542cf41158bee17e41c6840f079102a608a8b01187e052c62683dd188202a429f8543189e06fe21b81ab84c616ba054cc3f07ba31040208c210bee17e40548e3b071a311468186cd033319d477240a98082308405b8c3f081e02a47178c448297010410c4117848e36b45dc4115822a010431f85f70c6e17d42fc863d0bf630845808c4f049600d410c8c4d036a16e45e08c250cd608b436181bf1cb20b1c62083df188e11ec01d8a82822b010410c8115086e098c08b8199029616ba0ccc39f082612941f1411784c606d408a85c3022e081c0a5c53f008230845808c41188a00d42a74117873e18fc31e84210bee17d41018c4d166631142028a4a822b0104305821881bb00ec43740a9987e1074599409d806a00cc5f74087810e2a82044c63f0c6e18f458b8bdf168e3134371812b029609ea028c9cb0b222722027c88b192901060208449014e0274054863f0bee17d42fc85db089610d402783c500a21cdc2bd84bd007603745538221111606ac2b48088809f18fc2fa85db07b210e422084bd0076222c0898c98808300ec02784a508b2116c020863f0bba18dc2fa8115050e06646ed84d902fa230409a8303079e128c326411580be0b32027c1150076010402785f50bba13b404f847d18be25f4251409f86063122027c0410c7e17542ee85f50bb6029404f830303c6045c62682ef009e05fc0e7888b1891027e04c80a5008218fc2ed823104a22d440bf84bf045605fc5ed8b871626027c5d94231807604542ee85f5046205f40bc88c109462c145e58b791742027e04f8e38846317742fa8c5f032f0cac25141158c7e176c26c84bf045503862ee85f5187631244608148816305a45ce40ab98821b2c61f40418c6e0c5405580b1032e0df41a48115008102ae13f80a700ba0c540538c4d052209fc149863f0bee176c1188737015612f40708c488463029c1ec80510af5010618a8291050a09fc1ad863f0c6e176c058815f032e0df40488b51025e12fc1158bdb16262ecc1188b25028601045a1422b8bea09520d5c5f50b56044c64e40cd8c0a142c76389ab1b7a0cd443b83631c3603342d185a10355074e1d5801480cb3af403241cd830a13e20e4c7751d0906e621d8682816702cc1178272827b00a409e4109839a28d2050c3150272) (q (ReplayFast.packedGroup 6 0x18f431b85c5000e00cc017803702422f7a01bc00b00020104017803702422f0a01bc03502e602dc1248bc103ca19cc21386d501fa048464d8bd480670f740908bce800f0f7402080b5000e309c34b806318a633d433940078082001c6188bc10d2e19cc67a8c5c800f01042fc85fb09e607740748a5511be19c407186a5000e04745a9835d0d2e2d62017c00b000200bc6248033178e11642288037188e13cc2fd88df0bf2295462385f70bea021c08480530f4d00de22e8041184201342db86370c7a0f7c2e28c4108561a5c0a08c3a806700bc091811b027500be6248b77001600040178491026a04cc22880bb16662c1c3358d9d016100be0058c4707be0f84055400b9626002c588805315e200042fa84591602049c57c84f3004300ec54c400b9626002c579817107be0f845858b0908562cb43648d51111e3864578400b9602049408e8b1100a62bc2003c16703d9000e35f8198800301042fb8003000e011c005802115fe016c10a800115ba2c642dc8a9e8003000c02080070016008457f805b042a17dc2fa800115ce16e40df8b188043001c0058003007201040178be5184e14a403086730daa0854010853f006500be0018041042a000c0058039016e001c0fc86730daa011c017853f15ba024c2dc8bff18de14a4019c0010ae500c62b482be805f000c010c041009d002e023800b1a1e320c023800b16220104618800317ee00cc5dc866b0d860f7463b8021000e0e242a78dd70a7e06fc649400b87ba01040058045006e00bc02e80b501022f0a017c003005e0f740238495006e1524022800b0042096c0188033177201ac33886a51c42050c05f815317a205345628c5701ce31e2018c0b7028602fc02683dd04b62fc4212806b00622d3c0a98bbd1dca02543388beb0d4a039c5628bf8805f00dc2a480450016000c1ee802104b6012402e806f17e22cac017806a80df18f402082430bee17e432f854904b617d42fd8033177219b433c806b167208bc03781431c5a00ec0f38b5e80d70104042854e80bb000c0208c2917ca00cc1294037808a002c001800707ba008412d80410bee17d42fc8403089e111420e8049006e30a45f28033179a1e5c2b48086806f012401b8bf1165600bc129403780662ee43368679006e2ce42a7853f0a8616bc5a440458016000c02080450806103c20e8bf3185a017459e40458016000c00383dd0042096c02380410bee17e403580bf092a1054022814318e62fcc61683c900662ee41c1866b0ce21b0c3528dd7191610dc23080a309e2068c0af8e0717a901ae2fb85f90cbe002c00185fb00d638b401d8d0f0c7a010412185f50bf217ec5f98c2d167a2d8411781e680d70124020814300d62fcc6168b3d0676387c037406b8c7e061c08a400b8006008412d863f00162c3420a840f022a061c039400b80d6010457f804707ba002c31f8637011202fc24a883708c2028c0a1822d09e2068c57c8507020e05fc582408980d615241ee8b0b00062bec0208aff00422bbc039814300de19ec6f68d03010b14fc487820680e72bec0208aff15de08bc31e82430bee17e432f85f50bf638b401d81e715e101ae1ee8b0b0712002c0018afb00822bfc01080070806107457780370cf637b46eb8d03163214fc0d5405b95f614a458440478042011c1ef8021000601042ec85d50aba013e48786aa808f098c19840218006011a003c021162e000c1f08039008230dc5fe8bb90cd61b0c05b83df18fa001c0278e8d193a041460d82610386039c05f8089045e2d1a027c3df18fa0f846368385192a10ac1e640218bb217542ee85f50bb600842188435089205b401d804e80432c5c001802100b6010461b8bfd07c631f405b803303f219ac3618d031a1e322202dc021162e001c001804107ba30dc5fe8039016e07e4335866d1b3a371c33c84eb183609845fe8041186e016c06180bf17be2d1c0378147176d016e5a881688043000c29f80070082179c035400b8bb217542ee85f50bb610c421a8445161a05b401d8484800f2c5c00580070006010410d812d008230dc6318033092218fc31b85f50bf218f42fd837f17be05941ae812b00b609ec0a1861d13c5002e0018bfc800f000c5fe8b17004231f4019800b004214fc02085d90baa021461b8c630ac615ec05b8249000e098c0fc8073018619ac64a86c30222340c644408580420f8a039c173010900860058003004100fe04d8a808043010458b8c3717fa318c64880b700660f7406f81f90ce219cc35286bd007e214410a802104022b745ef81c300e500fe5fe8033008230dc05b81f90ce61af433886a50cda19e42278bfd0066010461b8c630c7e18dc31e805304f6027405d837f007e2f7a04ecbfd008230dc2fb85f90c7a090c5a3822f006e046442b408588560792040c041016e012405d805316a5002e00585ab000601ce0208b17186e2ff46318c95193a02dc019824902e610bc0f2405d837a00da024c041016e02bc597404780820852005c43500060104005803918da2c5c61b8bfd016e011c06181c309fe118420181f90cda19e43548037168e104c6448387075201241ef815518f90126020863f0c6e18f4648847b04f6054c282812706f5011e0208c37162e000c05b800b00722f7c0fc86730d7a08540208c3718c61774343822d0656088a010c0b70bee) (ReplayFast.packedGroup 6 0xec50340bf8076286a05ec03b145102ee01d8942817300ec42a40b78076233205ac03b146902ce01d89d4816300ec52840af80762902055c03b0fc902a601d8804814300ec40a409f807622f204ec03b1159026e01d88a2812b00ec46d4093807624ca048c03b12a1023e01d887e811b00ec426408b807625ca044c03b1331021e01d883e810b00ec4e5408180762482039c03b134501c601d883a80df00ec3f0406b80761f5a034c03b0f7900fe01d87fa803300ec3e840079ba60e7c003400d80760a4c01f800500d6044c00c8515055a00ec1498113000a01ac142829101b6038c034819d00de0784006406f8e8a3c34320858502b9006601d8005050a0a4c035803f022601bc06d80e300d20c540ef801880df00ec550828510de072c18a81df05820a744af406b853601fa031ca2b000501862348002805b07640764019833a0c54097800d0fea0064016405d8552028202dc0db0a06000a029cbaf000501462c086590065013e32d81a50499003e00789ef08ae0132007c04d001e27a40288569009d014602683cb009f224c0c6400f809a0014458800f0fb6013c4fb81f5124e0a7472881d31315003e00288b1001e013e027818c801f01340fa89271e5e003a027c9ed009a115c7c489ee809b00ec4f840018002188a025c00101e901260008632808f000475c404580020c72021c001040901060008902807b00043444039800224e201ac0011d0d00ce0008642802f0d4407580428023004424e8e7d0bc618a418d80118ece005c19180030d66040406d80110b0a162401d803311d212c41614033920e20344de89c08023113c1db87670d6603fc008808d07ca134c24f848708c60c8c00182550965004626983b70302082424f848708c6113c3b380170646004412a84510076000c1e78245059214342e984b50116193418f8050802f113c01d8323111600441e7849f0d6603fc00b8f5b06ed004626983b700220c0c24f8f6b0f621acc07783b1002e114c59081fb1b2a08ec33b8210802300440e385851542071c00886b301b6162401980350c720b4c0e582ce806b00144744033800a0b0c474402f8996000a016cec903ad003e0e889d68007003c74989e5000a23740168065000500b601689528007000c007402d98aa003a012cd550061007e0e5886c80270874223847f0f01003e01d8a8e8017033405c400781c60b040e28f0d003e03e2001c457151900062ee80130656000422c8003086a001c02085d50c6e1554341817d06fe0bd4005800f1609004e001800108b2010431b863d029e1712003c00108ba010431b863d0026001c0b585c4800f001c02080010006177431b863d118205fc0bc8b0506fe002c0fd8cd70b89004e0008459000618fc2ed8280800f001c007c00108b2000c21a84d90082177431b855509ce0164341809109560dfc0058bcb1742003c09f8c5d16b204ac070400f8bf217d42fd8053011e00ec36989ae801717d40a44007800211740018435008217542ee86370c7a07fc2e28007014605f411a400784ca02f2001c02f001600042db80410c6e18f422e800307c217140038c3318d62f0433586731b3a1af40078b87025604b45b18a0317b5003e0208c330d2e317c373812317b5001e1f083df0b6e0494095812d001e001c77286710ce61b5407e801316fe055c5d440139dca19cc35e866b009608a45b78b6b0dce004c5bc40078c7e18dc31e8c7d18da2e2c003827a801f01046138c2916e62d4c003c42b0079000e000800708b217d40078451005e002c02083e3060600ec01283ff111630cc63c8c9518be321405b8249084a34140018c1701fa1aaa012c0010bb6175422885d90bba09a40b6400f800e054400380010896117400580410c6e18f42e28697001e00b45c28c8f17b231dc0128e38805b001c1f1800108a218fc2fb85f90cbe11642fa85fb021204c47168f8d02b10096114866a800f00bc005800100820f74003802d004a2df46358c2702e202dc0fb80cf1749009622884590bee17d42fc80251922021c08483a306a6297a012c0410c7a18dc2e282650bb6112c228845908ba18fc007841902be12fc1fc8025186630c45e18b99185a13cc113402588a218fc2ed84bf07f200d4020863d0c6e17145e0866b0ce6367436a80fd004a2e146478c831762109c3e9817505a61b1c60a40258bf21164228863f0bee17d42fd8087011e04241d18523060600ec012895104ee3b1a016c3dd0002114422c85f70bea17e40168c5300723172016c0070002010431e86370b8a0f74017800b005a2df461380b7168a0c0c3638c0c805b000400583dd006605cc2288459009a01042fb85f50bf200d40168c91186e021c08480b704920e8c0fc8a550cd613740c8402d8002114422c80410bee17d42fc802d186200e60438109074600de01d8a5e805b002c01a800107ba00cc0b985db08a211642db863f0bee17e42fd80b704922f0437a81e50ce608b421386d501fa04f464d8bf3097a14a401640338bf2116422885b7008217dc2fa8c33191e31ac62f8249010e00d4112803b00e2027c16a895e800f0004020863d0c6e17141ee845d005e002c2db8697000e30cc6358c5f178219cc35e86e702422f6a003c0010b6e002c017845d08b2010431e86370b8a001c0198121179500ce00085b7001600bc22e84590082))) (q (q (ReplayFast.packedGroup 6 0x93c2c38051000622ac08e402b8b22011401583330aee066c32783e500b100ae020808703b600aa031c0770082004c027808d01660324002809f1c0a0714106859100fe00ae2c385911aa614f43a2802b073e155c7aa806280ff1e54077407780ee003a03dcc35041901de1068c35009d004e106804f002601dc28680f880ef22e4027c03301b5011e01980db008e083402085911e26003a023c1490066011c05f80930c0e192c2c8820c808f013c02380450305013e0238033010a03240328080808f011c019800500fe013c04d4033800a032c0078f3b00ee011401980cc80ef01dc01b8b3f007d018e26c806280ef003c06c80a300ee01140198005010611440458583073e0e8c0778ebf0a7a0624438820d01ca144403d408b9e760222041c07701060114019808b08b20ad2045c07701060e7c0e2874701de0e8c0e580b908aa023a041c0dd09e200d41cf807d038a072c3a380ee80fb3814066407780fa00dc22c839f01ba001404180cb00ee00fa041c00511be02a40478a731e3203bc0e2874680fb002c06680051e76032a019c62f0066006c31c84ee80f7034404180630d0901de07180f48093381402482c280cf0184076849f090e0eb400140518bda04240b74001800200fa001c11d15c2000a025c04b00160a3406d404b841a004c03d882901dd004e1068f890311002e002807500ce2abc02880ef00ea004c02580cb00ce01dc74d800a80ef000401f800f039a136411c811a8097039c0254013841a01d402880ef08a2004a03ac0db00a203bc414820c80a308347b680f280770aec03a80c6805f18bc028802f1b7a00ec30381c880e30064048807108a202ea038c07100ee346203cc0d7041901be00c806500dd01d605e80e30155016626c8120809f274c106404980d6038c03940458c8201140668101009e01640248333001d01660028641008a135c05b80891e7602ca024c64d0b920122027c4d101c20402024cd3d041901163178001002a01241068033008a0ac4195832d0082299c026c04d1bca036a00dc00100360052021c09b066a027a01ec0430a0d006e01e801a801301fc0c48009034d008e0e580ca80371344000804f0046162c00d85f100060474570801d1a96387200dc4d10656356c00d8d4b02b2065420f404f809e025c020800101de06cc02781cb00b202f444182c280b300043da404f81de13d41064047800a027a021c1e90d21010600080dc807b000418c4039874621b2019c0010081008e00080230bda17bc2f08038804700d40808033023a17c419580011ac60cb42f1803d04f2008a019c035008618bc08080330002011c0018f510a02056413a8eff1ad2045c13e8376808f00d402180010be204446ad825907f5010e3178049007a040400080a7022a000c04585f1087210f4195897d1ab60cb40218022806b000400a401397c20fac05a4001800218bc023804f01de004c106850d024a00d2022c0db001e274c06740358af238cc0584023831203a46c640138002134470e800109a201e403a8013022a044c0c5401380c6000c088826e8003008c0008045002601f432e4001809e03bc106850d004604040008067065617c408e83e50af90006011800114ce0f3c01a832d00b223c404540598046087410683e515623d2c775818900b2178c2f6855c806b08340118101065617c408e805907ca3bac0c440018046040432e803500020cac11f85f102b204740dc80028003008c080862f043e08fc194815902b6084c0bb80010116047427681110212030a000c20d07ca3bac0c4860f00022b841fd8063018703dc0dd402381aa013c077820d00460a340338edb1d36032c5f083eb01fe02ca011c0db0b6e008c06180448047013c077820d0b2203c401180ae81e308347b780b480b3040410e811d00062ac47a5843b09760162051c005019501f626b807d03261e0410e83270386028c08c808a81ab011400980c38f02067432e404f93ee013c078820d0342062407485110169013e078804f0c5e040406183930cba044c08a850102b201d40c5404f8c5e049c08080c30726013c21d811d0be20444084832b03aa09bc1b9837100f207ba027c0c3009e040410e832701460a5c34181930be217bc15c82b704ea08f408e868f01a9049e51b820d03420e7c7aa80b4818704040458063000617b41cc858704de07540c3853a81170404090400b8186002c0454125833e1e02091ce53019902c62c880b0800712fc00141218982000a08ec4c30005046e262800282330fcc001411787ea000a08ac4e30005044e2728002822311bc001410988e2000a080c4cd000503b6264800281cf131c00140d988ae00da06bcf6d0311031e6de80b6812f001405b406785120014228820d00ce03bc286825d08b20a3404b820d065a15e42be858d04ae117407380d7000603641f580ed06c5025e063820d00ce03bc286821f021205fc04b81008213097420c40f181e2019a083c4d90dd20952082c021039a00fa080c0031c6602d207fc00b017503f60e582c3058a21b207ccf4901dd03d60c2828e81e727dc0c4403b807629da077c03b154103b601d82ca80af00ec02b40eb807607ca06cc03b01b103a601d811281cb00ec34d40e180763c4206fc03b0efd036e01d8aac819f00ec4af40cd807626ba065c03b11d1032601d89968187) (ReplayFast.packedGroup 5 0xc1a8400f80060a62006c6290001002e00186b080130c6c00040078006275c52e894500ca233a001ce930003002400080ad0006003c00480070002002c03081fc800f002c00680190002018407680b501ba004c054806d000e1022009c0010026015c01f839f00b63c2200cc00b001a0004076806100a6047464087148017002c22c80e10002002408784590209002e06e807b01b50026002800b0012006c07780dd019a032c0118e048013009400c83370672002c077802d001a037c05a80dd007e002400280cb03960a8c00f8357057a0e9422c826b0ba20a8407083e709650066010800b8146002c00c802a8017000c00580050196000426a802503060332016c001001a019a00cc003001600b2004c02500120062016c02506660332015c0030016009401f80cd055e0d8a012c003001d00260028003065a03bc00480a100d20ccc02a806f00d63aec018400981de002414a80da80130ccc001832d0086027475d800880430374001800f007e03bc0008d750042001424d80fd0195006602680038002000c00c84cf00c2126c2438d0f023900660008003099e196c18a849b035204a40ec803c800f0f9408e4003841a000c00380db00020f3c2c8864909b20384029401380ae1032001c2b3000500360088000800f000400880030526001c17e8d8e800f0004003800d000a0e9c1498013020e0f3c077801911be02bc72480a880331964326832d14a60dfa009c3a7000a00340778007016a032c0e581231b9e0062006c001147e000a003c28d01b9000e0038003046e0002003c189041a14cc07740038002127c003800d01d200040c486050006019a003c1890002031400380ee801b000418a849b005a04a2003c10d01b5000e07086488003028c012820d0006004c00080d3006e038c16081c50095000e06e8025005607140e580ef001a004c01b820d000600fc03c88590e8a034c2c28315000e02d2015c037001a3c6401f4025819a003414f80371e3a00fa006c003004a10a4133800d0b7e004a012c025038a004c00183150436099c00685be804b00d403e401380260c5400140138056004c01280a3038a0122015c0db0006004c146802b01de009405181c506822aec038802f007600e401b402b8006036c0098c67086e0a4c2bf821904c616d475f82a507c20172012c003074e036a009c0db1b42000e01980db001e08342c880050196000c01980751e2603ac0f84003800a083403180770082004c0228003016e060c04440038056000c077804f0b22011c76b85bb038a0092015c06300ee01040228095030601ca001c04f00c601dc0208013008a00ac05b80890172)) (q (ReplayFast.packedGroup 3 0xc002800b19360f742198e810382009c00e841b0216047a005c00b005a007c2d58dc5004a007c00b400b804a00342f2803080070094010800b0026008c00a8002801700d400685e506560094019801f005a001401b802f0016030459d801707b600a410b4037804a00cc002821b041e1b7c0028033036e07ac0da82188067007c0168025001a00842f08d5d1b1600ca01ac01f005a16aa019c3c70066152a001c0030f8100ce0018712802f000c00b40318006084a017c00300bd00066e68000805b1adc000402b8006105a012c9b50001008e00184e8804318ac000401f8f12000200dc4a9000100666a280008027) (ReplayFast.packedGroup 2 0x12006c0038475003218ec0128001000600b40028b29026e04e4081800b083a0564716400b805a00040818099014a001c23a80250006007c00281371d02152c3468781001d001e0128001000600b400280070022040c5944003804a0084016800301f6004401581c080070094016801f0042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25905 : (runProg 6 (evenMask 217) (s25905,get4 s25905 0) p25905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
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
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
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
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h76 h77 h84 h85 h94 h100 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u21 := (R u85 Z1023 85)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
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
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s25905 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5036,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z950 84),Z5633,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6400,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z295 u69 69),Z5298,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1215 84),(R Z5784 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6652,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3382⟩,⟨⟨(R u76 Z482 76),Z5403,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1427,(R (R Z5990 u28 28) u68 68),Z1427,Z1427⟩,⟨Z2490,Z7615,Z2490,Z2490⟩,Z4111⟩,⟨⟨(R Z754 u77 77),Z5501,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R Z1658 u94 94),Z6208,(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u126 Z2812 126),(R (R Z4614 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5204 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1060 85),Z5711,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1975,(R Z6494 u28 28),Z1975,Z1975⟩,Z3116⟩,⟨⟨(R u71 Z328 71),Z5324,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1244 57),(R (R Z5805 u43 43) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u76 Z2284 76),(R Z6713 u68 68),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3470⟩,⟨⟨(R u76 Z578 76),Z5429,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),Z6036,(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157)⟩,⟨Z2560,(R Z7796 u116 116),Z2560,Z2560⟩,Z4307⟩,⟨⟨Z798,Z5548,Z798,Z798⟩,⟨Z1720,(R Z6258 u77 77),Z1720,Z1720⟩,(R u63 Z2842 63),Z4723⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5237,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z5736,Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R Z6542 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z368 71),(R (R Z5364 u43 43) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5829,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2345 u77 77),Z6895,(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3633⟩,⟨⟨Z625,Z5461,Z625,Z625⟩,⟨Z1580,Z6086,Z1580,Z1580⟩,Z2617,(R Z4455 u117 117)⟩,⟨⟨(R u85 (R u65 Z854 65) 85),Z5575,(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1755,Z6300,Z1755,Z1755⟩,(R u104 Z2912 104),Z4953⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z5274,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u71 Z1172 71),Z5762,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2080 104),Z6592,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3318⟩,⟨⟨Z457,(R (R Z5384 u43 43) u107 107),Z457,Z457⟩,⟨Z1373,Z5854,Z1373,Z1373⟩,⟨(R u63 Z2415 63),Z7142,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3823⟩,⟨⟨(R u7 Z707 7),Z5481,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6146,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2662 u116 116),Z4567⟩,⟨⟨(R u84 Z906 84),Z5614,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6348,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R u121 Z2955 121),Z4989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5043 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z997 84),Z5638,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6414,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z304 7),(R Z5303 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1221 84),(R (R Z5791 u43 43) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2185,(R Z6666 u116 116),Z2185,Z2185⟩,Z3388⟩,⟨⟨Z486,Z5409,Z486,Z486⟩,⟨(R u84 Z1431 84),(R Z5998 u68 68),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2507,Z7731,Z2507,Z2507⟩,(R Z4239 u117 117)⟩,⟨⟨(R Z779 u12 12),Z5511,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1672 1),Z6224,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2818 126),Z4630⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5209,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u85 (R Z1074 u69 69) 85) u117 117),Z5715,(R (R u85 (R Z1074 u69 69) 85) u117 117),(R (R u85 (R Z1074 u69 69) 85) u117 117)⟩,⟨(R u7 Z1993 7),Z6506,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3121 u116 116)⟩,⟨⟨(R u71 Z332 71),Z5334,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1265 121),(R (R (R Z5811 u43 43) u107 107) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6853 u68 68),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3489⟩,⟨⟨(R u76 Z585 76),Z5435,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u85 Z1484 85),Z6044,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2576,(R Z7852 u116 116),Z2576,Z2576⟩,Z4347⟩,⟨⟨(R u76 Z803 76),(R (R Z5554 u43 43) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1734 u36 36),(R Z6266 u77 77),(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2858,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5243 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),Z5741,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6558 u28 28),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u1 Z389 1),(R Z5369 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1336 u94 94),Z5835,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u126 Z2380 126),Z6900,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3647⟩,⟨⟨Z657,Z5467,Z657,Z657⟩,⟨Z1585,Z6098,Z1585,Z1585⟩,Z2626,Z4523⟩,⟨⟨Z873,(R Z5582 u117 117),Z873,Z873⟩,⟨Z1763,(R Z6312 u28 28),Z1763,Z1763⟩,(R u57 Z2940 57),Z4960⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5279 u43 43) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1184,Z5769,Z1184,Z1184⟩,⟨(R u121 Z2115 121),Z6602,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3326⟩,⟨⟨(R Z462 u12 12),(R (R Z5388 u43 43) u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1387,(R Z5864 u117 117),Z1387,Z1387⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7367 u77 77),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3868⟩,⟨⟨(R u7 Z716 7),Z5486,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1637,(R Z6172 u77 77),Z1637,Z1637⟩,Z2667,Z4583⟩,⟨⟨Z910,(R (R Z5619 u43 43) u107 107),Z910,Z910⟩,⟨Z1876,(R Z6364 u28 28),Z1876,Z1876⟩,(R u121 Z2959 121),Z5015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5049,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R Z5643 u117 117),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u104 Z1952 104),Z6424,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u7 Z315 7),Z5310,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1225 84),(R (R Z5796 u43 43) u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2242,(R Z6694 u116 116),Z2242,Z2242⟩,Z3425⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5415,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u84 Z1435 84),(R Z6014 u68 68),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2518 57),(R Z7756 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4279 u43 43) u107 107)⟩,⟨⟨(R u76 Z785 76),Z5515,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1695 65),(R Z6234 u77 77),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u63 Z2827 63),(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5215,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R (R (R Z5721 u43 43) u107 107) u117 117),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6518,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z336 7),(R (R Z5343 u43 43) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1274 121),(R Z5819 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2313,Z6886,Z2313,Z2313⟩,Z3505⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z5439 u117 117),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1555,Z6060,Z1555,Z1555⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z4407 u117 117)⟩,⟨⟨(R u1 Z825 1),Z5560,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1743,(R Z6278 u77 77),Z1743,Z1743⟩,(R (R Z2875 u117 117) u127 127),Z4942⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5264 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),Z5750,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z6568 u28 28),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u65 Z415 65),Z5375,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1340 u94 94),Z5841,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2390 126),(R Z6926 u77 77),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3663⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5471,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1601 u127 127),Z6120,(R Z1601 u127 127),(R Z1601 u127 127)⟩,Z2652,Z4543⟩,⟨⟨(R u84 Z892 84),Z5602,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1790 u36 36) u43 43),Z6322,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,(R u57 Z2947 57),Z4964⟩⟩,⟨⟨⟨Z269,Z5285,Z269,Z269⟩,⟨Z1202,Z5774,Z1202,Z1202⟩,⟨(R u121 Z2128 121),Z6628,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3355⟩,⟨⟨Z472,(R Z5393 u117 117),Z472,Z472⟩,⟨Z1391,(R Z5958 u68 68),Z1391,Z1391⟩,⟨Z2454,Z7538,Z2454,Z2454⟩,Z4071⟩,⟨⟨(R u7 Z723 7),Z5491,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1641,Z6184,Z1641,Z1641⟩,(R (R Z2689 u20 20) u36 36),(R (R Z4595 u43 43) u107 107)⟩,⟨⟨(R Z938 u20 20),(R (R Z5623 u43 43) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1894,Z6374,Z1894,Z1894⟩,(R u121 Z2963 121),(R (R Z5022 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5198,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R Z5648 u117 117),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨(R u104 Z1961 104),Z6440,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z320 71),Z5320,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1232,(R (R Z5800 u43 43) u107 107),Z1232,Z1232⟩,⟨Z2280,Z6706,Z2280,Z2280⟩,Z3443⟩,⟨⟨(R Z545 u107 107),Z5424,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u76 Z1439 76),(R Z6026 u68 68),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2542 121),Z7778,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4299 u117 117)⟩,⟨⟨(R u76 Z791 76),Z5540,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1703 65),(R Z6250 u77 77),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u63 Z2836 63),Z4683⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5219,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1103 85),Z5730,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u71 Z2016 71),Z6532,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z342 7),(R Z5348 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),(R Z5824 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6891 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3547⟩,⟨⟨Z606,Z5457,Z606,Z606⟩,⟨(R u63 Z1563 63),Z6074,(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R Z2610 u116 116),(R (R Z4435 u43 43) u107 107)⟩,⟨⟨(R u65 Z845 65),Z5567,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1750 100),(R (R Z6288 u77 77) u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2885,(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5270,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5756 u43 43) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6576,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z436 u77 77),Z5379,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5847 u117 117),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2401,(R Z6992 u28 28),Z2401,Z2401⟩,Z3794⟩,⟨⟨(R (R Z702 u77 77) u94 94),(R (R Z5476 u43 43) u107 107),(R (R Z702 u77 77) u94 94),(R (R Z702 u77 77) u94 94)⟩,⟨(R Z1605 u127 127),Z6134,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2658,(R (R Z4555 u43 43) u107 107)⟩,⟨⟨(R u84 Z902 84),Z5610,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1797 100),Z6334,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u121 Z2951 121),Z4981⟩⟩,⟨⟨⟨Z290,Z5292,Z290,Z290⟩,⟨(R Z1207 u20 20),(R Z5779 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2145,Z6642,Z2145,Z2145⟩,Z3373⟩,⟨⟨(R u76 Z478 76),Z5398,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 Z1422 84),(R Z5970 u68 68),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z7601,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z4091⟩,⟨⟨(R u71 Z740 71),Z5496,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1653 u94 94),Z6198,(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R (R (R Z4606 u43 43) u107 107) u117 117)⟩,⟨⟨Z943,(R Z5628 u117 117),Z943,Z943⟩,⟨(R Z1919 u69 69),Z6390,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5026 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5039,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z952 84),(R Z5634 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1924,Z6406,Z1924,Z1924⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z296 u69 69),(R Z5299 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1217,Z5786,Z1217,Z1217⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6658,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3384⟩,⟨⟨Z483,(R Z5404 u117 117),Z483,Z483⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5992 u28 28) u68 68),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u104 Z2495 104),(R Z7630 u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z4114⟩,⟨⟨Z758,(R Z5503 u117 117),Z758,Z758⟩,⟨Z1659,Z6212,Z1659,Z1659⟩,(R u126 Z2813 126),(R (R Z4615 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5205,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R Z1070 u69 69) 85),Z5712,(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨Z1977,Z6498,Z1977,Z1977⟩,(R Z3118 u116 116)⟩,⟨⟨(R u71 Z329 71),Z5325,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1245 57),(R (R (R Z5807 u43 43) u107 107) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u100 Z2285 100),(R (R Z6721 u28 28) u68 68),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3471⟩,⟨⟨(R u76 Z579 76),Z5432,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6038 u77 77),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2563,(R Z7830 u116 116),Z2563,Z2563⟩,(R (R Z4334 u43 43) u107 107)⟩,⟨⟨Z799,Z5549,Z799,Z799⟩,⟨Z1729,(R Z6260 u77 77),Z1729,Z1729⟩,(R u63 Z2843 63),Z4927⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5239,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1128 u94 94),Z5738,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2023 71),(R Z6544 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5366,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5830,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2346 u77 77),Z6897,(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3642⟩,⟨⟨Z652,Z5462,Z652,Z652⟩,⟨Z1581,Z6090,Z1581,Z1581⟩,Z2619,Z4459⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R Z5577 u117 117),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1756,Z6306,Z1756,Z1756⟩,(R u104 Z2914 104),Z4956⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z5275,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u71 Z1174 71),(R Z5764 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R Z6594 u116 116),Z2083,Z2083⟩,Z3319⟩,⟨⟨Z459,(R (R Z5385 u43 43) u107 107),Z459,Z459⟩,⟨Z1375,Z5855,Z1375,Z1375⟩,⟨Z2429,(R Z7248 u28 28),Z2429,Z2429⟩,Z3824⟩,⟨⟨(R u7 Z710 7),Z5483,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6158,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2663 u116 116),Z4578⟩,⟨⟨Z907,Z5615,Z907,Z907⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),Z6352,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,(R u121 Z2956 121),(R (R Z5003 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5044,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z998 84),(R Z5639 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6416,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z305 7),Z5305,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1222,(R (R (R Z5792 u43 43) u107 107) u117 117),Z1222,Z1222⟩,⟨Z2186,Z6670,Z2186,Z2186⟩,Z3390⟩,⟨⟨Z491,Z5410,Z491,Z491⟩,⟨(R u76 Z1432 76),(R Z6002 u68 68),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u57 Z2509 57),(R Z7734 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4246⟩,⟨⟨(R Z780 u12 12),(R (R Z5512 u43 43) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1689 65),(R Z6226 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2821 u117 117),Z4639⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5212,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R u85 (R Z1075 u69 69) 85) u117 117),(R (R Z5717 u43 43) u107 107),(R (R u85 (R Z1075 u69 69) 85) u117 117),(R (R u85 (R Z1075 u69 69) 85) u117 117)⟩,⟨(R u7 Z1995 7),Z6508,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3123 u116 116)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5336 u117 117),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u121 Z1268 121),(R (R (R Z5812 u43 43) u107 107) u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2295,(R Z6855 u68 68),Z2295,Z2295⟩,Z3498⟩,⟨⟨(R u76 Z588 76),Z5436,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1496 u77 77) u94 94),Z6046,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4362⟩,⟨⟨Z808,(R (R (R Z5555 u43 43) u107 107) u117 117),Z808,Z808⟩,⟨(R Z1738 u36 36),(R Z6268 u77 77),(R Z1738 u36 36),(R Z1738 u36 36)⟩,(R (R Z2872 u117 117) u127 127),Z4934⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5244,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),Z5744,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6560 u28 28),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u1 Z392 1),Z5370,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1337 u94 94),Z5838,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u126 Z2382 126),(R (R Z6922 u28 28) u77 77),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3649⟩,⟨⟨Z663,Z5468,Z663,Z663⟩,⟨Z1590,Z6100,Z1590,Z1590⟩,Z2631,Z4527⟩,⟨⟨Z882,Z5584,Z882,Z882⟩,⟨Z1765,Z6314,Z1765,Z1765⟩,(R u57 Z2941 57),Z4961⟩⟩,⟨⟨⟨Z247,(R (R Z5280 u43 43) u107 107),Z247,Z247⟩,⟨Z1196,(R Z5770 u117 117),Z1196,Z1196⟩,⟨(R u121 Z2117 121),Z6618,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3351⟩,⟨⟨(R u76 Z467 76),Z5390,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1388,Z5866,Z1388,Z1388⟩,⟨(R Z2451 u127 127),Z7408,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z4055⟩,⟨⟨(R u7 Z719 7),Z5488,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1638,Z6174,Z1638,Z1638⟩,Z2668,(R (R Z4590 u43 43) u107 107)⟩,⟨⟨Z915,(R (R Z5620 u43 43) u107 107),Z915,Z915⟩,⟨Z1879,Z6366,Z1879,Z1879⟩,(R u121 Z2960 121),Z5016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5052 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5644,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z1954 104),Z6428,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3071⟩,⟨⟨(R u7 Z316 7),Z5314,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1226 84),(R (R Z5797 u43 43) u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2254,Z6698,Z2254,Z2254⟩,Z3427⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z5421,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u76 Z1436 76),(R Z6018 u68 68),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u57 Z2524 57),(R Z7763 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4286⟩,⟨⟨Z787,Z5516,Z787,Z787⟩,⟨(R u65 Z1698 65),(R Z6236 u77 77),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2828,Z4663⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5216,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R (R Z5722 u43 43) u107 107),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6522,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z337 7),Z5345,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),Z5820,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6887,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3506⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z5441,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u63 Z1557 63),(R Z6062 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2605,Z4411⟩,⟨⟨(R u1 Z827 1),Z5561,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1744,(R Z6282 u77 77),Z1744,Z1744⟩,(R Z2876 u127 127),(R (R Z4943 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5265,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R (R Z5753 u43 43) u107 107),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6570,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u65 Z422 65),Z5376,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,(R Z5843 u117 117),Z1341,Z1341⟩,⟨(R u126 Z2391 126),(R Z6929 u77 77),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3668⟩,⟨⟨Z689,(R (R Z5473 u43 43) u107 107),Z689,Z689⟩,⟨(R Z1602 u127 127),Z6126,(R Z1602 u127 127),(R Z1602 u127 127)⟩,Z2655,Z4546⟩,⟨⟨(R u84 Z894 84),Z5603,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1791 u43 43),Z6324,(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z4966⟩⟩,⟨⟨⟨Z270,(R Z5288 u117 117),Z270,Z270⟩,⟨(R Z1203 u20 20),(R Z5775 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2131 u107 107),Z6630,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3357⟩,⟨⟨Z473,Z5394,Z473,Z473⟩,⟨Z1392,(R Z5962 u68 68),Z1392,Z1392⟩,⟨Z2461,(R Z7588 u28 28),Z2461,Z2461⟩,Z4079⟩,⟨⟨(R u7 Z725 7),Z5492,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1642,Z6190,Z1642,Z1642⟩,(R (R Z2690 u20 20) u36 36),(R (R Z4598 u43 43) u107 107)⟩,⟨⟨(R Z940 u20 20),Z5625,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1899,Z6378,Z1899,Z1899⟩,(R u121 Z2964 121),(R (R Z5023 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5199 u43 43) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),Z5650,(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨(R u104 Z1962 104),(R Z6442 u116 116),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z321 71),Z5321,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,(R (R Z5802 u43 43) u107 107),Z1235,Z1235⟩,⟨(R u76 Z2281 76),Z6708,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3445⟩,⟨⟨(R u76 Z573 76),Z5425,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z6028 u68 68),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u121 Z2547 121),(R Z7780 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4302⟩,⟨⟨(R u76 Z795 76),(R (R Z5542 u43 43) u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1704 65),(R Z6252 u77 77),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2837,Z4687⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5220,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1105 85),Z5732,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u71 Z2018 71),(R Z6534 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z362 71),Z5349,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1288,Z5825,Z1288,Z1288⟩,⟨Z2326,Z6892,Z2326,Z2326⟩,Z3548⟩,⟨⟨Z609,Z5458,Z609,Z609⟩,⟨Z1564,Z6076,Z1564,Z1564⟩,Z2611,Z4437⟩,⟨⟨(R u65 Z847 65),(R Z5568 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1752 100),(R Z6292 u77 77),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z4949⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5271,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R (R (R Z5757 u43 43) u107 107) u117 117),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6580,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R u126 Z3306 126)⟩,⟨⟨Z440,Z5380,Z440,Z440⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5848 u117 117),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u63 Z2404 63),(R Z7000 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3795⟩,⟨⟨(R (R Z703 u77 77) u94 94),(R (R (R Z5477 u43 43) u107 107) u117 117),(R (R Z703 u77 77) u94 94),(R (R Z703 u77 77) u94 94)⟩,⟨Z1606,Z6136,Z1606,Z1606⟩,Z2659,Z4559⟩,⟨⟨(R u84 Z903 84),Z5611,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1817 u107 107),Z6338,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u121 Z2952 121),(R (R Z4982 u43 43) u107 107)⟩⟩,⟨⟨⟨Z291,(R Z5294 u117 117),Z291,Z291⟩,⟨(R u84 Z1209 84),Z5780,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2151,Z6644,Z2151,Z2151⟩,Z3375⟩,⟨⟨(R u76 Z479 76),(R Z5399 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u76 Z1423 76),(R Z5974 u68 68),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z7602,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z4095⟩,⟨⟨(R u71 Z748 71),Z5497,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1654 u94 94),Z6200,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),(R (R (R Z4607 u43 43) u107 107) u117 117)⟩,⟨⟨(R u84 Z945 84),Z5629,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6392,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z5027 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5040,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,Z5635,Z958,Z958⟩,⟨Z1931,Z6408,Z1931,Z1931⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R Z297 u69 69),Z5300,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z1219 84),(R (R Z5789 u43 43) u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2164,Z6662,Z2164,Z2164⟩,Z3385⟩,⟨⟨Z484,Z5405,Z484,Z484⟩,⟨(R u84 Z1429 84),(R Z5994 u68 68),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u104 Z2500 104),Z7631,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z4115⟩,⟨⟨Z774,(R Z5504 u117 117),Z774,Z774⟩,⟨(R u1 Z1663 1),Z6218,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2815 126),Z4623⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5206,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u85 (R Z1072 u69 69) 85) u117 117),(R Z5713 u117 117),(R (R u85 (R Z1072 u69 69) 85) u117 117),(R (R u85 (R Z1072 u69 69) 85) u117 117)⟩,⟨(R u7 Z1990 7),Z6500,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3119 u116 116)⟩,⟨⟨(R u71 Z330 71),Z5329,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),(R (R Z5808 u43 43) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6803 u68 68),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3472⟩,⟨⟨(R u76 Z582 76),Z5433,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),(R Z6040 u77 77),(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157)⟩,⟨Z2564,Z7831,Z2564,Z2564⟩,Z4343⟩,⟨⟨Z800,(R (R Z5552 u43 43) u107 107),Z800,Z800⟩,⟨Z1731,(R Z6262 u77 77),Z1731,Z1731⟩,Z2848,(R (R Z4928 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5240,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1129,(R Z5739 u117 117),Z1129,Z1129⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z6546 u28 28),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,(R u63 Z3229 63)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5367,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1322,(R Z5832 u117 117),Z1322,Z1322⟩,⟨(R Z2347 u77 77),Z6898,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3644⟩,⟨⟨Z653,(R (R Z5464 u43 43) u107 107),Z653,Z653⟩,⟨Z1582,Z6092,Z1582,Z1582⟩,Z2620,Z4462⟩,⟨⟨Z864,Z5579,Z864,Z864⟩,⟨Z1757,Z6308,Z1757,Z1757⟩,(R Z2926 u116 116),(R (R Z4957 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5277 u43 43) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),Z5766,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),(R Z6596 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3322⟩,⟨⟨Z460,(R (R (R Z5386 u43 43) u107 107) u117 117),Z460,Z460⟩,⟨Z1381,(R Z5858 u117 117),Z1381,Z1381⟩,⟨Z2431,(R Z7254 u28 28),Z2431,Z2431⟩,Z3854⟩,⟨⟨(R u7 Z713 7),(R Z5484 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6162 u116 116),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R Z2664 u116 116),Z4579⟩,⟨⟨Z908,(R (R Z5617 u43 43) u107 107),Z908,Z908⟩,⟨Z1871,Z6358,Z1871,Z1871⟩,(R u121 Z2957 121),Z5010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5045,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1001 84),Z5640,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6418,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z306 7),(R Z5307 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1223,(R (R Z5793 u43 43) u107 107),Z1223,Z1223⟩,⟨Z2187,Z6672,Z2187,Z2187⟩,Z3413⟩,⟨⟨Z493,(R Z5412 u117 117),Z493,Z493⟩,⟨Z1433,(R Z6006 u68 68),Z1433,Z1433⟩,⟨(R u57 Z2512 57),(R Z7738 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4247⟩,⟨⟨Z782,Z5513,Z782,Z782⟩,⟨(R u65 Z1692 65),(R Z6228 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2825,Z4642⟩⟩,⟨⟨⟨Z35,(R (R Z5213 u43 43) u107 107),Z35,Z35⟩,⟨Z1076,(R (R Z5718 u43 43) u107 107),Z1076,Z1076⟩,⟨(R u7 Z1996 7),Z6510,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z334,Z5338,Z334,Z334⟩,⟨(R u121 Z1270 121),(R (R Z5814 u43 43) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2306,Z6884,Z2306,Z2306⟩,Z3501⟩,⟨⟨(R u76 Z591 76),Z5437,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1553,Z6052,Z1553,Z1553⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z4386 u43 43) u107 107)⟩,⟨⟨Z811,(R (R Z5556 u43 43) u107 107),Z811,Z811⟩,⟨(R u100 Z1740 100),(R Z6270 u77 77),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R (R Z2873 u117 117) u127 127),Z4935⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5245,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),Z5745,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2064 104),(R (R Z6562 u28 28) u116 116),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u1 Z396 1),Z5371,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1338,(R Z5839 u117 117),Z1338,Z1338⟩,⟨(R u126 Z2384 126),(R Z6923 u77 77),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3651⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5469 u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1591,(R Z6108 u77 77),Z1591,Z1591⟩,Z2632,Z4531⟩,⟨⟨(R Z885 u20 20),(R (R Z5599 u43 43) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1787 u36 36) u43 43),Z6316,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,(R u57 Z2945 57),(R Z4962 u117 117)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5281 u43 43) u107 107) u117 117),Z267,Z267⟩,⟨Z1197,Z5771,Z1197,Z1197⟩,⟨(R u121 Z2119 121),(R Z6622 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3352⟩,⟨⟨(R u76 Z469 76),Z5391,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1389,(R Z5869 u117 117),Z1389,Z1389⟩,⟨(R (R Z2452 u107 107) u127 127),Z7519,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z4059⟩,⟨⟨(R u7 Z720 7),Z5489,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1639,Z6176,Z1639,Z1639⟩,Z2671,(R (R Z4591 u43 43) u107 107)⟩,⟨⟨Z917,(R (R (R Z5621 u43 43) u107 107) u117 117),Z917,Z917⟩,⟨Z1885,Z6368,Z1885,Z1885⟩,(R u121 Z2961 121),(R Z5017 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5054,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5645,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z1957,Z6434,Z1957,Z1957⟩,Z3079⟩,⟨⟨(R u7 Z317 7),Z5316,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1227 84),(R (R (R Z5798 u43 43) u107 107) u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u43 43),(R Z6702 u116 116),(R (R (R Z2264 u12 12) u36 36) u43 43),(R (R (R Z2264 u12 12) u36 36) u43 43)⟩,Z3428⟩,⟨⟨(R u76 Z522 76),(R (R Z5422 u43 43) u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6020 u68 68),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u121 Z2535 121),(R (R Z7766 u28 28) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4291⟩,⟨⟨Z788,(R Z5517 u117 117),Z788,Z788⟩,⟨(R u65 Z1700 65),(R Z6240 u77 77),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2829,Z4666⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5217,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),(R (R Z5723 u43 43) u107 107),(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6524,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z339 7),Z5346,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),Z5821,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6888,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3545⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z5454,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u63 Z1560 63),Z6068,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R Z2607 u116 116),Z4415⟩,⟨⟨(R u65 Z840 65),(R Z5562 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,(R Z6284 u77 77),Z1746,Z1746⟩,(R (R Z2877 u117 117) u127 127),Z4945⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5266,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5754 u43 43) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2070 104),Z6572,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u65 Z427 65),Z5377,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1352,Z5844,Z1352,Z1352⟩,⟨(R u126 Z2393 126),(R Z6931 u77 77),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3729⟩,⟨⟨(R (R Z699 u77 77) u94 94),(R (R Z5474 u43 43) u107 107),(R (R Z699 u77 77) u94 94),(R (R Z699 u77 77) u94 94)⟩,⟨(R Z1603 u127 127),(R Z6130 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2656,Z4547⟩,⟨⟨Z897,Z5606,Z897,Z897⟩,⟨(R u100 Z1792 100),Z6326,(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u121 Z2949 121),Z4972⟩⟩,⟨⟨⟨Z287,Z5289,Z287,Z287⟩,⟨(R Z1205 u20 20),Z5776,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2136,Z6632,Z2136,Z2136⟩,Z3359⟩,⟨⟨Z476,Z5395,Z476,Z476⟩,⟨Z1393,(R (R Z5966 u68 68) u77 77),Z1393,Z1393⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z7594 u28 28),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,(R (R Z4086 u43 43) u107 107)⟩,⟨⟨(R u71 Z736 71),Z5494,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1649,Z6192,Z1649,Z1649⟩,(R (R Z2691 u20 20) u36 36),(R (R Z4602 u43 43) u107 107)⟩,⟨⟨(R Z941 u20 20),Z5626,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1902,Z6380,Z1902,Z1902⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5024 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5201,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1051 85),(R (R Z5708 u43 43) u107 107),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u104 Z1963 104),Z6446,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z322 71),Z5322,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5803 u43 43) u107 107) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2282 100),(R Z6710 u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3446⟩,⟨⟨(R u76 Z575 76),Z5426,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1447,Z6030,Z1447,Z1447⟩,⟨(R u121 Z2548 121),Z7781,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4303⟩,⟨⟨(R u76 Z796 76),Z5545,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1706,(R (R Z6254 u28 28) u77 77),Z1706,Z1706⟩,(R u63 Z2839 63),(R Z4711 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5231 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 Z1108 85),(R Z5734 u117 117),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u71 Z2019 71),(R Z6536 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z363 71),Z5350,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5826,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2342,Z6893,Z2342,Z2342⟩,Z3550⟩,⟨⟨Z620,Z5459,Z620,Z620⟩,⟨(R u63 Z1566 63),Z6078,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R Z2612 u116 116),Z4439⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R Z5573 u117 117),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R u100 Z1753 100),Z6294,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z4950⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5272,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R (R Z5758 u43 43) u107 107),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6586,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R Z3315 u127 127)⟩,⟨⟨Z446,(R (R Z5382 u43 43) u107 107),Z446,Z446⟩,⟨(R (R Z1365 u28 28) u155 155),Z5850,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u63 Z2409 63),Z7006,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3799⟩,⟨⟨(R Z704 u94 94),(R (R Z5478 u43 43) u107 107),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1614,Z6138,Z1614,Z1614⟩,(R Z2660 u116 116),Z4561⟩,⟨⟨(R u84 Z904 84),Z5612,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6340,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R u121 Z2953 121),Z4984⟩⟩,⟨⟨⟨Z293,Z5295,Z293,Z293⟩,⟨Z1212,Z5781,Z1212,Z1212⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6646 u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3376⟩,⟨⟨(R u76 Z480 76),Z5400,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u84 Z1425 84),(R Z5978 u68 68),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u104 Z2485 104),(R Z7603 u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z4099⟩,⟨⟨(R u71 Z749 71),(R Z5499 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1655 u94 94),Z6202,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),(R (R Z4610 u43 43) u107 107)⟩,⟨⟨(R u84 Z947 84),Z5630,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z6394 u116 116),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,Z3018,Z5030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5042,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z969,Z5636,Z969,Z969⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6412 u28 28),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R Z298 u69 69),Z5301,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1220 84),(R (R Z5790 u43 43) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2183,Z6664,Z2183,Z2183⟩,Z3386⟩,⟨⟨Z485,Z5406,Z485,Z485⟩,⟨(R u76 Z1430 76),(R Z5996 u68 68),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2503,Z7702,Z2503,Z2503⟩,Z4227⟩,⟨⟨Z778,Z5506,Z778,Z778⟩,⟨(R u1 Z1666 1),Z6222,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2816 126),Z4627⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5208,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u85 (R Z1073 u69 69) 85) u117 117),Z5714,(R (R u85 (R Z1073 u69 69) 85) u117 117),(R (R u85 (R Z1073 u69 69) 85) u117 117)⟩,⟨(R u7 Z1992 7),Z6502,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3120⟩,⟨⟨(R u71 Z331 71),Z5333,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1253 57),(R (R Z5809 u43 43) u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u76 Z2287 76),(R (R Z6839 u28 28) u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3473⟩,⟨⟨(R u76 Z584 76),(R (R Z5434 u43 43) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),Z6042,(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157)⟩,⟨Z2570,Z7850,Z2570,Z2570⟩,Z4345⟩,⟨⟨(R u76 Z801 76),(R (R Z5553 u43 43) u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1732,(R Z6264 u77 77),Z1732,Z1732⟩,Z2857,Z4931⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5241,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),Z5740,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2059 104),(R Z6554 u28 28),(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u63 Z3231 63)⟩,⟨⟨Z387,Z5368,Z387,Z387⟩,⟨Z1328,(R Z5833 u117 117),Z1328,Z1328⟩,⟨(R u126 Z2377 126),(R Z6899 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3645⟩,⟨⟨Z654,Z5466,Z654,Z654⟩,⟨Z1584,(R Z6094 u116 116),Z1584,Z1584⟩,Z2623,Z4514⟩,⟨⟨Z869,(R Z5581 u117 117),Z869,Z869⟩,⟨Z1758,(R Z6310 u28 28),Z1758,Z1758⟩,(R u57 Z2939 57),Z4959⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5278 u43 43) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,Z5768,Z1182,Z1182⟩,⟨(R u57 Z2100 57),Z6600,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3323⟩,⟨⟨(R Z461 u12 12),(R (R Z5387 u43 43) u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1385,Z5860,Z1385,Z1385⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7299 u77 77),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3866⟩,⟨⟨(R u7 Z714 7),Z5485,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6164 u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2665,Z4582⟩,⟨⟨Z909,(R (R Z5618 u43 43) u107 107),Z909,Z909⟩,⟨Z1873,Z6360,Z1873,Z1873⟩,(R u121 Z2958 121),(R (R Z5012 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5047 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1007 84),Z5641,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 Z1951 104),Z6422,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z314 7),(R Z5308 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1224,(R (R Z5794 u43 43) u107 107),Z1224,Z1224⟩,⟨Z2188,Z6690,Z2188,Z2188⟩,Z3422⟩,⟨⟨(R Z514 u12 12),(R Z5413 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z6008 u68 68),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u57 Z2515 57),(R Z7751 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R (R Z4278 u43 43) u107 107)⟩,⟨⟨(R Z783 u12 12),Z5514,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1694 65),Z6232,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2826,Z4651⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5214,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1088,(R (R Z5719 u43 43) u107 107),Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z6512,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u7 Z335 7),Z5342,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1271 121),Z5817,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2310,(R Z6885 u77 77),Z2310,Z2310⟩,Z3503⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z5438,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1554,Z6058,Z1554,Z1554⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4387 u43 43) u107 107)⟩,⟨⟨(R u1 Z814 1),(R (R Z5557 u43 43) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1741 100),(R Z6272 u77 77),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R Z2874 u117 117),Z4937⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5259 u43 43) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5748 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z6566 u28 28),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u1 Z398 1),(R (R Z5373 u43 43) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1339 u94 94),Z5840,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2386 126),(R Z6924 u77 77),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3661⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5470,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1600,Z6114,Z1600,Z1600⟩,Z2651,(R Z4539 u117 117)⟩,⟨⟨(R u84 Z891 84),Z5601,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1788 u36 36),Z6318,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z2946 57),Z4963⟩⟩,⟨⟨⟨Z268,(R (R Z5283 u43 43) u107 107),Z268,Z268⟩,⟨Z1198,Z5772,Z1198,Z1198⟩,⟨(R u121 Z2126 121),Z6626,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3353⟩,⟨⟨(R u76 Z470 76),Z5392,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1390,(R Z5954 u68 68),Z1390,Z1390⟩,⟨(R (R Z2453 u107 107) u127 127),Z7536,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z4063⟩,⟨⟨(R u7 Z722 7),(R Z5490 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1640,Z6182,Z1640,Z1640⟩,Z2677,(R (R Z4594 u43 43) u107 107)⟩,⟨⟨Z935,(R (R Z5622 u43 43) u107 107),Z935,Z935⟩,⟨Z1893,Z6370,Z1893,Z1893⟩,(R u121 Z2962 121),Z5018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5193,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z5647 u117 117),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1960,Z6438,Z1960,Z1960⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z319 71),(R (R Z5318 u43 43) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1228,(R (R Z5799 u43 43) u107 107),Z1228,Z1228⟩,⟨(R u100 Z2279 100),(R Z6704 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3441⟩,⟨⟨(R u76 Z525 76),Z5423,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u84 Z1438 84),(R (R Z6022 u68 68) u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2541 121),(R Z7767 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4298 u117 117)⟩,⟨⟨(R u76 Z790 76),Z5519,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1701 65),(R Z6244 u77 77),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u63 Z2830 63),(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5218 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5725,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6526 u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z340 7),Z5347,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),Z5823,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6890,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3546⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z5455 u43 43) u107 107),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u63 Z1562 63),Z6070,(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R Z2608 u116 116),(R (R Z4434 u43 43) u107 107)⟩,⟨⟨(R u85 (R u65 Z843 65) 85),Z5566,(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R u100 Z1749 100),(R (R Z6286 u77 77) u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2878,Z4946⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5268 u43 43) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5755 u43 43) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2072 104),Z6574,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u65 Z428 65),(R Z5378 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,Z5845,Z1358,Z1358⟩,⟨(R u126 Z2394 126),Z6938,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3756⟩,⟨⟨(R (R Z701 u77 77) u94 94),(R (R Z5475 u43 43) u107 107),(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,⟨(R Z1604 u127 127),(R Z6132 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2657,(R (R Z4554 u43 43) u107 107)⟩,⟨⟨(R u84 Z901 84),(R (R Z5608 u43 43) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1794 100),Z6328,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u121 Z2950 121),Z4977⟩⟩,⟨⟨⟨Z288,Z5290,Z288,Z288⟩,⟨Z1206,Z5777,Z1206,Z1206⟩,⟨Z2140,Z6638,Z2140,Z2140⟩,Z3372⟩,⟨⟨(R u76 Z477 76),Z5397,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1421,(R (R Z5968 u68 68) u77 77),Z1421,Z1421⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7598,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R (R Z4087 u43 43) u107 107)⟩,⟨⟨(R u71 Z739 71),(R Z5495 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1652,(R Z6194 u28 28),Z1652,Z1652⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z4603 u43 43) u107 107)⟩,⟨⟨(R Z942 u20 20),Z5627,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1908,Z6386,Z1908,Z1908⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R Z5025 u43 43) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5202,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1054 85),Z5710,(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u104 Z1966 104),Z6448,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3103⟩,⟨⟨(R u71 Z327 71),(R Z5323 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1242 57),(R (R Z5804 u43 43) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z6712 u116 116),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3469⟩,⟨⟨(R u76 Z576 76),(R Z5427 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1459,Z6032,Z1459,Z1459⟩,⟨(R Z2556 u117 117),(R Z7792 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4306⟩,⟨⟨(R u76 Z797 76),(R Z5547 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1712,(R (R Z6256 u28 28) u77 77),Z1712,Z1712⟩,(R u63 Z2840 63),(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5233,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 Z1112 85),Z5735,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u71 Z2021 71),(R Z6538 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5363,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5828 u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2344 u77 77),Z6894,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3613⟩,⟨⟨Z621,(R Z5460 u117 117),Z621,Z621⟩,⟨(R u63 Z1571 63),Z6080,(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2613,Z4447⟩,⟨⟨(R u65 Z851 65),Z5574,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1754 100),Z6298,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z4952⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5273 u117 117),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R (R Z5759 u43 43) u107 107),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u104 Z2076 104),Z6590,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3317⟩,⟨⟨Z450,(R (R Z5383 u43 43) u107 107),Z450,Z450⟩,⟨Z1372,(R Z5853 u117 117),Z1372,Z1372⟩,⟨(R u63 Z2411 63),Z7092,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3800⟩,⟨⟨Z705,(R (R Z5479 u43 43) u107 107),Z705,Z705⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z6142,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,(R Z2661 u116 116),Z4562⟩,⟨⟨(R u84 Z905 84),(R Z5613 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z6342 u116 116),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,(R u121 Z2954 121),Z4986⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5296,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1213 84),(R Z5783 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6650,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3378⟩,⟨⟨(R u76 Z481 76),Z5401,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1426 76),(R Z5986 u68 68),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u104 Z2489 104),Z7604,(R u104 Z2489 104),(R u104 Z2489 104)⟩,(R Z4107 u117 117)⟩,⟨⟨(R u71 Z751 71),Z5500,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1656 u94 94),Z6206,(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u126 Z2809 126),(R (R Z4613 u43 43) u107 107)⟩,⟨⟨(R u84 Z948 84),Z5632,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6398,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u63 (R u57 Z3019 57) 63),(R Z5032 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25905 ok25905)
