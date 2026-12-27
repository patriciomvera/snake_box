import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s35220 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126450682724363) (lf 90117) (lf 90117)) (node (lf 1826975) (lf 9150503889449974857772) (lf 1826975) (lf 1826975)) (node (lf 8338874188302428700867) (lf 9372026978707803340900) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642341) (lf 6051252716781923729434) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 221195) (lf 1117015860944044043) (lf 221195) (lf 221195)) (node (lf 10847144907794593103878) (lf 1026940568519524404) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906480331) (lf 137998642249748) (lf 15906480331) (lf 15906480331)) (lf 1859763)) (node (node (lf 1812127763) (lf 8265006119719660945432) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 954868681233039424) (lf 3288719403) (lf 3288719403)) (node (lf 121510330671253) (lf 1130512369261789222) (lf 121510330671253) (lf 121510330671253)) (lf 3326211)) (node (node (lf 88520954912905) (lf 9150422815860589019164) (lf 88520954912905) (lf 88520954912905)) (node (lf 101167016493206) (lf 8412724220483030745172) (lf 101167016493206) (lf 101167016493206)) (node (lf 140202833862863) (lf 5903624711100845686792) (lf 140202833862863) (lf 140202833862863)) (lf 3195211))) (node (node (node (lf 1335431) (lf 954868683179196480) (lf 1335431) (lf 1335431)) (node (lf 123705863954585) (lf 1008900881645305900) (lf 123705863954585) (lf 123705863954585)) (node (lf 15369543813) (lf 1130488177992351752) (lf 15369543813) (lf 15369543813)) (node (lf 62129856929895) (lf 909815091565248544) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 918820095555379332) (lf 131948912394247) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416589989) (lf 1144039658134208564) (lf 12416589989) (lf 12416589989)) (node (lf 1695947) (lf 1130514567211335702) (lf 1695947) (lf 1695947)) (lf 140754200461496)) (node (node (lf 29138736029701) (lf 954846691000483864) (lf 29138736029701) (lf 29138736029701)) (node (lf 1450033) (lf 1026926275271098432) (lf 1450033) (lf 1450033)) (node (lf 66526426865689) (lf 138000118644778) (lf 66526426865689) (lf 66526426865689)) (lf 3260687)) (node (node (lf 120407194837147) (lf 954848890023739420) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550824107) (lf 1117009263874359380) (lf 12550824107) (lf 12550824107)) (node (lf 141302345490593) (lf 5903624713299868942348) (lf 141302345490593) (lf 141302345490593)) (lf 3252619))) (node (node (node (lf 4630814725) (lf 1035940071326973963) (lf 4630814725) (lf 4630814725)) (node (lf 8265006124671624741008) (lf 954865381221548084) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1892551) (lf 1103512759717183496) (lf 1892551) (lf 1892551)) (node (lf 1144046262788341934) (lf 101166479114282) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 81605370723245044590002182) (lf 8855139800492854706200) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884478223274941366282) (lf 8265096210403906191418) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1843405) (lf 1130525562596212762) (lf 1843405) (lf 1843405)) (lf 1153058959936815324)) (node (node (lf 954848893111279762) (lf 1026904285038542872) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 132504104607919) (lf 8486457149184428113996) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610245066907) (lf 134703731900490) (lf 122610245066907) (lf 122610245066907)) (lf 3293467)) (node (node (lf 17594132414484) (lf 8486529180390187106332) (lf 17594132414484) (lf 17594132414484)) (node (lf 17114292399) (lf 1035947768177016922) (lf 17114292399) (lf 17114292399)) (node (lf 57731139018789) (lf 7453178237092054122508) (lf 57731139018789) (lf 57731139018789)) (lf 1116976278524854279))) (node (node (node (lf 1237127) (lf 1008926172358901850) (lf 1237127) (lf 1237127)) (node (lf 8338730055520019054755) (lf 1008918473160097844) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416455883) (lf 1130534357749841932) (lf 120410416455883) (lf 120410416455883)) (lf 1153054011731837104)) (node (node (lf 2214731785) (lf 981868287690702872) (lf 2214731785) (lf 2214731785)) (node (lf 26391299309580) (lf 1035930175990972474) (lf 26391299309580) (lf 26391299309580)) (node (lf 14698586323) (lf 137999447556128) (lf 14698586323) (lf 14698586323)) (lf 17249018081)) (node (node (lf 1302679) (lf 9150359765465805717532) (lf 1302679) (lf 1302679)) (node (lf 3959840787) (lf 9150611993433217990732) (lf 3959840787) (lf 3959840787)) (node (lf 14832738461) (lf 1130525565549002822) (lf 14832738461) (lf 14832738461)) (lf 3244331)) (node (node (lf 1302559) (lf 1026915279751774252) (lf 1302559) (lf 1302559)) (node (lf 1153027619828400288) (lf 8855473106447699329120) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 57731273252903) (lf 828750302298767380) (lf 57731273252903) (lf 57731273252903)) (lf 1116978477548142599)))) (node (node (node (node (lf 286727) (lf 136348502523956) (lf 286727) (lf 286727)) (node (lf 35736342732825) (lf 8486457131592242069548) (lf 35736342732825) (lf 35736342732825)) (node (lf 11953868503918561476612) (lf 1144040757645885542) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 60480320979018) (lf 7453223280784909303834) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 42334217805837) (lf 125351439925259) (lf 42334217805837) (lf 42334217805837)) (node (lf 15503515811) (lf 1117012562409111604) (lf 15503515811) (lf 15503515811)) (node (lf 15906480325) (lf 1103469879702585366) (lf 15906480325) (lf 15906480325)) (lf 2007269)) (node (node (lf 14161191059) (lf 8855301930079440338968) (lf 14161191059) (lf 14161191059)) (node (lf 7449468971) (lf 8412697187890150195264) (lf 7449468971) (lf 7449468971)) (node (lf 9003002017000365523092) (lf 1130525563401519142) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227913)) (node (node (lf 720660063086346376) (lf 864776897476165660) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 2039993) (lf 9150593983432754987092) (lf 2039993) (lf 2039993)) (node (lf 17114587343) (lf 6493929528659879837704) (lf 17114587343) (lf 17114587343)) (lf 3227993))) (node (node (node (lf 1597603) (lf 1026926274868150283) (lf 1597603) (lf 1597603)) (node (lf 123705863938201) (lf 8855464070661142249516) (lf 123705863938201) (lf 123705863938201)) (node (lf 125908377182341) (lf 1103473177297993736) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324303) (lf 101166076461092) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 139275) (lf 139646433312779) (lf 139275) (lf 139275)) (node (lf 828759099600830600) (lf 1144040757645852724) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13893198023) (lf 137998776467478) (lf 13893198023) (lf 13893198023)) (lf 2089211)) (node (node (lf 83417800140907063963435012) (lf 8265123213309972791320) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416605713) (lf 1035933474525855808) (lf 35737416605713) (lf 35737416605713)) (node (lf 1549304248486494232) (lf 1130511270421233712) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 3195157)) (node (node (lf 120409073901723) (lf 8265123215508996046876) (lf 120409073901723) (lf 120409073901723)) (node (lf 1581243) (lf 9372062998708729348180) (lf 1581243) (lf 1581243)) (node (lf 1859683) (lf 6493920523659648335884) (lf 1859683) (lf 1859683)) (lf 702645113813434392))) (node (node (node (lf 10000375941) (lf 1008922873824018516) (lf 10000375941) (lf 10000375941)) (node (lf 2885984291) (lf 1035930175722176564) (lf 2885984291) (lf 2885984291)) (node (lf 13356277897) (lf 1103466580496564236) (lf 13356277897) (lf 13356277897)) (node (lf 1144045712428351662) (lf 108864000032838) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1695889) (lf 7822194189957278826520) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 8412697184591615311930) (lf 102816082649251) (lf 102816082649251)) (node (lf 15101173905) (lf 1130493677161185312) (lf 15101173905) (lf 15101173905)) (lf 8523792494)) (node (node (lf 1237015) (lf 1035911484293300248) (lf 1237015) (lf 1237015)) (node (lf 106114751766673) (lf 9371900864724097204300) (lf 106114751766673) (lf 106114751766673)) (node (lf 9224371956933029609626) (lf 16443179112) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277089)) (node (node (lf 88521223397525) (lf 9371972895929856196636) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019870952046750) (lf 1080983764853407834) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 57181383196708) (lf 828752500785184780) (lf 57181383196708) (lf 57181383196708)) (lf 774704900767711243))) (node (node (node (lf 9739988966106397196292) (lf 1035947767908483083) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 55528894275589) (lf 1080976068271767604) (lf 55528894275589) (lf 55528894275589)) (node (lf 113263389532354) (lf 1103472078591655956) (lf 113263389532354) (lf 113263389532354)) (lf 811091)) (node (node (lf 10805715085) (lf 83569997676568) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292621) (lf 1080966172667363386) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728707) (lf 1130496975964553252) (lf 1728707) (lf 1728707)) (lf 17248821441)) (node (node (lf 48929945346069) (lf 981870486713958428) (lf 48929945346069) (lf 48929945346069)) (node (lf 12550824099) (lf 1080976068272013388) (lf 12550824099) (lf 12550824099)) (node (lf 69825498701903) (lf 1130534361642156102) (lf 69825498701903) (lf 69825498701903)) (lf 3244337)) (node (node (lf 2080595991) (lf 1116987273641361452) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 1117015860944126048) (lf 5033746499) (lf 5033746499)) (node (lf 65428391780391) (lf 7453250299084138692628) (lf 65428391780391) (lf 65428391780391)) (lf 954857688062918700)))) (node (node (node (node (lf 548883) (lf 918836583665713163) (lf 548883) (lf 548883)) (node (lf 53330676293657) (lf 8265123224305089069100) (lf 53330676293657) (lf 53330676293657)) (node (lf 15369543875) (lf 1117024657037197418) (lf 15369543875) (lf 15369543875)) (node (lf 16175177957) (lf 6494019610548032061466) (lf 16175177957) (lf 16175177957))) (node (node (lf 95118293082253) (lf 1144039658134208523) (lf 95118293082253) (lf 95118293082253)) (node (lf 15503515811) (lf 123152416636980) (lf 15503515811) (lf 15503515811)) (node (lf 8707854107422429315212) (lf 1130494776001740822) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8523800679)) (node (node (lf 14161240211) (lf 8265060162915189489688) (lf 14161240211) (lf 14161240211)) (node (lf 1450159) (lf 9150566950839874437184) (lf 1450159) (lf 1450159)) (node (lf 14966907031) (lf 1130534359494672422) (lf 14966907031) (lf 14966907031)) (lf 3178765)) (node (node (lf 828750302635262088) (lf 8412634117704157593628) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 136902151184537) (lf 8855464092651374805076) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332690018337) (lf 828750301493461000) (lf 53332690018337) (lf 53332690018337)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 1080969472745799744) (lf 1409359877) (lf 1409359877)) (node (lf 106113677861009) (lf 9150620983040286703660) (lf 106113677861009) (lf 106113677861009)) (node (lf 12027736546106338197510) (lf 134702523547656) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110621361574202983892762670) (lf 828759099599880230) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 647185) (lf 1144050653250650123) (lf 647185) (lf 647185)) (node (lf 101166882275464) (lf 1117024657037197364) (lf 101166882275464) (lf 101166882275464)) (node (lf 16040714439) (lf 1130493676758532122) (lf 16040714439) (lf 16040714439)) (lf 2056429)) (node (node (lf 117108257235091) (lf 9150566928849641881624) (lf 117108257235091) (lf 117108257235091)) (node (lf 11215908654132681342992) (lf 1080969471202246720) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 50033349713947) (lf 138000521166896) (lf 50033349713947) (lf 50033349713947)) (lf 3227927)) (node (node (lf 981886983952629915) (lf 8855419025868775440412) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1581231) (lf 8855446081551400173658) (lf 1581231) (lf 1581231)) (node (lf 15504023779) (lf 7453151215494289850380) (lf 15504023779) (lf 15504023779)) (lf 864774695634010123))) (node (node (node (lf 13221666949) (lf 1080980467862077524) (lf 13221666949) (lf 13221666949)) (node (lf 11476967587) (lf 954868679756480564) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 1130500272888872972) (lf 1663051) (lf 1663051)) (lf 62129789796400)) (node (node (lf 1433759) (lf 8486276976612030644248) (lf 1433759) (lf 1433759)) (node (lf 102266125508770) (lf 9150566947541339553850) (lf 102266125508770) (lf 102266125508770)) (node (lf 1974417) (lf 1130500274231050272) (lf 1974417) (lf 1974417)) (lf 17249067231)) (node (node (lf 1252017190694215686) (lf 1080947480969691160) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 16174817457) (lf 8412724216084984234060) (lf 16174817457) (lf 16174817457)) (node (lf 14832853205) (lf 1130514570298343492) (lf 14832853205) (lf 14832853205)) (lf 3162407)) (node (node (lf 121506840682645) (lf 9371981903129110954012) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362469408) (lf 9372026973210245202010) (lf 4362469408) (lf 4362469408)) (node (lf 1099008066820260036) (lf 101164465848332) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 918820090991050763))) (node (node (node (lf 1188963496839159814) (lf 1117012562409111563) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 125905692565667) (lf 1008922871206674484) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 1130500273425743892) (lf 1679437) (lf 1679437)) (lf 2056437)) (node (node (lf 11879456905) (lf 7822257240352062128152) (lf 11879456905) (lf 11879456905)) (node (lf 130304007577741) (lf 9372062984415078187066) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 1130525563267301412) (lf 1744981) (lf 1744981)) (lf 3195139)) (node (node (lf 18143619751945) (lf 85769020932124) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557179412) (lf 9372062994310682837068) (lf 3557179412) (lf 3557179412)) (node (lf 12913153249393756454942) (lf 16442523736) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342661)) (node (node (lf 10805829783) (lf 8855274919476792344620) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 1035953265735155812) (lf 13624713411) (lf 13624713411)) (node (lf 130857387704518) (lf 6272586621870053474326) (lf 130857387704518) (lf 130857387704518)) (lf 1116987273641295879)))) (node (node (node (node (lf 1204357) (lf 1116994971229945914) (lf 1204357) (lf 1204357)) (node (lf 88521357631641) (lf 9150566939844758159404) (lf 88521357631641) (lf 88521357631641)) (node (lf 14295867589) (lf 1130480481410842632) (lf 14295867589) (lf 14295867589)) (node (lf 15906676909) (lf 828753601639006240) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479093893) (lf 1117019160485757030) (lf 112710479093893) (lf 112710479093893)) (node (lf 11208532105) (lf 1035953265466703924) (lf 11208532105) (lf 11208532105)) (node (lf 7449731147) (lf 138001058545686) (lf 7449731147) (lf 7449731147)) (lf 8121139304)) (node (node (lf 29139004465171) (lf 8043735262827291246616) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452267) (lf 1008911876761583680) (lf 16040452267) (lf 16040452267)) (node (lf 14899789974) (lf 1130512369530224682) (lf 14899789974) (lf 14899789974)) (lf 3326221)) (node (node (lf 85231410240267290920763402) (lf 8043735265026314502172) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3959832618) (lf 8855473099850629562452) (lf 3959832618) (lf 3959832618)) (node (lf 6510280736) (lf 792708307113869320) (lf 6510280736) (lf 6510280736)) (lf 3244399))) (node (node (node (lf 2483134469) (lf 1144019867529101376) (lf 2483134469) (lf 2483134469)) (node (lf 7084274890716363292816) (lf 1144008871808679980) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1630403) (lf 134699301928968) (lf 1630403) (lf 1630403)) (node (lf 140203907735759) (lf 101166210547750) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 385031) (lf 8264843990133075312664) (lf 385031) (lf 385031)) (node (lf 58827831877675) (lf 8412580091001303466042) (lf 58827831877675) (lf 58827831877675)) (node (lf 16174932173) (lf 138001058578458) (lf 16174932173) (lf 16174932173)) (lf 2105565)) (node (node (lf 117108257235077) (lf 8855446045267516456984) (lf 117108257235077) (lf 117108257235077)) (node (lf 106114751783085) (lf 9372026958916594040896) (lf 106114751783085) (lf 106114751783085)) (node (lf 50033282596890) (lf 1130534360165761072) (lf 50033282596890) (lf 50033282596890)) (lf 3162395)) (node (node (lf 18143888236565) (lf 8486511165991677591580) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114341535) (lf 1026940568922259546) (lf 17114341535) (lf 17114341535)) (node (lf 15504007331) (lf 8781316788803793485836) (lf 15504007331) (lf 15504007331)) (lf 1026904286984699928))) (node (node (node (lf 188423) (lf 1144030862041055239) (lf 188423) (lf 188423)) (node (lf 12013854883) (lf 105560230330420) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 1130514566540247052) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 17248952559)) (node (node (lf 1187857) (lf 837753097467363352) (lf 1187857) (lf 1187857)) (node (lf 26941055131661) (lf 8486529196882861523002) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 1130514567882424352) (lf 6107603027) (lf 6107603027)) (lf 17249067249)) (node (node (lf 10671562903) (lf 9372026936926361485336) (lf 10671562903) (lf 10671562903)) (node (lf 1466419) (lf 9371954907919625748556) (lf 1466419) (lf 1466419)) (node (lf 15101305037) (lf 138001863475268) (lf 15101305037) (lf 15101305037)) (lf 3309863)) (node (node (lf 990879889489084564) (lf 9150666010240467468316) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953460897) (lf 8855464099248444571744) (lf 12953460897) (lf 12953460897)) (node (lf 1099008066820014244) (lf 675621313871790100) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 1035913685262712860))) (node (node (node (lf 10268844169) (lf 123152416636939) (lf 10268844169) (lf 10268844169)) (node (lf 125905692565637) (lf 1080980466318344244) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336164282380) (lf 1103490770289606676) (lf 42336164282380) (lf 42336164282380)) (lf 2056419)) (node (node (lf 1450129) (lf 837753100688637976) (lf 1450129) (lf 1450129)) (node (lf 1062946280693907596) (lf 9150503900445091135552) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48384216547348) (lf 1130500274633703462) (lf 48384216547348) (lf 48384216547348)) (lf 3260675)) (node (node (lf 88520954929301) (lf 7822257242551085383708) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515671) (lf 981901274113589332) (lf 1515671) (lf 1515671)) (node (lf 123710025195679) (lf 1130534363252768862) (lf 123710025195679) (lf 123710025195679)) (lf 3260743)) (node (node (lf 1302683) (lf 9150449846254446313516) (lf 1302683) (lf 1302683)) (node (lf 14161600707) (lf 1080989262411546724) (lf 14161600707) (lf 14161600707)) (node (lf 1071983720075411622) (lf 828753600967917590) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 112155286732811))))) (node (node (node (node (node (lf 155653) (lf 9060565044) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 8043735273822407524396) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 9372063007504822370404) (lf 1613893) (lf 1613893)) (node (lf 1621357445551800420) (lf 6272613645666841002010) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 352267) (lf 1144037459110920203) (lf 352267) (lf 352267)) (node (lf 1324114368157466630) (lf 1035947767908483124) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 13758980237) (lf 1103512760522489876) (lf 13758980237) (lf 13758980237)) (lf 1728691)) (node (node (lf 10134659219) (lf 8412580072309605793816) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 9150539929242110165056) (lf 3288719399) (lf 3288719399)) (node (lf 1098999269653364932) (lf 1130514568285077542) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3350935)) (node (node (lf 101715631349909) (lf 8043645193033766928412) (lf 101715631349909) (lf 101715631349909)) (node (lf 1581241) (lf 8486511196778003169364) (lf 1581241) (lf 1581241)) (node (lf 14967070927) (lf 828743704423596040) (lf 14967070927) (lf 14967070927)) (lf 3260747))) (node (node (node (lf 1597575) (lf 954868679756480523) (lf 1597575) (lf 1597575)) (node (lf 123708011454623) (lf 9150593961442522431532) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377247941) (lf 1103469878763061256) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826572574827) (lf 87967910264864) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 918828891648401540) (lf 131948912394251) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879620745) (lf 126450951569460) (lf 11879620745) (lf 11879620745)) (node (lf 1695943) (lf 134700241453078) (lf 1695943) (lf 1695943)) (lf 140754200461496)) (node (node (lf 46732801155093) (lf 8855392002071987912728) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622125) (lf 8855464081656258527296) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526963769369) (lf 1130534359763107882) (lf 66526963769369) (lf 66526963769369)) (lf 3293455)) (node (node (lf 102814874558611) (lf 8855392004271011168284) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824091) (lf 1144030862041235540) (lf 12550824091) (lf 12550824091)) (node (lf 15101304993) (lf 6051198665889813790732) (lf 15101304993) (lf 15101304993)) (lf 3187075))) (node (node (node (lf 9463472261) (lf 112157300195339) (lf 9463472261) (lf 9463472261)) (node (lf 8265006124671490523280) (lf 981886979388424244) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15503777987) (lf 1130534357481406472) (lf 15503777987) (lf 15503777987)) (node (lf 1080995317645164718) (lf 1071957877793341482) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187975) (lf 9150287705672744402968) (lf 1187975) (lf 1187975)) (node (lf 90068884532267570048622602) (lf 8412670162993851039802) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1974477) (lf 134700510019610) (lf 1974477) (lf 1974477)) (lf 2089087)) (node (node (lf 954846693886673028) (lf 8855464059666025971736) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953460909) (lf 954875278302806092) (lf 12953460909) (lf 12953460909)) (node (lf 122610245001371) (lf 138002266783818) (lf 122610245001371) (lf 122610245001371)) (lf 3178785)) (node (node (lf 17594132414476) (lf 1026906484061798428) (lf 17594132414476) (lf 17594132414476)) (node (lf 17114292383) (lf 8855473103149164445786) (lf 17114292383) (lf 17114292383)) (node (lf 57181383442500) (lf 8781343810401557757964) (lf 57181383442500) (lf 57181383442500)) (lf 1116976279532273688))) (node (node (node (lf 1368199) (lf 1008926169741606923) (lf 1368199) (lf 1368199)) (node (lf 1351717) (lf 1026932871938015284) (lf 1351717) (lf 1351717)) (node (lf 120410282221763) (lf 1103464382010146836) (lf 120410282221763) (lf 120410282221763)) (lf 974947)) (node (node (lf 3288473609) (lf 1008889885857579032) (lf 3288473609) (lf 3288473609)) (node (lf 24741830492172) (lf 8855473085556978401338) (lf 24741830492172) (lf 24741830492172)) (node (lf 14295916739) (lf 1103512761327796256) (lf 14295916739) (lf 14295916739)) (lf 17249018049)) (node (node (lf 1253401) (lf 9371720694350722990108) (lf 1253401) (lf 1253401)) (node (lf 1532083) (lf 8855473095452583051340) (lf 1532083) (lf 1532083)) (node (lf 8265136760400524181660) (lf 134703462809670) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3309867)) (node (node (lf 2214846491) (lf 1035922479140732972) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 9150621011627589025888) (lf 1597507) (lf 1597507)) (node (lf 61029808365639) (lf 720657310145576980) (lf 61029808365639) (lf 61029808365639)) (lf 1116978477548142603)))) (node (node (node (node (lf 286731) (lf 136347495333899) (lf 286731) (lf 286731)) (node (lf 53328528777241) (lf 954857686116761644) (lf 53328528777241) (lf 53328528777241)) (node (lf 11953940561512599404548) (lf 9150666050922397696102) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 60480320978986) (lf 6272640667264605274138) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 80999653353768227677749252) (lf 1080989263955099748) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433767) (lf 1144034160575987764) (lf 1433767) (lf 1433767)) (node (lf 13758931085) (lf 1130491477466808342) (lf 13758931085) (lf 13758931085)) (lf 2007253)) (node (node (lf 10403111059) (lf 9150449835259330035736) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 8486484164185122619456) (lf 7449468967) (lf 7449468967)) (node (lf 1098999269653250196) (lf 134701315325990) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3260681)) (node (node (lf 828750302635278484) (lf 9150449837458353291292) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622809) (lf 9371954912317672259668) (lf 16711622809) (lf 16711622809)) (node (lf 17114587295) (lf 828744803935240200) (lf 17114587295) (lf 17114587295)) (lf 3277145))) (node (node (node (lf 873787397950718084) (lf 1035933476472012864) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106113677893777) (lf 9150611975841031946284) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670172895966150788) (lf 1130494775062216712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826438324271) (lf 909817290588504100) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 139271) (lf 1117024658043895920) (lf 139271) (lf 139271)) (node (lf 101166882275492) (lf 131948912394292) (lf 101166882275492) (lf 101166882275492)) (node (lf 14966972619) (lf 1103512760656707606) (lf 14966972619) (lf 14966972619)) (lf 2056411)) (node (node (lf 83418980732527781374738436) (lf 8412697165899917639704) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446957) (lf 8855473088855513284672) (lf 62126769446957) (lf 62126769446957)) (node (lf 1549304248956297240) (lf 1130512369932877872) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3227925)) (node (node (lf 120409073868947) (lf 8412697168098940895260) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953542831) (lf 8412724223781565628506) (lf 12953542831) (lf 12953542831)) (node (lf 6913040483) (lf 828743704692031500) (lf 6913040483) (lf 6913040483)) (lf 702645106632753163))) (node (node (node (lf 11074117765) (lf 1035944471588290644) (lf 11074117765) (lf 11074117765)) (node (lf 3422855203) (lf 1080966172666970164) (lf 3422855203) (lf 3422855203)) (node (lf 1630345) (lf 1130488178260787212) (lf 1630345) (lf 1630345)) (node (lf 1974385) (lf 1071965575314260038) (lf 1974385) (lf 1974385))) (node (node (lf 1302663) (lf 8043555118842196099096) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 8486484160886587736122) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16174915729) (lf 1103473178908606496) (lf 16174915729) (lf 16174915729)) (lf 8523792478)) (node (node (lf 10256524826167014998022) (lf 8855473066865280729112) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 132504104607917) (lf 8855419052257054507084) (lf 132504104607917) (lf 132504104607917)) (node (lf 9224362949183415074970) (lf 16845832296) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195173)) (node (node (lf 88521223397517) (lf 1035913683316555804) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581121) (lf 1117012562409242714) (lf 1581121) (lf 1581121)) (node (lf 130307497681093) (lf 738667311682322444) (lf 130307497681093) (lf 130307497681093)) (lf 85770967089180))) (node (node (node (lf 9739988966106397196292) (lf 119853881704455) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10773348923200854310916) (lf 1117004865827602484) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119860593524939) (lf 1103473178103300116) (lf 119860593524939) (lf 119860593524939)) (lf 811059)) (node (node (lf 11879456909) (lf 1080947480969248792) (lf 11879456909) (lf 11879456909)) (node (lf 95119232770189) (lf 1116994970223198266) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728659) (lf 1130500274499485732) (lf 1728659) (lf 1728659)) (lf 9482770504547611443392)) (node (node (lf 18143619768329) (lf 1008892084880834588) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550824083) (lf 1117004865827848268) (lf 12550824083) (lf 12550824083)) (node (lf 69825498701855) (lf 1130525565817438282) (lf 69825498701855) (lf 69825498701855)) (lf 3350935)) (node (node (lf 6375596059) (lf 1144008871808237612) (lf 6375596059) (lf 6375596059)) (node (lf 5570650179) (lf 1144037459111002208) (lf 5570650179) (lf 5570650179)) (node (lf 61029808136231) (lf 7453277320681902964756) (lf 61029808136231) (lf 61029808136231)) (lf 1008900880973791243)))) (node (node (node (node (lf 548899) (lf 1026922976333217803) (lf 548899) (lf 548899)) (node (lf 53330676293649) (lf 8412697176895033917484) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111747289283) (lf 1144046255204073578) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177933) (lf 828755800259641370) (lf 16175177933) (lf 16175177933))) (node (node (lf 112710479126669) (lf 126450951569419) (lf 112710479126669) (lf 112710479126669)) (node (lf 15503581351) (lf 1080987063388209204) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 1130496975025029142) (lf 1695823) (lf 1695823)) (lf 2039929)) (node (node (lf 7748434236364146507923) (lf 8412634115505134338072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 9371927879724791709760) (lf 16040468655) (lf 16040468655)) (node (lf 14899888326) (lf 1130500274902138922) (lf 14899888326) (lf 14899888326)) (lf 3195149)) (node (node (lf 1269787) (lf 8486421093999130017820) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 9150611997831264501844) (lf 16711622809) (lf 16711622809)) (node (lf 6510329944) (lf 720650713075810312) (lf 6510329944) (lf 6510329944)) (lf 3342687))) (node (node (node (lf 2483101701) (lf 1080969471201902603) (lf 2483101701) (lf 2483101701)) (node (lf 123705863905425) (lf 9371981911925203976236) (lf 123705863905425) (lf 123705863905425)) (node (lf 1468229558381068294) (lf 138001058430984) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 140203907735783) (lf 882806693175001126) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 253963) (lf 6862891440528599253016) (lf 253963) (lf 253963)) (node (lf 101166882259080) (lf 1144046255204073524) (lf 101166882259080) (lf 101166882259080)) (node (lf 16040845519) (lf 1130494776270176282) (lf 16040845519) (lf 16040845519)) (lf 2056413)) (node (node (lf 117108525670547) (lf 8412724187497681911832) (lf 117108525670547) (lf 117108525670547)) (node (lf 11216124826914795126800) (lf 1116998268758081600) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 51683154083914) (lf 1130525564072607792) (lf 51683154083914) (lf 51683154083914)) (lf 3277079)) (node (node (lf 981886983818403986) (lf 9150566931048665137180) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1581215) (lf 9150593986731289870426) (lf 1581215) (lf 1581215)) (node (lf 15369789635) (lf 666609716570521612) (lf 15369789635) (lf 15369789635)) (lf 918817895927611416))) (node (node (node (lf 13221798021) (lf 1117009263874179079) (lf 13221798021) (lf 13221798021)) (node (lf 12013838499) (lf 981890277923356724) (lf 12013838499) (lf 12013838499)) (node (lf 58829040083011) (lf 134702523580428) (lf 58829040083011) (lf 58829040083011)) (lf 7584202800)) (node (node (lf 1695903) (lf 774702705905336344) (lf 1695903) (lf 1695903)) (node (lf 102266259726498) (lf 8412724206189379584058) (lf 102266259726498) (lf 102266259726498)) (node (lf 16175079569) (lf 138001058627616) (lf 16175079569) (lf 16175079569)) (lf 17114718431)) (node (node (lf 1252017190627065862) (lf 1116976278525526040) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 16174686353) (lf 8486511192379956658252) (lf 16174686353) (lf 16174686353)) (node (lf 14832853197) (lf 134703328460868) (lf 14832853197) (lf 14832853197)) (lf 3211559)) (node (node (lf 121506840682637) (lf 1080949679992946716) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362469408) (lf 9372063002007264231514) (lf 4362469408) (lf 4362469408)) (node (lf 1099008066820260004) (lf 1071957875780075532) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 954848891969896476))) (node (node (node (lf 10268778629) (lf 1144034160575987723) (lf 10268778629) (lf 10268778629)) (node (lf 11611185285) (lf 1026937269984591924) (lf 11611185285) (lf 11611185285)) (node (lf 42336231399437) (lf 134702523645972) (lf 42336231399437) (lf 42336231399437)) (lf 2007267)) (node (node (lf 1187977) (lf 8264979098121896673304) (lf 1187977) (lf 1187977)) (node (lf 130303739076749) (lf 8412634137495366893632) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933972369429) (lf 137999715991588) (lf 48933972369429) (lf 48933972369429)) (lf 3219847)) (node (node (lf 48930482233365) (lf 1080949679992504348) (lf 48930482233365) (lf 48930482233365)) (node (lf 29140413874196) (lf 8265123246295321624660) (lf 29140413874196) (lf 29140413874196)) (node (lf 15101321435) (lf 134706147213400) (lf 15101321435) (lf 15101321435)) (lf 3162439)) (node (node (lf 1319071) (lf 9150422824656682041388) (lf 1319071) (lf 1319071)) (node (lf 14161584323) (lf 8855473108646722584676) (lf 14161584323) (lf 14161584323)) (node (lf 130857387704486) (lf 828750302432985110) (lf 130857387704486) (lf 130857387704486)) (lf 1116987274648551468)))) (node (node (node (node (lf 1335429) (lf 1116994970222805003) (lf 1335429) (lf 1335429)) (node (lf 106113677910173) (lf 9371927868729675431980) (lf 106113677910173) (lf 106113677910173)) (node (lf 15369609413) (lf 1103463281693196296) (lf 15369609413) (lf 15369609413)) (node (lf 15906480301) (lf 747685504979615776) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835717) (lf 1117019159478976523) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416589991) (lf 125351439925300) (lf 12416589991) (lf 12416589991)) (node (lf 6375989319) (lf 1103489670912180246) (lf 6375989319) (lf 6375989319)) (lf 8121139288)) (node (node (lf 46732801122323) (lf 8265096191712208519192) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433767) (lf 9150593972437638709312) (lf 1433767) (lf 1433767)) (node (lf 122059885166742) (lf 1130514568553513002) (lf 122059885166742) (lf 122059885166742)) (lf 3162383)) (node (node (lf 85232590831888008332066826) (lf 8265096193911231774748) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3959832602) (lf 9150621005030519259220) (lf 3959832602) (lf 3959832602)) (node (lf 15101321437) (lf 101164197281800) (lf 15101321437) (lf 15101321437)) (lf 3285391))) (node (node (node (lf 4630618117) (lf 1144019866924613643) (lf 4630618117) (lf 4630618117)) (node (lf 8264866511433774596240) (lf 9150666019036560490540) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 15503777987) (lf 1130525561388253192) (lf 15503777987) (lf 15503777987)) (node (lf 140203907735727) (lf 999900283486847014) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 385055) (lf 8412417942723020161048) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 9150449853951027707962) (lf 58827831894059) (lf 58827831894059)) (node (lf 1843407) (lf 1130511268944838682) (lf 1843407) (lf 1843407)) (lf 2007277)) (node (node (lf 117108525670533) (lf 9150593950447406153752) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030849709) (lf 9372062987713613070400) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510733439179) (lf 134703329247300) (lf 121510733439179) (lf 121510733439179)) (lf 3195163)) (node (node (lf 18143888236557) (lf 1008892085552283676) (lf 18143888236557) (lf 18143888236557)) (node (lf 1532079) (lf 8855464095949909688410) (lf 1532079) (lf 1532079)) (node (lf 1035953273856082082) (lf 6051225687487578062860) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1035911486239457304))) (node (node (node (lf 319495) (lf 1144030862645379156) (lf 319495) (lf 319495)) (node (lf 15235080355) (lf 1116998268757737524) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 134699570364428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175194289)) (node (node (lf 1140957193) (lf 864774695634239512) (lf 1140957193) (lf 1140957193)) (node (lf 24741897609229) (lf 8855464078357723643962) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933443) (lf 134700912541728) (lf 5704933443) (lf 5704933443)) (lf 17249067233)) (node (node (lf 10671562903) (lf 9372062965723380514840) (lf 10671562903) (lf 10671562903)) (node (lf 3959857203) (lf 8486529206778466173004) (lf 3959857203) (lf 3959857203)) (node (lf 15101304989) (lf 1130534361507938372) (lf 15101304989) (lf 15101304989)) (lf 3326247)) (node (node (lf 990879889489084556) (lf 9372062967922403770396) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17248559265) (lf 9150612004428334268512) (lf 17248559265) (lf 17248559265)) (node (lf 1892455) (lf 6051225691885624573972) (lf 1892455) (lf 1892455)) (lf 1035913683047514123))) (node (node (node (lf 1187977) (lf 1080987063388209163) (lf 1187977) (lf 1187977)) (node (lf 1026915284114751620) (lf 1117009263874179124) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5167939596) (lf 1130514567077117972) (lf 5167939596) (lf 5167939596)) (lf 2056403)) (node (node (lf 1204243) (lf 9150422813661565763608) (lf 1204243) (lf 1204243)) (node (lf 1062944631225090188) (lf 8265096213702441074752) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 46734747664404) (lf 134702523793446) (lf 46734747664404) (lf 46734747664404)) (lf 3285391)) (node (node (lf 84122774184073) (lf 8043618171436002656284) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416508055) (lf 8855419056655101018196) (lf 12416508055) (lf 12416508055)) (node (lf 15101321423) (lf 134706147213416) (lf 15101321423) (lf 15101321423)) (lf 3293511)) (node (node (lf 14966579355) (lf 8043699245025388494892) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 1117018059967381604) (lf 15235342531) (lf 15235342531)) (node (lf 62129454243941) (lf 747680007421476886) (lf 62129454243941) (lf 62129454243941)) (lf 116557292929076))))) (node (node (node (node (node (lf 286725) (lf 7113965579) (lf 286725) (lf 286725)) (node (lf 35736342749213) (lf 8265096202707324796972) (lf 35736342749213) (lf 35736342749213)) (node (lf 46734412128323) (lf 1080990361923174502) (lf 46734412128323) (lf 46734412128323)) (node (lf 1621361843598311524) (lf 828750302701420570) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 614411) (lf 1035953267681312868) (lf 614411) (lf 614411)) (node (lf 1324114368627269638) (lf 119853881704500) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 112713566560397) (lf 1130534358286712852) (lf 112713566560397) (lf 112713566560397)) (lf 1126034062429536434)) (node (node (lf 10403094675) (lf 8486367048604578218008) (lf 10403094675) (lf 10403094675)) (node (lf 7449485359) (lf 9371900858127027437632) (lf 7449485359) (lf 7449485359)) (node (lf 1098999269653364884) (lf 134701315194918) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3178761)) (node (node (lf 101715631349897) (lf 8412580074508629049372) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526425) (lf 1008922871877861460) (lf 12953526425) (lf 12953526425)) (node (lf 17114587355) (lf 666607517547266056) (lf 17114587355) (lf 17114587355)) (lf 3178841))) (node (node (node (lf 1335443) (lf 981890277923356683) (lf 1335443) (lf 1335443)) (node (lf 88521223381137) (lf 9371954890327439704108) (lf 88521223381137) (lf 88521223381137)) (node (lf 117111747289221) (lf 1130491476527284232) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826572574823) (lf 828753601907441700) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 918828892453732493) (lf 136347495776263) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416491657) (lf 1080990361923141684) (lf 12416491657) (lf 12416491657)) (node (lf 1827023) (lf 1130525562327777302) (lf 1827023) (lf 1827023)) (lf 16712106168)) (node (node (lf 46732801187861) (lf 9150539907251877609496) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695688749) (lf 9150611986836148224064) (lf 62125695688749) (lf 62125695688749)) (node (lf 1549304248956297300) (lf 134702523875376) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3326223)) (node (node (lf 120407060603027) (lf 9150539909450900865052) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550758555) (lf 9150666041026793046100) (lf 12550758555) (lf 12550758555)) (node (lf 17248821409) (lf 6124985642184786214924) (lf 17248821409) (lf 17248821409)) (lf 3219847))) (node (node (node (lf 10000343173) (lf 1080976068271767563) (lf 10000343173) (lf 10000343173)) (node (lf 1335331) (lf 1008908577555300404) (lf 1335331) (lf 1335331)) (node (lf 15503843527) (lf 1130484879725854732) (lf 15503843527) (lf 15503843527)) (node (lf 1144046262788145326) (lf 909820590197129258) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1302673) (lf 9371648634557661675544) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 9150539925943575281722) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679505) (lf 137999044902938) (lf 1679505) (lf 1679505)) (lf 69826975227999)) (node (node (lf 954848892909928580) (lf 9150611964845915668504) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11879686289) (lf 8855392030659290234956) (lf 11879686289) (lf 11879686289)) (node (lf 9224371956933029675210) (lf 16443179096) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211553)) (node (node (lf 15944663597068) (lf 8855464061865049227292) (lf 15944663597068) (lf 15944663597068)) (node (lf 2089135) (lf 9150621008329054142554) (lf 2089135) (lf 2089135)) (node (lf 57181383442468) (lf 6051252709085342334988) (lf 57181383442468) (lf 57181383442468)) (lf 1116976278524854283))) (node (node (node (lf 1630343) (lf 1026940570868416602) (lf 1630343) (lf 1630343)) (node (lf 55528894275619) (lf 1035940071326974004) (lf 55528894275619) (lf 55528894275619)) (node (lf 120410416439491) (lf 1130485979774369812) (lf 120410416439491) (lf 120410416439491)) (lf 974931)) (node (node (lf 3288604689) (lf 1026904284635496472) (lf 3288604689) (lf 3288604689)) (node (lf 26391299260428) (lf 9150620990736868098106) (lf 26391299260428) (lf 26391299260428)) (node (lf 14295916691) (lf 1130534359092019232) (lf 14295916691) (lf 14295916691)) (lf 17248952545)) (node (node (lf 18143619768341) (lf 918820090991247388) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466531) (lf 9150621000632472748108) (lf 1466531) (lf 1466531)) (node (lf 1826911) (lf 138001997692998) (lf 1826911) (lf 1826911)) (lf 3178801)) (node (node (lf 2214846487) (lf 94565113954348) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 9371981940512506298464) (lf 4765294659) (lf 4765294659)) (node (lf 61029808365607) (lf 7453223277486374420500) (lf 61029808365607) (lf 61029808365607)) (lf 1144000075715018763)))) (node (node (node (node (lf 548875) (lf 139646432870411) (lf 548875) (lf 548875)) (node (lf 35736342732817) (lf 9150539918246993887276) (lf 35736342732817) (lf 35736342732817)) (node (lf 11953940565910645915652) (lf 9372026979807314968678) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 60480320782378) (lf 828753601236353050) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 81000833945388945089052676) (lf 1080989262411497483) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15503581351) (lf 1026943867054456884) (lf 15503581351) (lf 15503581351)) (node (lf 14832738445) (lf 1130493676490096662) (lf 14832738445) (lf 14832738445)) (lf 8523817079)) (node (node (lf 14161207443) (lf 9371810764144247308312) (lf 14161207443) (lf 14161207443)) (node (lf 11879702699) (lf 981890278997311552) (lf 11879702699) (lf 11879702699)) (node (lf 14967005383) (lf 137999850209318) (lf 14967005383) (lf 14967005383)) (lf 3293449)) (node (node (lf 828746454143238280) (lf 9371810766343270563868) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526425) (lf 8486529211176512684116) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161129118) (lf 675614716802023432) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3342681))) (node (node (node (lf 1089541) (lf 1035933474257109003) (lf 1089541) (lf 1089541)) (node (lf 123705863938193) (lf 1035922479409578028) (lf 123705863938193) (lf 123705863938193)) (node (lf 1630279) (lf 1130496974085505032) (lf 1630279) (lf 1630279)) (node (lf 110620845065368920025317422) (lf 1071946878650351652) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 253969) (lf 1117024657037197323) (lf 253969) (lf 253969)) (node (lf 96768164659336) (lf 136347495776308) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040714443) (lf 1130534358420930582) (lf 16040714443) (lf 16040714443)) (lf 2056379)) (node (node (lf 83418980840614172431630340) (lf 981868288764755992) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 62125695672337) (lf 9150620994035402981440) (lf 62125695672337) (lf 62125695672337)) (node (lf 1794139) (lf 1130514568956166192) (lf 1794139) (lf 1794139)) (lf 3162391)) (node (node (lf 837756402579759250) (lf 8486484144393913319452) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953542815) (lf 8486511200076538052698) (lf 12953542815) (lf 12953542815)) (node (lf 7181475939) (lf 7231790286609372577804) (lf 7181475939) (lf 7181475939)) (lf 774702707851493400))) (node (node (node (lf 13221601413) (lf 1035944469373550603) (lf 13221601413) (lf 13221601413)) (node (lf 2886000675) (lf 1116994970222805044) (lf 2886000675) (lf 2886000675)) (node (lf 1613961) (lf 1130494775330652172) (lf 1613961) (lf 1613961)) (node (lf 62129856913457) (lf 130854232637544) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1433735) (lf 8264916047727113371672) (lf 1433735) (lf 1433735)) (node (lf 95669055742114) (lf 981886980462428218) (lf 95669055742114) (lf 95669055742114)) (node (lf 1974497) (lf 1130494776672829472) (lf 1974497) (lf 1974497)) (lf 8523726942)) (node (node (lf 10256524826167014998022) (lf 9150620972045170425880) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 132503030833297) (lf 9150566957436944203852) (lf 132503030833297) (lf 132503030833297)) (node (lf 9224371956382669815962) (lf 134706147819630) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227941)) (node (node (lf 86322065875085) (lf 8855473069064303984668) (lf 86322065875085) (lf 86322065875085)) (node (lf 532528) (lf 1144034160576118874) (lf 532528) (lf 532528)) (node (lf 130307497681061) (lf 828753600296828940) (lf 130307497681061) (lf 130307497681061)) (lf 85765396856843))) (node (node (node (lf 1188959098322862084) (lf 1117012562409111559) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11611185315) (lf 1144026463994478644) (lf 11611185315) (lf 11611185315)) (node (lf 119860459299010) (lf 1130496974890811412) (lf 119860459299010) (lf 119860459299010)) (lf 679987)) (node (node (lf 1187981) (lf 1116976278525083672) (lf 1187981) (lf 1187981)) (node (lf 130303739125901) (lf 1144016568390074426) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698569923) (lf 138001058660388) (lf 14698569923) (lf 14698569923)) (lf 3162371)) (node (node (lf 48930482233367) (lf 1026906483658752028) (lf 48930482233367) (lf 48930482233367)) (node (lf 29140480991253) (lf 1144026463994724428) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825364451407) (lf 138002266128458) (lf 69825364451407) (lf 69825364451407)) (lf 3178821)) (node (node (lf 6375596055) (lf 8043618180232095678508) (lf 6375596055) (lf 6375596055)) (node (lf 6644392003) (lf 9150666047623862812768) (lf 6644392003) (lf 6644392003)) (node (lf 4353927054535982596166) (lf 101165002588180) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 1026915279751708683)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035930175722176523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87045020344130017658339344) (lf 981879283881033772) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907840311491) (lf 1144050653250650218) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177901) (lf 765696606027989018) (lf 16175177901) (lf 16175177901))) (node (node (lf 112711552868493) (lf 1080990363466727526) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879637157) (lf 1117015860944044084) (lf 11879637157) (lf 11879637157)) (node (lf 5302214727) (lf 1103478675795738646) (lf 5302214727) (lf 5302214727)) (lf 66528440295513)) (node (node (lf 1220629) (lf 9150503878454858579992) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 8412724209487914467392) (lf 11745452199) (lf 11745452199)) (node (lf 14899888278) (lf 138001058709546) (lf 14899888278) (lf 14899888278)) (lf 3244301)) (node (node (lf 50031738724379) (lf 918820093004709916) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 9371972926716181774420) (lf 1531963) (lf 1531963)) (node (lf 53332622901280) (lf 828753600028393480) (lf 53332622901280) (lf 53332622901280)) (lf 3228009))) (node (node (node (lf 4630585349) (lf 1116998269764829248) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454617) (lf 1080958476085968940) (lf 123708011454617) (lf 123708011454617)) (node (lf 1468229558850871302) (lf 1130512367248523272) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 132507192058063) (lf 891813892429758502) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 385035) (lf 7822122132363240767512) (lf 385035) (lf 385035)) (node (lf 1400875) (lf 1144050653250650164) (lf 1400875) (lf 1400875)) (node (lf 1695949) (lf 1130496975293464602) (lf 1695949) (lf 1695949)) (lf 2105589)) (node (node (lf 86321931657349) (lf 8486511163792654336024) (lf 86321931657349) (lf 86321931657349)) (node (lf 11216124835161333678096) (lf 1144019866924957760) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 51683154083866) (lf 134701986414640) (lf 51683154083866) (lf 51683154083866)) (lf 3293463)) (node (node (lf 981886983952621714) (lf 9371927859933582409756) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 2089153) (lf 9371954915616207143002) (lf 2089153) (lf 2089153)) (node (lf 15369789603) (lf 8191020978444014092300) (lf 15369789603) (lf 15369789603)) (lf 954846692946640920))) (node (node (node (lf 7231862348606289805445) (lf 1117009264881107028) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15235063971) (lf 1026926274868150324) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 138001058463756) (lf 58829979623499) (lf 58829979623499)) (lf 7584153648)) (node (node (lf 1695919) (lf 9150359763266782461976) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 8486511182484352008250) (lf 1417261) (lf 1417261)) (node (lf 1080987069697327248) (lf 1103489671583268896) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 1153061709118554334)) (node (node (lf 10268893331) (lf 1143997876692402200) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607889) (lf 1008918473831350348) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832853149) (lf 1130525565414785092) (lf 14832853149) (lf 14832853149)) (lf 3227943)) (node (node (lf 121506572181645) (lf 1116978477548781596) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526449) (lf 8486529217773582450784) (lf 12953526449) (lf 12953526449)) (node (lf 1099004218327990436) (lf 5903633724897170210836) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 981870486713761803))) (node (node (node (lf 10268778629) (lf 1026943869403299936) (lf 10268778629) (lf 10268778629)) (node (lf 15369347237) (lf 1035944469373550644) (lf 15369347237) (lf 15369347237)) (node (lf 5167988804) (lf 138001058529300) (lf 5167988804) (lf 5167988804)) (lf 2007251)) (node (node (lf 11879587985) (lf 8412553050711841521688) (lf 11879587985) (lf 11879587985)) (node (lf 792728653582860428) (lf 8486421113790339317824) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972254741) (lf 1130534359360454692) (lf 48933972254741) (lf 48933972254741)) (lf 3227907)) (node (node (lf 48929945329673) (lf 1116978477548339228) (lf 48929945329673) (lf 48929945329673)) (node (lf 3557064724) (lf 8412697198885266473044) (lf 3557064724) (lf 3557064724)) (node (lf 123710025195727) (lf 138004682096728) (lf 123710025195727) (lf 123710025195727)) (lf 3211591)) (node (node (lf 14966595743) (lf 8043645201829859950636) (lf 14966595743) (lf 14966595743)) (node (lf 15235326147) (lf 9150621013826612281444) (lf 15235326147) (lf 15235326147)) (node (lf 127008761233574) (lf 7453205264187376533526) (lf 127008761233574) (lf 127008761233574)) (lf 1116987273641295883)))) (node (node (node (node (lf 1597573) (lf 1144016568389681163) (lf 1597573) (lf 1597573)) (node (lf 123705863954589) (lf 8412724198492798189612) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369674949) (lf 1103464381204840456) (lf 15369674949) (lf 15369674949)) (node (lf 1080994217999302828) (lf 792721501253402656) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 112711552966797) (lf 1144040758250029158) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879637129) (lf 1080989262411497524) (lf 11879637129) (lf 11879637129)) (node (lf 7449731143) (lf 1130511268676403222) (lf 7449731143) (lf 7449731143)) (lf 8121024600)) (node (node (lf 29139004497941) (lf 8412670144302153367576) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 9371954901322555981888) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769429) (lf 138000118513706) (lf 66526963769429) (lf 66526963769429)) (lf 3211535)) (node (node (lf 87421711769747) (lf 8412670146501176623132) (lf 87421711769747) (lf 87421711769747)) (node (lf 3959767066) (lf 9371981933915436531796) (lf 3959767066) (lf 3959767066)) (node (lf 17248821471) (lf 5534689831825006821388) (lf 17248821471) (lf 17248821471)) (lf 3309935))) (node (node (node (lf 2483200005) (lf 954875280248963148) (lf 2483200005) (lf 2483200005)) (node (lf 8265006124671624773784) (lf 9372026947921477763116) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1695943) (lf 134699302060040) (lf 1695943) (lf 1695943)) (node (lf 140203773452495) (lf 101166210678822) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 647199) (lf 8486204919017992585240) (lf 647199) (lf 647199)) (node (lf 58827831861283) (lf 9150503897146556252218) (lf 58827831861283) (lf 58827831861283)) (node (lf 1974479) (lf 1130512368456482842) (lf 1974479) (lf 1974479)) (lf 2007261)) (node (node (lf 702645114753925252) (lf 9371954879332323426328) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953460911) (lf 8265096220299510841420) (lf 12953460911) (lf 12953460911)) (node (lf 121510733373595) (lf 134703463465030) (lf 121510733373595) (lf 121510733373595)) (lf 3244315)) (node (node (lf 15944730714125) (lf 9150593952646429409308) (lf 15944730714125) (lf 15944730714125)) (node (lf 1532063) (lf 9150612001129799385178) (lf 1532063) (lf 1532063)) (node (lf 1876069) (lf 6272586616372495335436) (lf 1876069) (lf 1876069)) (lf 1035911484024225803))) (node (node (node (lf 581639) (lf 1144030862041055243) (lf 581639) (lf 581639)) (node (lf 12013887651) (lf 1144019866924613684) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 1130525561656688652) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 16175177905)) (node (node (lf 2214731789) (lf 918817891967991832) (lf 2214731789) (lf 2214731789)) (node (lf 26941055082509) (lf 9150611983537613340730) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933395) (lf 1130525562998865952) (lf 5704933395) (lf 5704933395)) (lf 17249067201)) (node (node (lf 1253527) (lf 8043555121041219354652) (lf 1253527) (lf 1253527)) (node (lf 3557187619) (lf 1026932872340865100) (lf 3557187619) (lf 3557187619)) (node (lf 14832804045) (lf 1130514570432561222) (lf 14832804045) (lf 14832804045)) (lf 3162411)) (node (node (lf 990878240020267148) (lf 981879282806980652) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288670369) (lf 9371972933313251541088) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616135) (lf 828747003763834900) (lf 61029942616135) (lf 61029942616135)) (lf 85769020735499))) (node (node (node (lf 1253513) (lf 1117015860944044039) (lf 1253513) (lf 1253513)) (node (lf 1368103) (lf 1144030862041055284) (lf 1368103) (lf 1368103)) (node (lf 13758980293) (lf 134700107235348) (lf 13758980293) (lf 13758980293)) (lf 2056371)) (node (node (lf 1543675923) (lf 9371783742546483036184) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693858444) (lf 8412670166292385923136) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48384216432660) (lf 138001058676774) (lf 48384216432660) (lf 48384216432660)) (lf 3293443)) (node (node (lf 101715094462613) (lf 8264979100320919928860) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466519) (lf 9150566961834990714964) (lf 1466519) (lf 1466519)) (node (lf 17114603743) (lf 5460866824533992112136) (lf 17114603743) (lf 17114603743)) (lf 3342663)) (node (node (lf 1302679) (lf 8265060173910305767468) (lf 1302679) (lf 1302679)) (node (lf 14161633475) (lf 1144039658134257764) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755045) (lf 792716003695263766) (lf 66527500755045) (lf 66527500755045)) (lf 123154362794036))))) (node (node (node (node (node (lf 548869) (lf 136347495333895) (lf 548869) (lf 548869)) (node (lf 53330676293663) (lf 8412670155297269645356) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042086981) (lf 1117019159479009382) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 7453205266386399789082) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155085) (lf 1035953265466703883) (lf 1155085) (lf 1155085)) (node (lf 1368227) (lf 1080983764853276724) (lf 1368227) (lf 1368227)) (node (lf 130305886871693) (lf 1130488178931875862) (lf 130305886871693) (lf 130305886871693)) (lf 2040053)) (node (node (lf 12013707411) (lf 864774698452910104) (lf 12013707411) (lf 12013707411)) (node (lf 3154468903) (lf 8265123235300205346880) (lf 3154468903) (lf 3154468903)) (node (lf 1098995421161226388) (lf 137999850078246) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3211529)) (node (node (lf 6789122479188201341064) (lf 8486367050803601473564) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515673) (lf 8855446078252865290324) (lf 1515673) (lf 1515673)) (node (lf 14967070879) (lf 5903633718300100444168) (lf 14967070879) (lf 14967070879)) (lf 3211609))) (node (node (node (lf 1597587) (lf 1026926277217255488) (lf 1597587) (lf 1597587)) (node (lf 106113677893785) (lf 1026915280154820652) (lf 106113677893785) (lf 106113677893785)) (node (lf 125907840311429) (lf 1130493675550572552) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826438324327) (lf 765702102512386084) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 918828892453707908) (lf 136347495776267) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416589961) (lf 1117019159478976564) (lf 12416589961) (lf 12416589961)) (node (lf 1958095) (lf 134700241584150) (lf 1958095) (lf 1958095)) (lf 140754200461496)) (node (node (lf 46732801122309) (lf 9371900836136794882072) (lf 46732801122309) (lf 46732801122309)) (node (lf 62126769446959) (lf 9371972915721065496640) (lf 62126769446959) (lf 62126769446959)) (node (lf 1549291054346960920) (lf 138001058758704) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3178773)) (node (node (lf 120409073885339) (lf 9371900838335818137628) (lf 120409073885339) (lf 120409073885339)) (node (lf 1126002723126591642) (lf 9372026969911710318676) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1153045214564941984) (lf 6272559594774731063308) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 126452897726475))) (node (node (node (lf 11074084997) (lf 1144026463994478603) (lf 11074084997) (lf 11074084997)) (node (lf 2617548835) (lf 1026922976333217844) (lf 2617548835) (lf 2617548835)) (node (lf 1630405) (lf 1130485979237498892) (lf 1630405) (lf 1630405)) (node (lf 9372026984762097385646) (lf 101166881767472) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1433745) (lf 774702702281457688) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 9371900854828492554298) (lf 102815948431523) (lf 102815948431523)) (node (lf 16175079629) (lf 1130534358689366042) (lf 16175079629) (lf 16175079629)) (lf 69826908110942)) (node (node (lf 954848893111279748) (lf 9371972893730832941080) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 16174686381) (lf 9150539935839179931724) (lf 16174686381) (lf 16174686381)) (node (lf 9224371956933029675162) (lf 138003608961118) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244321)) (node (node (lf 17594132365324) (lf 9150611967044938924060) (lf 17594132365324) (lf 17594132365324)) (node (lf 2089119) (lf 9371981937213971415130) (lf 2089119) (lf 2089119)) (node (lf 55531914428452) (lf 828750301761896460) (lf 55531914428452) (lf 55531914428452)) (lf 1143997877296545816))) (node (node (node (lf 1122313) (lf 1035947770123173978) (lf 1122313) (lf 1122313)) (node (lf 55528894341157) (lf 112157300195380) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982156300482) (lf 1130491477332590612) (lf 981897982156300482) (lf 981897982156300482)) (lf 974899)) (node (node (lf 9731940489) (lf 1035911484024455192) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292645) (lf 9371981919621785370682) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794259) (lf 1130494776941264932) (lf 1794259) (lf 1794259)) (lf 17248952513)) (node (node (lf 13745439023113) (lf 954848888547082268) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466515) (lf 9371981929517390020684) (lf 1466515) (lf 1466515)) (node (lf 69825498701915) (lf 1103512763877933126) (lf 69825498701915) (lf 69825498701915)) (lf 3211569)) (node (node (lf 6375612447) (lf 1080958476085526572) (lf 6375612447) (lf 6375612447)) (node (lf 5033730115) (lf 1080987063388291168) (lf 5033730115) (lf 5033730115)) (node (lf 65428391780423) (lf 828753600833699860) (lf 65428391780423) (lf 65428391780423)) (lf 918828887084204043)))) (node (node (node (node (lf 286739) (lf 864793387331960843) (lf 286739) (lf 286739)) (node (lf 53330676293661) (lf 9371900847131911159852) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295802051) (lf 9372063008604333998182) (lf 14295802051) (lf 14295802051)) (node (lf 58830449360938) (lf 7453232287984164061210) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 81000834017446539126980612) (lf 1117018060974129252) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1892519) (lf 1035951066443415604) (lf 1892519) (lf 1892519)) (node (lf 15906480269) (lf 1103473178237517846) (lf 15906480269) (lf 15906480269)) (lf 8121147495)) (node (node (lf 12013756563) (lf 7822338305145354944536) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 8855419045659984740416) (lf 11879702695) (lf 11879702695)) (node (lf 14161600663) (lf 1103512761730449446) (lf 14161600663) (lf 14161600663)) (lf 3326217)) (node (node (lf 828750302635278472) (lf 7822338307344378200092) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711688377) (lf 1026937270387376212) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 6272586614173472079880) (lf 1843297) (lf 1843297)) (lf 3211615))) (node (node (node (lf 872488965) (lf 105560230330379) (lf 872488965) (lf 872488965)) (node (lf 123708011454621) (lf 8855473077860397006892) (lf 123708011454621) (lf 123708011454621)) (node (lf 1468216364241534982) (lf 1130500272620437512) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 110621361578709332299202606) (lf 828755801064947750) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 385041) (lf 1144050653854679160) (lf 385041) (lf 385041)) (node (lf 101166211170440) (lf 139646433312820) (lf 101166211170440) (lf 101166211170440)) (node (lf 14966972615) (lf 1130491477735243802) (lf 14966972615) (lf 14966972615)) (lf 2105595)) (node (node (lf 86321931657363) (lf 8855419023669752184856) (lf 86321931657363) (lf 86321931657363)) (node (lf 62126769446929) (lf 9371981922920320254016) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232909840411) (lf 134701986283568) (lf 52232909840411) (lf 52232909840411)) (lf 3211543)) (node (node (lf 981871590655615122) (lf 981870487788011548) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 17114341563) (lf 1008926170412744794) (lf 17114341563) (lf 17114341563)) (node (lf 7181492323) (lf 7305577262904345001996) (lf 7181492323) (lf 7181492323)) (lf 83571943833624))) (node (node (node (lf 11074183301) (lf 116555346771979) (lf 11074183301) (lf 11074183301)) (node (lf 11208532131) (lf 1144016568389681204) (lf 11208532131) (lf 11208532131)) (node (lf 13289160840) (lf 1130496974353940492) (lf 13289160840) (lf 13289160840)) (lf 7584202856)) (node (node (lf 1695879) (lf 8412490000317058220056) (lf 1695879) (lf 1695879)) (node (lf 102266259734699) (lf 8855419042361449857082) (lf 102266259734699) (lf 102266259734699)) (node (lf 1843345) (lf 1130496975696117792) (lf 1843345) (lf 1843345)) (lf 141304358887647)) (node (node (lf 1252013892092182534) (lf 9371981900930087698456) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12953460881) (lf 9371927886321861476428) (lf 12953460881) (lf 12953460881)) (node (lf 15101305051) (lf 138004682702958) (lf 15101305051) (lf 15101305051)) (lf 3309861)) (node (node (lf 88521223348365) (lf 9150620974244193681436) (lf 88521223348365) (lf 88521223348365)) (node (lf 532512) (lf 9150666044325327929434) (lf 532512) (lf 532512)) (node (lf 125909316706469) (lf 7453250294686092181516) (lf 125909316706469) (lf 125909316706469)) (lf 864776894657298443))) (node (node (node (lf 1188963496369373188) (lf 1117012563415990362) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15369281699) (lf 981901273039798324) (lf 15369281699) (lf 15369281699)) (node (lf 119860593516738) (lf 1103478675661520916) (lf 119860593516738) (lf 119860593516738)) (lf 64877763379250)) (node (node (lf 10805715081) (lf 1143997876691959832) (lf 10805715081) (lf 10805715081)) (node (lf 97318390243469) (lf 9150666026733141884986) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 1130514568150859812) (lf 14698569875) (lf 14698569875)) (lf 3187075)) (node (node (lf 48929945346057) (lf 1035913683047710748) (lf 48929945346057) (lf 48929945346057)) (node (lf 3557179428) (lf 9150666036628746534988) (lf 3557179428) (lf 3557179428)) (node (lf 69825364451359) (lf 1130534361910591562) (lf 69825364451359) (lf 69825364451359)) (lf 3195205)) (node (node (lf 10805829787) (lf 8486340038001930223660) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 9372063005305799114848) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 1071957876316946452) (lf 131407143297191) (lf 131407143297191)) (lf 94565113888779)))) (node (node (node (node (lf 1106053) (lf 1116994970222804999) (lf 1106053) (lf 1106053)) (node (lf 87046200935750735069642768) (lf 8855419034664868462636) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377182403) (lf 9372063014101892137072) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906676941) (lf 909828290133966874) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293049477) (lf 1080990361923141643) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416508069) (lf 1144037459110920244) (lf 12416508069) (lf 12416508069)) (node (lf 6375989323) (lf 1130500273559961622) (lf 6375989323) (lf 6375989323)) (lf 66528373178456)) (node (node (lf 29138736029715) (lf 9371864807339775852568) (lf 29138736029715) (lf 29138736029715)) (node (lf 1433771) (lf 8486511185782886891584) (lf 1433771) (lf 1433771)) (node (lf 14094483606) (lf 1130511270018580522) (lf 14094483606) (lf 14094483606)) (lf 3260685)) (node (node (lf 50031738740763) (lf 9150503880653881835548) (lf 50031738740763) (lf 50031738740763)) (node (lf 32439015923739) (lf 1035944469642133588) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510329888) (lf 747672310840082440) (lf 6510329888) (lf 6510329888)) (lf 3342697))) (node (node (node (lf 1409392645) (lf 1116998268757737483) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454609) (lf 1116987273641803820) (lf 123708011454609) (lf 123708011454609)) (node (lf 12027736546106338197510) (lf 1130514566271811592) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507192058031) (lf 909828290939273254) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 253959) (lf 8043483061248158040088) (lf 253959) (lf 253959)) (node (lf 32438747504683) (lf 8043645209526441345082) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101190349) (lf 1130500273828397082) (lf 15101190349) (lf 15101190349)) (lf 2105581)) (node (node (lf 117108525703317) (lf 1008889886529028120) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702701) (lf 9150666030031676768320) (lf 11879702701) (lf 11879702701)) (node (lf 51683154018330) (lf 138000521297968) (lf 51683154018330) (lf 51683154018330)) (lf 3326231)) (node (node (lf 1286173) (lf 8412724189696705167388) (lf 1286173) (lf 1286173)) (node (lf 17114341551) (lf 8486529214475047567450) (lf 17114341551) (lf 17114341551)) (node (lf 15504007363) (lf 666609717644263436) (lf 15504007363) (lf 15504007363)) (lf 1008889888475185176))) (node (node (node (lf 73735) (lf 1117009263874179083) (lf 73735) (lf 73735)) (node (lf 11476983971) (lf 1035933474257109044) (lf 11476983971) (lf 11476983971)) (node (lf 58829174300739) (lf 1130512367516958732) (lf 58829174300739) (lf 58829174300739)) (lf 16175194349)) (node (node (lf 927837191354318982) (lf 9371720692151699734552) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 26941055131685) (lf 9150593969139103825978) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 1130512368859136032) (lf 1728595) (lf 1728595)) (lf 17249067257)) (node (node (lf 10268893331) (lf 9150666008041444212760) (lf 10268893331) (lf 10268893331)) (node (lf 8855301943827497320592) (lf 9150593979034708475980) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101305045) (lf 134703328591940) (lf 15101305045) (lf 15101305045)) (lf 3260711)) (node (node (lf 720662262378037388) (lf 1144000075715657756) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953526433) (lf 1026943867457142880) (lf 12953526433) (lf 12953526433)) (node (lf 9003074083391570215076) (lf 828744804740546580) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1008892084880637963))) (node (node (node (lf 1122437) (lf 1035951066443415563) (lf 1122437) (lf 1122437)) (node (lf 15369281669) (lf 116555346772020) (lf 15369281669) (lf 15369281669)) (node (lf 5167988748) (lf 1103489670777962516) (lf 5167988748) (lf 5167988748)) (lf 2007219)) (node (node (lf 1319057) (lf 8486340027006813945880) (lf 1319057) (lf 1319057)) (node (lf 1062946280693907620) (lf 918839884214009920) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48384216547396) (lf 1130496976098770982) (lf 48384216547396) (lf 48384216547396)) (lf 3252619)) (node (node (lf 48930482233353) (lf 1144000075715215388) (lf 48930482233353) (lf 48930482233353)) (node (lf 1515687) (lf 8486484175180238897236) (lf 1515687) (lf 1515687)) (node (lf 140202833862875) (lf 138003608305758) (lf 140202833862875) (lf 140202833862875)) (lf 3227975)) (node (node (lf 10671579287) (lf 864785693569187884) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 9371981942711529554020) (lf 13624729795) (lf 13624729795)) (node (lf 130857387475110) (lf 720658409657204758) (lf 130857387475110) (lf 130857387475110)) (lf 105557411659787)))) (node (node (node (node (lf 1204359) (lf 918839882200645643) (lf 1204359) (lf 1204359)) (node (lf 106113677910169) (lf 8486511174787770613804) (lf 106113677910169) (lf 106113677910169)) (node (lf 14295801989) (lf 1130485978969063432) (lf 14295801989) (lf 14295801989)) (node (lf 1957999) (lf 891800693055733792) (lf 1957999) (lf 1957999))) (node (node (lf 774704907479523460) (lf 1144040757645852683) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416508041) (lf 1117018059967332404) (lf 12416508041) (lf 12416508041)) (node (lf 7449862223) (lf 1130512368188047382) (lf 7449862223) (lf 7449862223)) (lf 17181909236)) (node (node (lf 46731190542357) (lf 8486457120597125791768) (lf 46731190542357) (lf 46731190542357)) (node (lf 1958063) (lf 8486529200181396406336) (lf 1958063) (lf 1958063)) (node (lf 53332287332377) (lf 1130525563669954602) (lf 53332287332377) (lf 53332287332377)) (lf 3244303)) (node (node (lf 102815008792731) (lf 8486457122796149047324) (lf 102815008792731) (lf 102815008792731)) (node (lf 32438948806682) (lf 1080980466318524500) (lf 32438948806682) (lf 32438948806682)) (node (lf 15101321377) (lf 5682263784414951669772) (lf 15101321377) (lf 15101321377)) (lf 3342703))) (node (node (node (lf 4630683653) (lf 1026932871938015243) (lf 4630683653) (lf 4630683653)) (node (lf 8265006124671624773776) (lf 9372062976718496792620) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15503843527) (lf 137997836943368) (lf 15503843527) (lf 15503843527)) (node (lf 140203773452463) (lf 1071957877524906022) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 647215) (lf 702645111867277336) (lf 647215) (lf 647215)) (node (lf 90067113590792198824411146) (lf 8043735281518988918842) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16175079631) (lf 1130514567479771162) (lf 16175079631) (lf 16175079631)) (lf 1941725)) (node (node (lf 7822122132367603810436) (lf 8486529178191163850776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16174686383) (lf 8412670172889455689804) (lf 16174686383) (lf 16174686383)) (node (lf 122610245066955) (lf 138001998348358) (lf 122610245066955) (lf 122610245066955)) (lf 3277083)) (node (node (lf 18143888187405) (lf 9371954881531346681884) (lf 18143888187405) (lf 18143888187405)) (node (lf 2089147) (lf 9371972930014716657754) (lf 2089147) (lf 2089147)) (node (lf 55531981545509) (lf 828747003226963980) (lf 55531981545509) (lf 55531981545509)) (lf 1080947482513244184))) (node (node (node (lf 1122439) (lf 1008926169741606919) (lf 1122439) (lf 1122439)) (node (lf 15235113123) (lf 954875276826345524) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 137998105378828) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 17248952497)) (node (node (lf 3288473613) (lf 954846689523826712) (lf 3288473613) (lf 3288473613)) (node (lf 26391299309604) (lf 9371972912422530613306) (lf 26391299309604) (lf 26391299309604)) (node (lf 1745107) (lf 134700912672800) (lf 1745107) (lf 1745107)) (lf 17249018097)) (node (node (lf 1237139) (lf 774704904928591900) (lf 1237139) (lf 1237139)) (node (lf 3557187603) (lf 8855464088253328293964) (lf 3557187603) (lf 3557187603)) (node (lf 14832803997) (lf 134703462678598) (lf 14832803997) (lf 14832803997)) (lf 3195179)) (node (node (lf 990879889489035404) (lf 1008900880973856812) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 141300197630113) (lf 1035951066711900256) (lf 141300197630113) (lf 141300197630113)) (node (lf 61029942616103) (lf 6051252713483388846100) (lf 61029942616103) (lf 61029942616103)) (lf 1080949679992307723))) (node (node (node (lf 106507) (lf 1117015861950873696) (lf 106507) (lf 106507)) (node (lf 1324083581831888902) (lf 1008926169741606964) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 14832738507) (lf 134700107366420) (lf 14832738507) (lf 14832738507)) (lf 1859795)) (node (node (lf 1812111379) (lf 8043645190834743672856) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 8486457142587358347328) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 1103490771497566246) (lf 117112149942421) (lf 117112149942421)) (lf 3318163)) (node (node (lf 88520954929289) (lf 8412553052910864777244) (lf 88520954929289) (lf 88520954929289)) (node (lf 1368215) (lf 9371927890719907987540) (lf 1368215) (lf 1368215)) (node (lf 15101321375) (lf 5534689829625983565832) (lf 15101321375) (lf 15101321375)) (lf 3162443)) (node (node (lf 14966579351) (lf 918828889097732140) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 9150666049822886068324) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642343) (lf 101165136805910) (lf 66528037642343) (lf 66528037642343)) (lf 125351036878859))))))
set_option maxRecDepth 524288 in
private def p35220 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x321678f816318c202dc1778d391e92310c07180571e0a33941758d2306020b5435686a90cfa1c143b280691e3a0cc401883cb190a0f240c18f4b86360e0278fcc61016e0bbc69c8f491886038c02b8f0519ca0bac69183011e7e1ab43548f1f079208e418d81cf1a2232146ba80310ea21bbc38280691a9e059c1bc8cac9e3f3c1478f4f2583963cc278ec05702c605e4034803119093c167828f4918853c1678e831b1a22318405b82ef1a720bac691824d06023c947824f49854a353a7a2c3311d2e09fa79ac7a30ea13c761018c61016e0bbc35786ad0d520f241c183e098c3318405b8f431e72339406e807f0d623d1469182fb1e3a08040fe81f91af232b46638f3502d63d2279ac0591dee3c0c79a80c1060e0a546884f1d816e3d0c18886ad0d523c727a4c2a318853c7678e83c89e8f1e9439d4f4598c202dc7a18f3919ca0374781831100fe0b5435686ab0d520b9c1698cf5004a00a401c8f29198e06ec04587110dde1ce47a283c901a608040fe846f1af232b46b781010a5e066a7a2c0b71e3a3d0e35886ad05f20bf47a0c3171e793cfe05b86b10d5a1aa406280c707920d2407682f905fa3cf612882d29e771e8c3b94f3983e61ab435483111e6f0f641e440b7816e353a79ac10100b23caa78acf150e453cce35686a90792035c1e58493042a03046ad87429e631ab435581b09e2f19f40308063070102de7848d231e2e3c8c67280b71a720de41bb8cad1a220164126830705420a9c13f8cf518861d4401980e102d63c9e377870500d13c8e35686a903e60f5c1e440b79e12348c05b82d719ea0b64630804b06023c5c35686ab19ca3c0c1528c431e4e06dc04f80c503620de41bb8cc7195a3444080824d1e453c9e02b80e51e060c040418f27040207f40fc8d79195a331c77b816b1e5f0404796c0c11e571c7c37b873102993c9e35686a907920de41bb83cb195a34440b58f269e5307e47744f2781ca3c0c02d82150e8e1bdc38480709e2f031c7848d23016e0c4469c82d719ea0b64630804b013e0c6c688824d05fe0de465682a518863c9467281cb039e3c5a792c05b04fe1d44377870501c63c0c791816b000601a2791c05b02d6052c13f8f198e661e6c3ab4f17998e04040f4805b190a0a9462181670062038c787c14b00d23b8e39687a30e091e0e3d28728816f3b8c3c18f19016e3c2478b8d228f071aac05b867b018a08040fe81f903e635e46568cc702021e0c7874f218896144a78fcce507ae353a78bcf1719593c761ea8d4e9e37120c2354f179e2e3bbe07d81011ddd3c661c18d4e9e2f016435686a907920bfc18d81531a221cd41268f1584fe3c4e37f87589e2316b43044f0f9ade3a8428d4f0d8eb2030437f87229e171ab43558f009e131ab4783c317059d02de05b8f07198d02de7818ce503c202cc05686ad0d5606c40e481b703963214630803701161c4c37987671e0633940f080bb015a1ab435480b707920f2c1ec83311a713c0e0f086ad0d56078c0f28f029aeb093413f40b783c202ec05b86ad0d560c6c18b8d111a46093413f87570df61ccc7838cc7036a03ec0858105195a32140a781691ae93c1e0f48f059dc632b2781ccad198e3c0608581b49dff0cc477ec0c11df71d946adc7a30e351e0e6638ce51df63bdc04086b30d5614bc4ae819b03b6076439f804901461bec238878308b20f9c2458d5a9df706dc0dc81bb190a318477cc049013d3bde355849b092e35a47508d6e9deb1abc33883890d413bce1f083c89de31a343644eef9dd2331a776c6910d913bae359867b0ce210742814ee98d5a1aac0da4ee78d1a1a62772c3771a9d3b8e1bc8d4e9dc319ec28b4edf8d5a1aa418f864901a60f2276ec6b10d5e1aa41d883510cc2129c3244edb8d1610642ae85028d471a2c351425984b2096c3424ed984623b5e1a783e09dab080c1f04ed380f2063a768c15d07013b3e0ca81c09d9b1a343654ecb89a2035a764c32107993b1e34386df0d413b1634386df0d3d3b0e343838b0d493b06745802a9d7f136429a4ebd84220f3a75dc68b09be157c09b85049d73083c1e74eb78dc61a1c1c786a286ab1a1c34f434186aa0d0406b4eb5804a009c2dd4eb38ac2024c11681da9d6319e43398e6885970c5c1654eaf862a0b32756c6890ba21afc2814eab8dae1a82129c25304a20e9a754c3a704a23a9e18b82cc9d4b144428681129d47041c09e4e7387ee39ca750c4a907ee11ba74fc1791d3b040c09e4b5f96be3a6e74d85fb0c022d9274dcb6f0bfa2d8a5afcb6116be17fc5ad46a78dc21a9a74cc3331d2f1d443d18764874f1ab41d34e958d521b743604e938192034c11d4e918ef23a3e3cd87329d1b033c0154e8b84a609543424e89895611ba743c4b301ad3a1633f85149d071b8c3534e818ace165a73fc0ef03e205fc11d4e7d8a5a1aa47388c3a848705e4081813e847b090c062823c9cf71a1c3514e7981a208fa73bc6a90d5a2bb273ac0f506ad39ce25484668b3b16942d186c08b3716742cd86c0987730dc2978c3a9cdb0fc47364e7183ea167c737c4a50b1939b623e8e6b8942119a734c5610d81399e22a85329ccb11543064e638ab21b02730c683070e397e14783809cbb115429c4e5b8976133c06b4e59822206ba72bc4e309ca00aa72ac69b1ca7199c1b74e5186561952727c32b05bd) (ReplayFast.packedGroup 6 0x34cc2528f2100b630bc69685111a5617ac7a24d298616016c6a54c7186f20ac222ecf210ebe1e046988c2f1a5a181c29782c108ba0b5423880a2985f1aac78d46fb98aa03640568c3518c2002467c830b00b6325c7a98f611a2609346948c2f01c233447928cb704fe04043ab86fb0e66052c0b181671a4e31c41eb8d37839e08e2694c00918c230d47a98f6118aa0364693804319f2344c35886790ce20a942f98d3719d6174c17b85df1a52028a7aec2b915c534a624584831a5234b42e0860717e13d4e64b8c5501b202a461a8c611e42002467c830b01a2034c0fc81f3196e334408080e1185e3d641528d370bbe3d4a7acc67d07013d4e021805b0d621ab4675824705021d4c3ac86f30dfe1bc43bd8f5300520f8c169801505ee0104051848b1a513d4e355846f089634b46958f4587d210da62acc611e42002467c830b00b61ab462a80d103c207e465b808101821c7c37b87551a6e177c1408245049a0b4c6894c55986a002467c8c611eba3d846898c551e8a3d6262ac24d0616016c6a58f0b196e3c84185805b0d561aa43aa86f70e3e03047a981eb18a93d8635686a9062e0b3c17583c91ebf0e0c1554f5d8d5a02040418cb71a263ba418b8f5b804a0b4a7accf210616016c060871f0dee1d5402d86ad04fe35d41228d131eaf0c5c1694f459ea63d147aacf2519a13d4e0f181e5196e3c2c64b4d4b8502177c69b4c35801233e47a18f091a2609346288c611e420c2c02d827f0eaa1bdc38f8c3500fe07840f980c101ba334261accf91e863c24689824d0616016c13f87570df61ccc3aa86f70e3e314403f8f21186a030406e8d4b19a13c863558499093a34b47508d2a9a97314403f86ab0d5239c4699849f0182036c61786ab0d5239c433d8f209a63127c25084a31a5a34ac30383e90a5e117a61ac6ab0d5230d47858cb703d6078c62acd331ce2334261ac1e119f2016c64b8f451dd203ec0828c71029e05a4698400998c21ab4354831b186a3d4c00481e107920e0c1bf8d270d5e0f841e581e1015a0c2404180630d561aa462a82d906621d943b386ef0de61d743898e7101ee3d3c06b8f31039212840db808b000a00dc160860718f5351e3548a2f1a9628d2004cc611ea630d47a18f090636018c35686a91a8e07cc79183c906fe349c62a83cb0012124c07b80d69a97189c51e4d4786361abc35686a906ee0f841e4837f0402349c184808318aa0b6406f8d471932127c02c80c10e361bbc3b283330c9a352a004c08305b2037c0044f53986a3d0c7848ef29ea303ec0808f2919693cae034800302953c0e04583310e2633b63d28766991b128406b4c35991a0a5c646831b190a318461a81e1040207f40fc81f3053232646938f4919d92ce63d0873096571aa459c8b310c4e2caa676cc3300b20c140718cd319723c0c0b581011e5530d618d8d11191a32140318c610d5e1ab435483c901ae0f2c1f0837f1e4a33b416a86ab0d5230d47388f4f9e9e33040f68c869e9f07a40f58ca4986b30d46934f4d800e10c261acf490926002425180e30d621abc3558299051e308461a8661187e128473e864d0bba2f0a004c3050d560cc477f87650012016402e86ef1926327c3ae8ea10582181c6504f498102020c65a4ced849e012c358867d0cf619e433880a31df2044c13d8e8d082a1742646c31b190a018c63086b10d5e1ab4354867d0cf60bdc1438c8d07920f2c1bb837f1a220f8406b8f251df2044c6768d151932349c65c830903d20204249867b0cf2016477f80e31866010c25084a301463a3424584009e8b32dc0f48c969e7f32d40f48c9299db349c79f8cec9df3073c77c4f3f85ae345269cc78108b533263d1872c991b0c6c6428c6103c208040fe81f903e63bcc04183091a7233ac6468cb1199233c4072849f1e5e05ac676829f184d34e6630831b190a3bcc184808303e607f410081e11a72334464b8d33093e3c5479f8c2e9e5f01647974f3f853e349a78ac059006603840b580691ab703046ad87049a73318418d8c851de609240f981f903fa08040f080d30d620bdc16b83771a713c0e64c8d4700b2127c0604d398d56326402c8d391e36350a779c3771a293b963268d208e7f1e6c39f4d398612020c35584990c0e2854160875f0de61c7406080e5195e14bc66e4d118d5e1ab435480c501d23bca642c6ad04ae0b4a630cee5016f321467a8d11048e016c05b82d50d621ab43548c61015a02ec0f08f0319ca3ce469c82f7062e0f246a7c3cb1e8931866428cf51a22091c02d8c611e7e02dc35686a91a9e34e418882e91a46020c1838f151e920f241ea827f0eaa1e8478b871f01ae124c0604f49816e31841748d23060e020c02d82011af23bdc060871f1e3f1bdc3aa8d749e2b02dc6a78d391e7233940708c431e0a07f433e82a707013c1618886ad0d520d0c1e44d4f990a33d46888247016e1ac4356832105ee0c5c16980251e52331c0408f051dde03946728f231a9d3c16356831705a6008479f84931dee035c1008d789ddf0c0c02d8f150181321663080b705d60bbc6918d3901060c0464281e1040207f40f98d79195a339477b805901ca030438f86f70eaa3b946ba8d10990b3c7c0b18c611e0a33947928cc71e92310c02b80b705de34e41758d2306023214377872d0ea235d4688837f195a3bbc78ec1e90295)) (q (ReplayFast.packedGroup 6 0x193407185e903c2079479f8f25199d11767a18d390bce318424c8085015602a400486b10d5e1ab43558679062e0b4c2f18025048a3ca46aa8eef01ca32bc33085f319c219342ef8bc308ba301422a809d16c535560f281e9195d34e62f38c610932021405580a900121ab469c8c93062e0b4c2f18025048a322c79480e5190e078c7774d398c0e312a676c75f19da0cca625c6b10d5e19e433085f3195230ae32685df180918c600480ab1eb1179e0048cfd18c2002405485e7199a0f5c35886af0cf219842f98d0d0c9a0f3c59545e798c2002405480ab0bce33dc3038c9100b2126404283050d621abc07281e50cc2343432685e905ae339c1528387185605ac4a845e79922016424c8085060a1ab418b82cf05a60b540128f29196607a42f18ccd01ca17a43268d0c8bc719f479183808157002431880aa8a63340c2f58d5c815702ac00485310bc6179c681473b8f4a1c4a2f4cefd0665179e0048c610d563a8468085dd1a19179606f8c2f1899178e63080ab0a621aac2ef85e31d4235b22f1cc610ad717ac2ef8d648a6307f478580ab001231842988cb30bbe3312298cc610ad602ac00485e50c0e312c68485111a02179c2f186070a611796630856b0c0e02ac2f485e51a7214c639d85310d9619bc1cb8e768e771ac435786ab0d521cea69cc0ab18c215ac3038c4b8d621abc35586a90a5e1cee5e686250cc22f222b5c1fd1e163d240558c6101520c1400486ab19ee32d402d85eb1a323a842888c4b1a36347c24c81eb0a5e030438e871f0de61bdc39d87810eaa15ac13f82d50d5617ac68c8ea11a3612640078013048e066c22c8ce9036e022462780ed1a0f012c04f456b80b6126418280c10e3a1bcc3c0871b0dde1d9477783330026188422f40ab83fa3c2c63080a9060a002435580ab1d4214442b5863119ee347c65a8d1b093e31ee0428c4b00b614447b04c5983d621ae43580c09897038c2258c2c90d71c7c37b8755050918c63568317059e0b4c1368d068ad707f405585111e1631840548305001215ac3188607114232cc4358d089143020c02d824d0df60b043a987a50ebd21ae6308009015202ac31886070d5619e429785f3178118c604181fd0a221aac7508f0b197e340c6b581eb049a127c77780e3089630da2b5c0830a221aac7508f0b060a0b5416b82d911421934195832d0ad632fc6818d6b03d6016c37d849f1e1915ae35584990c0e31642b5805b18f621aa2b5c4990c0e31640418c4b0ad61bdc3aa86fb1a1915be11783e08ad71aac38f8799018218c40f5856b03ce15bc6588baf195e2c3402580ed045e027a62cc08318ba33c4684804b00b603b405186fb08e2122c3a98d550de60f9c69c48a18a223c2c1828c590932181c31687990dee1d544508d091df3016c37d48a18d621abc33086ab11422f2437d8c7b8a5e32ca62cc2d905ae0b5404185110d563a841828c591a0633bc6b5805b0df6012c24f87530eaa1bcc37b873b0e3e1e6431682b90d563a847858cbf060a03b404f8511036e35ac24f81eb0182066407280ff19b23be463d4f218d5a3d746024e7d9a0630dc37d80e31d3134763548a2d1466188c6a34c4b810631346258c5d1ea61bea638c0ed09162b9e02680a2945f010c04f469f8d5a1aa4573862315c1117635686ab17862b8c0ca89cc8157002462a86790bf23184054830508ba3d0c78480ab189e33dc68c80df093a065c616807d0d661ac4357867b0ce211343308d210d3e3474281864d1732252c2908c0a832f00bc698806d05021c1400986ef0ee610c2055c1fd1e1611747a18f091e92002433c85f918c202a418286ab0d5202ac6388197094211ac2618e7d05b228b45198623145d39f662a8c4d18ae306437d849d1a6131c603e8c7088bb002433c85f903fa3c2c0548c6108ba3c847a48f63032e30be2508c2e832f0c1435586ff032e03940718c25184230dc73e860717811bfe24c849d1ab9065e62a86ad0d561bfc6808cbd1aba1bec303875515c22f0437b81971e991bfe7b286fb0eb234c437f8c370ef63d127b2c6ad0d5632cc681860707d22b845e08431032e1c0e3be80c10e061c92698c7510eb21bbc37f87050ef634c27b1c0091e42315463080a9060a33dc68c8c2d093a038c0768f6301aa30bc68d83e908621dcc3bd86ef0dfe1c143ac806d000a0a027b1c1fd1e1632d47a4806101ae12947b0c2851a3e3d4e3aa81eb0dee3d3638f80c09e431ab418b82cf05d60de41544d5981821c6c38f86ef0dee1c143bb8d319e9a01b222ec00918c202a403e845d18e234c26a5c7a10eed34c635683790556345418b82eb059d341e1bc82aa98e3315433c85f9060a1acc35886af0cf619c422686610a061a7c698864d129631c45cc8c0b0eca14843778d070ea21bea698cc551aca3564686849d07ca1bec2188d298eb21e443bd4c718d5a301457182b90665315602d805d1a01117607380090cf217e463080a901ca117462a86b10d5e1aac35484a51ce219846178ce119b219343038c0498ab07f403086ab0d52129473880d7062e333a61ac24505a5117633d8512815702ac182845d0df60de467e46fb849a0a0222ec0b101561d6437f877b086a0de469f40a98012318467c8c3518aa02a406c86fb03fa3d846898c71008609340fe8f0b196e0c2c69487530eb21bcc37f845d0ef6) (q (ReplayFast.packedGroup 6 0x2a6354839b073a0d841ad82b7155e11740548c211972315e15382a5196e0b5c6584c5583ee3c2a22ec05701061aa43568c4f015231541e480d303c207f410081f3190e330465780e102d6052c39687330f461e6c38287210182126c24b845d197d31561c18cb88153313c35986ab0d521ab40fc832903621c4c2f383c90152021c0ef8f391a4d313e18f8311015502a60fc8f0b0cfa1aa40548351067a0f541c0828f155619045518c4b8c4a3182054c1f90d5e02a4628831f1e4a31162f383e08e2707e4785867d0d521ab419080ab063e179c1e48713070130ee0b5816718ce3c9462247298e521e943834c37996a181c65f47559876308213ecf0904fa1d7419080ab063e3c5c33e86a90d5a0e040fe83c907961d5422582b08eab28bc3aa80d9165530ae33c86a916c717d43244b2b894e035a517c301060633da3aacc5506621da43d08755145e35d467e4a2f98aa33dc68c82850bc234823ccc32105611d7e259858c8ebb0c84055831f0d521c24389c28f1dba1902384c28f1dbd09f678483210d5209f4055831f1e460de42f380d303c207e410086490c8a3d24325828f0d5619e46488cf7199a34242fa80590602039475085e9092e340a0c2c49b092e061237bc0e7145d0ca60828f2884fb0ca437b831f04fa19e435485e701a6192422585f486531c2437b831f1e463c24194831f060609f402d86790d52179c06982010c92191432581f90bea3d2421687130bd215ac24b8d1e8bcf1aa435685e68e270c7c181805b0d52093477784930c9219142ed864b1d321bea384c6f7063e1aa435681e10bcd1bde19080aa8de733640f28ca08ddf355464381e3191518c60f08ccf03c6079465a8f0b192517963d1875c88bb1aac750845d193e00bc0b580688ad71aac68d8ea11a3114c618b86ad05a6091477743d78f421d52196c747032f1e8438441859a063a8468040ab80123184355867901520c140558185032e340c64885e51d4201642fc8d01093a3d643778cf701060cb46668f2301aa11bc0138f29196607a40808b62865b020c24e8059060a1ac435781e50cc2343432685dd1e4217a20cbc0ab001219f41c0805b065a06140558c6101520c1400486b10d5e19e41c38531054a19842f98197194230dc6b6864d0bbe252c0b58cd91e460c5c68d8f211cf9065e15286ab1d4215ac0cb8d1d185e3d0a197c35b06dd065e3558ea10ad61bbc1978305032e193434f82b91a41065e1c3805b0d52303444b894b1e4218a46168d19192635740b38ccf18da065c0f98f2307ae313c0638d368a630cb40c280ab0152002463086b10d5e19e433085f30a6233bc67986ef0c9a177c17b8ce91e423472298c6790ce21ac42e982ad0c6214c437782f70de619343108d2105ae3472379cd4705ae0b7468c8c4f1a4217ac073804317e6028c2e084851a2d1bbe35686ab0d520c5c169802908de034c2f3c383079114c6123805b060a1ac42988d6d0bce0a0468e864d0ea20bdc37783170eca178c19980e519b118c63558ea11ada19342ef8bf30b8211246a845e785aa0b5c7848d1a865f038c06f8c2f18310cb60558c61015200241968c4b19210cb600480a9030a318435586790c623a842fc832f0d621abc330832c865f002433c86ab18c202a40c285e701560cbc02c86311d4217e40418305049a35d43a986f30ebe0b0435886af0cc22cac615832b1aca17ac60246318d621abc33c8d030cc217cc6158d6c865f318435686a90e260cbc68d8d03062e0b4c2f183c9048a33640f0820103f203946b58cbf093e0204777432f80b2318418286ab0cf23a842fc863101aa0c5c2378cf71a32009c24e85eb1e522ca444982851e7e1d5437b871f0f320304197862c8c631aac75086ad0d5219ec31883c88e271ab435586a91942324c18b82d3079200a4069846e8bcf02ac00485e68c63080428d45e787063d6222ec6ab1d4211ac2418c56865b1aac6818d0d1d42193468085dd18090ca607280e318490616054800918c2179c31881850c0e1174072832907ae1c4a194c45d0bce06141268c610c0e016c04280a9060a1ac43578d750ea61bcc3af82c106520cb43308b3088bb31840c286071a7218c42f38499010a02a4182800908ba07840f281e919c20b6438983d70d621abc33c86610be62cac1958c050bbe317c7928cc496571aa45948b2b0c4a2cd2670c24d00b60b043af86f30ea635d2389c6b10d5e19e433085f31856338222ec24d1ddd061669c86310bce016c6308499010a02a4182845d1e1206143898ccf03ca030438f86f70eaa357461682a51a4233a42ef82470501357602d81e501821c7c37b87550e361bbc382816b00d2001469085df05011c4e63080a90156021424c85e70c6234e422e81850e263c247a8805b060a002435886af0cf207cc79183d7018e0e1c11c8d5d1e4a07246278c6d05ba33a415286610be63484616864d0bbe059c4a54d5d810a3cfc5b1c0c10e3e1bdc3988152830b3c2406c80e501c6037c6678c2d189e07cc1eb81850086028c26082408e273c245b181e51e7e1c4c6674b6380b60c1477285e88e273c240fc8ee9020a31b479881b700b60c143548f25189e00dc04587110e261bbc37987510ece0a1419986210c4a28e222ecd390c62179c02d8c610932021405580a9060a1ac416a8f4308ba0bdc1528d21185a) (ReplayFast.packedGroup 6 0x15c2b5872d03fa0e5c630830901821c7c3d087310eb232943628cdc8eb300b462f87730ad607e40fe839718c20c2437f872d1e920784355852f185e3a8466c8759194130be3b981f9005a317c7a481e119ae327c3acc16b1e5d1cb606980d10d561d6468e8d611a6e1cb22b5c56b0a5e347a3b9c20103fa1dca0a6cc9900ae05ac0a64acd805a317c0fc8777815230dc663445f8c0e117a3b9c42d0cf6146a3acc6a915c11d5e3548d208e67015c6ac472d9d4235aa37fc02d01a6034435486ff0c8a0022391c16b18ad1bfe35786b1072e1982362c16b19d110c637f8d69092a35ba1f5c71b01810e5e01680d301a209fe354828f0c91054e0a980c0805b07f401641539df60cd2016c201005a07e40f080d100ae321c6488ca50102054c686839719260fac656830b04fe0fb407180db1a22325a1f5c02d03f2321c1008ca501a61ab40688397192632441678d0d02a602040f080570d52192432285db07d60fb41818347192d0fb67868280872f00b41008ca51a1a32440a981f9190e02040f080d301a2015c3548307072e32b432486450bb60a043ac87910e4603041f5c0e30cb6325a1cbc02d19220c1c1008ca51a1a07e4643808103c2034402b86ab0d521ab42188ca10a5e181c5e68acd0d8a0e5c2f18c8b01c2030438e87a50f02117c1f583ed0cdd10c60a981f9190e02040f080d300ae1aac750846b08de327c2388027003a0f8c1f885eb193a00d421887730eea1ddc3d187a50f421db4378871f0812005406084f101fe038406d8c651916311c64c8183039e04fa13fc5df1951054e06886ad048a09341698c92805b00b40a481f901a2054c2f18cae82a71cb4016814901a6034435485e302a60c0c183830b19a2333c6728f09068e19120a9c10103c2015c0a987330f361d5c13f472d805a052406885e3199901a602b80688e1b065c3b4407180ae01c2016c16b01c207e40f08057185e1c34659808119d21cb439987a30f361c143908cb1018200b46738069806601a2016c0e1018a015c034802d005e3134625809f19f20bac5174cb1830a34e2386c16b01c207e40f08d4719d632dc3868cb105a2340c65a470d82d603840fc81e101a6034402b86a9048e1cd4386830b0f22331c3ac8d2299d707846a38ceb02d6038402b8ce90e5a1e8c3828cf518a200bc0344d4782d60384181873499eb015c0b581e119d21ccc3cd87570e5a1e8c38280e101a603443548d470e6a01a41858005006633d4691c2830bb6192267acd2305a233d26a3c16b03c20384681c3070e6930be61786b3040607e40ed8ceb80ae05ac0f08d0319d21cb43d187050e661e6c3ab816b01c2078406980d100ae1aa439a806906060c1c1858005006633ac14182e70bb619246914d0382d603840fc81e101a21cd41818307196e0b9c65a4c2f8d66080c0fc81db036e05ac0f08057196602040808ce90e621e8439e819b1a8e30bc6814d478a5e34e61008d089a2f015c68b4d3781a603443548495093235846bc8d218bde192261ac057006a01aa0c2c6ab030909fe06886ad1aea09fc61a8cce8e6b015c38687910eb209fc00780051e1d1c3602b870d0e6a3caa68ec49f1ded345e793871a9a230b9c6234d0d8d56125c24d8ca11d42327a3b1c7910ec533ae3568ceb1e7a344a168c25105a11df63b5877c85cf1ab417482ce85a31ab417382d09a0f19e4354845c99e7015c06d8cf29a03059c63a4cf3811601ac677c1970e2933a6080814a99c31aa43568c8583f231b618883c8857f020c15f4c5f8d5a248262bc05701c2079410a814b16721d1a61dc6ab0d5a06c43598ee9020a077c0438c55187631940b88c8a989703ac1778d0698573ce465b492184ae0c5416948bf917e047409189a0917f248409288be95c3196c32248f989b2148427c48d38c3e17ca3aec72301811c2679c8f428d4332642f3cc5519710d861ad8370852b12cc258851a84fb0d6c1cf40a9852a02a435486ad189e02ac1b08cb70eba32cc02d830304fa0f2476f80d303e6176c3228caf050a192c0728e9884fb0a540548361196e1d7413e8f430156313c35783cb0bce3c5c68883e103e62caa2f3ccb30606016c62786ab0bce3c8c06981e1040232bc6158cc101ca3a8465f8085092e3bfa14ac0a90cfa1aa43568c4f11f20a5462a81f90bce0f241c0834306a20a3c51a8641189628b2338c3d519710a5605488f9189e19c4357829506860f541a88f09146a32d4384828f0d42331451685ff146d1c263548cb3060e22842ed86250c8202da14ac0a91e7232bc62786710cfa19e435486b10d5a0f240fe8c87052a0e041c382a1054e0e246108cc50ba605ac4a088d312a60d1c3008950852b1ab462786a90792080466081fd190e078479c8caf052a0a743848c85196230846308cb51e92127c1848f1491f3313c338867d0cf21aa435886ad14720d1c1a18c13079207e40fe88f907020a541478cc50ba630242fd8bfc91f319c433c86a90d620a841c48cc50ba630543008bfc88bb17cc2fa84b10c8902a633e86a90d5a02a473b8c57189e117462a81f90bce0f241c08351051e2ba457086411895117662b80a919723ce465786ad070e0a9c1bc845d11f1315e05482d50d5a3c246278361196a32e41c38f2306f2315c47c8caf08bb321c0b58c2086c3313c0fc87130bce349a15bc25105a1)))) (q (q (ReplayFast.packedGroup 6 0x14c60a98295016e00b435486ad06360dfc1e483cb18be1aac79c85311e6206d43b28757036e03ec2568a2f06123182298c153052a1d0c05b4295805a19c46548aec816f054c01686ab0d5a179c14a81b5004e11bc06a8493095a02dc38d429582a606162f3814d196632dc18186fb0155054e0a680a9005a1aac35486ad0a62317c18d83c907960dfc0a987590ce23cc40da8aed036e03ec79c827f145e181c63041538a6200b435486ad06360dfc1bb83c918be1abc0a982951e621a8400483e104560612350c6ab0d5a0a5401681b501f63cc40db86a907920f2c79c8a2f061209fc63042958d5a00b435483c9029a2b8465a8301196e1cb433d829482a714c401686a90d5a0c6c1bb83c900c6015c35586af0ea23cc40da832901f61d941f0822b01ae124c35080c1010602140a946a186ee015c38f87a10e621a84680814a8d430ddc0a686a08ecb1aac356802d036a03ec79881b706521aa418d837f07920f2c62f806300ae3ce43ab8c3b145e032424980831e66030463380311a2d1d46298874386ee053465c45318cfa14c43388c5515da1b1667083d5070119c607180e1029a30ac6574531805a1aac33e86a90d5a14c417f83c9079619c462a8f31036a178c1c081b7004a03ec1ea82d30d8a28ba338c6ad005a1aa417f83c9029a32cc1818671196d14c62f380ab0e86124c35586ad0a6200b40da801f1e620ca418f8c2f01ad1d0e2988c4f0e371aac356802d036a03ec0128f31036e315402b86a90792178c16983cb187628bc04180c10e361c7c3d187a10e861cc410a814b191514c62f3814d196e32fc6598531092e12646228cc08a63053465f808500ae0304298871f1e3e32d22f3c14d005a19f435486ad06220f241ea85e707011bee3558ea1029a00b402b84ad0ad6328401383f11dd232ec65b8cbd196632d401a80e300da1c143d187510eca1bea617c6b301ee03b40ef4aed805a03840718f55185d1d5e35986ab0d5a1d5a570c14d0eed28be6498723199d1d962f08cc48eaf3cc40da801f020a035c07580f503bd10c679d870484ff129c5704153829a00b435586ad197e346c7ad81b4829b00b40a680d901c2038c0a98cd10156061618f84a71e462bb20a9c14d01c2334a0a6c431015605342498431005a1aa4356861f063e0f2432486450796192c0a98757051e02fc622827f0eca0614684476580ae30da13fcd2d092e34ca0a9c31f0c3e00b40a987571a36125c6228d1e82a7124c62b414d886202ac354831f094e192414786a9063e10c401686ad029a09fc1808765094e191432583c90796187c0408057188a34240f581528ecb053413f8301005a1aa43568335863e0f241e580571aea1d443d18765066a192c37fc4a70c8909fe18f84a704fe05340168431063e129c37f86a90c92176c3ab8d1b0c3e02040c980570cf233dc62285f5145e21ac63d8f4e98b303b40524c4d81da027a0a6c431029a02aa37fc3170dfd05362188081005a015c354861f094e0c7c37f86491a26176c626814d19f231141838c591a65313618f84a70d52192433c842d0bea0ddc69347738d561aa45e88bc90c4e2f0a05bcc99016d1b16517830719f110c6016843100c60c3c362849318c91b1621886c51e7232c2362c431061e317c0318c4d1e720dfc3b9808100ae327464f830901821c7c3d0873109461b1264fc4a7094635a264ec4a31a313136218842d19591dce0168c648e5b1dcc32246c5993e1b1466b4431805a19f435486ad06220f241ea8381189a33941888c611a3a126439684310a2235aa626cc4d0d5a0c4401686a91939313679c8c4d094a33a2626c6ad062200b435483c907aa31342518d3e99a700b435483110d5a0f241ea8f3919a531362538c610d5a0c4401686a907920f5467e808100ae0c2c6264ce983d6078c66e4ce7860e35d2672c49315c11e063ba87a50f01336618680d6869b0d3406b4ccd809a0282622cc610d520c7c01686ad07921aac3578e7118892b863548ae09963064c1bf86ee995b19ec1bf851699530c443964ca18d5611ba64ec3c907aa03e4576cf1701ad1a7e32586a90d5a2bb431286ad0d3e2b8a64cc305061633e2648c063061e035a5b1c6790d522d8a643c31d0ead2d8e1898b6298cb03e406b4c5786321bfa570c31315c10b9e18682e68e5b1aac25080f90e5a11ba628c6230c4a1a7c0ca89ca989b17ac4354c4b894211ba623c02f011d1d6607080e30eb233623abc4ad0d5611bc01186a90eae1912399c0e3092a1cca61bc3351d2e35d2617c0e301b63142566c0e309361784399477386820f5478b47599e7234b237fc6ad05a6008437f47578d561c7423546ff8d621ab416782d301ae094437f472d8046035a38ec4cb01ad1bfe07682fc8ad71ab418c82d300521aac256846e872f0c64169414d8d5219143ab865b1a5500b601681f503e219ec28a402d829a0384016837719a5053601681f901a603443558773029a32f47508757159905360f98201005a317c0a6839718c20c24779414d872e00b437f87730e5a0ddc0fe8c6103f200b462f8f4903c2015c060871d0f4a1e042b586ab0eb230bc750814d0022040422f8ca0829b334c0fc802d18be3d240f0805701821c7c3d08731029930be3b98d3e8eb300b462f8d148e4b1c94060456b83e608043b986ff03f200b462f8f4903c2) (ReplayFast.packedGroup 6 0x20c3088887112633c62d6860e99db136429c4ceb80b61dec6a58f131e9a002c1404ce981d2035a62ec0f718b9339e1f48ce5886e10c40364ce183ea03dc2984cdd806a335e071806c99a7156c0ef4cd180860282667c4a70c8533162c18cc189ce151265dc1f7021606b265cc61b092115062a08e58996f03240638644986f022c61b82168f2b1a1474587949963139c2a785730a8932be08281ef039206b2088c1ad036204442a247a585ae09243d24cad83e20f641204ca98d7e169a652c3130c61328602782ae993f16ec3424c9d8abe1b021fdc3fb07f21a1264cc4df0a05228617888a0992f18e43624c2b89b214ca141cc2b0505324e03081fd01ad322e2cf8240990f01ac63dccef0119197e32d83568cbb197c32e86c098cf16ac2e34c6581b600bc0354c6186123d3262ec59f047d315e2ae86c098ab0f24628c363074d0eb61d680d6988f0c4410085e2988b08046164c4389be3b6a61fc3e5085d30ee0fe806105a130de39d874498670df43424c2f8606177c326862c985b0c7c7434c2b9a5210d2613c72b0e2930961ad83988df3052c74786f898430bcc3604c1f81da075424680a098332ce437d4129865e04a25e0c3030bbe193474c828096c71d6c3be843295db17041354647863e191a574c02504f52b8627a812a959b3a2c13d4a2f8142053411f48a1891e028a435c31f06691e961808ced05811e8e20d86171d6217423d0ccc90df51e7e59c814a87eb03dc11d43f387ea0fcc342479d9dc61bea3cdc6db0afa1b123cbc0df00720b743c6479584f61e4e2d9802a8f2305ac37d478d80fe3c0a1f6c05b07d91cce04287328f170c0c566478980ba34c222fc08508bd1dfe03f8cf28e430794390463180ca18c23bbc1e51a8d1dce03f8c4680db015c036406f80ae01ba035c05700d506660408198811f01fc04742c181060b020cdc081033510ce02e8432811701fc045445b810a116a217c05d085d10de02e8436886b017421a428380b60a0a142c05b0509053e02c814e82a301640a8414b80b2052a22cc08508b1023603f808c8587020c16146f58f421bd23b8c7a10f291dbe3d087888e9b1e843a6472b8f421caa1f5c7a307d51bb63d186ec8ed71e8c3bf47658ed61e7a3acc76b0f2d1d5e3b587928eab1dac3c647518ed61dc23a7c7910f391d2e3c8874e8e931e6c3c547438f361d22378c7a50de11cc63d2876e8e031e943a540158e02005237ec6fd00291be637c80148deb1bd400a46f18de20052376c6ed00291cb602d8ce68df7040402c8f1c8de71a1c75546a78d0e1a9a377c04f1d451b563438e828ba71a242e946c58d521b52282c68b0a09151e35585468a931aac2a4454b8d56152a2a2c6ab0a89174634485d08bb31a242ec45d58d1217522ebc6890bad142e345850a8a0f1a2c28345038d16140a284c68b0a111a9634386a48a9b1aac2a640a988a202a2016c02d18590f560168c3e85cf1b6c36042d1863e2caa13fc6170d81054e0bb8216829b123c2ce40f18c360bda05bc58d09ce152a054c67d0152315436240a9862219f435486ad05a20e040fe83c901520d0c78440a985ce1ab418886a90cfa0b441c081fd07923ce4359867901e2076c13f80a9016e14440a985f918c20d4435586a90dde0534354819513ae31444e9414d8d5a053205bc0a90d5a0c4435481fd07920c4435586790d520d4415180b70be631841ea852f0ddf2f343b9862517810f566848d1f18ba33c46bb830705b6177c45040f181e219f41c081fd1e2e0c4406b83d503fa3c121eac043096a028a13fc67d05a20e040fe8f170622178c1ea827f0eed0f5635683110d5219f4168838103fa0f24355867907aa0d4405b85f318c21dcc31186fa87ab14bc13f86f285cf1c7c168c2a705a21ab418886a907aa0f241008321005a1aac3aa83cd16190b4639686ad06221aa41ea83c904023ce41bc86ef010a1cc416882e71e120b54153802d184230943aa8c271832040401c81bb01ba022c0cd87110e731e8c39c4731854e00b4616860704fe310a396c379005a0a9c60f472380fe037c16e803901151c8607e816502951bce3798d1e8e3f00b461940b78d5202da38dc1030a2d1c4e22085168df718845e346f38c0e35e2140c05b05011a860f881f50a291a7e34886c681831c84060467180b621aa318c0f90bcf128c06b45e381f214c625280d6866b12c406b4295867a035a0c2c33f01ad053634f8ae8816f341c320402d8d521ab401680b7030a0c6c1e483cb06fe053414a8f390dde0cd42558756852b05340c2802d0ce1053614a8713030a0534004802d052a0c6c0318f310d5a1aa41e486af06ee0f8411580d709660dfc05b8c9703da34ca0a6c295030a00b435486ad06360dfc1e483cb18be3ce43ab814d066a12cc63042958e86061601686ab0d521ab414a818518aa06d4013846f01aa12ac1e485e307960cd20c2c185052b0a542f385310155053605b814d015218c430386f28a6300b462a85e70d521ab430f831f0792178c1e58c45066b1aac356802d036a03ec79881b718aa02dc19a872303da337219acc8b03ce329214ac5e7016e02b405d814d005a015c35486ad196632dc14a8f09062e0b4c16a83c9048a353a14ac14d016e02b405d802d0d521ab457083351969054e2598b62816f00b40a98295016e14c4338cc870011)) (q (ReplayFast.packedGroup 6 0x13a41ff86849fab150c7394fd38aa611846624fd18f363f3e2be831f078e3f2a7e6c203079d3f2e7928e5a9f9308241e74fc783260e6a7e2c4ad07fe11a27e1c57d1a2b137c68a47d38fa61fec45d812313391fee08e812512391f4e472896d023e29ca3d7c7a90f6a04943d747cb8ff61f2c09187d28ff7047c08e87fa9f831ab43604fbf8c661b127dec68f0d2d3eee26f86849f7318047734fb78dd21b027dac5ad0b853ece33284f89f6318047d7c5c51f5b198c34c4fab83e63c3a320c31f0c813ea634686969f4f16c42e84fa58b56170a7d1c08908f53e863118f109f3f159c2994f9d8c4216bc3044f9b8c36027417c4f99882210840154f97809a029a7cace2f1c6e181c71f4f93888217d27c8c07d05653e3e7208dd105b2391a7c6c67f0a353e2e11a818a9f1308d41f04f8780fa063a7c2c4070b853e0e30886c09f0301f4220844e9eff37846ee81bb1b553df608a8f768ebb04540ee462f893218bc3a7875c9ef7377c0dd8da29ef316b42e24f778a3a34e27bac4550c113dce22a860e9ee3136428f812309f13dbe270854a9edb1b5c7554f6b805e339e24a8ce69ed316c43424f678b5e3d9615c860a9ec7139c2c2854c9ec313642b38e669ebb15f42d34f5b8ace14d2677c4e70a951dce017806b19de1dca7acc22903b53d5619086529ea7189c7764f5185720e627a7c6b50d5e0da47a4c68504be0e9a7a2c0f909a93d0e2a98d2a9e7f021424b83ea9e7b03ac17480a29e7303d47844f3381ea3cc60fa80d68b9318042e44f2f887200aa792c0611e493cb62d685c69e5719fc2fa4f2986560f32793cdb302de3672792c0650a313c8e25886c49e430b5c15f4f1f8a5e116278ec04f02853c5e303845a9e2b13647334ae1807e2b82787c31701ad3c3627a85268e5313d4394806a9e1703f40808d9e8e531ca4095448f891e028c30a84d4821f043c0da4f0983e6035a782c0591e5906660f4879f0e7a0662781c05300553bfe12482db057d3bf636d86c49df71b841aa4ef78b6e1a12777c30104920b5c1604ea3893a177421b42cb874a0b2a679c6630d8d227e1e483a318a90bc6178889b81d6028a44bc561013a077a43bc5ab0b8921a637186c0905b155c36047db8aae140a0a3c105035905060a3801902811e9e31186c88a7314e444d8ea30dc21e9c43b47bd883617423d3c7a70fb6020403f87bd03851e9e3d38eef10ed1e9e04280810f4e227c4168d5910d1224e33f85d0905b155435587a7113e02140418893105a385c44b482d8a72226c34386df19e61b023dec53911363404105882d0f7a0e4637183911cf53bce62383e09ddf14e444d86e11d453ba636f86c09dcb01fc0418edf84ce0b8a76ec66b0b8d3ac607680a29d570e4c73d4ea38a720d5444d4d098aa213842824539912614e46844e9989c21422743c07f0106348a73bc1a703b92136211850890831b9c1a886608a73210443b85390f4e227c346869b0a3a21346a8c41d1a23137c28348878a3a1a6a420c5391a2239dc42688410fb6354444385210f7939de20e850a910f08a473b48418982344444387bd108214e43d3889f0d1a3a1c285884d1d2f148434d4e87810a01fc68f4887910e39da741c6e50d8139f630f85650d8d39de29c807d070e064272cc5571af3137c2824d6b8846142a40ac1571d09200621185d68a73205443481150102021429c866d100120562738d6b10ee04542a787a7113e020403f81c50fb635e440a81a71d9a15942a34e178c4618326bcc08101060e726b2c5551ac935ae3d3889f1ad621346bbc51d1a9d35ae08a808100fe35ac0e287da9aeb100c2814d6f82ba14526b5c7a7113e1a3409b87bd1ad3148c34d4d65834e151a6b0c41d1d59097612e825f0d0935762da802a9ab3159c29b4d55810202146764d518f4e227c6a7c68d0d35351e373835107c134fe18b83c89a7313e469bc6650d3534c610885989a27198c2e1480186e22002686c13b0a111e4e2da87928f4f1e9c686858510d134363d385651a251e9e04080851a6221a46868d3110d234dc3d386d711361b6c43b86b90102021469c85230a0614143de81310a2a144c75d841902b605f473981af1c2d34e63d386d7113634e41df88149a730204041839f0cce1a6a69bc081010a135c29c4d319a62224a699c4e10a8934c63d386db10ee1b7441686b9010202140418d010c1e1f6c335839f102a34b60d38d2b89ce151a68cc61f0d890d3619d834c8f4f020404287a709ae346429c88689a3b1b1431d863919e9345e31d80d6910f080c040807f03851e9e68e888710ee15f436286390c7634443d384d301ae07e42a38d1710d1349e116821d01ad348e19582e09a3b221c43b8d1710d232c444388770aee3472690c1250389347e20184789a3b1b142568d1b863e190a68cc88710ee15dc362861f010a020c30688929a2f221c43b8d110102021467685370a7221342b284d71a2b144c22385029a230204042854f0aae3442686cced1099221e4498081010a020c443860f0cd214e468a8869105a155468b4887912634343548d03110e1a243604d179a021f6a68ac08101060e741d788149a27020404285369a23213467688689a1b341c42086171126342668188869a0f021403f84769a0702140418cf09a03020403f8cf9841e070a67bc4a519eb134c06b4cf3810a) (q (ReplayFast.packedGroup 6 0x422684485d6a25704947bb512984c60dba893d081032634aa0d5c4ef0356151a892c08705f9448e03e82aca243445488fc4e70a25411e82384faa23b4454289511b824a34e229dc53b0a2544666bb8aaea22f1ab41b18ef6a22b0fdc2548468a22709d417b5111835e3142887c1930a6d443630f8f10a2170e9c0fc81aea213032423751079d42441626f8512a207068c0ee50fb8aba43ea880c20b0b3141ce015813d20e543fe08185149a1b15742128d0ca1fb041409e50fb8846140a87cc115210143de18b90f583f20f22879c11506c143c60c9827ca1df009c00e8142a1db198c30750eb8a3a1a72874c19303b5439e3468e969f732fac7dc8bd6898b131406b50e58d0e1b8436050e389d200aa870c32107a5437e750851309d2312a47cc12311f1437608a8370a1b719b41b7421981ee086406b50d9851e17da86bc225028543560cf81daa1a703dc0ed50d18dba1b12867c12506c1432e2568319219542f61ff90bca0ff0c3483f50cd84be09442e950cb85a600a423750c98bfe1a62863c4eb00553ef62ff8fbca18b106c7d350c38c4a3bc2860c1f7021606ba85fc4031f4d42f61f885d0a177180432850b992a2304e0ae851897932f2460950b7a0321a6285ac41b210942ce09290b1841e071a857c5f1215b19fc28950ab8b5617ec2e14bc9a1422f22854c4d909f5429e4e98125173d429609281231189428e2758684a14313647cf509f97d2159c5e54ee98d0e3ba284ec44120c50d261a482fc90d31a1c434509b824a13e284cc2790bad425e3008fa8a12b19ac1b8509393b204945d250918c4a3bb2847c1ef01ad423613183749f733ee45f3508b824a0dc2844c5a90c1d421e0928374a10b09d42ec49078416241a841c12509f9420610781c0a0ff0c64330507d83de08fa83dc34505f941e665d8514a0ef13e4823c66d06e140a618c86449f77147428f88ec9ebb148c34e4c3781ba30da3c6c0df0f193ce62fe90448bdb1a442f64cad89ce35ba0a9c0e102a5023e07a8cac807300e40474ee58d163eea247c0ed091d34b61888f38998f1b6c7ae41998202066222fc49908bd1dfe017877e997f155477247ed8aa21fb265ec1fb208d32d60fd9038996700dc8144c5f8bf621da62ec5551a5922860fa8c5c902303b4450472180b21c822b5c0810d56021465f8ea1197a020c65a8c5f196615ac6638679102141d635586ad20e307e40d84fbf8db23efa2a0c1fb0a81307e0248c1e907f20fc83880a2a0e70fc428450718036007416680d508d141be2f580049dcb069c2a44891894211a2444c1a70a8e211e34183a6908b0204041827c907f031c06482cd005211a2414c4b30632035a409c5af0c1d20462f585f90a711fe61338fb08fcf1f9c3fc47ed834e41423f3cd07010a01fc04187ed0c32184430b8843108a1f9c70b860f0cd60b84195881f1ea220423f6c84700fe020c41f861b0c261fb4446888905c20cac4148081010a020c70b860f112219ac1cf83af1025211e772906f0c36211a837cd030fdd211e6818842902320441d788468ff3341c3fc48058c021a723ffc5850d891fe63fc8617100a340c3ff506d8d6e0d52835c0e3000941a63418380a0cf0f942194789895a0c643214005800a1e22832c4b304021b4c2c6506389ce161428950618b0a34aa82fc04f02892b6630085ff15b12fc630085ff17e141762038f2ca0b7155c282505981d60bbc1ab50578b6217c282acb9b080e2d92616c05f01ce30b2668c0e719a1414e022810302f604fa828c4e10a8d413e0fd8146a09b1a141f9904b8b7200aa757c51d0d2d095e12b8eaea093097416950478956150c2c6501d8ab61b9480e4753803a0fc47ec47018e021d4a822c68f0d313f6e2f58fdaa08715840ef50418aba142281fc1cb014140f62ac82e78d520b9a81dc1151cb140e62a181aea06f19d428d50359e56145a819c0fd029540c60f6814aa05f157c285502d86560f4a815c59f1e4940a60df80dd0119409e2af8d78a04b11cc046412b806e037409550238cfe1422810c06500c617d2047c2dd011d1d5e3088fa68e4b1c943ab85708bdb18942f64f8d80ca01847c64f05841e16621f5c0e306060fac7828705000601aa77cc26706e90c1e1838ef8a03f22ac1958834a03b18543604ee180ca0184770501b8aba326280cc66706e1405e2ae850aa02b16c42e950138cfe145a808c1e50e69403e7fd8854a01b15746bc500b8cba0ac2095c1bf0255213626f855d1099402634686c688b30fa422c4ce589b213da613c6830a3504ae0468c2702550016009800519c9401e30885d0a00b00d4035900388161cc43834ff180c2017c7f850018e0a3ffe79d842e9ffb18643604ff5824613f2386c70d066537ee06780cb00ca01847fa4d9780c6018402f8d971bf605ac70d4ffb80ca01847fcc4df0a2d3fde34886250d8d3fd62c684e70a2d3fc66f98ff11b06018402f8ff382ca362a7f8c0611be6017c6c84df39be605ac0b88dd69be737840b38df29fdf3fac1c480cd0196018c03083810daa0d8c1e44fed8aaa069c0ec4feb87121bca3e5c06500c618cc2fb47af8f961eba7f4c5550d813f9e30c85d89fcb01940318fe38b6217d2771cee302a11e263c482809fc319fc34182609fbf15540ef4fdd848e3f6e18582809fb3050c09e855f0a05325e36c8c969faf) (ReplayFast.packedGroup 6 0x27de2e891730bb126ee22a853a935f157c64c495f822a42322e4c5ff0c9d0dee62e837b12be44842288ea1137626bc5d38f9d0b922e724d7c451134244845bd8ea10b9226bc5bb49d78c2e43124e9c6890c2e463a4ddcb871d4226bc2e48b82935f11447ce49a18ace3e7c33286ca92bf1fb488345c98b62415c2fa84ad063a191229dc6230c12198c364437b877e0dec890853b0b9226844dd89af12be0ea44fb495f88a228e48508a1512be04944eb81931a56154c88a8a26935f0ea489085c90a760dec4d089bb08a2282c13389d3135e099c62f8f2922be2ca24ebc125210126be2289087135e275a4e9d0a713a62f24598914116d2154c8934a0b97fa270c5908bb9024a42048ab81931e862d724ddca21137645bc5eb49a1973e282c4d08b8f04ce0ea458082e586560b921bdc3bf06f51d761b9875d05c52bde04381dc8ebb021c3ae4a35822a080c0ec486989ea1a721bdcc5d08a244842e4853b10d228d457b8ea1166a2d545fe826718be30248c485130a321a9433f837b0be92d568508d7716aa0ea45864b55a1420cac1e982111d8624b257bcc5d179128d65d18c5d08a23a848a78b7890d3448429d8fb917d21b8e1c486a48a770efc57b86e307e2100c2e4912108a22db488a846d16aa21a451a853b23a12d5651089bb227e2d525b6c41b0dc52bde37183f108fa2bda59ad18314712bde62e846c8dc70efc3714989865645d2449c5ff20891b8e86f85c92242114444991110dc644544348a35166a14ee1d4911508a226240928af70a76449a57bc9f722ae2bda4c4c95f13120cac329861f0c4a415c4e54b359472275c8ab8b6c946b28d485389d316d202240e3820b217121a65058b4322ae2682371c8930aa6185c888912121be17243568d75226a1b8c60a886913ae04942a9912716691b8e89085c921be224c88885530c2e35d489a86ad0dc621a44ea81251a56064c0e0820b195a254a371d1112242172486f88930aa635d430b91992236474c6958193195a1b8a8e9c6171f4e257c4c489cb239f0cac3128652a3331ab48538c1113a634ac0c9908110d22cc289ac6170aa61ab45d0913510d22c0289acd2b03262684840911b995a22fa6bac6171aea14748cc91352236275a89ac6171f5244d42ff8125218a272a8ccd0a7226935d65cf8d7517454446449912121be17242288b8517ce28845f589bb2222455c5aa51118d5a154c30b911117d23e9c5ef8625233228848b6c32b0ca5444609291350a4245b2449d0df2222185c75088930a2546fe1b18ea6a36316c42ea50df98ba437a6bac6171dce353c2ff851d218a2e5a5e4cbc9173d241e35691b100551b8e84089070381172688387ed0aa213842a381930d16448422885c923a646fc8e78403083218746ba84750dc62daa6bac47513291b8e6ba86e31f8146fe88387ed0aa213842a3819308a23b6c8df519990d22c624ffc2dd06e9172689091070fda15442708547032611448e98503080610648cc847516ba17244ff519996d228d48cc89d2a3a710748e751d188ea2db28e7d1a7220d47361f8846ca3971afc28145c984ce17228e4c6170ba1471e2b386caa38b099c1ba91c1822a35e287cc6131dd135d687c855109c22c848e089f704ce0dcc3358d750b8d470e30a8fc0a383045468451bf96aa26ec8cc8a20a37b16bc5fa51bb8b721a128d9c67f236546e61b1910ba21604141d351b794ba2a5c69888ee9d4f3a9c1d34f2b851e3caa8dac55d084632628d9c2910bf146c61b4904ca35f0ad430751ad822a46928d5c6ad06c63b928d4c5b504de174a8d3c4e10aa2140a8d2d0190d352d9e346868f16cd4576308915ca34716d413885d2a343099c6ba8f2ca33f100c7964cf9811233e28b8c28f22e146761f88890a337353c72a8267144946660448479038a100c08a8508a32f2fbc8a68be2a1f343e46845195822a14128a7d14f1f3d45961909164a327101c672474f8e9e1dea76ecedd06dd35de5e58d77175d46265578a39182a46245f549af937642844d75191880e13da8c7c6ad1cd14636347869a8d3f189c34f436d89ea0db4796518b83260e9a8c4c51d230f099c72a4d39824634e28c2c263010e0ad417d5183942a4284510511188d611b406a80d30052009c166911097732ee48508bd6a243448486f518184ce3de2885c363221545fe08f88eea2fb19cc2f8517b894211aa8bcc407208d45de28e8a8e85cb0f4c8bb82e49abb17642e984271ab945de0df83748ee31dc47a65175841e0f4a8b9c6811d5145c61b18380a26b13e427e866d080644d41b950d78b6244da049c09303b6435c0ee516f84ce421a8b6ccad126d45ae1ba83710cda199c27d85c10d3144862619120a2d3057472f516786aa2ab28b2c20307a5458e55a8627154d06161a98184a2c31104289515f8882447a8aed0bd1121456e78891598c3e43628abc08908ed455611a85a6a2a713d47965151880e33c423c82db20b922262aa8888944f27fc513840709f6453e26b8512a29b16bc3138608a297187c42051498cea1b028a3c61f0bed451608a8d38a0ff41fc166514381120b8a8a0c407227f022423c513d8096028289dc34705ed44e619082f69a3334643045137851e17d289ac2630bb144ce1a3911287a3083c1d3819319f20f44043832105f144c6203912f824a411a896cd4f155d))))) (q (q (q (ReplayFast.packedGroup 6 0x47de03e844ea3eb1b643198fbf188e19828f9c76b0e2147c615a915ea3df3de432882d722bd47b65f48bb3144645445ab4c4b804a312a8f5c5650d9547a60c981d8a3cf18947164ae9809e2ba2679ccf30c15454622a9150a3cb159c1d381930d96478e3328534a3c3110486c51df8422165a8eec62323ad476e8cf8c9887f70fec7eb84e907e616dc20051d98a3e048c83b51d78ace1b328eac12306e9474e727860722d92d0e1958b42a3a3100c2e351998c46457a3aec2670eb9465e86e81d8a03340643654f498d5a3d247534099826a02640ee515f8b5a182a505ca0b1d4d455e2c484c5887a146225ac4b509890cd60328334a29b099c1b751279d7623a27b7c55f034e3dba88cc4071f69443e28a8517095e1632883c1d903b601240a150ed81ee090486dc0d309a943163118ef09e87147c7a150b9895611aa850c4e90d09415e3c187749e8708442ca4e7d828645ca6bbd1731a3301340ee41998dc6066259acf990ba128d614b85f489f313e451a859496330cac3284a0b803600946bb44f7880613da4fbc6bf03b1268622a914c90db1894328484782460dc23f6c62322d91ef635b83e0833306640d383631d4e139c59a477189ce1a12192c4ab08d106660cc8325151229fc3f68a6f0a3a0dee1df8d4f15150c963b887ed03320dec53d87bd14d60c941d78a5a864b2ab422a89e9101233b40c990c5064a2ac47ce832b154e2c64329477183320dec55687bd14d6115454a89a115690dee1df837a8c0b159468c437b8f7a06643f6837b0ad2181428e83630fda1ef40cc91990c0b297c5aa8a7c8ad3446453b437b877e1fb453884d9152e2a443fe8a611e8626ec0c98a93064b184489389f706d20dac7cc41998f7a06641bd83bf17661fb45be8bd3064a147c4988bcb02ba3d4c5e2844120ae419428c432597a628645e5887110da16f435683631ea62f147b484d709ee100c3ab8bcf0c4616642c986530c9e079c2b480e5064a1dc4302483d851217d21bdc3bf06f620f473e84d92172457c0c98363074e0ad442384d908aa399c85088130aca282a423c363077a0e9c12b90c50d121ab45b88f5316ca1a148838846a1731fb45ab90b908aa399c0c991970aca211a73ecbe90a3e254c1df915f16f3064c1b18b01874e095c4aac3871da120f61df837b09b213e408a8ce5080620f44aa915f03260d8c8e94a0b908e303a4aacb5717de11544dd91970eae2fb241ecbe9230630521bdc7ed22ad06660cc837b107a0efc28e8d370a3a13dc2018d4f0d36199c3478bc70b62282a41ec7ed06f620f41df8b7e907b2de43468f5316ee353c291891902ba110428c8e7d20ad0dee1bd83bf17691bb62908d3886f72ebc3f68b731ea62eb46a785211252057441e41998f7a0dec0cc440b8dda1db4205437b86f60efc28e8b0106c61364672840309f2045409191d303263d6c75f8e5d12aa15942cc815d04061464225818896030d8c28e84d919ca100c27c81150246474c0c9851d1eb63afc58089170aca407e2208c1286f70efc1bd4b198c3e216e22085f0908f431422085f50a26095c423437b86c60dec26c885b08aa39740c983a7056a183c3358b189beb184480a4b199d4e006c1b8811523a2449a42dcb591a9e1484488815d1ea62d4c41ec44120ae146430f856520110dee1d4836311f224dc0ae837b070e01f40c681c9031d0dee8938611163106661df819884a718442ec4199907a094c3f68363203e11544d0885b21b6148c493815d0332135c59a8d6f1d4e1594887419988aa06dc1ca8e671cba15942c8819303320dec28c83a71bea10f41128faaa1b7115486d81931a6e397286dc363074e0ad4876869aa03f2e8c5a2c68d238d20f612987ed107a0efc5a44b4384220f4a41ec83d16861a342b386c70d3e188c5a08b450eae18442108411203e4052129c7ed167a094c6bac3bf1715094e3f68b8508aa21244dd914d170e2e0c3088757202a108420882631aea094c0c990db1cb9466626c919919ca13e40c98403022a474e8628ea91d4e175c00d91d18d7e45ca8cccf5b19da29b422a8aaea307159c2c950b996ae42e45d98e5d17d145ce0ec81dd01d2028a8afcf5b19da2dc422a8c14a2af2df45c48ba1168e11544d083bf1751453e26c8e5ca283188c32751358d36199427b5127a18a3aa42e94f698d123da27adc4d91eb5446e13b85d89f1b161462e47bd877e185c7c690c50f793e3630b81a7033e068c2138f8d0ba6174420a826f1d1a35d42c68f24884f158430b801d0132109c5b651119716148c49351078b1a143425985f89f1b068c0cf81a70b6a16cc7468f8d1ae9437e22285f8a18b1a042da8ea69aef050c6bb50b9976613645c450a78042098416480d6a03f09bc6ba47ed935e1fb41df901e96cf021c23d47ed8abe13843f681a70a9612ac5b3501f935e10a420b836309be46ac59a8ea71aea067c0678f8c9f7316bc310860a851b17d42f8828d0c893e362c68f8c9f3f030c06784d49e8729fc5308e5d152135de5dc81f303b135d65f3802b1897068c7534be786d20dac0154bc9a03e1fca5dcc1d903ba03a41204b6d989612425b4c2770ba92c665f38a211e522c625b3c42316bb0fc42344b5588aa268259ac6890d5a0da42da86849663115423a4b0196ce1a6a513c55f026e142a50ac28f0b6217ca505d1290ba9) (ReplayFast.packedGroup 6 0x1ba4117855b0b4e159450881931d7e3432510c09316f2133468e8a211a1a464c5008af90fda2dba68ec57d07860f047e54d0d9432437c5a64cbf968a28e40498ba1168e2de45be845517d62ea44dd8bfd899a2e925f5d10d0f352f7e14980d696f315cc62e4b559476099c5584b458982024a51ccefb012528865e9919316e12846049822f0ab63a9c0ed801b1d6124ae13185c690eb2e848c88b6a90df1b6c68e4323899212dc06b409386c6024a0ccc55f0a09024e191819901262f5c43a86ad189621bc345855f077e2f747a98bd509be35e4281813b209921be43783230332024c5eb86e317b60efc5c08bdd0a421a344998f5317aa11040ae91eb0a3121be191809303321b8c5ed83bf1a9e2f72049c3230dc606640498bfb10de14742918b8f1d762502437c1990dc60c8c0498bfb077e353c5fe40998b5e182a049c3a906c60efc04c83230332024c4378ebb13fa148c495894718862d5448949fd9a9e15a469889468ad32c9c48184f98d1a35a2049c3bf01320c8c0cc809309f214745ca8b4516e913e66a78aa1172a2efc34d8f710d1e251c27c8bf686db148c48e409986c60c8c3718199077e300c04c868b111e1ab4625886f177a2d545b08f5309be28e45fa432386c60c8a12fc22704bd0c8e1b6855f0ad20c8c4fe91c5144127f61b6886f0ad20c8c2af868b09be2de45088bdf0cda3d240c98e5d188627f25efd0dd1af12de61b684df16f215a2494c6850b6f16dc825436d8ad20c8c1b68099077e2fac5c28ee70bfa2f7c0498baf11f224dc1c388d382ba45c21b6c3230ad20efc04c809311a632fc34685ad1a1a148449484d90cde0db48b54929925201f41c3815d031a04548b54d0d864615a404c83bf197e1a3434c85fd17061104686483d8b7220f2686cecd0aca33967958512997f2e2c8a98a2491a70efc04c85690646466a3aec07d055d15a619187fd0eba157c345856918961ab44694a399a1a445c8dd802a90df1a2c27081a71e911d761918a910646277c538856910de024c53f91510eba29842618a9291a7137c6bc85030276413479c8a8e91a3104c284486f86460efc54b456986460dee3718a94864721bc1bd8b45147221bc1bd8b4510de32fc291856918961ab4191868b0abe234c6bc84df1d7604ec28187ad209a3ce446848d384ce0dd4796811511a528e62b4832309be157c58083bf147132fe4378d4f0646157c2b4886f174746b46bc492d91d2232e75d8a768ebb188c8f74569875215a234fca79232629a22b4c86f1196148c34f91270ad11a7e43788cb0a460dec34f855f1d76137c2818c4308062cc446e469f90de232c28e837b06461a342b391e504ae1a7c363875d14e915a61df8568919721bc6a788cb1d760efc8db48cb90de353c191437b90de2e8c345855f1d76137c7a481a706f632fc346892d1ad2232a496c4df04ce353c2918503233e24b265fcba309be1a2c7a481a7077e21bc1bd855f1602286a1bdc4df0d163d240d38ebb11c2148c1bd4ba390de0c8c049868d1a9e148c28e89190d3217f41c3916916ed024e62581a709ce31742aa8ea70a96161c2c183bb0036008401484690126035a5bcc55f1603099c505486f8132137c437855f0d161b8c7a491fd1602282c13383bf147d2c061df8ab48b2b15942ca4a0b86ea0dbc08a866b23a21422469c4030a1521be04c855f0d161b8c26f8f49034e2a2450c91a1179518be147843b8b6e10ec2fa4323875202641df86e3064618bc28e918910de33948c98a6d09862014559486f9436454c5454859863e0c6c2fb462f941e29f41338e551e72148c5ce892709f30a3c4aa432381320efc191851d09f228e48c38aae89f302641df83230a3a069c1d382b50aaa33c4228854b197e135c2b284f88647069c1d382b5160a21745078859174629f41338e4f230233c41e783cd0bfa084c10383230c5e457a04cc36301321b8c0cc83bf18062f6c5c98bfb1ea62fd4469886f1779234e625888f034e15541d38ea7003600a462e84e70402160c2a58f0f012611a204cc36301311d76220914681331b8c04c887f11a61d748f683bd22c51d76371809914462a541338be911a63f4c82e8b5684bf0e346a340998752234c37183bf14161d7451f89e9146e28645aa91d71402187c31385611eb63dc4518819311aa0d8c1d38ea91d4e026462583bd04ae097c04985f9088a429a3aec3630dc60efc4698a0b0eba30545568bcb1ee23d6c5bc89528ebb1b8c1df88d314162c047a991230eba2d345b2886fa3ae3d6c8f2861f0326095c2f9825f1d4d1d7637188d3077e282c580875d0326067c7ad886f22c70eec25a475d8dc60efc4698a0b1602312c1d38ea91d4e095c3ae512396aa437e82e826715111d762d683a7056a182c30f825f00363d4c2b08093077a429c89185670d96199c3ae90df22c5448e86f8bc496032ad459d8bd304ce3dc48a8895b16e22c040c98ced23a6130c60b4b0184ce0e9c75482b504ae0b7c190912294170d8c2aa81a71602282a7e9cc4b034e0e9c753801b04be095c754855501260ef47e990a6a3f7159c49848d38dc62e241df8ba923f62df4469836323fb0e948f251fb8dc60efc5d481a711a72e841b183a71d4e3d4c15a825704be2e6c469915ea3f3148c698515384ce3be48a98e5499cb147472a8ce50b821a728f7c60123dd)) (q (ReplayFast.packedGroup 6 0x40262b39008a493157c924520980864822941c04b1d614a0626f8d6ea4ff39642ab922380a2140a801c619244536fe25986449b33400c6cc8dbea4fb185c2ec527b890601247585279820a04242a352778abe1422837c3192435400e0df8dbe9a5334a48334e158106020470a443b907a10ec0154e05893a41ba6fec03507ce11cc80180db00d9371e2b391e30d8d36fe6e381b91b7d36660de8e048c8b0c7c3224d899b1205dc0b58dfc9b1336240b68d98a4eb009409e5273805e022a938c101033549be29681ae86630b641808330a4db0fa424a8436a4d7022446a49f193ce0d844f85269810602046de52679e8e1d1238cc7510e31499630c85d0a4c726e445e8211130d498607781f1048139be0ff8e6e9fbb2ee40f881d899d7011474e498d808a050a3acc0ef0481180e5ea8b8d0a3a2fd21f6c5df1fba1d6c3ac8602801b33ac21b800d00260fb2486d261163a2434105898ca4c349844df820912794986108820f1189497e1ff854b0a8e17543a7c3f1064918b63a7862c90831844420525d8d6e0bda92dc61505ed49662a785770a8d488611a9220a4af05740c7525581c61c3403652538c6617c289bc5b117bf110489b48c997be17da1ffc67f0a8e152c1ff83248f1f1e3c466851d119149465068a230a3e23523c7c5230a4228122b8c57103363d1c3c7524f86a249361c1924b851e0aaa924ce570a05491e15a8c24a48b0d443738df50cc217642538649063a490e22682aca48313ac28b522b8b5a48ac2e2523f8b0a437a91ec5eb0bbe3922835c30320d53cde0f98f36a40b00c407f81b901c2066c902806aa47707b48195239893630fa096c72f0f0604b291bc49507d210ba91ac0ff03c6066a643c473190d48ce2c881e702a548c60858cb48e5300c4394505187b61b027cfc3e509ea1022770c55120a11e8e3d18f9e91f3019403185f690ff098c157486184ce317a424c35b07351ff620e90068f6f0e340c7410d9fde21fc770806500c6018400b80212026145c7fd86750d06139c424810d10c20e1c3db88f90ff948be0318061245b1a041c0522ba2be098c15a82f6a4531854373834b0cc1489e30c90230bad468e308841d1f4d3f8604e8fe08f2b15543ca50858c324212400c617100130b61008c2c8073037c01c4d2b8a9e34aa795c5551e5545c630c91a29d571b84755475387fa1d4a3cfc1690f3d28be0768a2e821b04341c090a122e14896694828493ff27fc1e9522384ea4052910c6db0f360ee41db84a71dae035a90fc61123e948762e891a91f31486e07b8b2aa43308dc7e1521786b6485608e83709a2f18e468b4fc387720edc06b4dff8aae3f0a6f6c07d1b3705740c64b6986ce0d947f285b10c5e3e645b483ea82cf37b46cd81671bfd0d260488348a42703440698644a423057c809520f87d6428a906c1550701482e031838723a5482607380a2a33716cc20b85d0844b0314112919a9fa715547e952078b6a09bc143836504c148167a38706a40708bc669520182ba145a8ffc20107913f4e7e9854b198a07ec06b51fd8c221a248f7d1c5012547b607982b0a3d7056c0c74d3f9a7e07cc0fc81daa3cf07bc0da51e580a2050a200c4e90801474e1b18ed09fe70ae413e4df38a462cf2695c5731a5536466f98d911fe6360a8e2c6ad03110e7615a8193073946de20b84e30a1146b616b8c24a34318442e9519f826a01528cdc1b503b53cae0d28f2a861b0c341674df780a6174216fc2b905bd378e0fc81b49bb3076c19481de9b0b0fc4015416582ca378c6c2816b1bb1363628e88f082cb05946c681711bed05960b281671b25464e88b89e8a313181c160518787fa119a8b8c061005545a60b08380a2c70c7c324510da21a28fa8a9c55509de06948a983250a95454e2aa8fd30a8e11a40d28e8c834306842a35151958a0cbc53d514787d61a12893c35b1ea104361c0810d0d09448e06380c50791445e52682b91559443660a82b915e10fae1b283eaa1bf139c7e943eb86ce00aa02dc05b07d5412e8258bb8a19b433416950dd89d60d9c3424e838abe395c01581330a0906262ad8e8282b305640c450a7820e042434250978192034c120504d83e60f22825c1f503b13f862b08cb89fa715542a24f878d1e2cba7adc09103b53cae27785469d53058428d43ad87560eb2716c55b1f6d38ae27684689c4f0e3c3534d1d9dce2aba686c229189705741c38f868d3f1204360446d86c621d4236869f1896024c2ad8ba2989711b434f83bf18962aac84b8aae9897024c2ad8d790b5a312c34580930ab61ab409d84df0a063fec201904d0b8628f62fe8601154928e61438fe0920f0ad47134795834e152a236c093099a343434f868b0126156c3568a3906c6312c72c84df16f23b9409d85031e923fec1f989070b76067c3ca864104ba0eec191846d147a28dc5568c11182a301c13391e6947b34747158a3d04ce286451f89bb147538ae5588a8914d626ec55a4e2788a2183a68ece271c56181c7164d0d8126156c7e1869e947b28041338a6a944312fc67a469f8d3e21d626680928d3f21d40498a211a3a343434f8d4f14791a7e8c38a8709821a7a68ecfd1012534364028874997f187c3cd4a2196f2024a43ac36310e928461148cc690eb024c5a28a3916f232fc5088bcb09b221d2508c093168a28e45bc8cbf1442) (q (ReplayFast.packedGroup 6 0x36dc2258daf0bc211346d68d29060d0fb62268db71b4a36e478c92f107d93c666db864d25f90fb66d192c907d93c4e2f085df1b5e21ac6dc401380663b8c03540118022004c0a58f1905011dee3bc877b1d1e3c4c0a5800f05013c0e1f98f02a5ff17846db52fd9b524bee1538daa8a7b0c6425686490f1211a423586d9005214f416991c305994be616b8332a5ef0ddc6d5519d88fa467297ac5431d414bce25480650bbe3c3c6d3824d060e2f0479a82d70e0a368c88a847d1b5a33746be92f1854a36aa977c3791b554bb67938734a5d70a5c6d552e985de31c245cc09103bd22d645a88b90a3a230a7bfc5210a462e026cccb150a3a2bf258ecd991efd2c165828b1d0a3a2cea973ca3f144a14745074dd582de05d40bb8dd4a4a32c0c4c5812514b51e3e3c79250924f429449341a18aaa0682972cbe90a3e2e82971c3e51d454b860f28150a5bf35ec6b185eb1a154b76029842a8ee7036c3b952db80920512687c051028933fe67f85df0bc2359a67fcd0f0bba33fa60dc117183545fe008842e933f22f44cf812312dd4296852917f12ed3dd62d78f74a5b3083c767516b824a45aa894d12920294b5e14782b0a5ab15840ed52d381120ae469152538cfe494a968c56525014b3e0448125038d381e0ca8e06a59b04748d24f7b8ab60b9a734c41d193138061a386609bbf186c7344ddb9ef6376a6e2cdc51c0206f46ef52c99b4617046d652c78376085a962c4e70a99357630b8d5c9dd3185477441578262055c0c650238aba108c8118800a4571aa48dd50999db610642718b6c99231ab434581a720a2076a48dc61908524262429c2fb01d602823c3c5b504e2200208cc35f02320dc237bc2e90ded17b62f68a7a8d4328f454c85ff153917b62038a6a850732442f9414f81fa053a132cf3b0f09045e1328117123613d433a8d570a25099608b891b258a13d413281230bda3b9c141811712364b1427a8265024617b43448947254a3ce44a74283822e246c96284f504ca048c2f6851d0d4215f414189348d43045c48d92c509ea099409185ed0a3a1a242be8f39126510c60378431246d17b63438689128a3ed44a942658d121a1c1328a9f254a3e9455342658d12148496388e4822f4b1448d86870d1648ac08b88df14f6148c53882651dce29f208bd2c512361a1c34581172592249208bc91b02d205cc0ba8d49022e163c962891b194e337c61e838324c1045e91581170d161a1c5c492a517061a2479c8b80822f4b1448d86870d16045c49282651dce249a08bc91b0d0e1a2c952811704ca2e748228ba884cb1af43cd8cc7063e1a8490d4121845e169a08bc68b099a1a1c9528121022e246c34492cd10ae2e4c5d285251736214c3c382650de23e942d583e50bd9099634386890d1609945c952cd92363b9a964d2a525914b2e33a858725814b26822891e9f973f2c06b52c78d0e23b49528f3911cd4b161c3891b1a9109961328c5ea587163c26a40ed81da122c6664d57888e355a95ec57f0b4d345e68b879a992f162464b52ab937a04945c44d9b870e366a89ccc3b0cc1246e344868725464a941b6913925624aac48d52b18d121a1c34592aca27344e435a86bb067e0c7c3305139a54a0db489c92b109a24af410084d1257a19d4960c1610a291a8633a86a0a57b48ac25e80d6a27348ac2669139254f4a9c693821d1f9715ec7e552a7a4561af435a85a70afe396a1b6c68906da148495e84cd254e24fc95fc5ff12854af6290851d256617f4499436d8d121a2c94f84cd257617f41b68b80a5772e0c291891ea5574aac54f85fb15614ae6476826712894ade0b092b584021452959c51d0a4224d2958c6890d0e1a2c956868725563eec54a51398d121a1c34587d3254e44e446192af934a048c4ba52a7a53e18042fe92a6927314742908938a55b2e4c5d285fb17354aae34486871236048c4ab85fb12894aa646189a50a3e26f2953c52112954a963398bdea54704546f652a18c7619826f6c3871bd94a7e344868b253e17fc3008b8ca53f1a243458b910bfa2e6294ec675087a1294289522b8cea01840328516a2731a1c34591390bf62e940928ab0a2731a1c3458b9b024a2a9a7cfc9cf0bf62762765c33f05160ac248dc687120325340918aa6919b00fc7cf4283850623341c18900919b238c46683bf11e5233689b89331fd624ec76589390c023ebc131906d119a246c6129139079932d60828cb4a2730ad489c4e4981220bf264ec321245524de3458c9c85074a7449b88e3253e233489b89330b5a3b2c49c86010bb617141318265051e4a841c083c5055638f41a28c93092610fc1418e48a54316b414786010b8a098c34085f30c3e42ec19082aaa53f44dc4998ecb127218048c088e2a09f413c2a2529d8de624ea48dd13712663b2c49c8feb1276180448d861b119a238c836c2671f5d246e35b891b06aa24ea48dd13712663b2c49c8601126e44dc499891120da446448d506d89be41b294cc2c7074d41b67658939226e24cc8e5906d127618042019298a537187c32752999f6a24da94bc049014d3b2e7df82010c66043414783c50bee12bc765529586363b2a949c275252318642e9528f81de08ea907d20f00554a36273918693c7278c52482b915454a2e02b80e306020302944c60113814a1e26f9200a50b1a2c35585510d81) (ReplayFast.packedGroup 6 0x1e268278cee8ef704140d74765820a07bc0d7475b81d21cd602480a0831b0a3c768815d23a61a0c33e86770d02145428b9123095e080422180d7228e0c44039818d05511c0e971849d0e051cce3c985d48e5b184c3728e628cbf1b9441646398db20cfc95045e7a43a46a43c98f992235178e2129040866b124c19a868f23c22eb2249c493066a1e6a298c3450559124e19a868d0d1e47845e3418d809e011c0c643358d1a0cd45da84cd0d1a1a3c5e3828f092617d433f8dbf0a25124e346868f08822f1a21bc61b05f910d61318f78866b10d421b863325360cd221bc68f175a0c7c667868f078e219c2698d16886b1a3c21a83350c6618ec31c8bad10ce0f1c67a44358d1e180421a8437226e2eaa21bc60109260f1c21b44939fca219221bc63f1cb510d67e78bac866b3f445d843158b163aa2185c027003a04f2183c307023e048c4b943079346047453c42d185a2266408e8a6e85a3047c09189688543128478d424da5664aea123c4ab1e6106d60fd81b4821f0d8c087416782ce091c6eb81751b15091e0b781691b05054648789110a3a24520a5c5fb0c9d036655185ff155502fe35686a9189e0f2205dc41d0a0e19fc80340b38c32175a056c40304c63cb202dc61b012500ce356893680470c7c7844013890a4732008c0e505a1001e189865e800b0f9c78b4003800e1d946d5800525de36740088d7d002636840b5800301b2008c6d180690e0a332405d81508047001418182a11b51004e00180f5000f36a4002830325e5001600280071b4a02f49778d9d0006036400892ed1af9001e05e92ef1b3a000c06c80111afa4bac6d180f71b4205ac0094005a5e6001c002400d81020712002d2ef1b3a000c011800d03ca0012006c00d1b524bbc6ce801100b635f2011d2ef1b3a000c06c80111afa02cc39a400da5de367400180d9002235f407a90111b41001e0088d7d25de3c9a002c0f71b41000e00180051b5e0194251814b0159000e6dc80051b5e128c00180111afa052c1268db6800700146d78065000600cc6d280111afa30bc0a58493000e3c9c7878da7001a36e42238dad006a01ac3828db71e6a177c183400d801a36d40028daf00ca3112006c0051b5e01940a5849f092e36e46d8831f1919001e0028daf00ca00446be8003006636940a585111b6a127c24b8db91b62323418c8da70e5a3cd43828cdd088e36b2002c005017a001a002c0111afa000c61780331b4a0c0c97f8004800f00340308023092a001c6d84023800600cc6d28303185e3f6a003c14b191a000c0198da5060600446be8c2f1c0a36e46db83190bc2369c183875b1e6a1df43828433000e335a006c42d000600cc6d28303002235f461780230bb600346dc8005093636d4622806da0264082006c003006636941818c2f0019008e00180331b4a0c0c61780231b72003624e800c8047367400180331b4a0c0c0088d7d185e052c6db85e10a7241ac399878b1b6236d497b80231b4e0c1c79a87051e4e01c2011d06f0f12008c2618324806700cc18a8da7063a36e40018c2f002235f46db864d25d6368c3d2806d0c0e1da46d88197233a33746d6403380c6052c6468db1017e00cc6d740bf80c6052c2f3403380c6052c01985311b6900ce0318db7000600446be814b01ae129c6dc85dd060a1ccc0198daa80db0c0497c403386f207b46ce40039b5236dc3b280030296177c2f08db91b5e0c4c19a4003802235f4185806100c601940018da51b5e36ac1508da3048e00cc03687051e763cd414080bf08690c2e3b284371b72052c185831101ad0c2e18580111afa052c06a84930bc600145b145e3a44a1e4221bc14b25f50b461828f4c80234bf497882d11b72017c079814b0022128c06b8da31e2636dc617824717820b5c8c442d180be03cc0a5886b002303cc02f814b00220b446dc40ad863e035a008d2f11b4634a459540039e4e36746178da902963c2c3188daf016202b405780031b6a178c0318da50bc200443bd843680073c9c6ce8c2f1b52052c78586311b5e02c40018791086a018c2f08da480071de43be8e8f0e1e40c4001806e9e1730bc7854791829603646178da90f2236e431880d71b5e128475183e91b614bee07c8790a5ef36846be816b016202f405f92f700c61cd46d252f782964bdc18985e2a5ef36a46d08d7d0eee4bce97b8da4a3674a3428b5189862e369a006c5eb00193f6e97f800c9e2734a46d247658eca3692785c3111b5136ce1b291b323752d8e3188dae965736941238daf1fb61d6c3be849d0bd610d23c8c31316550fb6070817700d50a16184918882970a146d4814b25f635f2142cdb7029635f41f68da10f2236940f0830301ca112c2268daf1b5a17841f2800d16c60a120a5c14b01c207cc6d0414b9b6601c43828cc90295367e23e9114850b02fc3c88da50bc20a123c8cd9f1b661e42617c0e501c636841f68d7c829707840fe81f91b3a3c2c0a54791a5d6368c6178d291afa00cc071806b0e0a33240f981fd03f236843c88d9c9b6736cc793817703e236826cfcd291af930be3b28da88f231e446cf4765853636aa126c06501ae3c3c17f831b0622369c6d28da9049a3c4c14080e30eb61d94617860725e636c222dc3e708b54b2618e8f198962190a1f6c3ed1a530a7c6d543ed87da03bc02f84a71a523eac6d34d299b4a)))) (q (q (ReplayFast.packedGroup 6 0x19123cfc0fd0f3d2a6e2738fd2952300648a94a858f9647d23b8c6ab0ee129de30c913294cf0d948dd4a5987de0fe428449e581d240fa4b8c04f1d8123a606e92c6919704f40a08051234d232616c9272900707e478745958a863a22221c13b026616da1c8c6990cc6199c2e183710806045428340d990061b8c55680d91556232c4b88c970722184454d85fd154611047df86330b161344464439181b22aac4b886e3155a110c548880323ea2a8c3478391110e29da1c8c39111d225c446580d915561b8c556880323ea2a8c2fe8a9b017604c42f343918dc62ab42218a910a460e442ca8443152225c43718aad0a4603647318aaa92e31b8c5568aaf0d1a1a6c2218a91155e25c42b38a8509ce1b8c5568e051196147453b91610aa22a8c73485fd153525c63718da91559232e3718aad08862a4477989e48723299c55786e3155a232c7d4844315220e4452c821111d225c454d86e3155a17f45518a671c0a407a533c9711536036455586e3155a299c2fe8aa30c664782533c8cb0dc6299a4b8c8cb01b22aac3718aad10062da4551921f2259232e1c88a5908862a441078971042223a43718aad0a3a232a5b4c6e3231a2ab206cc0d90dc62ab42218a9116d227968758a7681b3192c3718aad0c022a6c70089e501b20e4452c916d1d03187c50a4b698dc62ab45b48ef30c0239a454d4b6996d22abc2218a91072229642af855112e22a141078e8096d31a2c32586e3155a200c3548ef301b2180454d85b1083a46c413782771cae2da43424ef388862a441c88a5909be3bcc4748ebb12e2083c2cb85651add3c6e2c2855120c644546994ef38dc62ab42218f5d15213b5619086549d9b185449b4db7812636d630d918e925b11049434391925a110c5488eb7155a148c474839114ee137c1da8e051add0e4649684431522147428f839094cf1a74556492d9d9a24b45558fbd15460ed45578fa90c02110486b8a9a925b0ed4496844315223b14556851d14ee1b9c5578db714ce1e2c76a4a67925a3b1455684431522147453b8c4314ce36dc55789e51b6a154476aca8522964022496c6e706a224b41c68ed5088616645484d479a8e48a2496c8e908862a44496910112e124b64968eb7155a3bcc8964f178d123e0a779ceb7155a24b477985651cc53bce49684430b262a42496c44315223b14556851d0a4624b2766ceb715590e461c88aac9c0b1594557868d1d9a23a47028ec5155a44b42218a910a3a29dc26f8ed310064a1c257843907d60e1c768820125293b4e09c841f0a0d3b36702844315222abc27c8ec515590e461c888e885230a441304e05955638145518441155e45643634e059fee2aba221c4431c0936ae3748ef29b4f103c2814535832a14d2221cdab0885347608a91e88887133422186e1155a2aac3748a591b4e0cac4f28d1d1c032aac06c86011d9936e622090ae9b4f110c37483cd14b1347636d8d1c88873c5c52c8da71da613345558aaf1c02110c78b8a59024225c47698db9155e3c6c78fc44122093c6e34688e914ee148434b4db9899a2aac7138aad01b2180454d89d72006299c4f28fa31b7242fa090c55b02413c5e2668f171e36459c55580d90c022a6c801902d13c93c6e7698aaf06aa3b9c5564f17888623a410182090b4e156c4b844439e2e29642218fcd0b4d3c5e8aa84439da613345558aaf21222a8c2a7880308853c4e30d8fc09e171a247fe4f09894e008a769c803078a0f1c72d4ecda0062a6a731cfbf231a2a8a702cefb1559375e0c98d2a9b7344b435f8dd711d22abc6db8aab1b7247dc2208e009b7336dc2e58aab155e36e4700d0c31545375e2908e6914ed36e6220828d094e17c26dbc61513ca184c53386bf155e13345488d4f1b6b14742918a7711d2326475d84031f4625c26d8c55722a9197e345865e9b5f100c7d14dad8aca3b326d5c5650afa36a67668aae9b4f389c5564da58c320d0c8894da3824a070243bc26710ed36866d08c0b0c4e30426d0c6230c4a301a6cecc0f182e188460a41a18b0e06826c5c5b905a5351e2538d4701ee008a0a5c6250295360e2ae85029a5303d41204cf786f2145a656c585195932de7668d4f0b220f3a38cc03b08121c640464a0b8c4e0262381c05d0e05195e2708a0a86530ca435a8d83188a33dc1c18ed686531b4c69481db19ee077c6c18c45065232dc37386570d81360e0328061202640842594cf7863e08043698d2903b60f240d181df19ee005c03080651ff2050c18f86d304020f249058cf689671b4c25991628caf195c65b4d7d83ca085a67bc31f04021b4c69481db0792069c83284b319ee1912694c5550ab6419268bc171240933d618585bb1d6a006c09e4ccf8dbe3802627c581185f18f43624bc1883649f25b1c5150a26057c7974499835a06cc0fd8544800b1264002499f933e2d8c08f812511cd2d8e48f811d14e91e1629387850ede3cec3a3842f017a02c410b4b2b8936164421782650a4d268e3ba8707085e02c40354911a4660cb41f6472981fe1ca2435c4971e3d219e0ed804903b12196027804b03b920b61438ed08f4b0ae47dc47918212438a118c2311da513162bd84c488870e1c0ae828f031a39841c085170cfa19dc34083b30886443c8a3823500e6063a1eac43909be1a2c20f844907d60f540ab8ed104b200aa3c5c6152509) (ReplayFast.packedGroup 6 0x1947f883df045e1e8a032c06d076a48bc0324061802e007c41c813d00da030c3e1838300c2017c0b340c39ff6059441c87bf00da0d0c3d487ad002e007c09e80c3013e1ed43d78f770006043404484c10f6505967fd87bf00da005c00f8839027a018402f87af02ce05941ee87ca8f5b005c00f8839027a1efc03683430fe61eb40b285211ff61fa2032c06d00c61efc1a8883900ca17d43dd416580da018402f816707ba05923dfc06300be0ac41c1806c8adf1ba42b747bb8f861efc3e390c30f751f2e6ea8d7f10a91ee62b186c08b57154474c40cd8dca3c5a065c6830a2d01b6032806300c240d403685ab019622740668fef1a9e2262067c4511961033641c87bb1ff6212c290851f11323bec08640cb90721eec7f58899019614843dc40cb9fd6032c41088390f76033410182090fb2156c66340cd9fd6032c8158feb0196019402f844f112a20e43dd80cd0186018c030801f002e388c0b28cdb1062221420e813f1e3a156c17382ad0c320d5a065c89900be0194227889510721eec41080cf0196030c086824109aa0844291841b1c4620c4442406d8b5620e4410806d0f963fac3dd8899099a47e408647b99ff6212a036c5ab1072019402f8ec500da22743e3844f099a23e432d919d101101b6266810d0b560194030806d0f71202606588390186090408685ab1042084440485230a3e403a404c06500be365c6c98e1f1c42387424a906a8f7320e43dd84f9113116ae7f788510f7220e441080cd0186018402f87c3111e20242d58211021a13341ab8bc91b11202602f85db00c6222c15682631012206445584cd1ff6209a40cc14b065e22bc1df881891170c841a388ab106219522d5c88f0b56017c410806311164384156488b911e017c032844f080624aa42ac06100be37546c381691b0121463dc8821019e030c032806100be113c20d885109aa21544458f25202615f494988af239e1fca445c85100be0194227841b0186033c77d84d490ab3bec455485180ca017c227841d0f7213347628827819620e40618241021a208403280630f862154108851f11151ee63478f390f72432442847b99e721a3c41c806500be1a6c2278827099a043429187b9083a1ed2445ce1b1c3e178471148519072019402f87bf1116113c20e8e9710a120e61c3882a906b188406c48318c0217ec44c4437813a10da415c06500c601848348516904f1474266810c90433fdc0868dfb1072208441887cb1056019402f8ec5106a1a3c2278f39104e10749074ff79042133441848219bf620e47928feb106a3fdc2be882102193fde2ff8ff7105520867fd90eb10413fde03280630c023f8c4134dfb9bf601940308f25202615948108ff71055483e44388209bf720c436184cd1bf63c927adc22b1eb534660288d189db30e3476c520b862e3cd238ec4b90e394816310864ea14f1a2c85384ff12e1376e49082f49b8b37146ed51f592420bda6e2cdc5037e06e46dd51bb8dd2169a8c7cbbd0ace2f6a8c4c0890005461e30b90149b8301fc0428dc08a7f14fc2559186a2cf145c809867b0d06452a8acc5570a15455672b8508a2a7101c23d514ba142483a899cf310a0d44b627a803f0819446e277911aa18f1c4c27490c6a23713b4015510581ea0f641ab50e3a42e2a7286bc67f215a44542a2470d81c61c3466e4c578d16315a85fc267065d42d609781d6a15f139c28a50a59c9a48f471e48c1860e230409288eaa0df303c60b85fb18053f7e5d4851f17dd36865188a3b0bf628aa6cecd9d03ad05c601880e102e201aa6cecfdf15591e066d08d9c88b311643c09236a0c71ba490c83e09fa718647e991711f31413e2b28e66a093139409e4801a1f619fc400504180fa495a81fc4df1af24a1c79883ef0a0540a63478a82a03f16a420180b291e329046f688f0a02309d41a3825301da0bf2804c64d0799401e2bf92c09aff05b46bf43c9863e0f227e9cfd30ba1249e8528927134e047453e4ffd804e00740a2411382be044a7fcc6651ccd3f9619a86989fb706546d14fd38f2609e42ec4b35a2e22cd260ccc190e8d3f3e73991870a2d3d2e1f58f4a9f7f020429784970e4909ce136827300550b461688919024a238246ccfbf11e223627dfc11d023e2902708c4df0fb5382e7848cc69c0723b43618d4f11dd37ce6f992af023e047453d4df3924a230c09288ec908f0d6c4234df18a4237ca6c7ce111c06382c6f887771b1d25e65f6851f174923c64788979024622ca478c125023a23c2465cd0909ce4a1c28b810311953ef6131832e9f0706e41e74f4d84ea094a79bc447202525fe5238ac315a625fc8958adc9e6b19dc33e868320913c8e2c48f229e6304c409c802a91d3078c4744f0981ee3c2268bc1e31a2d08c61c68230922300d4488433182da4b8206fc0df06613cbe041928a9e4f038c0384c8b83ea322a780c61124892a460128a9088db16f42364459892a11626d8c6e91b61048637481209b7f186c85a478b8dce1e2a249c58f092517be2f792c8800f03e400348d18aba2342369c6d31b7d33ae0bd8cea9de74a7c9584ec18696496a744c17f24c1398e1888f369c0b12b48144e0182d248ea6d4c1b92469313e36d8c4e9a671544699475b839e1d6a3b2c1c90ec92da603f9268955f137c93f4aad83ee3c02555c6a90cf22a8e32085f50962)) (q (ReplayFast.packedGroup 6 0x147475d8b908ff70c541b98ebb1bda45145c843158ff60c542ff83b512fe25045fb497f862a0ed4469d1e1094e19123fdc31506e615a6113838520810c562b485ff06e60c5456c8a990ff624fc1b081150246409c5c647fb8bfe3aec6f68f7d17190c561b987fb0d5211744bf88d314aa240c5ef844123c219fc31f831501ae27f4369851a93fb01ec5ef85b90d0219fc952862f051e057c4fe80f9055927f61318ccf12e2475493b8afc91a70dcc46989fd1a6223924fec45d051e2f7c22091e10cfe18fc18a80d700f6278466382ac93c3098c72a497f88ba0e1c03e92d71197214492b47fb86e61fec1c388ca8ff70dcc3fd88cb91a627f23fdc56906e60a3c317807d25ae0abc89183111cc632141ab9059216a09ca2b4c3a9119617fc1c38569163e47e449f4569877e0dcc465838711a61fec2b448d38a3a148c48e88cf8abe110c5ef4569877e15a2298c07b0a61232e1b985ff1196233c49f84f913c1233e2ff8693077e2fdc6a78ebb0c05232e1b988d306c60efc35685690ff61474291891d0abe3b94221c4431af11fee75e8d4f128d0dce1b987fb17b20ea454685ff17aa0d8c35688cf070e24cc4bf8f7f1dca11048f088cb20ca42b24bfc9b7259a24ca467cb15151a0a3c31789b706c60e044678933047a082408e8de1020633ac650813c919f01f40aa82af04e63ca450e47fb86e61fec4e283a9119d1fee1b9897f0bfe27045038383130a0e1c3fd4a07851e0efc4e491d309f222ea4bfc373075225fa4f0c3bf17ed25fe1b983bf1d722c9c8628b208ff747e445d437386e627142ff89c107932f7c8f0867f0da645821b9c3730ff617fc56c83c91531250627c893e87930d8408a811d1bda24fa1b9c37307922f64467ceb916451fee7a58ada87930a3c1e48ad3151a0d6c1b887fb023a0e1c49947fb86b60cbc1b88263023a3e221e4c37312820f241c387fb14aa23942918f048ff70cbc1b08263022a1fec08e8903041e45d45ef91e11af240b419085b90d7e233c1cb82f692831a4c55c897f13c23c121e4c3c912821174317828f00ee01ec1f58381078a324a4a0c28f25ae0abc190826322ea0cbc52a43c9a3c2484c1e4437387060dcc56d8a2900fa438c4a14373876a25045698a8d06b60dcc90a893286e72a341c183729283250456f8a470d1a44ac34d8ac313c3148c49688f4928327847d58361140e04744a04fab954213e44724a07865e0d84131811d249a251c19086230ca527861c1828f00fa0dcc96b82af01b20c841a1826305be278222ec43f0c7a43621b9c35b051e01f496b82af06860cf41318373024a117433f86790ce62b347698c25140e0ae45c74a29851e2fe496b82af06420d0c13182df14513e661d980d69f131d744994f778d262fdc3018d4e9e972a741ad921512863b5e951837089d313a44944237846e3b5a09fc105027d3bf61c68efc9e6715cc8574f318aca4062792c61522753c3e04e92d49e130ae48cc4f03812e00aa77ec6e91f113abe31187a299c308bc67081209d330e3466c4e959d9a024a741c403022a344273cc9ff038d396e6f18d768723137c1c84e5789be24a2715c8190a09360e6c186c49c470cdc1a280d69c3f031c73c4e1d8b12035a70dc55f1a121414272805e985f1624617405f80be0772705c403205d37ee08a8daa9bab470485b4dab912e459421b4d97992e2a6a14ac34f0529364e07580a4802f005c8534d89802e4552414c0171051361e00b908e9b0b005c8b3471d802e1c726c1c0171c15360600b914a9aff005c8994d5d802e431a6a3c017207d25c600b897084e7005c1394d2d802e3cc2693c0171fa5344e00b8f4a966b005c59a4443802e110a674c0171e11200e00b880299c3005c6d54cd9802e351a0c2c01703090f5600b83d48e67005c3994247802e091a3c8c0170f2116de00b85b69253005c4944b63802e2d8a0c6c0170319323600b8c8c999f005c7814cc7802e4bea011c0170045327600b8fca988f005c8a34793802e1e4a622c017254d0a5600b829497cf005c90f4bc9802e492221dc01708752a6e00b8fc29443005c9104a11802e486a2f3c0170bcd086600b82189257005c54d48f9802e36121d6c017075922be00b8e8290df005c4374323802e0c8a455c01714410fae00b83ea896b005c25a489d802e2f9a44cc0171ab9225600b9072911f005c7cc488b802e3eaa444c01719b1221600b8f3290ab005c7874851802e34b21a6c0170699212e00b8ce89073005c6934831802e3382415c0171889209e00b8c468683005c1a040d7802e035a410c0171cb500ae00b802a9033005c72b48098c2a2a123f9c55b14211fa608e90b68fb31564086c01702191f2e2a990608f8f15dc92c8e2b0a911f0e2738585223a48fa088c1110a911efe30d8e948f77005c6278fc280db153c03647b5880e344c75747b383260ad413e47af868610da039c0731b351eb627a83708f53186c04e82fa8f47327432845359a261a621efc5650a690f7630a8cce871f1ae41aa4165802e3f0c1a79062821b382c3cd40c38d061e52036c0171c1601962bb8efc80c7161428a4061802e22246b282c72235017e8f381de8043104c6c1401f8eb6073c09e814102123b6a00bc06d002e0e3c415401780da0e0c00b88391ff6007c0a180610f7e01b41a1835100c6017c01082af04f6) (q (ReplayFast.packedGroup 6 0x3b342af868b078e325c26f8c99030a28742078acd115e0a1c92144fd89fa055c08f84f9192e06bc6c1918d099e13f408f84f9171a1a4c3018157192e06bc49f8d39153113f62fe8157023e13e42678c97035e13f412684cf0bfa221c75e88e6910f17f475e8e55123e170489a44fd823e055c27c8c97035e133c2fe893517b22bfc57a851d120a101c27e812314ad06be1c3807d1d96086492b4157823e13e45ec84cf117a221c4c38bd7136e2c5434586a9078e325c0ab8c43190a3c6c499823d16a206bc5d5846b04120efc22a8e0715a5261e27c88bd1326047c4e18987110e2f6464b815718863c6c235823d117626444d58523042232da4c9ceb9130f22f45ec811f09f22c844c28887192e055c6218f1b047a240c5798b0908d6148c1058cb6910f221c45e811f09f224762678bd50d1e2fc44998f7f0d35221e08f84f9130e1a3c45e8bf1110e35a448e4987917a2f642678693163e27043018f04926b184c31c83c7192e132c06b48bd899e17f445e8a8f0bfa133c5ec88bd162e26e427c8987170631b449a8209023a26e46218f1b175a0efc7678ad4930f17f4267916b151d22f65ec8ca1047a2fe427c85fd099e047c64b8c431e3611ac4c388bd24c6264c4d689cb0a4632da4c3ceb90bfa047c5ec84cf120a261c291820b192e310c57a8b291e362c2c2358cb788aa3882650cbf918db2f640ab4bf9899e17f45fc824d18da29d4473899f1f6635a2642ceb521b931b64cf91a497f313e408f8bf1870e01f47658ab9878e2b0a27cc11f09f2321455c8bf9151a157c5f88d7921e62b4a5fcc4f915722f6458a8bf9136e3f244994c47877631b255ccc470d1e13e455c8bf91ad2251a5fccbd902ae321255ccc85023e2ae45f88bf9194213e46a785231d7222ea650cab917f2321427c8bd9023e32845f8c68b17e12ae665b8bf9190a13e45ec8ab91942157c6bc811506c22952650c9030a4644044c24bf997f2321627c811f194233ac6428933151a1bb45c04ceb89f237846758d839efe360a6f0cca1190a047a650c4f917b2047c6758f7f194236b64998d838a3a2472675d18d188d32861c3807d1d963012623c4f917b2133c5ea8c471942148c0ab893e994313e42678d4f17ed311e27c84cf1eed13e626785fd09f22aa426785fd188e328427c8ceb129e047c3458be50a462fc496689d099d72f944a78523173a34e455444f99942311c2fe8bd9099e047c27c8b17126a353c1b6824d17e23f244dc4bf189be1ab474a855f0d6e35e464c8a1d0266103c457897101263d3c12e8bf089f332dc27c4ce5881e22ba27ccc4709f1328662385fd17b2133c6508ad5162e2f9449a8d4f049a137c7e489b90abe141408a8361151d328662385fd17b2133c650894f23f22cba650ccb709f317f45ec84cf09f22412623c11f188e32161c3807d1d9631b61de8ac2988f047c1c3807d1d962f64602c07d070e413492b4bf99b5a4a025f9c54f0d812fc60e682fa97c333a41f04bd99646047a5d1cee109561e220d0c4e703411e2627085510f112e4602681de96470ecc1d88ac295c71a2c34286b30a092b7e34586ab09c21a1256dc1951cb92b663458819188d2b0e25e8942948f0b1c17b4a3d87760ef406b44138aba10942828503082634b2212c55d09c6206469684250a15110e2af84428be312fc06b450d8cfe14342f84a1da4461412023c04704f6281e2dc8bde8aff1afc35c86608a1325c428444cf823e0a3c8f084cf0c6e281c2bf80d709a2047a2bfc57f0b0e4192503d1e10c6e2f7c33f828f099e1104754894389a2035a31ac2091cf1133e31a843f0bed0f262288d32862b080406b411f862a0f244a185fd0c02047c94f8b99188638442078aaf07d617f430086931d36396408a8557147a28746028bc30b5a11543078371056a0d843368ae30443462c72e411f8bfa1804011894b140e148408f89cc80470574110838700fa1e6c8ab9257099e008a503c6010bfa156c686810d12ff252c8738c0c92870f2418a86010bfa2f845038a291296250c291897f1731250e1e48943062928a61c1815d00fa0ec41189257043e035c21e88311825281e2fe860117c2250c5cc81571296148c4bfc97f139a4b3451e497f8abe35e408a91a51479055e26f838700fa4a1c75d928102ae3b4c92b843d087200ac70f8885050e0ac24a1c6010bfa250c5f0411f8d36047c7d949438a3a18042fe8943129634e451e4943a28a37b20c6c3870319234e7e68fec862b0c544bf88d3140e3f4460082211286155c26f8d79155e04f40128dad16c5250e4a18bf30d1e3a5c5c84221870e01f492b82350442208414591d318da0ac2503c3150d26234c4bf8bf30ab604346008d0d1286281c5c8929f188632645af840f143a2eec4d08bf8943b2abc1f5857321ae1dc2503c521231925fe18a88d3140e25fc50e85571af204542ff8a9906e20ea41ad8ad8943b17fc1da8bf7127e439c5c6497f8bfe234c503893f12fe3f2458f4a078bfe234c18a838700fa495c11a8fcd163d27f60af8d8492ff17fc18a88d31382156c0868bf711a61a343d38bf091a70c5446984410afa33924a0c573223d1fee1b3920c86e71b6c6c1431586e60c545ec85ff17aa0a3c5468bdf119e1a045c089550dda24ca18ac315153a0dcc3fd89430a4634e45c8855f17451fee18a83730ff6) (ReplayFast.packedGroup 6 0x1ea44838fe098db1b948e14c578c2e174a32fc6150cbd2e8e30d809520f51e2617e82fb066e0b4a0a3c78908d2034c0a38ba2980b0cdc1554c0187e60144215430d861a0aaa22ec441089e01ec22e84d497f303d434e4bf181ea1a62144c58915350986144826097b3157c6bc8c99143a04cc207889d04e600ac16383a7039a0bd25eac067055d2eb62af8e68973f30042fe8c0c91370bbc44d49cd8aca3c7a206c40d0bfe4a22130c2c704c12716273857322c110364e685fd1389005600a875108192e5e2a88e6896a704548ac4b3586863bf2594cd1b0f352c8e549851d14f12c7e20e9084962b206458a813d0056103c6c44b158a0a369c696443b888210ea585c1a300552c16546851d14e52bd60d482010a912bce0d4854a95b347d41564ad5a242152251cc0d71926162c28a49f189a2365a4f1c6090c16115415c8ab693c307cc8f5499b971e2f5c89589c292ff09342fe863692a32e542908946926b2e74290894e92132e5428e8bdc920b2e7428e8be4917b45dc53a46379efe36b22fbc6370bed223e290899a8e670e347c8469b880644fa337c6152021172e33782f68a13187c42040e981d20be21e4c565079113e63c48d088803186c62b423f8d16395a112c14100050866638920282ab1b7476c8c2f1535047e20a91c881eb03d4354811f09f2055426f821912a210746a88c43210a3c6c756811501b20efc48285a90c1e278c2ff89f10572292a10cc4df0d1216c453390dd0a11055607a86a9023e1a242e5826f02aa173c86e888e82ab03d408f85cb04de09dc35481550d12057c1be802b0f2642820aac0f5023e254445e85cb078a09bc13b86a90d121ccc0aa86b70b9a43746c0802b0d0610e42008225047d055639980f5023e254445e84f90b963f441df83c50432242413a85e70ba213ac2d4869b08a224142c281550d7208fa482c0d915a617fc532845515051cce07a83c7078a12d234dc0d90c1e46344f145cb89f2254408f88bd01ea3f4410c89090e66100c34d868f226a29d227cc11f09f203d408f88bd12a208647e8890912fe108420883eb13c2172c0af837f126a2b522e5c0f5077e0f1408f88bd12a23f444bf842108220fac3548689120a2b6435b86190b9608fc7838a391b012b6674285d2920b22f44a8811f01ea08641da8fd1078e0f14484858901ae01ec28d8321079a1a6c482868f1a722bfa56ad1a5231a267a4bfc11f01ea254410c88bd12122784399c97f02be0de41bf873300ee0aba484c24d0bfe24e2482c9050bfe24224bfc3c7078a175493e85d90cfe1adc11f858901ae01ec7a2851b85660ddc156423f8d8a3c6428d42258b0a42e210cc6a90d120e1c0ae807d1bda063c8ab8225084210446898851043222bc68785cf21b908960ae915700fa0e1c0c78ded1452008c8fb843901ee13545e08225078e08fa4a8c0f512870f1c64b83c512851ffe0aa8fc50ffd24361458e74835f185c0d74509921a46c43178508921b105c48641558b0a330207ac11f02aa03d2267c41d099d055626f81548d2b064c7f944f9883a35444af8986899f1f6c4c384e309ca287a0aac41d1aa239a43ed86bf0abe13e4267889881eb03d408f8155088a1a544a885ff14e903d608f8155088a03d434a89510bfe239c8738aa892a3055434a8a7902aa03d434a88eb0a42047c0aa844501ea46344bf494987060d0c2b74695823e055422289510bfe252456a86950a422e743d38b9695ab25244a885ff023e05542228d391a9e2e724a4c11f02aa11144a885ff01ea253c862894892a3047c0aa80f5088a2b548c689510a422e9c7a98b9e92a325647a98950928332c488a894095ab2e64376894a92ff25fc5cc493992722e1c291892295a729a406c8455150d03d60ae8387023e1a2407a827704de01f46f6818f0f22361428a84391a2620c207ac15d070e055408f86890d26008c03e8a291bda22bc157818f0dd60a2c73a80f5180a18647e083bd03a208fa50fc27704de00aa322d015235209dc0154445851e3f8c22286451429272e275815f0a2d26ae08491e49327139c3ca49878baa176433f91ca844b1a24027812f07d61e4c01587710ba247248b886bf091e13540498224926b1084447879322e209840498f06923f186459a491d818e035426a45098d12174435886bf0a1124362d8842915b10556266815489a7137c80344bf89a612fc6494155823e18442f3815f023e055420e86110bce00648d48819113332642a888990a2922be03e8387056505560aa811f0c22179c01380192352130c0af84eb152222645b148a1840216320aac1550d26228408f86110bce057c27585150aca1a5459186cb160a24341e748a182aa2c8c45e8d4f121a22ba0aac11f0c22179c5918155070e410427588a10a2922f689b811e915f1a6c1e78f869133080488740a98152350a443c44905323f8a267c103027a013c267466fa27a0be227ec4df15c513e68cd85d10cfe16d46bf44cf8bb2174c2148792835f176420a8898830b16d469641578192034c11f411f823e1334267811f09f21aa436c8157030a06bc2af8ecd1d2a13f45ea8bd7151a2b4c2d7835b0d1e19bc1b884d7232913f62fe8a8f143e42fc56a41af823e13e40c2891d023e13e40c284cf0bfa2e0c0ab8c97126a06bc5a9824d1a6e46420c2c157023e13e427e86a90db2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x224c76a8f9094e713e434bc38d06a23e4227cc4f901ea138a27cc19101ea1a5c27c44e39dce138a27cca7311ca2a842908fa883ab13e40ea44d38ff605120eac3b5188e0e0c0c884d301ea0752623cc470706134e2ab8e1109a62abc6bc840f027a040c6898820988f0ed41c180f519820d0c1d48c47198316e434b4c4785560acc6688dda83ab3b9c0ea49638752248234bcee714fa29b434b88ee8e3f25cc5348fa313cd16e68368ee7216e283c092896289c7249c85b42618b720982148c6a9206502fe2dc82908043138c0104009817e034c354828f22c6002414e83770e3d2f6626f8bd89133137c44c43d587aa4a1a5ccc1eb1f7d09861b48260803f012400f48d9836e2362168c1b705a12cbe2018e109127224c5344a998d321a3c54c4ad997ba1a7434c85230d1e2b644a34b17939238845ca4ad9925a2fda53ac5551b05291e2038a7c91272a4c3da8a788d1b114423b458b94ca101c53a41d593922a8407a8b9522561edc5ee84f912a106763738cc0832344dc059c68d0322067420e80b2833b06448428b2f15b21a340c88619148e224c349841108420fac2f3929122e22a4433f86790f12162c58b921116c61bac0ce8ea503aa3c2a597cbf9148e03d41df8e48962f057c275910e8b17057c90891571d0a11242c58b1695b306441298619188e24361a3844d15b106464c38a47112603d4597869d0d32404434788bd216e04541c3807d121a0642597c943165d2e461e28fcc965f291c8204adf882e10a41f58a910f262b7a594c097233d291e346855b021a1a3452388931c22134c72c8aaf0266105c05f87c6962f388c56c4a4797f203d47d58d0d0d19274609a8b908d1b261c34649b9809240aa491c4df1afd1a363468923077e421430c842110a60f14866492397f23c044dc892313a126e6337868d937203d4523901112461a32523c4cd137203d480849b993a2224c07a8b2f16521a7452386990d1e22f44dc8b991ca228224dcc51d1c4226e2523c6990d1e291c58b4b2f82ba468479b825296531b6c594857d1e46304a4e8c0f50d19243603e88af121a0aba346c6990d1a1a3c4e88aa91c422e723c3c787165d418e1c2822707c135a633f8d6924ed39267248698912744dc4c383b5112641065fc8f019c922fc2449c987226e2fe41da8f0101ea13e477388929ecf189c7b344f9870a08d4820414789f234248d383f1028d41662af80190276017a148c365052141368b88f56a07f137c0ae910ea06b0ea47ab418b82ba062a819c6dd126d02ce2af80b31ad2489a710c125216d28861c68a208f6f0494710469b8d3638420adc15b0f6d3ad628e8eb4a057214c39a80c705a5224e44985212055224e49a889312b140ae49a8893174d2fce3728bf28d2f3e1429086630d2d269e4d385211189031606290daa04702448695011a0221a72810c3f3193d4046822824ca01f2af422a8ad090b718cc42d4ffb9262115448a4ff796c22ef422a8bfa993f3a2c64f489b90ca45ca025c04b113536362918d8c869b18541a648b58a4223ca447cb57168e147c48a45ab916a148c447448d8c2a031c19d83170b96123417c44ad8b5612b27f8cbdb138e083c5924fef898239aa7f4cb89080e2d5a7f1c04d0f1112467eb84909fbf2c6c28f8b029fa70c848924987883a261a7e6c3c701ad24ae4958b6e9f972e4c28f8bda9f8b00ac3c890fe9f872db40248c4c9f57411477389349e673ccc7d5821113793ece75383bd0ef53eae4858f3313153e2604482e09f0f388c1564f8392a6255c311895a9efb255c794890a9e0b3c144614e579742395c5624f778bf61e8a7a7c6ab1fd10d5e18983569e972e943118ba890a7214c17b4b9f973e41ba731c5471cc61532799c20b04122c6a78cc5fb12ad3c1649d820f12152fce3558bf29da714745ca4b9f973e17fc3008bf69d9b3c448de86089d6b148449e4ead9fbe256a4bcc97912ad24ae2038ba488cb0684232892a9d37101c4924e978572260274ac47308b113a685184e9005504b607e812d20652f860fa875e8aff1b9c5f0857e88cb119406b4e778aba124273ace3902de37e2725ce750bbe17847254e759c6a177471f43f58b3a0fd2731c47f1121034606380d1047508de37482369caf0ae45064d8982ba3cca606c6ab0aaa3c2a3e3c79307d63b923c3cc0d1ca228ca256d0230846157430b91b716da012c6c4878718990446708919d196101961e3854f077e15dc0328111095a11a43e3802703593926347868d120938867d986969c3b21247c183609c0f100c23d4de1822a35426ecc0f51dcd018e27380629b8315540d383fe95ff408c211878704f23622523c51d15fd23f61909112869b0d3472480d6884b1e1c21290fa8b57108c2d5402980520d1c1398615148d238e77388fc91bf237c28e88e29b5b100c80b4da790f6361668087de9b072a440d391069ad304ec09987929a873b5421b49238f36129c59448c191820c1c4914d398ab6043269bc6d92385343e2c58e1c99d71aa436c8ecc990b036c6424cc18d5a3a524d5c6ad1fd1232606d88c889ff13fc4d54cb78aaa39da645c311220903de07b8c8a9523009c5484ca18d66376208fc5b3023d324e0408dc099230e8490548d189c62342643c55d19211d4e0138752990b00ec643457183d615c2394c1750e511c06380826a920f) (ReplayFast.packedGroup 6 0x98c9148ec10c3e47c2537c1a71e9e29b633b83a694cb18847bb4a63a1e233ba52fc26718cd04de09b822919a5295e46a82b911f529564768a950a3e29ea528c5730a9e46ea179d28305e6166a527c03119cd29266648f3b093645fc818489b9842226a34fc47f0d3d26e60ef89b903b902ce5e080b2861b0adc1864a47868609d421b4a41a57223524cfce35093638ea460c8c1124e18944cf45d1883a35a42e8491b923618643c449cd8a06105c69643d987b203a24e4d171005609e40d7491b8c3216d413885d68b9719fc48d881881d303a42e549c3856a182a4e0d287087234b24dfcc9105f126e60f78d28936f09cc17a499d856a3ee24cdcbfb1fee3e724cac55b026e35aa089c3670225264620e87da8ffb155c6a3418591aa24540a08df3014a462446140bb8c221ff405d919b030911161da8444931f17442e980531b0109fe2b0827e930b27540928ba092ef0ad48cc496d941a04944b047b78d060d941b38a1d0a0a1edc09e496592c2047446a493d832a2122499c30b11a1244e17c82fd04a240d2487c7b7121304ec20f92768dff2ac42fd8aa6887f01f496b83b507660d4419e8295087e1bfc86c490396e2101c5d448f184ba214a46fc029005523166268e76917f1c4c45e48bb809e09ea45ac2d7073120b60ae8ded025e04d401587910872145a275c3651059044e27581129127057422087131826139c832850c8ff70a3c3fd862f04e61d72434c28b18091fa604b90588fa7057473085150afa06323dbcce517910aa617b892105511cce76d9049201916e604e8561112e16e40ed460583460e9a2e4ceb522211226244848b194238b22dfc34320c516e608291e48b57237c290852314e105463498df102a1162e6c688b515810f561b08d1d10910e461ed910683ab100c688407980ca064403c8a6301ea26440ea8b5122562cfc34c90b70d1e04745ad892d122507560c8807900ca298c4c880f5216e04540928e59167d01960ea806507aa162c0c880f500f23b9c56c8391216e047475c80f517ae24cc9408cad0d3215947fc8baa872301e40c8839087ab03d40328079032216ac07a8a990d3a24b41ea45ab9bfe3b9c550439181ea26dc34e86990a461a3c45d892d1381019603280f500f206441c890b713363b9c3e98b170b561a6471086650d1e2e34656844116ea413c609439181ea2c1434e406581ea01e40c885b91dce1a6433185bf1c420e440328b8e8b7f198c03c8191138601944e445b981ea25b47e883908b5701e40c880f5136e43ac4ce43919dce2e547108aa083ab0e440ea819100f2261407a8b210b564a042b28ee7164e32b45848ff90d3116ae52a87e91205162e72c811506690e460c881d500f2261457e8a55024a0cd607a90b685a326e43c4407985a20cd403c80f5072203d453086990d3a1a3c2918a650b72237219ac2d100f2376407a83911bfe29b203cc07905a203d429a83350b1642dc08a811d024a37b4487458b94be43ac530407985a237642c580f50b5642dc08a811d024a243c5a483c71e722d046cd8c4f078a01e406b45ab932a0cd47da458b9fa229b219ac965131e21a485b42d185a20efc07a833512ee3b9c29a84030d3219943478aa9234e3c7c54585651cce036219ac0f50e6603d477390b7022a2312168c2d112ee162a168c58b01ea3ebc2e490b70a6a045420385bf11e21a6434e8f390cca1edc032893d213a0cd456d81151bda0b4219ac6931bda16aa032c6650b1e1b6c032833508aa181473347b7822a37b445f45c99212162e07a80d9137e17242c580f51f6a1a6434e84030cca1a3c8d389cd1bfe224c3db8a7f0a4624b447049cd948629243dbc9cd1ccd162e7da8699080e19943478a4112ce162c84e8adb14dd17262e487b70e6526fe06c80f503aa26fc5288fb50d32100c332868f14ae469c78f904f14a526fe06c80f5223125de07a8390927b03d434e8ded049923c607a90b7022a23c2484c0f50a6a42dc20181151a22045407a8ee7118b37b449347b79dce14d44bb8403234e38446888a8b0f6e2a5a449d1a70d1e25bc5478a831a221ede08a92d88e673b9c52385348b933b9c52745b98a3a24b452f44f9822a06540e241d5876a03d40ea43d591ca148c54641d583aa06442dc84f91dce2f744e485c90a46251c1c683b307aa1eda2e4c19115422f74966894725a2164a2dcc0f517f213e40ea85b91dce17244498b590a46245c3998f1f094a3d12449c5c911260d0c92648938b923b9c0ea8bf911260e343ae48939212148c46288ee8b9324f41c688930b9224f477381d509f226fc5199181181126fe7d28403234e312c4b1c21f207d17262dc8ee715662aa441a85c8927b3b9c0ea8bf91212148c822894e921326fc54b87e91279224e1a182b3055633444b182f48f6f469c81f45b98b7207545fc8ee711261edc1a88b590a46245c4848f9091273b9c0ea8bf90f6e0d44449852312123e44462c8d7118a099c0448c591b9524261c6906d11ad224e8368a248f6f0d4454b85230e6623ba2dcc38319b113e607a84f903aa06442dc8ee7121116e62dc84f903223ea44e487b7172916e627c81911f522a8227cc0f50b720d0c39984f88e3f0e3444945b98b721c7a3aec28f0eb9224e1a18f908e3f29cc27c838d112618047c88a7914d20d0c203871e912729cc0ea84f9071a)) (q (ReplayFast.packedGroup 6 0x7ac91c89af0eea26348778f4701f649e47358be30335017e0b1844d02e6386467d8cfd00be379c022844b021605a44d7898d02121c6a178c3191c5d05a60a0813d0212140a085c6bf03a207cc1fa405f9c72113471981731c3203e408a81691bf207c473f8e89205e017c35c8561021638dc64684a1123a0d042bf410b9c7200546e6816308e637c473d888e80bf113408a81731c3238e40b48df91cfe3a2471980151b9a077408583b50752017c29684e70896144c71a8cbd1d2a38da00ac1731c321ccc0e78de7002a11c4241848b1c6e38cc1f382f11b2a112c71c8e35092a23347ff876c85e305cc5e28e18802b05cc70c8733039e379c00a8b64829b012c1574015829a05cc70c87330396383404081cf1bce03fc0e9816301f2010c2269209089638cc8178e391c7a38d427a816900ba0f946fc801503e23f747188cd909aa2504253864d1c7d05360b98e190e66073c6f381d3039633ec67e85a5029a167471c889b02ea365402182f105551cce0b98e190e6636545e2ce391cea05d45e28de68e6705cc70c8163008633442608e390e66050473f8de702d237e25f1c52f1c6d2f1602481cf1d3d2d965f18d9492f321441584941848224e436a897889ff24e44bc417382e62f1200ac2a31e7a389471780410b82092400a417389fe379c0b98e3889ff2d946ca816301f20114081898d027a301c27f86e31c7a03d446789411056392a27fc16316ca36540228103131a04f46038c0909fe144a604c10302c62d946ca8045027a26bc4c64c07889226ba5fac47100c92f8e0ba8e38820304046fc4b2d837e2cb25e2ce3902da37e25cdc3ef07d52cb65968de6972314446fc4b6582ee38e2596c1b703763834082903881f303e48f64aa7874a38ba523cc8118fe1b02518ccad213a093213fc68904fd273e07a906c9393190472647b38f660772480c2750321015603b8054835f047c50f81ae8e13424c558446f88de3c3c44b810504ea06ba237c46f0e1202742b0861904ea45c44e48789025e440a384c4150b664992237c46f013a186434487090b3911be480811f1392291c84b846f148e03dc795490188363f82066c901165a03344e78aa714612b9610783d31fa642c2553caa7099a2e4457283bf181e250406689cf1736422c3c08b278cce1b224a0cb27236a2502593cbf5164e13346048c070f0247c40888b9115ca03348dc8e58928325045f18901165a03344e7820f1812303c5c88ae50b2e15942b391ab178a154486b4941980e30242678c0f099a302c3118b651d9a11544a08bc4981337fc593c901165a03344e78a319d722f8a4e9c36f06ea19ac1e0c11503aa171a066c0cd12022cb41e08c0b1e5228c2066c901165a2a9c4af8c0716ca03342018aa71722274c57240cd954e2e445728c6716ca033460389d388f611d4043845519422f145cd8cb7022a411a4d5c45108e903360668bf5135e4152066c0cd0782274c5b28b2717222b940498c09056a186460386891202311c5e289ab1f1a1baa623c4551662407c30749d387822e4457280cd1202274c1df86ea964f2e4457280cd164d30264808c4717222b94066809311fb186447e43c197222b940668093180e0f046078be319222d946048b9b19822fd46938a9118c133060668c0719222d946048b9b17222b94049905d19820ad4678845108aa264c5e24cc184c63c92604cc0719222d940668b9115ca024c30a85d117ea328467882b517222b941e08c0f18122f1465fc1a718a130260668c0917c532865c88ae508a211547b78bc499232e4457280cd0126319e553890112be2cb2630cf6117890f065c88ae507860f0456140cd819a2a9a2bbc2c7168903364808b2d0ab62e4457280cd178a069c2668c0b1e5228c41e782031fda219c08a806106e2199c2b285770d96303a066c0cd099a302a066cc6116ca03345fa8c0708aa26ec7888cbf181d03364808b2d0ab62e4457286ad0d1203346058f29146218647bd8c071376303a630c901165a13346058f291462257e1e783cd04060c8444b895f086d315e2ad8c20989b0cbc13183cd184a0c8415a925a985b0cbc1318f5505ed2e46553832f184a098c6268321056a0b5c5188b9105ea1ea404382f716ca18645fa8c2d22a62e6a626c901188f0f345964c2d92022cb45c8855f18430f3c10183d498132d942b38c07180b399c5ebc665238d2e464e789011c3a2cb24a6c2c505f124065c886b907522b944a68901154e0d6c1138fc7232d2e46480894d070a089c1f0834314620ea45728aa706b63d446034a29870a3382480caa712020ea41b08ae49203253408a8901204e2e6a4a6caa707522b941ad89cf06e20474514894c971f42543054b8da4721de43a4852a90d70f9c239886b23e6023218ac4a506291bfe37f8a9e955337645548b5b8d1e2fc25acc01b24e92d460418c60865330b41944b4992da27a2128c25123412d068fd895a967f1a2435486dd04fd2c9e13a8092964301e41318b179ca61a62582c5b115fb315c0c84ad9989e2e4213cc27904e200aa54cc5c91d5921960ef81db020a2632372c0531fc513962af8d09033240bc2728e5a8597382c29a42b781ea3eba128c2511532156c37282b70d5a3c5c13d82cb10c92a6604982b684f7094413d49079f6a3de42018263120d29e6311853b0d9a14bc4244a73a0ba) (q (ReplayFast.packedGroup 6 0x1a471983e51c7201740378dcd039e38640e68e0d03c6020402481b7000a005407c8cfb19fa028c058881105de3cf42cd8e251c5e38ec020824924722cac3ba84f10de205ec08040b185aa163c00a8cfb19fa38c407282170e8e352c3a692391c760bcc2cd8e2505da01047178e3d04922bb2034c06f1b9a073c70c81cd1c1a078c0db8005088e01a4047c44d1b2901a62c7801501c2085c3a38743032e023c0348e24811f31c42458cfb19fa4ba417582f31c6238bc4cf8f2e80df02c4706806f1c32023c6ca8e39036e005407c8c650e0e1c2c39d8743246638ec2528803104e04fe71788c91c6102c60378087000a156c874406f811e36540378e33000a07247068d2b01b6015c2c780150b3e39b471d8e37005e2e6471a82ff094620e2047c06f011b1134719406f800a163c00a806f01b603746ca8e190b3e38e471d844b1c7a38d407a8b8c80df01bc71c4071842e0c1c3a3406f880600140db806f1bf201c401d808f1b2900ee706803b000a163c00a8179190a31942388e370e1612843a188e91c32167c9468d2b1ce6144a038c06f1bf2100c0db8005039238640388e3507ca023423884731c6e023c6ca89111c76150c8bd408f9c2205ea046c03b002a05e438c8d9509e205ea038c1c91c3201bc6fc803b036e00142c7801500e211c404687170e86085c0f3814280e3072470c803b036e00142c7801501f2023c04687110e2e1dac3a18217017a079c71d84af1faa200c4158e371f2a116a037c00519c200ec0db80710ef21c5c037808d1c6a11c4047c473222a38da038c1b7000a163c00a8e8f0e861bec6be8e0d03923862037c3e50076163c00a8cfb247210cc21792371c76176c05e849d1c6e167c71f8e191afa30dc3a3874505aa2ce439d80070df602347188e0d08e20b6429e8e2e800b005467d8cfd02d201c4719800500de06dc09f84710906373401d81791b2a112c0bd8e3d1c6a37e41f2808f011a1c543888d4b1672292475186fb1c7638fc7068cbd0d9e1a7a047c01500de06dc09f8471000a120c6e680711c6600ec0bc8d95089638d40b4817b1bf202c406e8c3f1c321de40e48e8f011d05e663280db18f504fe00284a100de05a409f8e1903a205e40c090ef08d105e625080f909aa33f467d900a827f01c47198169000a01bc25080f909aa04fc0bc844f02f646ca0bccdcd036e00542258e731c7236542968c6512221c1471d87391faa38340f19271172104fe325806f000a12840388e3319f633f40248c1f24f6073c0e6848f05aa3864360865d1c1a078c71e86591c62020471f80e5060a1c3438181ac80df001407c806f09061cd2037c16900de365403e814080df373400a8c650e0a33240378103020a0c62037c16920be2f52002ce39000a37340b4806f027e05a4037817b00e2113c0028dcd1b2a38cc0db81cf1c3224440a1c5111c7504fe08192da800b38f40b4806f02f601c42278d951c6638dc1f38015190a319406d8473036e1c143b990050ed60b542de85c11c4a013c121827b1c3238bc0dd82d9000a38347188e3f03ee3292037ce3700e238cc71e8e3900de0124022804f1b9a365471285c11bf901be6fc8e3700e238cc00a806f089638d491b87750ef21cec74786fb1c1a04fc0db81c9039a38646e6803b01ba409209fc015089638d491b87791d1e1bec7068169027e06041988e1880df37e471b80711c6605a400a80f91b2a113c01a84a3028601bc3828cc90df6383409f818f195e0eb483e406f9b2a0054037414380e238cc01a8015036e32146e681cf039a3864706879d07d901c60b4801500a211342238d951c6a01c46fc81431c6e00bc91b8dcd0ef203b474781cd011d050e6ca8e3504ca03e40a1407180a205a407c807108fa050e1f884a109aa457421540719c6e11346ca81690286386407084471c6a365400a92370efa1c3c0384143820601440bc814282f7040c022817b02850c660478df8860f065c61a4265802a122c23e8dcd005e38da11dc74901ea14a20b9c173257e25120b9c5fd1e3105a60b481731c6e38cc1f384f1002a326460f8dcd007611cc204876d0ea23cec387923718ca06b671a844b1b2905ce6218169234e45ea0b4d19d089a365462180f9088e38d471c850109e238dc0b48e3b094a135400a8cfb19fa48dc3be870f1e4e1974718416987d20054595802f1c321d6c6e6410b84ca14a2047c6fb1c19017e6ca802f87d212548008c64802b05cc70c805f1b2a39d471c81751bce040c0f880f9005e12ec00a81c9147a06b200ac08f1c6205cc70c805f1b2a39d40f8802f097603e442a8e2f0602167c71d858f1c7205d46f380151b9a036c02b81631c1a34ac5cc8e370ea63fba017c1731c32017c6ca8e3902ea379c07c81631cea07c411d81c91c1a07440db8241020600546e6802f01b60ec41da8c8d19de38dc7388e3b1a2a21ac8f28e32811f05cc70c808f09762142047c1731c32017c6ca8e7502c6023a02fc163089a05cc70c805f0b46042c183850b008a05a2183c10b02e6386402f859f1c7638e42268e33089613343538e3d1c6a0f9491c87750e62058c0a08de7060e44b43008df2821738e42268e330216379c27a805f02e638642cf8e3b0b1e112c71e8e3524721de43a480f50a49042e0db81731c32017c2cf8e3b0b46058c2268e330392112c2608e0d1c6a) (ReplayFast.packedGroup 6 0x20ac18a882705aa06dc71f8f9505fe38c414282c31dde003c09440138096004c01b84491c6500de03481b700260fdc25480bd1c1a01c471d81eb000a379c07f80371b9a38e400a8ae10e4e1ce40cd852d0906119a034c0371b9a012c02180f900d1004e01b8dcd0096010c07c801300d3120c050401380e238ec71c8e35000a379c05e8e0d01fe00dc6e68015036e01640098e32809701c471d80bd1c1a00dc6e68e3908a203e467d8cfd1b2a05a407180e11c6238642508483029a012c71a80b1036e074c034865d258502c60028de7002a03b403c8e3309ea042c91c4071806e37342418071003a0c92038c0db1c6614fc25580051bce02f470680ff006e373471c801501f233ec67e80a1036e2b84393873900e238640e9846b07fe14b40cd81e9186637e2038c0051bce38e405e8e0d01fe0054570872b016207fc03840db806e004c6e640bd806e373407c84a1090602f40db80da817b03e401b8dcd0906128405e80db8142007423440bd806e373405e8e3b0906128471c81cb1c3211a42c880051bce00541f183f107ee38cc71a84f50f0902f62a182a0806f38e40028de7002a021c01b8e1901ba38ec25080bd1c1a150c7368e3309ea036c6fc80fd025611c47e740db8a8612840a4846a817b00dc70c80dd1c7600146f381bf1c7201c40ff80b10e560402058c747021100de71c80051bce005401b8d9501b6319405e8e0d037a1ca409f80b11c6502f601b8d95002a38e405e8e3518ca1c2c3a487070e621c1479d845102e238ec0028de70a8639b471984f507ca419c2948f39225902f6228803702e238ec6ca8e39017a4bd470640bd81b600146f381bd0e52367c7194037889638d471c80051bce00542268e331c7a13d401b8df9017a38ec91c823b0ef102f60bf859f01ee39fc36a902f00bb03d449240379c6a0f940028de709ea0174101803700fe005407c80fd030238ec0fa818f187e419c05e8e4b025a1be4414835d1c5e09241b7418f89ea1de43a485970a4d06067008e91247103762288171000a379c71c801501ba079c0df8591042e11343a38e331a9648e40bcc44b1c6905c66ca80db02d10536241844b1b2a038c0a68e3082d338dc0028de71b2a00c400a816902e201ac3828f3b233a38cc91c91151c6905c60028de70062005407c8cfb19fa11c4241847f090237340bc81b7037e06f470c8e0d20a241f20b4c58f1c7200146f38d9500620054035870b0e9246747868e3280cf023c0028de7006e005407c806701b605e4632877f08e21c1438582d51e761d0c3cc8e3102d2129c663865b06ae3d140f083cb0446085470c41699c7e467471b8169088e38d20b4c3e91d45004e24280f9199a001481380f9009a12141f8842b199a2b9c0b480130c323cac13c87930ba505a6242874e827f00146f381bd01fe1c1438387390e76066c0028de7037a03e40f58e3b0956222c428813e8293410c860408d800a379c390872f0e7632cc239808c828b1c846fc4143800a05c46f34101800a379c0dc80ff002a38e40808ae1011a3652084c0f9191a04241888e30821300146f380ff03c61cf40cd852d01f2323418f8e3f002a039410b8e391cda38cc0028de701fe00540388ae10b221c9c71d8f3b0a2238d424e8c3e820300146f380e10e5238cc736852d1a2d01c60f180051bce03fc6fc80711b2a03843cf87290e7a38cc0cd80b18a5a39b2038c0051bf2379c07f8015089a38cc57087a10e4d01a60028de701fe126c00a85710a5a39b47198059a472415c570403b81f220ac71d80051bce005467484a71c32200c07281e71c1a06e4297821724ce36a2002c03b1c6a01646fc810300e201a40028cfb19fa0404708850f20a602c2080c03b1c6a01c4034800507f21f6c7fe40b192e20aba02cc00500e2016408487db00d205040838ed080b305240388069000a016470680b1028604046ca41439c3201c47198e3900d200142c7801500ce017c0c7870b0e8623a46e68049027902c602c8e0d1c7201a4002858f002a1bec39b8e8f0eaa1c2c29384f1016236540c08140816301a400a8c6525b6373202cc059016238ec0f6814300d232bc0388765234e05040c08d95000a08d41ca852d03de00ec71a801501f233ec67e84a30b4a361c17f8145145e373463280db0e0a3cfc71b83f70d3e11a20a2c2ff000a163c00a8049009e3734712807f18ca036c38287250bca127c77f82f11c7d050e0588e3b03da38e40388e3300d2001400a8e1902023654771805e820301147088144816305240388069000a15043ed81410162063c02281448163167c002405f806a0fb201dc005007601c4708403b80761304002403b80d2005407c87351b9a00ec71b80b11bf2414c02f40b1807638dc24a80f900d21cd46e680711c6611cc00a8c3f08b21de42968e8f0df63834082877b077a06ca01dc0f900d21cd46e6842d000a163c00a803b1bf202c44cf859f1c32040465a8e0c82033064474403b80e238cc0348005002a414c6ca8c650e0a3cec91c8e3b0b3e07fc9188e19165a00ea058c0691c7201c471980050b1e005461f87791d1e1d2437d852b1c1a01e4082905e80e301a400a84471c6a03b46e6919d1c6e113402f406f81da3732034c0691c6601bc6e681cf1c32073470681e3000a06dc2c780150162365407080708163112c0028e350982)))) (q (q (ReplayFast.packedGroup 6 0x236c08083cc825716ac5fc407180e22394034813e80e301c437180ff81ea23b2038c0ff00e223ac477812b11ce189409688db1632231c13a8191027f1b8c476412d91de04ac47386911d6e1a64476412b91de04ac46d8eb71dce23b2095d003118e01c44758e81163103fe371847100e223ac476806901fe2392038c8ef1d8a23b403488e5099a04ac2d591b523462e5c46e88e700e22382095cec51c0504a60348feb11d901a6349806882171564789406991da01a4477810b11ce04a431988eb0c3e03d432741298f3603d406c86990d3a19942d58f1f188642742b288dd1cce2382085cf3911d9042630380d882030cac13a88c681ff237407ec9d711ce1a3c34c85ff0c02239c4eb88e481f33fec4a940f79bee174a070c5570b4d030e06c8627156902f68078aea8163245493588c2812b154c04a8af507761c7204ac09508c602c4890801b0b2a46fa05cce4b214902c605886b5012a448427384630b2a22747a440b18162154c05c833f15ea1c7205cc61301621984265855310560c7c2a481a90e3902c605886ab0aa6184c890854314da1b02058c0b10172150c89040b9812a02c42a9861308c602e483f82c90b0e1c7205cc6ab2292398a058c6130aa61aac36086750aa6151457984b90996222441486130cc10256061855301622bd405c80bd068e184c17c809501b720ac33040b18d6a030c2a980b115ea036c04a80dd8776035a06dc0c30aa63312061c0b90c26154c355854308c2030c06d86c0818719dc06140db868e036c231861304e60bf492e809b058e00aa06dc0b908c2150c1b580c384020e9c2658854817b0b1438e40b9a242154c0d585450cea13b4058809b11bd02c62a98af50c261aac32e894d0e3902be06183a6814337cc112409f8b022a6a047d20910c9005e00b80f51dce3f44559401781ea005c591869c811b14745fc40179886005c03c826301ea02347d78a9c811b310c00b807904ea005c4b98c4314d2279c03c826304de09dc40c80d922860ad415c8d51172e292c6b086812215005e07a801715263aec7ae88ea802f005c54e8e1108060364037c0f51f69005e0378c43032216c47088e59082e005c35580f515a647346b6407193420362037c4cf0d262a9434780570d3101ae5b6809f22122312033c06711d501260248105039a04f2034cdd911d9019e76288ed0c262a145ad88e680bf199c7a8405d9d8a23aa02cc561013a1ecc3d440578d421bfa01bc09705f100c602b8037006228147628b8700b23fac1aa900317161adc5c08eaf1709016601b8ec5170e0e2402b8b830de62e2c31289c880af015c5c580370dae0d5401b405780b2015c57d40599d6e00da02bca71006e015c1c483cd0d920c84333869106de2e0c131924a80af00dc0188a050c3e0f748048b86806f015c01b8ac080af2e2407a86990d1e2e0c8f08b85171203d40188a050c3e3bc45c58a710d321a7419786630d1e098c305860917060ad43198a31170e2dcc3288455064203c459e403f9f7a0642018c03f171200c457d8dd9076a2e2a025c1f3251d00fe0188eb715f500c65c28031224e29c201dc32b01ea1952018c03115823b1401bcb891bb235d2018cf29170d00be2ac855b00f1005614490d0802700944fe400f818e0c4c1414005800a128c009800f12f23862009c44b000b003c70c80051bce005401b802f002605fc2268e331c7240bc27a8e3d0d4a0172009cd95000a379c01880131c6e38d400a8430805f003c70c802f0b3e03e401b81f1007608e41da80050d4e168c6f390ad1af2249c6f983b1097e3bc42fa88c08077057401b402f801e386401b80131c6e38d41f480051bce005407c8e7f1b2a00c471c802f1b9a48dc4d180ed0ef21cc47198749119a13d42388529227a019201bcdf9002638dc71a9237000a379c00a87791d1e053a007ce39002638dc042804b1c66003c24b81e7007600dc6ca80051bce13d41f3801508962cac71a403b815e00ec6ca80051bce012c719803f001e0054035870b0e9238e42c88f0c807700ec6fc800f0aca004c0028de700b203fc70681f700ae2ab486f8cba80b300ec6fc80f900b238bc184805e80b300ec6fc80671c620bfc0258e33001e00146f3801503fa18c471a806900b238e2034c0051bce06dc0df86f71b99019e07c830500bf30ec71f403b81720bfc0098e37009638cc1f380051bce00fc00781e7010a005407e87210df2017c6ca808d1b9a019c01d8e3080cf09141518e25049238bc17482cc8077003c0098e3706020c147178e3f0076164471c405f9d1e1c2c0a1405781f20bfc06b84a71c7e0c24553404b9c72012c00781e7000a379c2c8808f00620fb41968152809700146f381b7037e01ba007c0131c6e00146f38e3b1c72003c24a8e350096365401883ed0e0a332428881448097004c71b800f092a05e201bc05701c2356c02f400f9c7238ec0098e3701f2080425288551c5e003c71983e7006e365402b80e100be1c140cb876b105638fc5a8845f03c607942968e0d1bf228f455640379c7603e401b882b1c7d00de0078e3b040203e42528855104e38c47178309002638dc3038e331c7a19340bc92e30bba18b2007c08f000a379c0188e3b1c720fb40078dcd037e019c71e400f8e0e1e0c38285e5000a379c018820101f2129442a8e2f002638dc00a8c7101da) (ReplayFast.packedGroup 6 0x3a612280648093019c345812f07e63b946bc84df143a03440998eb70de61a8c01586b704aa097412d82f705f648b4188804902c23152068c08f027902de2dd8c9f0137006c4784067816e019c1b2836309be034404d8ebb20360e1c92b850303ee1afc16882a3137d026e06880b706ca026c09d8bc8813703441b3836506c6026c09e40d19a2202de05b836506ce103c01540b786ca0d8c04d406786ca0d8c033809b816e137c30d809b0bc6013c3c440b7803a137c50e86bf0abe1b944918d110dde0b42033c36500ce155c3fe87b680cf019c05b80d10c2a0d9435f8d470cfa100487640d1816e19f4033840106c624dc11e8e1f02ae4a0479a888501d102de33e806708020d8c1da80b7250a24dc4b180d11e6a0f6205bc3b506ca0d9c01583630cfa137c35f8d4703d2225424c813d1d260df452c81f3016e309a0f4c365045619f410d83b506ce00ac34084df0d1630cc1d88465221d019e26f80671c2216845cd851280cf0fac33e86b90d6e1a2c82886b906ca351c35b8363047a07a40e781f300cd07a635c83651a8e08f435b836309be234452c81e903e62794033c2411a52031c03341e9a0963aa45dc4151881e3442097c38f193104ae5aa837482030cbc02e408f82be111c92040719e663c12033cf3505f1018e1da806702a2018c1298feb236242140598bc10baa176406685a90d6e1afc3ff8c99077e01c41e683cf0642080c28d807b011e3ccc0c24071966e27e44858b331fbe2be408089e280cf0544031815d0baa22bc4138e8480c7250c1378feb02a2019c1da80631bda04aa031c067078e0f143548689009e1e44038815d1ade4804031843907d625c4342812f096a1b442e687b880e307a4033c3b51fd60efc0a886a90d12310c5cb8d51135e137c08a804f1d162d8c4e085650b120c2c23390851eae316415680671e66165c03842ad81ea42dc34e805d0a4601920f4c1511fd60ed4095c263210a07a402e8065037e04ac52d8b4313d107a6156809303d20abe6f98374855b0a84197858b1ca90a868a8832f23aa23ea14ec42108220fac34484410b6220f42744151884210441f586a90d120efc0a890dd1b02481c6938f0682a30f141da8feb083a108420d867f0f26173c0af81910a2a15942c28d0f00f6146c19083cd16062c445998f1515f104e684e893114aa110414e885912a604e464b925309a228e209cc93b1216249426c8f7d0f1e3ae409c92a90b22257c7338150853b1b7461783b7213a11041dc8a9b00f6113c25a840302a203e423a404b853a012a077c4b10a31012e150804b04360c6c561404b854203bc18d81f30be2012a150c6e706ee0f82144cc7318ea1b02142c96513d10a0e2a08a1d21fa141213dc32f03e109de02e836103e106d60da851884cb0bd449082ac82730f3c4854021884a2654010406b84c602ca010c55d004212b421186170272469c035424586c2050a083c0250266041c7d942438abe165c10181df205e08ee0438e06847305cc02b8123025a047408a8239204e103211cd0271f3e271a0b9c173129624fc112c6010199085e0298acc842b048c82341ff865e050a0fec385087d02be0d380ae83f303347d28b61177a2fec4d08c0283ef104c668415b843e056a0fac30104923c820f8c6e303df23ec07a88fb11c623ec02e81ef11ea03d40f8869d1a72162c2af8dd483e30adc13180f5116601e402e90b7022a403446c41ef91f601740f781eb032107be07a86990d1e275c47b41ed812a157449984ad08463f0a0f5c26303d303d458b41e5879a0cbc1908263248e0bda0f1c801032107866bc86b90d4500662ad8f0a8027006400941d38716062a0e6c3870eb902ce58280b283970e1c2754029804a00a20e4c26d04c106fe00b8ab0821f07e408741bb9c2222620a8c151111d06e67bf8fca835b048c8bc41ab84c62b920d4cb0b1d4d066e7a980cc831f09d46df819082d30494843904704c6100c93e415389be1ba472c80e1155e048474f851480cb054c7f5818f151e03640b48a93033605fc54a80f500ca06aa0cdc19b035a06a47f58a9483533eb462181b9028605a454981ad03522a340c78a8f02fe1a6434e85c50cca16ac84e826302ba110453f8d430a320f7c4b541b9877e06b654b8ee706f506ae8018a8c82d305fc0c78a8f10122a5c76281688353063c547900302fd063e0c7819b81ea0dea0c7c18f152e3d4c06c418f9fd6411454a417f82fe0dea0c0c6110ba105fe07a8ee7152e0efc07a89df01b2050c02f869882f310447d3414d822a0e140a641699bb22a52032c64f0c462a5c7f58a61152a05a4530843500c905a63118a970d521884547861f02d211043458db302e3137c4874169a23200c20a9ca971bb20dea0a7c26705c9052635f861b07fd050e0a180f5029229140a7811500621bb46f688f2829f03d408a9027022a29144be812500624034590414d844e062a0a4d0b7148905162ae8afe82871b8c56b413f91aa27a40918a0c825b03d4956412981ea0332080c62117d234c459940ff906a2ac207ed215136501c654a8b1b137a288c034c11d1cf1019e4a980b101f2295c6e7405d80e20174033812d11da01a407e88e480bb01c402e812911c9017607f8071020223ac5f388e700ba411447640ff81fe017602e8101820204fa096cfeb00e104060c88071076a)) (q (ReplayFast.packedGroup 6 0x1fc7d782631bf642da041cdd9001900060068001010237644544081801a02043318bf081030214041860e801713340314001801a2fc43478539213a0efc0738001078a0b4c0128de28003248409e800d17e21a3c29c83c5059e362c0008ea1219617e2000c2d50016000405a8081010a38247078701050104f67a080e681df2ab400981b481cf003407a8e15001a03d40428083155a378c9208ea11c8903760068bf10d1e14e403683c7021a156c1df83c5189e06c40178f4101cd01fe03f800d1bb2037440683a9108a207206ec3b500ff07e40068dd9077e20ea030c09114790036077813d01ba1ec43fb807f00c2047400640dd81de054403080dd010201fc1c981c5022a0782077c23f01de01840f48d010fd508fe03f80831a4603740f482411a020186030813d0f9e03bc3e480dd1d8a3a1c3ef40ef81ba3fac077415180c204f4040807f0f9e1fdc690882281df054407781e903ee355443141e99df603720abc049109d05460778061010202140a887e51ab21f520a8c0ef0102021411f8d0101de04f404080851ab22092077c0ef02a220340a88061027a01b43e687f71a0201920a8c15701de037409e8245107605443708d01110505460778245027a20ec0ab808103d2220c10781511b4621720f4c0dd00c207a412d42459fd603720abc13d00c21f3c07787e500da1f5c75e87ab1eda0372077c0dd00c207a4122825502ae0964077887904b7153c3f390e484b3341c68087d082af095406e806103d209643ee88a31dd2153c0ab425984b2037412d806103d2020403f825d1dd2153c2a887d700623484032425d83d20214041887b0a9e33c4785888c84b71b7c370887a84b3037403082590dbe361212cc35501b90956122813d1a0e207a122c0dd00c207a409e80850106154c87c8245105e385c41942458aa601840f480dd21f2186c872824500c2369a122c55301ba01840f4861b21ca03bc3ee81579a0221e2077c0850106385a06ec0ef00c21f8c040807f038a045468480dc81df01843f1813d106e020403f88711a0222040e281151aaa396442b40dd90ae348440540618dc601843fa80ef027a20dc03f80831a461334456406181de1b8c040807f0106055c356824500da069c45888a700c236f46248c93203a22b470286231b8501860ab824501de025c04880610aea15e406e42458dc6091443841578dc6055c40d42458dc60952077c6e3048a21c407787f504ab02040428ced0092215a122c6e302ae206c7c688b101de1fd409e8837101622044698ebd022a1f1409a8f3100c1055e371815681df1b8c40580ef05aa024a120cec510f5039e1e380d70102020c5b48e131096039c075837906ee363a11fc04910e633b442e41f98102020c407827d0fed07de024803083d341d42b54167870615ba0abc845101504f675b813c82a31f9c942413d90160ea4077c8451035037e2018407135e280a05cc9cf01ea1a7406f852300ba147405c8f3901de3aec45e815d1d76398445f40ef92de24b44b340df939e019205cc1b701ea41b415b826300f214d4201901b01ea1a6434e868f0b563e0445e404b875200e2023c3b11f3100e601c804b01723364023924e817311343ab404b80720d4496b403986a200e4158837f050e0acc66c804b108222ec0b3404b80720d441588ecb076a0dfc32484b301dd00e61a8816300960f2c1a88ec719b202f42619209007201ec6cb8299089612f48b180b88097012c1554039819a03d47238dd11c823e3c18080df13de28b43b48767057a0f5c39d8281000a0a6471480390e4606dc5fa40bd84ae0c3205bc99715f2083c5ab40a99eb60eac2324067a15606fa029c02b113a4a62024c4df00ce2c7c024809b0152014c05b867915c609b40b880d0816f019c58f8049013602a426f868b1d164084389815f199d02a664c8d11135e1acc0278ee519ea137c74e87128093012404dc0b703962702024cb1f0092137c3458c43015202dc08a809b0abe04cc48489af0806103c09e802b02a21aa46ff8ceb1e3609741df8157010e02f415680cd1f4a3fdc23a8b60817b03d45af805706e20d6c05e847882af0efc17a83c71bc634a40ed4151813626bc20784df121202dc099802b050e137c04d89af02a2144c960843d08923e1a0a8c09b135e137c0a88517040210f42248e230a35054626f80a9013602dc4d7840f027a2424099802b022a05441bc886923fd05462888161188626bc3a78b1f009200a47b78bd90c820de4711857b02a203d472580cc82a3100c15681f8827b026c4d7840f09be242405b8133025f281c015409b816e137c04d8503143a034204dc0b718862c7c03384df0d161afc35985570aa23b9404d83bf19ea137c3898e6f1e3d02de6218b1f00ce137c3458d7902a2344427e81990d7e1acc20f808f047e02da054cc43163e019c26f868b025e02a4772813d1af205440cc86bf016d04f60548067025e2c7c7728cf502e2096c1a18f5e815304bc621806709be1ac435486790d561acc5718503143a4734068834907660ec406b8c9d087a443c2898cf706fe12cc05480aa825f04bc33c8bde825f137c389815f1886019c3458ef714ce04bc0b88929143a0ea435f809a825f344420f802a8137026c168404980ce137c345838f009205741aa838b07021abc12c8d4680933bd41c783890091) (q (ReplayFast.packedGroup 6 0x12f41d68396819301fc15a809512a633c47dc813d128901fe02d890b012a24940648263019e25141a180f105ea01fc48a40cf80b6242c6d2809481930254064805b1b4a242a064c05b121602544a2834312a6249402e905d122a0dd47cd8df2812b02144a9805d11aa032404a8a5705b6033a04ac953010a249404a80dd1482183c30685a90cd216bc8d080cd1f0646c409c84f681bb017406e827a812b01740428263019e098c04a40eb99e22512064c8d512a6032413180eb14ae0b8a075c26301bb017404280cf81260aba064c05d11aa02144a9805b121603240498a57019e3b7c4a28b3f01ba3e0c30640dd80ba254c46a80850126295c76f89450c26106c08088d4819f11dc48a40c991aa37cc0a080a101ba033c0c280a71b26032400e84691bca0b5c6f540cf9be603ac24280cf24fa290206ec0a111aa03740758487090a0406171895321122902075c1411be63794070cbc1148103760a08df3030a029c06380c90036007416684691bd1021606e814501c2021407c810111aa02c40ab8df30282061405080c70192029c075846b003637ac6f282cd05ae37a20abc10111aa051404280f901c2230c34d8914820301240708df300b6242c02e836102d1021604284cd12ad0216036895b0a9e1aac4a9805b12161ba431181011e1602144a241019bae03840a280b11186017469081c5124a0454270905a81c3051406e805b12161ba42ad822f01c204046068a9111aa0684270925f00ba23540ab8952834301744a9910702af064c0d38ff303e104064988101124a051402d890b122a254c09085651e2904060a280f9122a040470840e182ae2cbc02e80e10342064c0d3884903e1068669580e180b6242c117855b028a245407c80e103b6021c23c40e182ae016c485822f0326051407c893100b6242c37485370aca03820abc157022a25140a28915124a101c0d0814502ae43bc4488cb0834342a4498415792a6016c485822f0ab6051448a81d90326055c02489250342453c49841a180b6242c1178a5082af016c485855b045e07640c99203010e254c4a28145122a017446a8ff303de3fb407c8479043240bc74d414581ba016c485805d02ae1ebc46a81a1128a2d140a241a180b6242c06e8157045e1ba4344827f0c2e19e424485d682af016c485815702d30ea40f7415783420d8402e40dd84c6017413d805b0752242a067c37500b9020e02d83b512150206729805c80b701741e5815702d2020c02d895f0101016e06e895700b6131c48a405b92a605a44a2815700b624c422a8049124a101c23a408382d225140ab805d1186020c48a9131019d020e06e8957098e020a0d0c1151cb237ca041c3cb010505a60ab81691b7e24520b4c05b126203744ab84cd1276055c30a895308aa05a42e889251856018c5a0416982ae0374337895682af016c0b4891501f2055c058847682af055c06e887512ad055e02d816901f2254c06e895700ba07c452b8157065e204c4a282631bea03320b4c95311aa03744ab805d0c2606844a2868902d247bc89381f082d3017406e89570342251430988c302d224940f6884d022a09da0d0c95311aa01742d6826702ae2d14461916f06ea171c49281151b59055e46a805d028b42fc0f840dd92a6017406e894502ae051446a8a410656053c16f88c3168a07ba0abc0dd128a192c4a9805b00ba0f2c04080f91e22187c3cd8f82828b051408a8157201a37ca0abc95f00b9051602e895304ee0dc433383bf0341037602e80dd02ae11bc4618953028a0dc4333837504c618643448ae51276156417381a18f4e256a0a2c46f022a05146f9415781ba254c02d80f91f3a04f2080c40308e9033e0248924812b04040f8405b80b6256c04a894500da018a04ac05b12b601b402e83cb0b7a020402e8553012a1384580804911a902562de805d012a033c0f882a104ee098c52080e7822a0162067c05b1f1a256a04ac05b12b637cc1df827680b7017404a895701ce251402d88c3029e23544a980cf0c36055c4928df3210e411c2e08eae82af310c06741519e220f2436340cf81ce25144a980950d863e0c02e83cb010202160678f1080b702140f78b79010a07bc0738945012a1b0c02e83cb0dd6254c7c180810b5a016c4e18a6e81cf039c4a98f53027b400c06640e7812a255c06ecf2911a9025604281ef0796025448a80dd099a24ec07388d523fa230c058807119f2071c0c98df30aa213848ae854a81cf02140f7809501ba19bc5488d2681bb02140f78095122a1aac02e83cb128a037446a80e7118644c4492865f0101039e04a86ab00ba15540d38a9101022b54636865f0aea29b488382c51071037604281ef012a251402e8267122a0f2c4a9808120ba153c32b8924810b01740428e1d11850216042855118420172042c05d010a02d62aa8c20810b249402e835b2116230a041c90b00e20f3a040c915128a254c04089252262101c82e88c3208e098c520811508ea454c07c80870aaa06844dc81df196e1d641324081928a254c2d6804914820f041ba407f810e454a006ca6b12ea02244f4400180020204041800c8003000403f80811086003407a80b910f21fbc3da815680ff0004681807e8107376406e88a880ff020c454807f01ba21e203fc00d01ea000406c906d0fde01fc3ee912b02ad01fe00680f50002) (ReplayFast.packedGroup 6 0xfe273843d0b06144a01dc06b007600fc02d8feb179d016e035803b007e016c02e8ec5177a2a2430a8a1904ce184c5a68bcb011a2a2430a8a1904ce2f2c35f91da811b41745be405d80d618e455c405b93e2133402e8ec515122ecc50c8bcb1622023402d80bb16fa449c5688093098626cc5a680b1811242ca046c4cd1d7a2eca02ec611011a2b0c1e1805c811b1b6431d833b0cc101763088a770c72433201fc3bf016602fc5a58acf01ea00fc5dd80b1011a01745d8403f807e2a1a05fc0bf01922a045f38b5b1505032605f80c915922f9c5ad8aca8193023405f832f04c6064403c8bab01ea1a6434e868f0a3a2edc5ba844310b502fe07a80bf148641b44f688091e722b2a05fc08d01ea02fc8368faf04c601e4067861519d62a141b092a3202102fe06480b913ba1a644049028816702cc2618a87017e03d40248b7b01ba26c434e85210a3a24bc3f98bb081bb44ac7f240bf81ea02c2059c4c313ae2d6c5e140b1950e285c8368bba80bb1ed40248b7a807700ec058818f00d600ec058805d011b124c5f8405d80ba01245d5808d16e9017602e80b3077e201428e8049157d015604b8054816718047f2405d8c023f9402e86011f5e098c05988050a3a148c1b081151e7240345bb81cd123102ce3008faf04c6192c03c88050a3a0d8429a81151e72100c165845d16ed02c601d806b1fd602c405983af15a102ce02e8feb0dba1aa405f8401016502fe7f5805d169a0d6c1978263017e03f438f8014817f0d6c1b88115072a1b7405f8b7d024616fc00a40bfa05e08ec70d40b396fa0d6c19783712116098c08a8059136502c60358feb00760174058832f01b902c67f58bcb00ba02cc5de8b11017e0ad48af80b1169a037c070c04916f9037e804911881632f2c2d682630c3602c4483809d1b5615842e09099022a411c5be40b1936602c45be90cf01b902c630d84c10832405c0588bb2817f3fac02e80b3177a098c5e58b11077e2b441ad8371017e03342fd9204817f0454568835b017e073402d80fd02462df42af87e91c5502ce05980dd877e2b42059d003019a2f2c7dc82b50c421864616403b80d601bc1df8feb00ba02cc06e803b04c6037c7d88a1281bf1fe41978ac881bb02cc50c8bbd15a22c4413380dc80773fac02e80b301be1fe401d8b0881bf284c4f68601019e0d6c29a83710d3a13d46218a02819f27ec03c80df0a6902ce06780b3019e28645688b1106b6261c5e58b7d05720dc47dc8123019a073402d40cf84c6033c50c8ad11622037619582df1795033e0f580b2815f422c5be406f876a01aa02ec3b51fd62a2407a8a5300de0cac4ee80f500ba4114541405d81ea02bc0e6828f00ba14c456c8f5d00c902be0c78a811e722a0c317827317be1104908406f9fd62a24037868f150644dc8f08a810c3e42ea037cfeb0d322a22035c06b0dc62f4a035ca8b00de286c03589cf177d01ae05789b500d6421c5bf8de100d60dd2057c0f5015e03262498698815f02bc5df8bb521d62eb45bf40af80de273c50d406f81ea01bc5df80af13ae41145e340af80de24045df406f8d2602bc589806f00922dfa058c11515c902be7d782630686493479c8bc680df2f4c0578b4f080e01bc5e640af81ea02bc8758bb4815f131c3718bd317a218042788a8b015e41b47d78a1b04c614d485b8407022a36ac5a740af96fe26d45458125066a2f4a056c11718e5020e5748f1c810305cc27f897f037217ec066407f93b2275431189da802b02544ab807f122a254c041895b1f06194c00a845108ea11dc70b8f110c12100c16c89450b52499446a4015812a01fc041895b1f06005405684e10aa234cc2a585650d8e02048d3828300922b7c52040ad80fe245400a80f908ea100c23b8049135e02c204ac07f122a021449d8953015a256c04a89311682301204ac095128a005402d890b00ba1544270878b16022352056c01500b6242c0248d97015a23544a9807f002a021402d890b00ba021c058819d0abe08ac0f8869503b502b604a8015009223544a9894500b6242c02e8edf075e295a04ac0150302012446188d500fe24544a980950b5e03346d78756812b01fc4a9861100b6242c3738015250a03e4284860880ff310c00ac015015a017404a8df306ea098c070401580ba02546f9908d015a186c02d890b12a601fc4a2834317460bdc15a915f0c3e00549148f8280ff02b423880951be6230c03f892500ba1f042de8001208e0dd484583e70082092c1af840a815b017404a8df3211a017404a8df3124a411c05688d5122a249420184071fce2512056c915012a230c16a808918b2028204ac05d010a025404981f106b6254c7a888d4812b016c485807f012a11bc07c8c0d0aaa2a446d282b5015e07bc0d38390812b01fc228805b121602b42b0809d197216e410d8095056a3e6c19c84b4812b02b404e856100fe114465c85b90406100c042893b012a254c4a285ad0b86182c2cc817302723e0a056c09512ae251416a805b00fe1144492895300ba245407c84070aaa02b4057899303dd02be03f845114c60172056c5ad036e114415a8607015e07c415d85c708f609a43c68652812b251402d890b069601fc228892512a629cc48a8561013a10dc0568cb880ff0254064895700fe0ad44a980eb00b6242c1a586150dce134469380250cc2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e0038673010203540074081800e0a3c00386730c6217d2003c00702b2034c19e809507061a1c34482390d7a1ad434586bb05120504622808082b3034c1c18d4881a7004c00380d302b61a1c320815882b705a419b834502b6034c33a929d01ae4b2c45092c082d3001c0ad80811916312a040cef30d121a1c02b868b010208e483b415b8cea401c188882082b31e046bd412b822e35c2069c6bd021a1a1c00980cd000e1a240b4805701a604ac5ed8b251d7a005403e8d45022e056443f83748257034c34385fb17da2cdc75e801500fa27846a2929d1c46045c09540d38d0e034c2fd815a81a71a1c3448bdb01a62c920b4cd490d0e001c0098ed502b72fb459b80d39d7a0e1c00a409580fa056c94e8294800f025400381690d0e0cfc15386311a9234f400285e1025102560038169054e19dc8b4400782d21a1c0bc83510026033404a817f1a1630f400380d302c2329c0b5885119bd001e19f83470c62358c2f580071af505fe1a8817902d21a1c00980cd012a0cfc0bf8c29030a18c40698161191e21440b58cca830b0d1c0038cfe82ff0d443438013019a0cfc1a385e10bbe05fc0b08631000e359a0bfc687002603342ef85e106a20d4c1a3818502fe001c62041859ace20ac81b417f86a20d1c0bf8007195505fe0bc86870026025419f816b02fe338c0f9863082ff0d4c33a882b0a2905e60b4867712a905a618783530cea4a7495b80d682b30a6c94e86890d0e1a2c6a488cb0101055e28f91828213159c29991c723ae199c084839880bb155c02e4145858e09c4429413d86b60dc47f9832f022a064c13187a5019a40548d886bf0c2e35da09cd0031b4a2674066412f822a0dbc33591d122b104460098feb172503be06c80131fd6261406c801306c20efc57540ed80ca30940a140cb865e2baa05dcadd04ce293205cc3f3092102b64139062811b16cc8b8861904f200ac37285d8809b013430c82011e9a29dc1a38275058a0bf4252834d01d9013634491710c320d8c356898f0b6619fc7a6834704ea0bf402688df02be145203cc403225d01de0c98da280eb004c3718b0280ab3ef46fa402f8b96005e1388260802700bc00980171c22100c72c81151bfe2fc4333866301ea3b9c1b885c3154100be00984cf002f004c02480f51dce005c017813d03c6098c58b817e805f00bc00b8013009203d434e8ee70a46015449688d70172251a02ad137005f005c009804909be1a2c07a869d17e21a3c7738a3317ca02e42918bf7129e078c7758d511d16270200bc0630026012435484df0202310c03c8ebb03320454156401381ea1a745f886630026005c017805500c6110431b89cb0b86100c147843b00ee113a02ac15d0222005a017cfd10025005e0098fd117e21a3c33380f50d3a093476b88bc8027005c5f8868f0cce198c07a869d1dce004c5ce8aa90196063c5fb40138c5e2fc407a869d015a015477380bb002e198c009808d005e1304077402f805e11040ae8c132402490433a867b0d821684097802f00ea04e4260807882732744594408d817602b402a844101ea3b9c00b808d0d3a2fc4331861b01de057460990130af60a32077c52112a23e1448b40138882005c952801304e502b6801801680ab110400b80550d1218642d88afd002605e413c405581ea3b9c53e80f51dce02b405d8b950fa6110400b869d17e2199c3318371162e138c2e18115022e098c2018013051e015421d40bb81ea1a7477381390b91005e07a869d17e21a3c773869301de005c05d40f3853a3e9a00bc08d01de03d477380ad17e21a3c00b878701ea2c5c1318bf10cce0dc407780ad0cc61a7477380f30fa62c144a887f90b8613d450740f381de02b404680f50d3a3b9c5d38521031a256200bc08d002e03bc07a8ee7015a03cc7288a5c81e703bc07a8ee713d503be7e880ef01ea1a74349814501e604e43c7414581de023407a869d127204e60ae81119cc21c4a079c0f50d3a02b405c8e5100c63662077c0ef1fa2018a077cbf10d1e03d434e86670cc63f443498603117a0444065c7ad0b8502ee48292e7226e02e4769813c815b02ec05680f50d3a2fc43478ee7076a224c48240bb815a03d434e8ee70d260ed454c40ad870603d47738bf10d1e0ed434e80cb126a271401d84410752338405d89a7032a050449380ad01de3772065c235070a05746708f8b24ae131402284d3063603cc7cc40bb8d2604e2046c4cd128602340658bf10d1e03d434e8ee7028a2f9429180ba828b250c89b808c817702ec4a7408d8196012407a8bf10d1e3b9c0468a3301722fda09ecbdd01722892046c4df08821c4c04681611585032e07a869d17e21a3c77385c9120a057489b84410e2620f460980cb0cea19ec273850d0ebe2f846ae807502b2113c2618c0082231a4c30180b91411041e1b186ad0d16137c72c8aaf00920444083892882732b1c29081ee82031a2c74582171176141a008c011027a29ec16a8ba101260402008c9a502722c0c008813d82722c0c7948bfc82730ebc5d08a7b0203449c56240fd94f6098c25e84d1065e28f456240119d7200c2000c001002103e600087248183000406040eb80021bf206fc0010de903760008670819f00042f440c9815a351205fcb6b14020ae455e40b39b22061c00a408d852617da02ec5cb139a141202dc2271b39) (ReplayFast.packedGroup 6 0x400c06690910075005e00b8a891432010c568802d179e04f45e54043877e0ea40168bcf00d62f2c3118a1922da2c42016c003002e18448f786111432005c5688043019a16c43ab8df504a22f2c15c8887005a03ca021ca1915a2002c0214035806a130c5e7406f8006184c23791ee806b005c01a8bbd08de185c2138085082a01bc44e91a9035101be5e58a1915a2026c037901481371e94066408580762f2c3118017006a2ef4213846f143202142d486810b6616d40d48f6515a1021601a91c9177901be131806e806b00ec0428a19013600d4568409b810a2d1400b4085802e027430d808505f20c841a183cd1621021601d82b523322f2a037c32f151100d67848bca803f086c86a4017815e004c0378bcf1366032406a801716fa422c33387a71795005e0378013179601bc009809b177a00d406a89b3019202bc70e8ad1179e021400f8623002e45b450c401780ba005c0cd409b80de004c01a89b3019202bc5e78085029e026c50c40d5803e01ac3ec806b003e0f1c009806f136603240428b4d070e0354568907106c2433c08a8b7d22b2155c2018373078a11ec2c0808701ae08cc58e40d5877e01aa064c085003e004c7558a88815f133400f4035806a021400f80131d562c4203cc079210902160578013003e3bec04240af80763764037803516223f244d9406f9df6007e0378ec5003d01be01a806f0192004c75c89b280ab099c4e9401f81aa007c01a8b0f1d7226c200fc01f006a0154037c0131621015601a8055003e2adc4c18a5306b60d848458115023a02bc03a401f803e25a475c80d4803f015406a8eb9003e26cc4bd806f13320f3c1b091d9040604540e988b680df0124037895c803f035475c803b003e430c4d68d4f0a3a24b44cc40d580ca00d402a8143160e38744d440c980262eca057c8ff0726078202ac055135200d44c1801313660f3c1088ec3116d01be01a8f291305015602a83bf00d600d4009806f015e03244fa8b0d006a188c36486672116012403a40c980aa3ae41df806b175e217c31183cf0a760f341068205064e1b3424b80f8815f00d4529807b9d720192037c0350dc62c444c48bb280ab004c3718bce808b000c08540359d6e004c01a8a8913660ea4568835b009202ba01ac3a9006a033450c8ad1076a010e0358f67179500d601a8bcf14320ea45688a89008642fc5de404380aa2b4201ac06f1432192c5448035177a2f2c222819a806b099c19783a915a1007e4d48ebd116d001e6b485b30b6a10a40d440038cea1aec34586870d6a1af401a8003003e01f4225917d0a2e045c0bd8c8318f2291c1b68006803f00d42258d71000635cc3438d5f22fa177409440078bba0332001c03501920a9400980c9006a007c001829f000d000e08b8002803f112c01a40038026032401a8003053e112c003cd051ae219cc3438d5f0bea0352001c0db000600d4345807b131a0094877804510563f12001c6bb000e007c17e80db0026032401a86bd0d1219cc35a86870d16291c001878f053e13347c98da0803f1a1c00980db002a032401a86bd0d1219cc345829f01ea040c082801f18d217040dc84cd021a2a8a00fc0350086032434590ef0282007c4c6802501c63f12082c03501921af435a868b0d76291c00f817b19be05b46534103806a03243458c77003e05ec66a816d193503d622680348007001c6348c6f05ba000a071c3290069032601a807d006a1a2c33a80c9131a040c225851681b701f401ac0e3006a001c35a86bb09a2036a071c6750a2a00d400386bb0d6a134489c40d380262cda04ac0130029022e07a8da0810717ec1124035806a001c28d401f8306007a040cf4b174100d601a844701020a5c34386730bea004c0668083094e346a041ccff25bd00d601a8387010100d60408673006a28d40408095006a034c343868b052e03d4066808b01060502069c6890d0e034c11c40d58bc20332045cc790bc231aa041c0f50d7a1a2433986870d160a5c78e80830bea041481180cd19fe129c323831f1f9900d606a80950102001c344868b187234bc6a980e3006a3374383873b025631f414b8f1d01060504682810305aa06dc651808b18b6007c3bb8cda82571a2434384410471035604a8081089e128c09580d51836001c35e86890d161aec78e80830282040c0828c1d204605b461181cf11160be206ac12b000e1a24345816f025a0a5c78e808302060b5464a8c8f06060352096c12b02ea05bc1bc8c6282571a24343844102e5035606a8769032e3c9c66e816f1935035607186870666193407a801502de05dc6558ce91911025604080070d7a1ad434586bb089e355c61e8d351ae200d40958a4719ae1c1466480951e3a040c0828ca7198605bc37d4095800e34d40be8ca7052e342c0c1809481a719cc51a40958eee337a040c095186234ec0698d49088e34f404085db0bba3534253831d0c85020669d84471a7a001c69280e30d7a1a2435a868b0d76020496e83f11a82293c93682890efa43bc38781631e4d02060038d2501c634ec23e80811ed63502069c0070561025604a80070d7a1a2435a86870d161aec6928c311a9a0c1401a82b11a92093c326925505aa22ec1448d4509ea4b5c0964095812a100c2274095800e17bc15840819a76122c629400f95e22bbc3118aea800f001c0b086752569)) (q (ReplayFast.packedGroup 6 0x364626832f146e002c1338034833b004c5758c111e520f3c51b820303ca1afc1ea4197802628ec51b8623147d064600983510f02187c8f0402d80262ad401681be831f0e9487b418d8b0a005a0c3cf2b002d05de270801681d71d2c0754159820a06ba0abd2c5002d04466e080f8818b0d1c45740b58a8a005a054cee1002d026e19383cc80ef037c3b0405b839620b201fcb491cae464c0928e97130900d601a80b500ee07aa01ac0a915ba2a7c01f8015018a01dc592805b153e00fc00a8bdb006a026a02dc03f002a2f6c0548add032e016c05aca9f007e005405480b4818b485c4e3403f82ba02a456e8077164a15a41d88c4b1bda08c44e38203043e045406b8ecf007e005a04dc09b002d02a60ab807780ee2a7a034c20900d101de03b80a9138e061c60140a9815201dc60183cb031a156c06281a1033a3c3c2d28158818b02a403b8c03031a06a45ff8a2b0fda2fea054c3cb015203147f883ce818b01dc0548add0796300c0dc81e281532b7462b8e1d138d01de03b80150152271c0e98fc9164902d64e3811d031d02a608881e900ee00545ed8a9f016a005c7b88b930152016e621805a815301dc00a8a9f016a005c5ed809b9ee207ba03bc0a91d76074c04d8ff1138e02a403b8b6117b62c9454f80491e3628ac7fb81cf1d0644fa054c0a917fe074c0628bfa8153026c5ed807702ee271c0548b9302ee271c05a801709b21b6403b8b6117f63fdc733856510121b1430f8ecc82ef2e4c0c88a9f024a074c592809b17b6083c0db80771b460d840c98add02ee158c2c291211ec5064654f807716c2026c5ed81d3164a02c4515409b8fe6271c6ff8191022101de3ec809b18862e4c0e980b51fe2271c2a98a9f00ee418204dc3bf0135073e4ff90b08137005c0e98a9f15ba073c4e38ff101363f6c08a900d1725073e56e8a9f17f6039c0e741d3879607820c8ca9f219e2e4a0abc3a9164902d601a8b25153e155405a8f8d18422b7205acc0302ae02d456e4157806a2c945bc818c816b00d459280b5153d00d601a81ed03a502a602d81f8806b00d40548157044e225c08a819082af2b7454f81f106c102a62aa81611806186c04e81ed17b6069c6438f0f02ae089c4a240358aaa2a7c5b0820d09ce00d456e81a71aca1e540548324806b089c2aa8343071a1ef442480350326021c346854a841b139c00a8a9f00922e4c091818f0aaa069c6b2879507563d6c1238a7483a7074c0fcc09315b907c64a2812303df01245c941ed879607ae5928949164a28ac54f8bfb0752449c56e41e983c20f2c54f8c571649078e5928a2b079a2a7c0cdd1ad065d016e1ca805b128a065c0cd84e481670d6c01d832e80b728ac54f835b065e016c01d8b2480b72a7c1c38361022a0e54113805b24120574059405b844e016c03e80b283c30ed459241d3953e2fec0e7d127145506e60c68add079e080c54f836103ca06e408a89f6831b024c1e78bdb153e080c0c681cf03723c3a0e7cbfb16c21b2c80c8665022a399c7f6801683732f6c54f8193036a005c0d3884915b906d62b391e3238d06860d08b2512be2a7a0d0c19316f2005c5b081a100922e4c8a78bfa8343068430e81a996f2005c356812d03522d845fd8c03033a064c4d08e5d019a13640838b92833b2d842ad81a1033a2ffc5fd8b79002e06a46018615134203341b18107074e3a9c12b801b004a255473e41a98afa0f0c437419d833a0efc601419d96f2067400b41a196f2005c0ba8c0302162ffc5b0819d93762fea0cdc11506c22a7a0ccc7cb002d065e5c991d9153d064654f818f86c22b720c6c58f0aca31748c741578b1e056c0ab8017034e06261ed8f0e82af055c5c9418787961b0c5fd8f53019a3f240c68944818b03147e88bda818b2a7c0c481870189062654f8c43172647644a28ed7030f0d6c088c3bf15b903165928a9f06e2045406281110092137c51581991312271a062cb61153e0dc408a858f0c96422c4e387c3002e266c7fb8f15229e033423b85650326021c6dc81d70c7e0314508418580262e920c1c2c7240d00be1b186ad005e3da2070c61b0ab20382073c32f06c2098c07340b980da005a001c003017105fe0018bf282fb000c7eb417b80063d3a0bcc00309d105de0018d3682eb000c7bd417380060fea0b7c003214505b60018c6c82d7000c7164169800640f20b1c0032039058600187be82b7000c6db415980063c4a0a7c0031b6904b6001872c8257000c91541298006377a08bc00323dd042e00191c4820b000c86e41038006428207cc0030ee103d6001818881e7000c7a440e38006299a070c0031f6d036e0018fc081ab000c74540c980061672057c0030d81026e4e38ff11d9e2b72042cab506b62bc2035caef02862aec5a189f28087154c00b403b916a0f3200bc6e3002d00d60ed839d05f100b631180d8802f004c00b8bbd008601ac2e08263005a00ec5e78615068e0bf4043803508f62d3201dc085007645045e540858086005c5de8a8904c600b42e08083039a005410a80e080d700b401a8b4d002e2ef4035840701c101ae00b8bbd1f6a2f2a021cbcb002e2ef40168035169a4174070402d951200d45a68017177a2864133836f06ea19ac08a85c70806101c6888b7c802f005c021804d005a2f3a021c01704ea18640218bcf121a3d32021c017005b) (q (ReplayFast.packedGroup 6 0x8140d2824d0f4e02ce36686670aca02cc1cd42058c9600b40ce803500023c4422881450aa6139c8f086d30a8907b630d87a2828b00040dc819d028a019400b80350c463c4422a84c104dd051600b8145037106d6024824a834b0124325802d04de067401a824b055600040d286bf033a00d48af8f1120ba0ad4228826315ea33147118b6705e90696137824b0002067401a82ab0c9600b48af905d230a11ea0ced0030372066e0bc800082f73ae412741799ea603320a4c149005a0ed40b6c1bf1e52093a0a4c2d5059200048af80350132275c066405f849a00040dc805f0d9100e61c1825f007202520a2d1dd000102de137825d04b609a405b81ce8223469c00b410f84aa083c11240ef84de099c13840b383264b12014c04901de185489d83bf0166008413184c301de00040268111005203340878193034e005c0a4914f04ba08343138dc6821f00041d383591ea600de1b781b88053008405984c304c60004026811101de32fc07780210166130c1318001009a04440978615002e05140c9810f005200dc1908149229e05361e68268829300c40da81ee828b03bc628412f86d61812088c03501f2417408540298d5a16dc0148178821700c403a8eb9019503e605b83cf04d103be1de8317158502ce1de8615021605b424688aa80bb09dc13791d904b9008674c80950706012a00ac1a5002d002e30c802100ba28740a2400180160124000400b8016090c00a82471e52087a005c015048e002c12884cd1d720902005c21f01de00040c08035043e024c06c8267025e0dd2000c0150166091c1288001002e03640058fc91b120252005c00b043e091400a80b304a2091c845835902f6098c1578001002e09048408ae501f2064c0a4400b848a002c00a80b3048e094406c817b225e45bc1318403006a094c8d88243053e45b2077c0ef03d902ce059821f01de07b4102809281df005412383cd03360362059c0b301b2005412381ed189a0672059c001002e0d8c00a824701b2257c0884001848a000400a824701de087c0a6809301b202cc0f6423fa35a0f320a6c001002a091c0a6824081df090400a824701de053675c825081df002c0a6852d0532036475f8193002a091c005814d0532257c1e7901904da080c08a80ef03ae13d45b340018002081600a8247043e3ca42668242835b400c066403f870e0252000c00b002a091412380d9007e07b4356858f029a00040b1824312be424413680cd20061f4c01a81ad012900061228015048e002c0a6823f04a20abc845866709b2426c1e683cf20321b2410282090ada00043b78280807f0054123803f04a2156c1e7820307aa036201fc19510920362009c013007d0b3e00992aa8103004c0404035802600d2035c01300d502160098084801f004c00740fd802603f205dc013017500460098010827b004c09e4139802604e205fc013017d0036009800c850b004c142407f802601fa05bc013016d03fe00980fe827f004c09f4071802601c2061c0130185028600980a0859b004c5a442cb80261c22066c01301990b2600991928587004c48142b780262d52158c01312d90abe0098984855b004c84942ab802617b2153c0131fd10a96009892a8547004c72b42a1802637ca14fc0130f010a7600992508537004c88b42998026427a14bc01322190a4e0098806851b004c3f0428980261fc2141c01310f90a06009852a84fb004c55d427b80262c6a13bc013168d09c60098a0084df004c535426d80262daa134c01315f109860098b6e84bb004c5ab425b8026265a12cc0131379095e00989d884ab004c4b0425180262752127c01314b509360098a4c8497004c53d424780262cca122c0131741090e0098c108483004c5f4423f80262292119c013141908c60098a3a8457004c5114225802627e210fc013146d086e0098a3e8433004c5f6421780262cea108c013182d08360098b7083f3004c57841f180262fba0f7c013175107b60098aea83d7004c55e41e9802627ca0f1c01315dd07860098ac483a7004c40b41b980262ad20d7c013131506a600989808343004c4ed418b802627a20a6c0131829051e00989748197004c4d240158026051c5d0801307522bac00a89d5219e036200ac0d900260534065894917d2002c60a909f07522bac1b080e7022a2dac2cb85930486080c972818b002905ee0098ba1210e27520a6c3a90026051c0a681a101b105360098aeb029a032c07380d8829b004c06581470aaa2e845758b6b029a089c06c817b010e11ec8a98403210a00d20bdd0f303bd0536009814717422bac00a884701b1051e02480cb8026036451b8147006a099c1d480ca828f004c0a384cd0351051e0098be9028e0ea457580d906b606bc37381810c222e840bd80171ee20dc40a6801483170e140c541af802606a60058c151822111484880cc828f004c1d480d9028e06864c2836115d5051e1d491b50026275451b8aeb16d602247d18403028e344427c801681df004c0058be9182a427c2c9400b8026002c1da8b3280170efc0098aeb035e004c57580d9034227540d4801301de002c0248a368017004c0d089d51312002c60840ef80260364575835b006a03bc8a68a36835f2fa46ff801301b206844ea81a9a19e2e82077c1a1009203ba0d0c013076a2ccc1df801315d60e5406c819d0026) (ReplayFast.packedGroup 6 0xb0c8234053803e156c0bd801f0ab6014c0ed822d0141014e00f855b012e014c102806080a7061c00b815100a502861028a3c803f035c06d815b0142007c37540db8052035c09c817f038e035c09c86eb01b6035c09c817f0d5a053c16382ed0742076c0ee81f302ca02f412280f502a2051409a416582fa0c942348187026b425c09a8e8c829f05fc62840d78052024401a80010b5a035c0b2814f04c211541b191af074d035e0a7815b0142035c375416582ce053c0008623012200d48f88c50829f064c0b2814f04ba0694000414f829e05941a1816703ee086404880351f3625dc000414f82ca07dc375814f034e09720b2c165034f064c0d34165809207dc0c9816703da05940ad41ed8ace07b20fbc19302ce02840d3825d0ace01240f6cebf04ed069e0b3800108aa35640d2d14f03ed059e0b3820d012200d40d281a7027204240248245058626aa0e3c3ab1eb6054e0848153002d069e0b38001041a11540488035041a11d402482c2834b05fc0c98167000201240c4c20d229e07ba0b3c15b014205961d486ea81af06240ad401f8ac2027400f817f1e1e0eac7ad883101ae090405e4091a00602441df804d000211bc097c0cd053e3dd4776820c817f0e9c100889e81230efc02683a90d5a05fc09c80bf1e161bac0f682050b42219c0ed809101ae0b1409783a70f261a0c1b4824511f249920a9c1a5034e035a05fc13902fe02f40c380170cfe0ff430c805304f234642eb40bd82fe04e412340a1829e1b7c014408b9d6e00b414f83830c8239340458009014241346d240a1806a08e404180a08117025414f86411c9a033405e8e43052e02fc16489a1028204b47348c99006a022c2018a5e82830b240fd82a30572038609181430157147c83b4023804600b2052ca290059015e0c98246808f3b3c12881c6805b389c02b802d008e0ed47138057013e00b404a80130706012c052829f0c8237bc0a98140814b0ea4009837506c207a422280ba80af015c0b3409f9c4e0ed41d4809f0042004c1b0837103f2003c593409f92920362016c3830afa015c7138095009600b404f80e10da602aa04fce27012a012c2b283a9013d00b611b802c813f004c140805f031500b602b856f1c4e025402581651056027c00480a5001a00b46e941659c4e15940098165050215ec1d6428186c240640fc41658b020592128c25103d1015e1a7833d062a015a111c263208e100c8d88035080e03ba02bc05702a6389c1118281012a0d0c1a88013075211140fd800100be00d41b0826703c241740f542238dd21564149822325790a4e19e83228503015c1a787ba80af0ed402b4251811207aa02bce27012a015c267834306a20c84009829f075207ec02f83610ca6078a0fdc2330316211c0f440579c4e0d0c1a88321006a033400981fb01163be402b41fb83f600d4128821b10c20842128c03510ee21b411841fb837221b40df40139c4e07ec81d82a1144240ec0fd82a1166a0b341d48013099a017a009c013075207ec09281a906b640ec1508b35059a08be7a88000837b06e409281a080270ea481d81fb05422cd412580cb045e0c840f08251037a004a128c1fb20760a8459a82cd1fe60002009c2cd00260b82117d03b03f63bf415041fb82420454117855b03b207ec1c1856f0af60a52121c2610c46083211acf2d000106d62b280b4833305dc096850481430d840f1404780f6093c023807b049e0ed406c8c59001a09bc03d824f033213340df8147037211ec0e39091022a03340da8e59014106d637482351b6206d202fc02d00bd066626680d9033209bc03d824f076a06e410186e90316051c0df9091019a3e8c2018e11036b100c155803519523e9a0ccc07b049e011e26484b7008d01ee06c818b00f63ca40df407b899a01ea0bdc109002d03fe75c814680f701ec0a340d9828e00240b4826f01b203fc0cc818d02f50666059824d032a453c0da417b816605a41379003006a04240bd845108ea100c155812d0a0505ee83c824281ff03640048943037e03347dc80ff056a193c32988fd00ad05a600483b5001205a40bd8251033109b6084818d002d09461278065016609340a392d9022a01246f682a082d3186c0b4800882f70024059825102f6019405c83c7036109460b08043077206c20bdc17b028d06c629681b0836714b40d940178a8e005a123c549002d09162a580168487153400b424188c2005a10fc463002d08162ba801683db15e400b41a78b06005a0d2c587002d06762b9801682ff069c00b415189da005a0a2c4ef002d04e62aa8016825b154400b410989ce005a068ceb70271014602880d081fb3b1407e40f599de1632067c0951f7634c2059c3bf001101b6310806d1eea005a004c145037e00a40a281bf049a02cc30a800101860334004801702fe06e40a281bf004202cc3158629049e0b541498065079e0f341098207019d00260dc800900ca2f5c08440098166187c0a281bf00421854024824b09b2002407a812d028e2b6c13740098cf200242f940b3833a00d40dc80b3002e054412680010d923c4433386cd0a5e0e6a0a8c145005206fa059c001028a06fc0ce8035037200a41268f110d9211440594145833a00d40dc864b028a000401681a5019a020c34890ab03da054415541a58372192c016819d006a00047888451028a)))) (q (q (ReplayFast.packedGroup 6 0x13e0388095039e47640654039877e0ea401c864b004e00040278ef9006a014430f8a15053d01461ba83710cce2e3c16b87a7079a085a027c00d1e520a7201cc3bf007101261318267230e00d201cc64b032e00e2023c277024a096a01fc1bd03dd00e60008027001a08cc1588039019a095414483952116411c1ba809906ba0d7c0208f9d07520f9c11280df0ec207d41e64039801a009c158823306c60a3c4aa837520ee088c260878e805715941234027875201ec12740259286099c0a4401b856a00ca006c00d003600940278986804b3544006401b801a354473486b300364a1c09884390f8d006e26f800d1322018c6a8841d1fb2057c0dd400d80721ae41aa80390aba04b42af85570d66012426f8035004e0d9406a8025008e072c00d80a716b2003411e8193032a37140798136804b009c012801b0002137c01c86b301c60334024855d0abe029c06a8035025a0ea40d98047007e03bc0e58383076a3dd404a804b053d009e01c80490d66137c08080390aba01242af8035025a155c0158193008e01440069281004e08049374027804e023c491400d812a01c40e181c1023a0032028c3a9076606c2015c0390aba01242af802b1f2e4a5c68840478abe0124028402b807201242af80350056011c028c14700aa0952023c0490072155c2af812d0aba00d401f80ef00a208ac0c58047009204540398284805700e42af8035025a155c015806700aa051a033c0390aae157c096855d009200ac01a803f01de0146133808900ca014408a81d508f501460e290b1032a093c1d4824c80570124115818b0056011e1b0837103d2199c1df91c7043500ae0248115050a044c688928707de00aa01fc0390aba01242af8035025a155c01f89d3031500fe028803f06c60ea41d382b5228603e201fc24d028609446e4803f041604740234051832a36ec197800c80731b8c621803900a23aec04a8d79027604cc024812f006a045426f89af080605c43db80a90116250c09580cd00ce0d84035408b806a0a1c21d80cd0116297c09a40a99af2014409989af027601240978403000205c401a8dff050e10ec066823501de022c52f81e9043621244d081930151022e000818b0536030c8af4039825e01440248ebb1886000409c88cf0072022a09cc9430c3a0a4209bc0bb03d104d61b081e8825f0074028cd7909be326450e808f00a2072c58a4117822e0454114855b03b2064c0bf81e3109206fa08bc4710002045c22a8137144e021c68f41178002061408a82610452156c8f4914e820f42fc01a41058dba1b1431e8a9a806700cc0664103839a025207ac18b072a0522076c24b01da06e403280f50aca3d0c04a810902ba1c4c06686910d9503d603280db1d7a0252076c0650496063406780db821235ba06bc037059606fc1b083bf03c502f681683bf03d101860d4812503c100de09c855b0abe1afc003803700b60182037c05b0129018604a806f01220184032406f80ea477c0184061812a02444238142806f156c09c8061006e159c35f8007028609ec03280ed079a079419782d7045501862af8943027201bc030809501223af403a4091812a3dc4067824e80df156c35f800704f6050c03282191e52079411540619bda074462540378aca156c09c855f0ac207c40f781b91ee2025401b80352546018201bc55b03e2157c0f7813903721afc00380851ee2025401b82630bce20542e94007815e02441b18007014a1ab400e8003075201bc7948211017a19fc07940bd86c600743568105020619140cd40a39ea60002037c21701a6424406685b102e60414322403380020a7c04c4007833e024400e86ad000e09fc03783a90dd60eec19140078326000c08b86ad012605ac00080a3000e02f426c80a51cba09a47948260800f007401982630006174c34080068067000c356803302d6024a019c033003a02440c086eb014a396408a837502d9031e12f8094803b032405f801d017e000c06381b9006a029413380bf1dba0dd42018b53058500762ad800301ae05fc05180a90c3a036c3418017048a0c9400e91731d623d6487740db82fe156c1d38ea7062e006c75881db043a22aa06bc0d704de0294001803508da035c2ad826706ea3b7408a84f51af209da06bc0350002029422a80d704ce33c41b782b50cda0d6411040d78002115401a84cd1f4206fa063c9430c3a05d2052c003014a03241df821b0002062c7a980cd0fa6041c09f823306ea130411140a982ee02a412287db040a2d7205fc0031689029605280c8817b1ab40578185019205ac03a80031e5208ca057c003022d028e0bf80c90146067405e40a38192035c356816b027202bc048800301b6005c10085a103b6219c07a83a7017e2274063821f014503d641f8eb310a9036e06480d700061a0c0a883a71d4e15dc23440d7827208140bd40c98006024a050c4d900a5024600181750125014e008823280070efc001401f88063e02001c00100a60e8c00f8949031e068c0bf81930d5a058c0248003012209848a781848007156c30d809d0f52000c13940918092014c0bf8193031226ec00f894900a60e8c0c7817f03461ab40b1814d01220c840b981c91e0626da048c12f0001014e00f86ad00a6186c0648f0e80a7007c04880530d5a058c01a8363074e000415a85ad0c163dcc121406183de) (ReplayFast.packedGroup 6 0x184407e85d880a7250c20180530372015420380350eae066a029c03d006e011402986150986016402ec403080e3d3401a405983ca07aa029c03d00a600dc0228059099a07fa02cc03d00a6100c1318253006a101c1338271098e08aa029d1d900dd013e131826704a600d2023d1d9012a0dbc1ac8667010a0e1c76891230516471c87a8152807b011c02784cd007a014c07f80070986016409280b1016d01660d4823f00710156261826e80a701941678361000e050a027c0470196092c70e800703c1011e4a1800b01b21854023804f00c206a40d58374809f313406c40479286002c06c861503ca13340a140458d5a02bc00e86b71e2d00fe1d48004807b0894115810f079d00e6197806106e900c616780e8804b0064021818d021241e413640238fb20062008c0110046004436d8019004a01140034025804a0a8404a8031108e06a47e4827c80630d840f0402580221b6c04a80190d5204a4016805300321b6c3548129168a250c42381e3007e07a2008c095002200c40648024806300c404a8011024641dc28f82591f920ea413d4031812a0044012c84701c100460088233004a0a841b083bf03c1009600c846f006a006406481e106c20cbc08a8263004a01641194029a19e095a00fd15f0c9e194c15d85c10f2e11ea00cc3b5001a00a400c858f0062007c1ad8371022a01746f68094805300f400f839500620cbc13180390052004411980011662115420184771f3a021c066891b0882456c01a403d803e00c41978263007200a40008b3108aa100c2038f9d009e00d201cc039007a00dc084818d0a26445405a403d8062007c14e83608073007c018835b003200f401c80cb06e20cbc8ba82a104c60c844574039807a007c018835b003200a401c8c25056a0f3c1078213040e0a341b8832f01360f347948127023636a4131824906420ac439e87410e7e0bd406f87630182021c160845708ed00f60c68037003e00c41ad8371022a00e40c9824708a22bdc23b4039803e2124018c031055600d400c858f00c500c6137803116620002018c0190b1e03b412740298032250c0df8029006206148ec8095031a036a018c029128606fc00f835b00720dc2014c019128606fc00f835b06e2045400681851bda024200cc94300320864006802901ae0432014c943003208642be80b9037e007c090893d04ad006602a8019013e00c200cc055000200c405c8019006a00a401e8037003e09bc01e8361022a011c56c80cd01064812023c22d117100f61378047003d006636d801f0d52006401e826f008f0d840068046807b000403681ac8063007c02a82d50002019412e828306c20cbc01e826300ce01a4032801f065e098c1b0825d0002020c2e08b31007200c4423810280d3019400f832f06c200f402a800100d23ed400682a680d3098c141825d05aa019e01a8619202a03347dc8f9d057a114c693826b01f603aa02ac001003e0ed4033806504ba09ec115805506560ae401a8f89027a0962033c01f0002019c034827106c2003408a80b908aa028409f82b11cba08a40c981d7010e11da034c0670002449c00f4067849e3ca40c5405580ca42fc115404d933a033200fc01f000e007c0f4894303c60ed401fcf2904f9007e1df81eb076a250c00081e3003e03347dc8621240a0ad43298083064200d413a908504760bd200fc00104fa00fc0a18001200600d42d68ebd012a007c026847b0b8e021c131807d1d920992026c403080e04440f0401f803e2cc201fc94303c602e422a8f9d019a400c5f58034807304540cc402f8cfe051448f402988aa2faa00bc245064a005a005c029000b00340178001000600e402680050342085c75c81f0800b002c01a80030bb6188c3d38f110cce1b340858497007e0f3c1e6832703ce01c4072828f01ba0e1c002403f807e06ba026c02f001600040268034807300bc0058001006a00e4026c0cd215629947a9861b058500e60178001000600e40d78075042e1e9c333803fa116002201cc02f0002000c01c81a10f4e199c3e980b305420dc201cc02f000202cc01c81ef210e3f241318102807302cc00187a70cce0dc43e982a0805f002c01a800304ae034c059800d055a061475c904704321304152400b801200e4278802f009a002a01cc003000200fc01c81a0807f01e400081ef00733d4c0d6402f800200bc0bc400b83de084400080030342085c30c8363030600bc2e580cd1f720ad41e881f1079e155c00582090129001e1d480390126001c35f8055007e019c1df81b880cf007400380010c2e019c4dd826e80cf00740038611037d00fe01c801d000e1844052800d007e06147948074807f00e400e80070c2200fc36180a501261afc02a80010c2e1adc02880950452169c2b28f1504c2090c8b6826880ab04240ce817f002d01460918001003a08541ba840304c63d4c027d1b1019900fe01c80a5003a001c30883bf04223ca410b403986c600e4006804f05960a844a1815d070e00fc72f819a809f0ea40278255044a014475c822a80a300e41d4804f099a08c2027c3bf06c600e4013804f099a095c10880d300a218d404a40518fa6066a027c04f12aa0a3c066805112aa0a3c06680550146068202ac955051e03340008f531d72085a028c0a303e1013e04a804f04f601a412c404f801a025402780ab00e9)) (q (ReplayFast.packedGroup 6 0x3fd200fc015000a0d0c30d809d1225007600a80e71f7a00540028003003a0d0c0db801f071a089c03e87bd0551007e0008035001e192c00283cb012a211c1978081003e09da00ec005001e03440004015800a00540168efd06420644329800e802b0324007864b002a00741318bc10002008404a81fb028204f401981e10246088a010c01d04c6003c002838d00fa0acc19081910ca5007606480050ad2009200ac01d002a0084012c09523aa0cbc0f04021801e00d462f80cd03fa001200ac01d006a099c0f48233000a211c2b48094801f00141c1800f002a009c01282630071003e00780050042001a013c005001e012c0634025800a003c0108007004a033400780050042250c00082c901860262012c00f002a098c89b803509860aac11a4015801e001402586970129003e002800f002a0ebc10840158d86003c01f8006801f06fc0f181850052078c007801501ce06fa00ac015006a078c0df82b7065d0056002800f167e08440f1846f037e185c1978263202a033400a8000801f09840c28001001e00d482e82b704c200040c2800f006a417413182a5000a06fc10a801b8e3e0252007c001003200140078da52006006a007c0190422005400780cc802b08c450582b90029003e22280048017033414f8eec800b00ec00781bf004a002c01d800f055a0d840f183bf0009009601d800b001e06fc1568361002b001c0f1400f801600ec0078019002a036407a8027049900560078019000200542d680350c2e16bc066866b2251005600580150216008c0074015801e000400a84d70cda136426d84dd06e20064021800b024a049c146836f004a06341ca8007016a0b54228860f0c120c24017401580560052017c24900ee0afa015c00f2546004200ac00f001600541b083bf03510056007800b002a13ec20180110032008c01583750062009413190b1041e4b6404381cb00aa1e2405e402b801e00440008019000e186c8428f81006a005e53280cc802b0efc005824f053a0052007c00b001e093c14e802f002b0d8413e400f8076002c0078015005e005c005807a802f000400b80370c4600aa01bd0cf03f100ae36486672115005e00081a1035201fc12d884914f214ec366819300861144015401580760052007c03b001e005600b81e100ea002c0658e1d0495003e01d80010016003c3118015005e074c0d4824d21160184843912f02320d745c78041080a037c329876103e900be01d8017800a001a00ac03b0016003c00086230f4e14ec4dd86cd0cce11442b2839b0326055a007c001042e068400781f925a6086c8678008801f085c0028014801700ec022800f0032005c10b81ef041a002c00acf290435002e00581f90372211c197809504c600541908001005e00d430c9003009a0bda00ac00b03f206e41b08115065e098c4238095042e00dc1e9820303be076404b81930002453c00a802f006a1e4c948402f8b7a44640e68b9e802f00040248047014a003c01b801704de30840f54017805e005c01a80450c46011c052800f0032101c82e864f04c6020c0e68095042a00240fd402f8092011c0528037049630840f04017808a011c052800f006e013c13781eb04e229e442481930c3200bc00b90bd0489013e3118037009e14ec36489bb0d9a1144333856500ae0e6a027c0a503d209d40274049808e02940078045044a09a413e824f065e098c00086230092013e30c86232522176404684030d9a2cc40274049849e0cbc0db801f0069011e16a8007008e003c1348045006e09f4000862305723994305860d19e619ac228856500ae0e7a023c0010fda0112007c00f00a2011c0738008808f00040078051017e011401d80470572017c029805b042e0124727405b851e00ec02d85a90b5a00d450a8aab02b1016e00780450c463d92029c0010f4a0332023c00100a200ec0cb8045001e014410d818b14f200dc084853b08a206d4366400f817e0784028803b006e093402981e9001e016c05d804680b7185c2d89015023e03dc50f83eb051e2854555816e801f02fc00781f91dda0332029c0bf049a0784028803700a6011e02384c10285014e04e80bf00a200dc1318d3f0f51014605f804500a2093413e895f00a5015613e861b00a73ca40f440518076014c30d805101e9014e022803b00a2093c12580f502ea0194067805304c63b2421b405388de00d462f80cd070e1fea028c05b0021011601d8045042200640df80bf03c6039c01d81bf06b608bc1184045807606fc01d80d3030a00dc0228c2103c50116361803f019202fc000826100a2025408b8f5306ea088c066403b80a6133401d8065079e3af4101803d9896025201dc053008a015401e835b065e017401d823280bb085404a8059a5460d82022c03d00b200dc02281e1042a01ba02cc055000e00f403181e080ab133401e89430016015402e805900c744bc0d44059806e250c00582150286025402c804680bb3134029405984c6031202ac9430016014c62681e080a7093c01e8075042a025402980552106016c0d7405580ea13cc8234053849e00f403a8215012a4a8c27d404f8aca061a01ec03d009e089403a84c300ba09a2027c03d049e100c0298037008a09f4027832e80a700f412782d500ea06bc867800704f900f6201803d006e011402981e10496313411981e1020e) (q (ReplayFast.packedGroup 3 0x4c00a800b03d200040688035003200440aa861b002d004e1d4800480170b54003800b000700540f08003210e06a2005c0150016050c0f080030352004c0f592cf0406082c01e4013802a02ec1318bc08017001404f8023000a004c00a800f0c960dd400381f903d202ec222800a802b000c02c82a106c1000e00780050006006436e8011167e00d40568ed920c6434408283210c3e020c3284003800a00544a48003003a050c0fc81e1003e09d400d91830b2615940c38d268037147c00d401f802a000c00e81f9000a003c01a814b019a007c0fe8094803f00d400a8003003a078400f81eb080e00144a481430a3e) (ReplayFast.packedGroup 2 0x186a50001000e1c48001801a000c000800f0c96001400c80f5000e0932002c001001e192c001818b000e017a001c00100120004002801902c215840b44001800a002c00a801303d2003c0f080010686034401a801103f2000c8cc8263056a0bd4078808722a607aa008c005001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35220 : (runProg 6 (evenMask 217) (s35220,get4 s35220 0) p35220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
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
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h84 h90 h91 h94 h95 h100 h104 h107 h108 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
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
  have good : Claims4 f s35220 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4295 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u95 (R u71 Z751 71) 95),Z5266,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1706,Z5861,Z1706,Z1706⟩,⟨Z2677,Z7293,Z2677,Z2677⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4667,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z940 u20 20),(R Z5391 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1953 104),(R Z6164 u116 116),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u1 Z398 1),Z4831,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1132 7),(R Z5613 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2180,Z6424,Z2180,Z2180⟩,Z3327⟩,⟨⟨Z583,Z4977,Z583,Z583⟩,⟨(R (R u91 Z1391 91) u123 123),Z5768,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2435,Z6733,Z2435,Z2435⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4430,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z791,(R Z5294 u117 117),Z791,Z791⟩,⟨(R u100 Z1754 100),Z5968,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2826,(R Z7475 u108 108),Z2826,Z2826⟩⟩,⟨⟨(R Z295 u69 69),(R Z4709 u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1007 84),(R Z5407 u90 90),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6212,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R (R Z3119 u116 116) u123 123)⟩,⟨⟨Z454,(R Z4864 u117 117),Z454,Z454⟩,⟨Z1182,(R Z5639 u117 117),Z1182,Z1182⟩,⟨Z2258,(R Z6488 u116 116),Z2258,Z2258⟩,Z3386⟩,⟨⟨Z629,(R Z5017 u117 117),Z629,Z629⟩,⟨(R u95 Z1484 95),(R Z5784 u117 117),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2490,Z6886,Z2490,Z2490⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4535,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z809,(R Z5330 u90 90),Z809,Z809⟩,⟨(R u107 (R u100 Z1799 100) 107),Z6026,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨(R Z2873 u117 117),(R (R Z7650 u28 28) u116 116),(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u7 Z317 7),Z4748,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1046,Z5544,Z1046,Z1046⟩,⟨(R u104 (R u100 Z2067 100) 104),Z6284,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R Z489 u90 90),(R Z4890 u117 117),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1217,Z5712,Z1217,Z1217⟩,⟨Z2334,(R Z6546 u28 28),Z2334,Z2334⟩,Z3447⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5042,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u95 Z1594 95),(R Z5828 u117 117),(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨Z2576,Z6926,Z2576,Z2576⟩,Z4041⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4622,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z859,(R Z5366 u90 90),Z859,Z859⟩,⟨Z1899,Z6100,Z1899,Z1899⟩,(R Z2926 u116 116)⟩,⟨⟨(R u7 Z339 7),(R Z4791 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5577 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2115 121),(R Z6344 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z4935,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R u57 Z1254 57),Z5741,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u126 Z2394 126),Z6644,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3521⟩,⟨⟨Z705,(R Z5202 u90 90),Z705,Z705⟩,⟨(R Z1658 u94 94),Z5844,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2623,(R Z7072 u28 28),Z2623,Z2623⟩,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4306 u90 90),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z770,Z5272,Z770,Z770⟩,⟨(R Z1734 u36 36),(R Z5865 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7314,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z267,(R Z4679 u117 117),Z267,Z267⟩,⟨(R u84 Z947 84),(R Z5395 u90 90),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 Z1962 104),Z6174,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z422 65),Z4835,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1145 7),Z5626,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2187,Z6440,Z2187,Z2187⟩,Z3353⟩,⟨⟨(R Z594 u108 108),(R Z4987 u117 117),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5772,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u107 Z2444 107),Z6753,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4447,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z797,Z5300,Z797,Z797⟩,⟨Z1758,Z5978,Z1758,Z1758⟩,⟨Z2839,(R (R Z7529 u28 28) u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z302 7),(R Z4719 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1017 84),(R Z5411 u90 90),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2016 71),(R Z6228 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨Z461,Z4876,Z461,Z461⟩,⟨Z1196,(R Z5643 u117 117),Z1196,Z1196⟩,⟨(R (R Z2266 u36 36) u43 43),Z6504,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,Z3413⟩,⟨⟨Z641,Z5029,Z641,Z641⟩,⟨(R u95 (R u91 Z1580 91) 95),Z5788,(R u95 (R u91 Z1580 91) 95),(R u95 (R u91 Z1580 91) 95)⟩,⟨Z2507,Z6890,Z2507,Z2507⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4562,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z817 1),(R Z5335 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1848 100),Z6038,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2877 u117 117),(R (R Z7752 u28 28) u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z322 71),Z4774,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1060,Z5560,Z1060,Z1060⟩,⟨(R u104 Z2071 104),Z6296,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R (R (R (R Z3233 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨Z493,(R Z4894 u117 117),Z493,Z493⟩,⟨Z1222,Z5716,Z1222,Z1222⟩,⟨Z2345,(R (R Z6562 u28 28) u116 116),Z2345,Z2345⟩,Z3472⟩,⟨⟨Z679,Z5046,Z679,Z679⟩,⟨(R u95 Z1603 95),(R Z5832 u117 117),(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6949 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4055⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4631,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z884,(R Z5370 u90 90),Z884,Z884⟩,⟨(R (R Z1920 u69 69) u117 117),Z6114,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z362 71),(R (R Z4795 u90 90) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1105,(R Z5581 u117 117),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6356,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 Z3306 126)⟩,⟨⟨Z550,(R Z4944 u90 90),Z550,Z550⟩,⟨(R u121 Z1279 121),(R Z5747 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2409,Z6652,Z2409,Z2409⟩,Z3547⟩,⟨⟨(R u7 Z716 7),(R Z5206 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z5848 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2631,Z7112,Z2631,Z2631⟩,Z4214⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4379,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z777,Z5285,Z777,Z777⟩,⟨(R u100 Z1741 100),(R Z5869 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u126 Z2809 126),Z7332,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z287,Z4691,Z287,Z287⟩,⟨(R u91 Z958 91),(R (R Z5399 u90 90) u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1975,Z6184,Z1975,Z1975⟩,(R u57 Z3029 57)⟩,⟨⟨(R u65 Z431 65),Z4852,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5630,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R u107 Z2233 107),Z6448,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3372⟩,⟨⟨(R Z598 u108 108),Z5006,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1439,Z5776,Z1439,Z1439⟩,⟨Z2461,(R Z6783 u28 28),Z2461,Z2461⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4458,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z801,Z5305,Z801,Z801⟩,⟨(R Z1788 u36 36),(R Z5990 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2851,(R Z7578 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z306 7),Z4731,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5415 u90 90),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2022 71),Z6240,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3197 126)⟩,⟨⟨Z470,Z4881,Z470,Z470⟩,⟨(R Z1203 u20 20),(R Z5647 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2313,(R Z6520 u108 108),Z2313,Z2313⟩,Z3425⟩,⟨⟨(R Z649 u69 69),Z5033,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u95 (R u91 Z1584 91) 95),Z5820,(R u95 (R u91 Z1584 91) 95),(R u95 (R u91 Z1584 91) 95)⟩,⟨(R u121 Z2535 121),Z6895,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3999⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4578,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z843 65),(R Z5342 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z6060,Z1871,Z1871⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z330 71),Z4779,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5564,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6308,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R u95 Z3247 95)⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z4898 u117 117),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u84 Z1226 84),Z5732,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u126 Z2380 126),Z6608,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3498⟩,⟨⟨Z691,Z5050,Z691,Z691⟩,⟨(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),Z5836,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160)⟩,⟨(R Z2607 u116 116),(R (R Z6999 u28 28) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4079⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4643,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z897,(R Z5375 u90 90),Z897,Z897⟩,⟨Z1924,Z6128,Z1924,Z1924⟩,(R u121 Z2950 121)⟩,⟨⟨(R u71 Z366 71),Z4816,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1118,Z5586,Z1118,Z1118⟩,⟨Z2136,Z6392,Z2136,Z2136⟩,Z3319⟩,⟨⟨Z557,(R (R Z4948 u90 90) u117 117),Z557,Z557⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5752,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2423 u43 43),(R (R Z6694 u108 108) u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3641⟩,⟨⟨(R u71 Z736 71),Z5232,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),(R Z5853 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2660 u116 116) u123 123),Z7176,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z4245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4414,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z785,Z5290,Z785,Z785⟩,⟨(R u100 Z1749 100),Z5956,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u126 Z2816 126),(R Z7413 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z291,Z4702,Z291,Z291⟩,⟨(R u84 Z999 84),(R Z5403 u90 90),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1993 7),(R Z6196 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z446,Z4860,Z446,Z446⟩,⟨(R u71 Z1171 71),(R Z5634 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6468,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3380⟩,⟨⟨Z620,Z5013,Z620,Z620⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z5780,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z6835 u108 108),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4466,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z805,(R Z5309 u117 117),Z805,Z805⟩,⟨(R u107 (R u100 Z1793 100) 107),(R Z6014 u108 108),(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨Z2859,(R (R Z7593 u28 28) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z312 7),Z4744,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1032,Z5515,Z1032,Z1032⟩,⟨(R u104 Z2059 104),(R Z6256 u28 28),(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u126 Z3202 126)⟩,⟨⟨Z481,Z4886,Z481,Z481⟩,⟨Z1210,Z5651,Z1210,Z1210⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6532,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3441⟩,⟨⟨Z653,Z5037,Z653,Z653⟩,⟨(R u95 Z1589 95),(R Z5824 u117 117),(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨(R u121 Z2548 121),Z6900,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4026⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4585,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z851 65),(R (R Z5348 u90 90) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,Z6080,Z1893,Z1893⟩,(R u104 Z2912 104)⟩,⟨⟨Z334,(R Z4785 u90 90),Z334,Z334⟩,⟨Z1079,Z5572,Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z6328,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3292 126)⟩,⟨⟨(R u91 Z525 91),Z4902,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1235,Z5737,Z1235,Z1235⟩,⟨(R u126 Z2388 126),(R Z6624 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3505⟩,⟨⟨(R Z701 u94 94),Z5054,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u95 Z1640 95),Z5840,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R Z2612 u116 116),(R Z7049 u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4102⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4659 u117 117),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z909,(R Z5379 u90 90),Z909,Z909⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6142,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4822 u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1126 u94 94),Z5606,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6408,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3323⟩,⟨⟨Z573,Z4969,Z573,Z573⟩,⟨(R u95 (R u91 Z1373 91) 95),(R Z5764 u117 117),(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,⟨Z2431,Z6708,Z2431,Z2431⟩,Z3647⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z5245,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u65 Z1700 65),(R Z5857 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2665 u123 123),(R Z7217 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩,(R Z4271 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4298 u90 90) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,Z5269,Z758,Z758⟩,⟨Z1712,Z5862,Z1712,Z1712⟩,⟨(R (R Z2689 u20 20) u36 36),Z7295,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4671,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5392 u90 90),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u104 Z1954 104),Z6166,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z415 65),Z4832,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1135 7),Z5615,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2183 u108 108),Z6428,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3328⟩,⟨⟨Z584,Z4983,Z584,Z584⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5769,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u107 Z2438 107),(R Z6738 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4431,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z794,Z5296,Z794,Z794⟩,⟨Z1755,Z5970,Z1755,Z1755⟩,⟨Z2827,(R (R Z7484 u108 108) u116 116),Z2827,Z2827⟩⟩,⟨⟨(R Z296 u69 69),(R Z4711 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1008 84),(R (R Z5408 u90 90) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6218 u108 108),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R (R Z3120 u108 108) u123 123)⟩,⟨⟨Z456,Z4865,Z456,Z456⟩,⟨Z1184,Z5640,Z1184,Z1184⟩,⟨Z2261,Z6492,Z2261,Z2261⟩,Z3388⟩,⟨⟨Z631,Z5018,Z631,Z631⟩,⟨(R u95 Z1485 95),(R Z5785 u117 117),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u104 Z2495 104),Z6887,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4539 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z810,(R Z5332 u90 90),Z810,Z810⟩,⟨(R u107 Z1805 107),Z6028,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2874 u117 117),(R Z7651 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z319 71),Z4749,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1047,Z5545,Z1047,Z1047⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z6286 u116 116),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,Z3211⟩,⟨⟨(R Z490 u90 90),Z4891,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u84 Z1219 84),(R Z5713 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2336,(R Z6548 u28 28),Z2336,Z2336⟩,Z3469⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5043 u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u95 Z1595 95),Z5829,(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6931,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4042⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4623,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z864,(R Z5367 u90 90),Z864,Z864⟩,⟨Z1902,Z6102,Z1902,Z1902⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z340 7),(R Z4792 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5578,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2117 121),Z6346,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3303 126)⟩,⟨⟨Z546,Z4936,Z546,Z546⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5744,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2396,(R Z6646 u116 116),Z2396,Z2396⟩,Z3524⟩,⟨⟨(R u7 Z707 7),(R Z5203 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,Z5845,Z1659,Z1659⟩,⟨Z2625,(R Z7078 u108 108),Z2625,Z2625⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4307 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z771,(R Z5273 u117 117),Z771,Z771⟩,⟨(R Z1735 u36 36),Z5866,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7320,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z268,Z4682,Z268,Z268⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z5396 u90 90),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R u104 Z1963 104),Z6176,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z424 65),Z4836,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1148 7),Z5627,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2188 u108 108),(R Z6442 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3355⟩,⟨⟨(R Z595 u108 108),Z4989,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u91 Z1430 91),Z5773,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u107 Z2446 107),(R Z6754 u28 28),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3729⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4450,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z798,Z5301,Z798,Z798⟩,⟨Z1763,Z5980,Z1763,Z1763⟩,⟨Z2840,(R Z7553 u108 108),Z2840,Z2840⟩⟩,⟨⟨(R u7 Z303 7),Z4722,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5412 u90 90) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2018 71),Z6230,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z462,Z4877,Z462,Z462⟩,⟨Z1197,Z5644,Z1197,Z1197⟩,⟨(R (R Z2267 u36 36) u43 43),Z6508,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3415⟩,⟨⟨Z644,Z5030,Z644,Z644⟩,⟨(R u95 Z1581 95),Z5817,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u57 Z2509 57),(R Z6891 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3975⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4570,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z819 1),(R Z5337 u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6040,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2878,(R Z7753 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z327 71),Z4776,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1070 u69 69),Z5561,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 Z2072 104),Z6298,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R (R (R (R Z3234 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨(R Z514 u27 27),Z4895,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1223,Z5729,Z1223,Z1223⟩,⟨Z2346,(R (R Z6564 u28 28) u116 116),Z2346,Z2346⟩,Z3489⟩,⟨⟨Z680,(R Z5047 u117 117),Z680,Z680⟩,⟨Z1606,(R Z5833 u117 117),Z1606,Z1606⟩,⟨Z2592,(R Z6957 u116 116),Z2592,Z2592⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4633 u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z887 u20 20),(R Z5371 u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6118,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z363 71),(R Z4796 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1108,(R Z5582 u117 117),Z1108,Z1108⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6360,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3315⟩,⟨⟨Z551,(R Z4945 u90 90),Z551,Z551⟩,⟨(R u121 Z1280 121),(R Z5748 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2411,Z6664,Z2411,Z2411⟩,Z3613⟩,⟨⟨(R u7 Z720 7),(R Z5207 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1677 1),(R Z5849 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2632,Z7122,Z2632,Z2632⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4399,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z778,Z5286,Z778,Z778⟩,⟨Z1743,(R Z5870 u117 117),Z1743,Z1743⟩,⟨(R u126 Z2812 126),(R Z7333 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z288,(R Z4695 u117 117),Z288,Z288⟩,⟨(R u91 Z961 91),(R Z5400 u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1977,Z6188,Z1977,Z1977⟩,Z3071⟩,⟨⟨Z436,Z4853,Z436,Z436⟩,⟨(R u71 Z1165 71),Z5631,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6452,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3373⟩,⟨⟨Z599,Z5007,Z599,Z599⟩,⟨(R u84 Z1440 84),Z5777,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6789 u108 108),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4459,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z802,Z5306,Z802,Z802⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z5992 u28 28),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2856,(R Z7589 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z308 7),Z4737,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5416 u90 90),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2023 71),Z6244,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3198 126)⟩,⟨⟨Z473,Z4883,Z473,Z473⟩,⟨(R Z1205 u20 20),(R Z5648 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6524,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3427⟩,⟨⟨(R Z650 u69 69),Z5034,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u95 (R u91 Z1585 91) 95),Z5821,(R u95 (R u91 Z1585 91) 95),(R u95 (R u91 Z1585 91) 95)⟩,⟨(R u121 Z2541 121),(R Z6897 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4581,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z845 65),(R Z5344 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1877,(R Z6062 u28 28),Z1877,Z1877⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z331 71),(R Z4780 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5566,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u104 Z2076 104),(R Z6312 u28 28),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u95 Z3257 95)⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z4899 u117 117),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u84 Z1227 84),Z5733,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u126 Z2382 126),(R Z6614 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3500⟩,⟨⟨Z693,(R Z5051 u117 117),Z693,Z693⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5837,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2608 u116 116),(R Z7000 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4082⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4647,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z902 84),(R Z5376 u90 90),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1931,(R Z6130 u28 28),Z1931,Z1931⟩,(R u121 Z2951 121)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4819,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1121,Z5602,Z1121,Z1121⟩,⟨Z2140,(R Z6396 u116 116),Z2140,Z2140⟩,Z3320⟩,⟨⟨Z559,(R Z4949 u90 90),Z559,Z559⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5761,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u107 Z2428 107),(R Z6698 u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3642⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z5233,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u65 Z1694 65),Z5854,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7192 u28 28),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4415,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z787,Z5291,Z787,Z787⟩,⟨(R u100 Z1750 100),Z5958,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u126 Z2818 126),(R Z7419 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z292,Z4703,Z292,Z292⟩,⟨(R u84 Z1001 84),(R (R Z5404 u90 90) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1995 7),Z6202,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z450,Z4861,Z450,Z450⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5636,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6472,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3382⟩,⟨⟨Z621,Z5014,Z621,Z621⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),Z5781,(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u104 Z2482 104),(R (R Z6844 u28 28) u108 108),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4467,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z806,Z5310,Z806,Z806⟩,⟨(R u100 Z1794 100),Z6020,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2860,(R Z7594 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z314 7),Z4745,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1038,Z5519,Z1038,Z1038⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6264,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R u126 Z3204 126)⟩,⟨⟨Z484,Z4887,Z484,Z484⟩,⟨Z1212,Z5652,Z1212,Z1212⟩,⟨Z2326,(R Z6538 u28 28),Z2326,Z2326⟩,Z3443⟩,⟨⟨Z654,(R Z5038 u117 117),Z654,Z654⟩,⟨(R u95 (R u91 Z1590 91) 95),Z5825,(R u95 (R u91 Z1590 91) 95),(R u95 (R u91 Z1590 91) 95)⟩,⟨(R Z2556 u117 117),Z6918,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4030⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4586,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z853 65),(R Z5350 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,(R Z6086 u108 108),Z1894,Z1894⟩,(R u104 Z2914 104)⟩,⟨⟨(R u7 Z335 7),(R Z4786 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1082,Z5574,Z1082,Z1082⟩,⟨(R u57 Z2091 57),(R Z6334 u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u107 Z526 107),Z4903,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u57 Z1242 57),Z5738,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2390 126),Z6628,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3506⟩,⟨⟨(R Z702 u94 94),Z5056,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u95 Z1642 95),Z5841,(R u95 Z1642 95),(R u95 Z1642 95)⟩,⟨Z2613,Z7054,Z2613,Z2613⟩,Z4103⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4663,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z915 u90 90),(R Z5380 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6148,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,(R u121 Z2959 121)⟩,⟨⟨Z387,Z4824,Z387,Z387⟩,⟨(R Z1127 u94 94),Z5610,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6410 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3324⟩,⟨⟨Z574,Z4971,Z574,Z574⟩,⟨(R u91 Z1375 91),Z5765,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u107 Z2432 107),(R Z6710 u116 116),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3649⟩,⟨⟨(R u71 Z746 71),Z5260,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),(R Z5858 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2667,(R Z7223 u108 108),Z2667,Z2667⟩,(R Z4274 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4299 u90 90) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z761,Z5270,Z761,Z761⟩,⟨Z1717,(R Z5863 u117 117),Z1717,Z1717⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z7297 u28 28),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4674,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R Z5393 u90 90) u117 117),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1957,Z6168,Z1957,Z1957⟩,(R (R u121 Z2964 121) u123 123)⟩,⟨⟨(R u65 Z418 65),Z4833,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1139 7),Z5616,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2185 u108 108),(R Z6434 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3351⟩,⟨⟨Z589,Z4985,Z589,Z589⟩,⟨(R u91 Z1426 91),(R Z5770 u117 117),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u107 Z2439 107),(R Z6744 u108 108),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4439,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z795,Z5297,Z795,Z795⟩,⟨Z1756,Z5972,Z1756,Z1756⟩,⟨Z2830,(R Z7491 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R Z297 u69 69),(R Z4713 u117 117),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z1010 84),(R Z5409 u90 90),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6224,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R (R (R Z3121 u108 108) u116 116) u123 123)⟩,⟨⟨Z459,Z4866,Z459,Z459⟩,⟨Z1186,Z5641,Z1186,Z1186⟩,⟨(R (R Z2263 u36 36) u43 43),(R Z6494 u28 28),(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,Z3390⟩,⟨⟨Z632,Z5019,Z632,Z632⟩,⟨(R u95 Z1487 95),Z5786,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u104 Z2500 104),Z6888,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4543,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z811,(R Z5333 u90 90),Z811,Z811⟩,⟨(R u107 Z1808 107),Z6032,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2875 u117 117),(R Z7676 u116 116),(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4750,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1051,Z5549,Z1051,Z1051⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z6288 u116 116),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,Z3228⟩,⟨⟨(R Z491 u90 90),Z4892,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u84 Z1220 84),Z5714,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2342,(R (R Z6554 u28 28) u108 108),Z2342,Z2342⟩,Z3470⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5044,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u95 (R u91 Z1597 91) 95),Z5830,(R u95 (R u91 Z1597 91) 95),(R u95 (R u91 Z1597 91) 95)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6932,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4043⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4626,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z873,(R Z5368 u90 90),Z873,Z873⟩,⟨Z1908,Z6104,Z1908,Z1908⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z342 7),(R Z4793 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5579,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2119 121),Z6348,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3304 126)⟩,⟨⟨Z547,(R Z4941 u90 90),Z547,Z547⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5745,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2401,(R Z6648 u116 116),Z2401,Z2401⟩,Z3545⟩,⟨⟨(R u7 Z710 7),(R (R Z5204 u90 90) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),Z5846,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2626,Z7089,Z2626,Z2626⟩,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4311 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z772,Z5275,Z772,Z772⟩,⟨(R Z1736 u36 36),Z5867,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7322 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z269,Z4683,Z269,Z269⟩,⟨(R u84 Z950 84),(R Z5397 u90 90),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z1965 104),Z6180,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u65 Z428 65),Z4837,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1158 71),(R Z5628 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2226 107),(R Z6444 u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3357⟩,⟨⟨(R Z596 u108 108),Z4990,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1437 84),Z5774,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2451,(R Z6760 u108 108),Z2451,Z2451⟩,Z3732⟩⟩,⟨⟨⟨Z35,Z4451,Z35,Z35⟩,⟨Z799,(R Z5303 u117 117),Z799,Z799⟩,⟨Z1765,Z5984,Z1765,Z1765⟩,⟨Z2848,(R Z7563 u108 108),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z304 7),Z4723,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5413 u90 90) u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2019 71),Z6232,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z464,(R Z4879 u117 117),Z464,Z464⟩,⟨Z1198,Z5645,Z1198,Z1198⟩,⟨Z2295,Z6512,Z2295,Z2295⟩,Z3422⟩,⟨⟨(R Z646 u69 69),Z5031,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u95 Z1582 95),Z5818,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R u57 Z2512 57),Z6893,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4571,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u1 Z823 1),(R Z5338 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6052,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2885,(R (R Z7768 u28 28) u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z328 71),Z4777,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5562 u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6300,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R (R (R (R Z3235 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨(R Z515 u43 43),Z4896,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1224,Z5730,Z1224,Z1224⟩,⟨Z2347,(R Z6566 u28 28),Z2347,Z2347⟩,Z3491⟩,⟨⟨Z683,Z5048,Z683,Z683⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z5834 u117 117),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨Z2593,(R Z6961 u28 28),Z2593,Z2593⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4641,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z891 84),(R Z5372 u90 90),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6124,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4797 u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1112,(R Z5583 u117 117),Z1112,Z1112⟩,⟨(R u121 Z2126 121),(R Z6364 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3317⟩,⟨⟨Z553,(R Z4946 u90 90),Z553,Z553⟩,⟨Z1296,(R Z5749 u117 117),Z1296,Z1296⟩,⟨Z2415,(R Z6668 u116 116),Z2415,Z2415⟩,Z3632⟩,⟨⟨(R u7 Z723 7),Z5227,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1678 1),Z5850,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2634 u179 179),(R (R Z7133 u28 28) u108 108),(R Z2634 u179 179),(R Z2634 u179 179)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4403,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z779,(R Z5288 u117 117),Z779,Z779⟩,⟨Z1744,(R Z5871 u117 117),Z1744,Z1744⟩,⟨(R u126 Z2813 126),(R Z7341 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z289,Z4698,Z289,Z289⟩,⟨(R u84 Z997 84),(R Z5401 u90 90),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1990 7),Z6190,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3079⟩,⟨⟨Z440,Z4857,Z440,Z440⟩,⟨(R u71 Z1167 71),Z5632,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6456 u28 28),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3375⟩,⟨⟨Z609,(R Z5008 u117 117),Z609,Z609⟩,⟨Z1447,Z5778,Z1447,Z1447⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6808 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4462,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z803,(R Z5307 u117 117),Z803,Z803⟩,⟨(R (R Z1790 u36 36) u43 43),Z6004,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2857,(R Z7590 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z309 7),Z4741,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1023,(R Z5417 u90 90),Z1023,Z1023⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6248,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,(R u126 Z3200 126)⟩,⟨⟨Z477,Z4884,Z477,Z477⟩,⟨(R Z1207 u20 20),(R Z5649 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6526 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3428⟩,⟨⟨(R Z651 u69 69),Z5035,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u95 (R u91 Z1586 91) 95),Z5822,(R u95 (R u91 Z1586 91) 95),(R u95 (R u91 Z1586 91) 95)⟩,⟨(R u121 Z2542 121),Z6898,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4010⟩⟩,⟨⟨⟨Z87,Z4582,Z87,Z87⟩,⟨(R u65 Z847 65),(R Z5346 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,(R Z6064 u28 28),Z1879,Z1879⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z332 71),Z4782,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1076,Z5567,Z1076,Z1076⟩,⟨(R u104 Z2080 104),Z6318,(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R Z3258 u123 123)⟩,⟨⟨(R u91 Z522 91),(R Z4900 u117 117),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1228,(R Z5734 u117 117),Z1228,Z1228⟩,⟨(R u126 Z2384 126),Z6620,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3501⟩,⟨⟨Z696,(R Z5052 u117 117),Z696,Z696⟩,⟨(R u95 Z1637 95),Z5838,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R Z2610 u116 116),Z7038,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4091⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4650,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u84 Z903 84),(R Z5377 u90 90),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6132 u28 28),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z368 71),Z4820,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1123 u94 94),Z5603,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2151,Z6400,Z2151,Z2151⟩,Z3321⟩,⟨⟨Z561,(R Z4950 u90 90),Z561,Z561⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5762,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2429,(R Z6700 u108 108),Z2429,Z2429⟩,Z3644⟩,⟨⟨(R u71 Z740 71),Z5239,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),Z5855,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2663 u116 116) u123 123),Z7196,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4419,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z788,Z5292,Z788,Z788⟩,⟨(R u100 Z1752 100),Z5962,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2821 u117 117),(R Z7440 u108 108),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z293,Z4706,Z293,Z293⟩,⟨(R u84 Z1002 84),(R Z5405 u90 90),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1996 7),Z6204,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z452,Z4862,Z452,Z452⟩,⟨(R u71 Z1174 71),Z5637,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2254,(R Z6480 u108 108),Z2254,Z2254⟩,Z3384⟩,⟨⟨Z626,Z5015,Z626,Z626⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),Z5782,(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u104 Z2488 104),Z6884,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4514,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z807,Z5311,Z807,Z807⟩,⟨(R u107 (R u100 Z1796 100) 107),(R Z6022 u116 116),(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨Z2868,(R (R Z7595 u28 28) u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z315 7),Z4746,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1041,Z5540,Z1041,Z1041⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6268,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z487 u90 90),Z4888,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u84 Z1213 84),Z5710,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2330,(R Z6542 u28 28),Z2330,Z2330⟩,Z3445⟩,⟨⟨Z657,Z5040,Z657,Z657⟩,⟨(R u95 (R u91 Z1591 91) 95),Z5826,(R u95 (R u91 Z1591 91) 95),(R u95 (R u91 Z1591 91) 95)⟩,⟨Z2560,Z6920,Z2560,Z2560⟩,Z4031⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4587,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z854 65),(R Z5351 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,Z6092,Z1895,Z1895⟩,(R u104 Z2920 104)⟩,⟨⟨(R u7 Z336 7),(R Z4788 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1088,Z5575,Z1088,Z1088⟩,⟨(R u57 Z2093 57),Z6340,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z4929,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R u57 Z1244 57),(R Z5739 u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2391 126),Z6632,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3517⟩,⟨⟨(R Z703 u94 94),(R Z5200 u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1649,Z5842,Z1649,Z1649⟩,⟨Z2619,(R Z7058 u28 28),Z2619,Z2619⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4665,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z917,(R Z5381 u90 90),Z917,Z917⟩,⟨(R u104 Z1951 104),(R Z6154 u108 108),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u1 Z389 1),Z4825,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1128 u94 94),Z5611,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6412 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3325⟩,⟨⟨Z575,Z4972,Z575,Z575⟩,⟨(R u95 (R u91 Z1379 91) 95),Z5766,(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨(R u107 Z2433 107),Z6713,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3651⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z5261,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u65 Z1703 65),(R Z5859 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2668,(R Z7244 u108 108),Z2668,Z2668⟩,(R Z4286 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4305 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z768,Z5271,Z768,Z768⟩,⟨Z1729,(R Z5864 u117 117),Z1729,Z1729⟩,⟨Z2735,Z7301,Z2735,Z2735⟩⟩,⟨⟨Z247,Z4675,Z247,Z247⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5394 u90 90),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1960,Z6172,Z1960,Z1960⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z421 65),(R Z4834 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1141 7),Z5625,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2186 u108 108),(R Z6436 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3352⟩,⟨⟨Z593,Z4986,Z593,Z593⟩,⟨(R u91 (R u84 Z1428 84) 91),Z5771,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨(R u107 Z2440 107),Z6749,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4446,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z796,(R Z5299 u117 117),Z796,Z796⟩,⟨Z1757,Z5976,Z1757,Z1757⟩,⟨Z2836,(R Z7508 u108 108),Z2836,Z2836⟩⟩,⟨⟨(R Z298 u69 69),(R Z4715 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1013 84),(R Z5410 u90 90),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6226 u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨Z460,Z4867,Z460,Z460⟩,⟨Z1191,Z5642,Z1191,Z1191⟩,⟨(R (R Z2264 u36 36) u43 43),(R Z6496 u28 28),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,Z3412⟩,⟨⟨Z635,Z5020,Z635,Z635⟩,⟨(R Z1498 u94 94),Z5787,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2503 u108 108),Z6889,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4551,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z814 1),(R Z5334 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6036,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2876,(R (R Z7695 u28 28) u116 116),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z321 71),(R Z4768 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1054,Z5550,Z1054,Z1054⟩,⟨(R u104 Z2070 104),Z6292,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R Z492 u90 90),Z4893,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u84 Z1221 84),Z5715,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2344,(R Z6560 u28 28),Z2344,Z2344⟩,Z3471⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5045,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u95 (R u91 Z1598 91) 95),Z5831,(R u95 (R u91 Z1598 91) 95),(R u95 (R u91 Z1598 91) 95)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6936 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4046⟩⟩,⟨⟨⟨Z141,Z4630,Z141,Z141⟩,⟨Z882,(R (R Z5369 u90 90) u117 117),Z882,Z882⟩,⟨(R Z1919 u69 69),Z6112,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z361 71),(R Z4794 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1103,Z5580,Z1103,Z1103⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6352,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3305 126)⟩,⟨⟨Z548,(R Z4942 u90 90),Z548,Z548⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5746,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2404,Z6650,Z2404,Z2404⟩,Z3546⟩,⟨⟨(R u7 Z714 7),(R Z5205 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1666 1),(R Z5847 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2630,(R Z7097 u28 28),Z2630,Z2630⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4371,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z774,Z5276,Z774,Z774⟩,⟨(R u100 Z1740 100),Z5868,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7326,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z270,Z4686,Z270,Z270⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z5398 u90 90),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R u104 Z1966 104),Z6182,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z430 65),Z4849,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1161 71),Z5629,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2230 107),Z6446,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3359⟩,⟨⟨(R Z597 u108 108),Z5002,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1438 84),(R Z5775 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2454,Z6767,Z2454,Z2454⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4455 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z800,Z5304,Z800,Z800⟩,⟨(R (R Z1787 u36 36) u43 43),Z5988,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2850,(R Z7568 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z305 7),Z4730,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5414 u90 90) u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2021 71),Z6236,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3195 126)⟩,⟨⟨Z467,Z4880,Z467,Z467⟩,⟨Z1202,Z5646,Z1202,Z1202⟩,⟨Z2310,(R Z6518 u108 108),Z2310,Z2310⟩,Z3424⟩,⟨⟨(R Z647 u69 69),(R Z5032 u117 117),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u95 Z1583 95),(R Z5819 u117 117),(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨(R u57 Z2518 57),Z6894,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z3986 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4575 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z840 65),(R Z5339 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z6056,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z329 71),Z4778,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5563,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6304,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,Z3245⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4897,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u84 Z1225 84),Z5731,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u126 Z2377 126),(R Z6568 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3495⟩,⟨⟨Z689,Z5049,Z689,Z689⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z5835,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨Z2596,Z6976,Z2596,Z2596⟩,Z4071⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4642,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z894 84),(R Z5374 u90 90),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6126,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 Z365 71),(R Z4798 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1114,Z5584,Z1114,Z1114⟩,⟨(R u121 Z2128 121),Z6380,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3318⟩,⟨⟨Z555,(R Z4947 u90 90),Z555,Z555⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5750,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2417,Z6672,Z2417,Z2417⟩,Z3633⟩,⟨⟨(R u71 Z733 71),Z5230,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),Z5852,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,(R Z7136 u28 28),Z2658,Z2658⟩,(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4413,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z780,Z5289,Z780,Z780⟩,⟨Z1746,Z5872,Z1746,Z1746⟩,⟨(R u126 Z2815 126),(R Z7356 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z290,Z4699,Z290,Z290⟩,⟨(R u84 Z998 84),(R Z5402 u90 90),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1992 7),Z6192,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z443,Z4858,Z443,Z443⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5633,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6464,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3376⟩,⟨⟨Z615,Z5010,Z615,Z615⟩,⟨Z1464,(R Z5779 u117 117),Z1464,Z1464⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z6814 u108 108),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4463,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z804,(R Z5308 u117 117),Z804,Z804⟩,⟨(R Z1791 u43 43),Z6008,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2858,(R Z7591 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z311 7),Z4743,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1025,Z5513,Z1025,Z1025⟩,⟨(R u104 Z2058 104),Z6252,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u126 Z3201 126)⟩,⟨⟨Z479,(R Z4885 u117 117),Z479,Z479⟩,⟨(R u84 Z1209 84),Z5650,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6528 u116 116),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3430⟩,⟨⟨Z652,Z5036,Z652,Z652⟩,⟨(R u95 Z1588 95),Z5823,(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨(R u121 Z2547 121),(R Z6899 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4022⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4583,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z849 65),(R Z5347 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1883,Z6076,Z1883,Z1883⟩,(R u104 Z2907 104)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4783,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1077,Z5570,Z1077,Z1077⟩,⟨Z2083,Z6324,Z2083,Z2083⟩,(R u126 Z3291 126)⟩,⟨⟨(R u107 Z523 107),Z4901,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1232,Z5736,Z1232,Z1232⟩,⟨(R u126 Z2386 126),(R Z6622 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3503⟩,⟨⟨(R Z699 u94 94),(R Z5053 u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u95 Z1638 95),(R Z5839 u117 117),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨Z2611,(R Z7043 u28 28),Z2611,Z2611⟩,Z4095⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4655,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z906 84),(R (R Z5378 u90 90) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6138,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4821,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1124 u94 94),(R Z5604 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6404,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3322⟩,⟨⟨Z564,(R Z4951 u90 90),Z564,Z564⟩,⟨(R u95 (R u91 Z1372 91) 95),Z5763,(R u95 (R u91 Z1372 91) 95),(R u95 (R u91 Z1372 91) 95)⟩,⟨Z2430,(R Z6704 u116 116),Z2430,Z2430⟩,Z3645⟩,⟨⟨(R u71 Z742 71),(R Z5243 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),Z5856,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7198 u108 108),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4427,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z790,Z5293,Z790,Z790⟩,⟨(R u100 Z1753 100),Z5964,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2825,(R Z7470 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R Z294 u69 69),Z4707,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1004 84),(R Z5406 u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1997 7),Z6208,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3118 u108 108) u116 116) u123 123)⟩,⟨⟨Z453,Z4863,Z453,Z453⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5638,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2255,Z6484,Z2255,Z2255⟩,Z3385⟩,⟨⟨Z628,Z5016,Z628,Z628⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5783 u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u104 Z2489 104),Z6885,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4531,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z808,Z5312,Z808,Z808⟩,⟨(R u100 Z1797 100),(R Z6024 u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2869,(R Z7596 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z316 7),(R Z4747 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1044,Z5543,Z1044,Z1044⟩,⟨(R u104 Z2064 104),Z6272,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u126 Z3207 126)⟩,⟨⟨Z488,Z4889,Z488,Z488⟩,⟨(R u84 Z1215 84),Z5711,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2332,(R Z6544 u28 28),Z2332,Z2332⟩,Z3446⟩,⟨⟨Z663,Z5041,Z663,Z663⟩,⟨(R u95 (R u91 Z1592 91) 95),Z5827,(R u95 (R u91 Z1592 91) 95),(R u95 (R u91 Z1592 91) 95)⟩,⟨Z2570,(R Z6922 u28 28),Z2570,Z2570⟩,Z4038⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4621,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z856 65),(R Z5363 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,(R Z6096 u116 116),Z1897,Z1897⟩,(R u104 Z2924 104)⟩,⟨⟨(R u7 Z337 7),(R Z4789 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5576,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6342 u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z4933 u117 117),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u57 Z1245 57),Z5740,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2393 126),(R Z6638 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3519⟩,⟨⟨(R Z704 u94 94),(R Z5201 u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1652,(R Z5843 u117 117),Z1652,Z1652⟩,⟨Z2620,Z7068,Z2620,Z2620⟩,Z4111⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4666,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5390 u90 90),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u104 Z1952 104),(R Z6162 u116 116),(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z392 1),Z4830,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1129,Z5612,Z1129,Z1129⟩,⟨Z2171,Z6422,Z2171,Z2171⟩,Z3326⟩,⟨⟨Z577,Z4973,Z577,Z577⟩,⟨(R u95 (R u91 Z1384 91) 95),Z5767,(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨(R u107 Z2434 107),Z6731,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3661⟩,⟨⟨(R u71 Z749 71),(R Z5264 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),Z5860,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2671,(R (R Z7253 u28 28) u108 108),Z2671,Z2671⟩,(R Z4291 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35220 ok35220)
