import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s39129 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 1302559) (lf 7527136367765052981292) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 1103486371706159116) (lf 12953575583) (lf 12953575583)) (node (lf 123710025195679) (lf 936830091722489876) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 9740205143286557491204) (lf 98965107064884) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12148056197) (lf 918833287144243252) (lf 12148056197) (lf 12148056197)) (node (lf 56630151028807) (lf 1103512761596231716) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892581) (lf 12348751904) (lf 1892581) (lf 1892581))) (node (node (lf 3288473609) (lf 126453166309478) (lf 3288473609) (lf 3288473609)) (node (lf 792728653582860428) (lf 8412634137495366893632) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1062963875027648652) (lf 630578720528236552) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007251) (lf 882802289893998640) (lf 2007251) (lf 2007251))) (node (node (lf 7822230220957683957892) (lf 774704904928591900) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388643) (lf 8486511196778003169364) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 891787498916200456) (lf 1744981) (lf 1744981)) (lf 3260687))) (node (node (node (lf 1335429) (lf 702645113813434392) (lf 1335429) (lf 1335429)) (node (lf 14966841503) (lf 954857686116761644) (lf 14966841503) (lf 14966841503)) (node (lf 140750441922736) (lf 134703731605524) (lf 140750441922736) (lf 140750441922736)) (node (lf 140752589668560) (lf 101165136347158) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 42333143932933) (lf 954873081225707592) (lf 42333143932933) (lf 42333143932933)) (node (lf 15503515811) (lf 8486511179185817124916) (lf 15503515811) (lf 15503515811)) (node (lf 40136939708425) (lf 1103503965905731626) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676941) (lf 999913472794427424) (lf 15906676941) (lf 15906676941))) (node (node (lf 5570207763) (lf 702645112806801432) (lf 5570207763) (lf 5570207763)) (node (lf 11879702699) (lf 8855473088855513284672) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 8781325793804024987656) (lf 16040714439) (lf 16040714439)) (node (lf 974951) (lf 1071965575314260038) (lf 974951) (lf 974951))) (node (node (lf 13745439023113) (lf 819740901202378780) (lf 13745439023113) (lf 13745439023113)) (node (lf 1098979476296204436) (lf 1008926170412744794) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16577716423) (lf 7231790286609372577804) (lf 16577716423) (lf 16577716423)) (lf 3277083))) (node (node (node (lf 2483101701) (lf 900805696441352220) (lf 2483101701) (lf 2483101701)) (node (lf 2617548835) (lf 7084369478396991160372) (lf 2617548835) (lf 2617548835)) (node (lf 46734412128323) (lf 1103472078994309146) (lf 46734412128323) (lf 46734412128323)) (node (lf 15504007331) (lf 7674737329858134196246) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046280383705464964) (lf 112159515148364) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1515685) (lf 864791192066850870) (lf 1515685) (lf 1515685)) (node (lf 114912455598217) (lf 16443179096) (lf 114912455598217) (lf 114912455598217)) (node (lf 131957436235950) (lf 1071946878650351652) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 46732801122323) (lf 8855301930079440338968) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446929) (lf 981894677983346760) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085573325) (lf 74772696530952) (lf 123709085573325) (lf 123709085573325)) (node (lf 7919747166) (lf 7674737355146901635140) (lf 7919747166) (lf 7919747166))) (node (node (lf 828746454143238280) (lf 954848890963263516) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076626847213796245654) (lf 123153356243040) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526963769417) (lf 76971719786508) (lf 66526963769417) (lf 66526963769417)) (lf 3244331))) (node (node (node (lf 13221666949) (lf 1035922481355735084) (lf 13221666949) (lf 13221666949)) (node (lf 55528894341157) (lf 864790091615698996) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747322053) (lf 134703462531104) (lf 117111747322053) (lf 117111747322053)) (node (lf 531485236082262054) (lf 111061009891354) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 1302667) (lf 123154362876000) (lf 1302667) (lf 1302667)) (node (lf 1417261) (lf 981884782378696758) (lf 1417261) (lf 1417261)) (node (lf 5369339916) (lf 1103496271203270726) (lf 5369339916) (lf 5369339916)) (node (lf 132507191877809) (lf 891803991590617126) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108525670547) (lf 8412724187497681911832) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460881) (lf 8265123241897275113548) (lf 12953460881) (lf 12953460881)) (node (lf 8855446076609906966672) (lf 891813890416492552) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3350935)) (node (node (lf 14698111123) (lf 6715425585324827770924) (lf 14698111123) (lf 14698111123)) (node (lf 12013887643) (lf 134702523547656) (lf 12013887643) (lf 12013887643)) (node (lf 120410684874907) (lf 7674737324360576057356) (lf 120410684874907) (lf 120410684874907)) (lf 3293511)))) (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 6375612447) (lf 7822320301741961707564) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 1103496267310956556) (lf 1581121) (lf 1581121)) (node (lf 14967070879) (lf 6493992585651732906004) (lf 14967070879) (lf 14967070879))) (node (node (lf 110511187435657) (lf 98965107179572) (lf 110511187435657) (lf 110511187435657)) (node (lf 125905692565637) (lf 8412670159695316156468) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736546106405347334) (lf 1103486373450989606) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16175112393) (lf 104459510726688) (lf 16175112393) (lf 16175112393))) (node (node (lf 5436219409) (lf 8053932043) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693858444) (lf 8265096213702441074752) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449747535) (lf 6051198663690790535176) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 111062486286384) (lf 2023603) (lf 2023603))) (node (node (lf 84022336846697872777953286) (lf 7527082315773431414812) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 8486529211176512684116) (lf 1482805) (lf 1482805)) (node (lf 48384216547396) (lf 8781587002582412951560) (lf 48384216547396) (lf 48384216547396)) (lf 3195157))) (node (node (node (lf 1335431) (lf 864774700399067160) (lf 1335431) (lf 1335431)) (node (lf 35736342732825) (lf 981879284820557868) (lf 35736342732825) (lf 35736342732825)) (node (lf 13356277955) (lf 1103512760522489876) (lf 13356277955) (lf 13356277955)) (node (lf 17181712592) (lf 738672808166719510) (lf 17181712592) (lf 17181712592))) (node (node (lf 81000834017446539126980612) (lf 1008916274136809483) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8486322024707295297670) (lf 8486529193584326639668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 1103489672657010736) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 1071978764487606304) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 774702706844860440) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 8412634141893413404744) (lf 11745452199) (lf 11745452199)) (node (lf 62127843434569) (lf 7010456377123196321800) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577781943) (lf 122058139484248) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945346057) (lf 864776897476165660) (lf 48929945346057) (lf 48929945346057)) (node (lf 279253416822489110) (lf 1026940569861783642) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 135254830104774) (lf 666609716570521612) (lf 135254830104774) (lf 135254830104774)) (lf 3277089))) (node (node (node (lf 4630618117) (lf 1008892087498440732) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 8043600170231632674868) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 1103489671180615706) (lf 55530505183301) (lf 55530505183301)) (node (lf 6778798148) (lf 8781587010278994346006) (lf 6778798148) (lf 6778798148))) (node (node (lf 253969) (lf 1026937269984591883) (lf 253969) (lf 253969)) (node (lf 1450121) (lf 900819989085880374) (lf 1450121) (lf 1450121)) (node (lf 113813212455107) (lf 1103490773108179006) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407076245678) (lf 855785095410728998) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46732801155093) (lf 8265042148516679974936) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702701) (lf 8855446071655795523656) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556937) (lf 6272631650169745866760) (lf 123709085556937) (lf 123709085556937)) (node (lf 17248952545) (lf 936856480538820676) (lf 17248952545) (lf 17248952545))) (node (node (lf 50029859676187) (lf 981870488727535644) (lf 50029859676187) (lf 50029859676187)) (node (lf 101717107974297) (lf 1080989262948466788) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691900407449987481672) (lf 7305658327697637818380) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3244337))) (node (node (node (lf 73735) (lf 94567329103916) (lf 73735) (lf 73735)) (node (lf 10773348923200854310916) (lf 8043681235024925491252) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111478853765) (lf 134705073340448) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577847527) (lf 101166210138144) (lf 16577847527) (lf 16577847527))) (node (node (lf 1433735) (lf 123154362990688) (lf 1433735) (lf 1433735)) (node (lf 26941055082509) (lf 1008906380142968886) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 16443326552) (lf 130306155323595) (lf 130306155323595)) (node (lf 16174948529) (lf 999890383050309670) (lf 16174948529) (lf 16174948529))) (node (node (lf 117108525703317) (lf 1026904285038542872) (lf 117108525703317) (lf 117108525703317)) (node (lf 8855301943827497320592) (lf 1008918474770874444) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6107603027) (lf 999900281473581064) (lf 6107603027) (lf 6107603027)) (lf 3260681)) (node (node (lf 18143888236557) (lf 8264952087519248678956) (lf 18143888236557) (lf 18143888236557)) (node (lf 11946770586) (lf 134703731507208) (lf 11946770586) (lf 11946770586)) (node (lf 120410617757850) (lf 675621310113693716) (lf 120410617757850) (lf 120410617757850)) (lf 3244369)))) (node (node (node (node (lf 548875) (lf 105562176487435) (lf 548875) (lf 548875)) (node (lf 4228112407) (lf 8265060173910305767468) (lf 4228112407) (lf 4228112407)) (node (lf 35738289045536) (lf 134700106776596) (lf 35738289045536) (lf 35738289045536)) (node (lf 53332690018337) (lf 828753600833699860) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 106507) (lf 1035927978913873974) (lf 106507) (lf 106507)) (node (lf 56628540203047) (lf 954862085102796852) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503794375) (lf 1103496269055787046) (lf 15503794375) (lf 15503794375)) (node (lf 131956832239816) (lf 107758045659168) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 11879456905) (lf 131949449314315) (lf 11879456905) (lf 11879456905)) (node (lf 4228259887) (lf 8412697187890150195264) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 6051207670890045292552) (lf 14027448523) (lf 14027448523)) (node (lf 1108019663920054450) (lf 111063426596926) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10268893331) (lf 8412526031313100505116) (lf 10268893331) (lf 10268893331)) (node (lf 29140413874196) (lf 1035944469642133588) (lf 29140413874196) (lf 29140413874196)) (node (lf 117112149942421) (lf 5682263784414951669772) (lf 117112149942421) (lf 117112149942421)) (lf 3211543))) (node (node (node (lf 1597579) (lf 1008889888475185176) (lf 1597579) (lf 1597579)) (node (lf 53330676293649) (lf 8486529189186280128556) (lf 53330676293649) (lf 53330676293649)) (node (lf 13624729795) (lf 1103478675795738646) (lf 13624729795) (lf 13624729795)) (node (lf 6778806339) (lf 891813891356016662) (lf 6778806339) (lf 6778806339))) (node (node (lf 112710479126669) (lf 109960223342664) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416589991) (lf 1035926877456089140) (lf 12416589991) (lf 12416589991)) (node (lf 396360752573235268) (lf 134701986283568) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 7584211023) (lf 101166076330020) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 8486313005409049673752) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 8265096218100487585864) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192781) (lf 738665108095631368) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121139288) (lf 891817185730150462) (lf 8121139288) (lf 8121139288))) (node (node (lf 48930482233353) (lf 8412616103305648078876) (lf 48930482233353) (lf 48930482233353)) (node (lf 101717107957911) (lf 8486529217773582450784) (lf 101717107957911) (lf 101717107957911)) (node (lf 135254830006422) (lf 675616915825278988) (lf 135254830006422) (lf 135254830006422)) (lf 3162407))) (node (node (node (lf 9463472261) (lf 85771236081692) (lf 9463472261) (lf 9463472261)) (node (lf 12013854883) (lf 819754095341912116) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 1103512760925143066) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 125909316706469) (lf 891797393312579610) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647199) (lf 116556286296071) (lf 647199) (lf 647199)) (node (lf 58827026571307) (lf 918834387595395126) (lf 58827026571307) (lf 58827026571307)) (node (lf 8043708269824413548682) (lf 1103512763341062206) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584202800) (lf 936849888703545382) (lf 7584202800) (lf 7584202800))) (node (node (lf 83417800140907063963435012) (lf 8043735262827291246616) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174686383) (lf 8855473093253559795784) (lf 16174686383) (lf 16174686383)) (node (lf 123709085556881) (lf 828753600028393480) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162371) (lf 1071964470836396100) (lf 3162371) (lf 3162371))) (node (node (lf 10404368998033136959498) (lf 8486529180390187106332) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953526453) (lf 1103458883646619656) (lf 12953526453) (lf 12953526453)) (node (lf 1794139) (lf 792710506137124876) (lf 1794139) (lf 1794139)) (lf 3178821))) (node (node (node (lf 1122439) (lf 981883680853491723) (lf 1122439) (lf 1122439)) (node (lf 12148056227) (lf 900818888634728500) (lf 12148056227) (lf 12148056227)) (node (lf 125908377182341) (lf 134702523777060) (lf 125908377182341) (lf 125908377182341)) (node (lf 15503777959) (lf 93464394285088) (lf 15503777959) (lf 15503777959))) (node (node (lf 1695919) (lf 1080989263955099748) (lf 1695919) (lf 1695919)) (node (lf 26391299260428) (lf 1035927977907241014) (lf 26391299260428) (lf 26391299260428)) (node (lf 130306155323589) (lf 134705073340504) (lf 130306155323589) (lf 130306155323589)) (node (lf 974931) (lf 7674737340853250474026) (lf 974931) (lf 974931))) (node (node (lf 99516339626117) (lf 83570937643032) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557187603) (lf 1035940071595622476) (lf 3557187603) (lf 3557187603)) (node (lf 14698586323) (lf 855758701897170952) (lf 14698586323) (lf 14698586323)) (lf 3195149)) (node (node (lf 17594132414476) (lf 810742498980167724) (lf 17594132414476) (lf 17594132414476)) (node (lf 4362592311) (lf 1103512759717183496) (lf 4362592311) (lf 4362592311)) (node (lf 6510338139) (lf 828747003763834900) (lf 6510338139) (lf 6510338139)) (lf 3211609)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353386082315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819095707) (lf 918828890037256236) (lf 12819095707) (lf 12819095707)) (node (lf 141300197695665) (lf 134702523645972) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332622901280) (lf 101165002588180) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 1269899) (lf 1008911876090232839) (lf 1269899) (lf 1269899)) (node (lf 10847144912193109417990) (lf 981883681927544884) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8486430125394151096454) (lf 134702523826218) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181451306) (lf 108857557303328) (lf 7181451306) (lf 7181451306))) (node (node (lf 1204243) (lf 8264843990133075312664) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 1008911876761583680) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 7305586267904576503816) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 1071964475802632260) (lf 2023543) (lf 2023543))) (node (node (lf 12282224791) (lf 7822239228152575868956) (lf 12282224791) (lf 12282224791)) (node (lf 101716973625493) (lf 116556286476372) (lf 101716973625493) (lf 101716973625493)) (node (lf 134154714382484) (lf 6272559594774731063308) (lf 134154714382484) (lf 134154714382484)) (lf 3326231))) (node (node (node (lf 7158066364012550996100) (lf 83572212711448) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 87046201075363972919820304) (lf 1035922480349102124) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235375299) (lf 134700241453078) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 1071957876451164182) (lf 15504023779) (lf 15504023779))) (node (node (lf 112711552835717) (lf 1026932871938015243) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416589989) (lf 98964100431924) (lf 12416589989) (lf 12416589989)) (node (lf 14027399367) (lf 134703329247300) (lf 14027399367) (lf 14027399367)) (node (lf 7449960495) (lf 891802892078989348) (lf 7449960495) (lf 7449960495))) (node (node (lf 1220629) (lf 819738703118647320) (lf 1220629) (lf 1220629)) (node (lf 35737416622125) (lf 8855392028460266979400) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553901283135817486237712) (lf 882780298318970888) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007277) (lf 8781587032269226901566) (lf 2007277) (lf 2007277))) (node (node (lf 101715094462601) (lf 918820093944234012) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107859607) (lf 1035951066711900256) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332377) (lf 7674539165976971395084) (lf 53332287332377) (lf 53332287332377)) (lf 3309863))) (node (node (node (lf 10000375941) (lf 954857688062918700) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 7822284277342989189172) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111478853827) (lf 134701985955872) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 7305793443383040573466) (lf 1892455) (lf 1892455))) (node (node (lf 1187975) (lf 119854821228551) (lf 1187975) (lf 1187975)) (node (lf 11745468587) (lf 8486457137089800208438) (lf 11745468587) (lf 11745468587)) (node (lf 981897982089117834) (lf 134703328460868) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194349) (lf 855775194571587622) (lf 16175194349) (lf 16175194349))) (node (node (lf 86321931657363) (lf 954846691000483864) (lf 86321931657363) (lf 86321931657363)) (node (lf 16174686381) (lf 1080973869785677896) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353681) (lf 7305703361494888349704) (lf 132506252353681) (lf 132506252353681)) (node (lf 3252619) (lf 130855440597080) (lf 3252619) (lf 3252619))) (node (node (lf 120407060603027) (lf 1035913683316555804) (lf 120407060603027) (lf 120407060603027)) (node (lf 864792845495992472) (lf 134699301470216) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6107578394) (lf 855760900920426508) (lf 6107578394) (lf 6107578394)) (lf 3162439))) (node (node (node (lf 1122313) (lf 1026919677798285319) (lf 1122313) (lf 1122313)) (node (lf 125906229436579) (lf 8043699249423435006004) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670170696942895236) (lf 134703731736612) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805189808295) (lf 107764488110112) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2214731789) (lf 125353654681700) (lf 2214731789) (lf 2214731789)) (node (lf 130303739125901) (lf 8265042170506912530496) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027697860) (lf 630578716770140168) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 679987) (lf 1071957878195994672) (lf 679987) (lf 679987))) (node (node (lf 6641530511650192507012) (lf 7822194192156302082076) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482931) (lf 8412697198885266473044) (lf 1482931) (lf 1482931)) (node (lf 1728707) (lf 7674728314962298044424) (lf 1728707) (lf 1728707)) (lf 3326221)) (node (node (lf 10537353364) (lf 8412535047308448284716) (lf 10537353364) (lf 10537353364)) (node (lf 4228309023) (lf 1103472078054785036) (lf 4228309023) (lf 4228309023)) (node (lf 6376087583) (lf 792714901499150356) (lf 6376087583) (lf 6376087583)) (lf 3162463))))) (node (node (node (node (node (lf 90117) (lf 3342687) (lf 90117) (lf 90117)) (node (lf 2214846491) (lf 8412580083304722071596) (lf 2214846491) (lf 2214846491)) (node (lf 12819292335) (lf 1103489670241091596) (lf 12819292335) (lf 12819292335)) (node (lf 15101321423) (lf 81369766297620) (lf 15101321423) (lf 15101321423))) (node (node (lf 9740205143287027277830) (lf 98963160465419) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15369412773) (lf 918833288083767348) (lf 15369412773) (lf 15369412773)) (node (lf 12027628456416746422278) (lf 1103475378334548006) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16175128777) (lf 130854232637472) (lf 16175128777) (lf 16175128777))) (node (node (lf 5435957257) (lf 131948912394251) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907620) (lf 918839884214009920) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1695823) (lf 5534689829625983565832) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 7674737344151785357360) (lf 2007219) (lf 2007219))) (node (node (lf 7822230220957885309060) (lf 774704905868115996) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282388627) (lf 1008922871877861460) (lf 12282388627) (lf 12282388627)) (node (lf 48933972369429) (lf 111059801931784) (lf 48933972369429) (lf 48933972369429)) (lf 3293455))) (node (node (node (lf 1597573) (lf 774702707851493400) (lf 1597573) (lf 1597573)) (node (lf 999903581552459926) (lf 954857687056285740) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441873584) (lf 1103496267847827476) (lf 140750441873584) (lf 140750441873584)) (node (lf 15101313232) (lf 891795194289324054) (lf 15101313232) (lf 15101313232))) (node (node (lf 42334217805837) (lf 981894678989979720) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282355879) (lf 1008905279691817012) (lf 12282355879) (lf 12282355879)) (node (lf 48933703852103) (lf 1103512761998884906) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676909) (lf 1071971067906097184) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 7379472332187444281368) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 1035933475465379904) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 693629111553441800) (lf 16040845519) (lf 16040845519)) (node (lf 974903) (lf 114362766786640) (lf 974903) (lf 974903))) (node (node (lf 48929945346069) (lf 819740902141902876) (lf 48929945346069) (lf 48929945346069)) (node (lf 1499191) (lf 1008926171352268890) (lf 1499191) (lf 1499191)) (node (lf 14966907031) (lf 7305577262904345001996) (lf 14966907031) (lf 14966907031)) (lf 3178785))) (node (node (node (lf 4630585349) (lf 954848891969896476) (lf 4630585349) (lf 4630585349)) (node (lf 2885984291) (lf 7379517383576880857140) (lf 2885984291) (lf 2885984291)) (node (lf 55530505150531) (lf 1103473178505953306) (lf 55530505150531) (lf 55530505150531)) (node (lf 1035953273856082082) (lf 891795195497594902) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 7527046286980976582794) (lf 981901273039798283) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1351817) (lf 7822320307239519846454) (lf 1351817) (lf 1351817)) (node (lf 13490495625) (lf 134705074077790) (lf 13490495625) (lf 13490495625)) (node (lf 1080995317645164718) (lf 828755801064947750) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 29139004497941) (lf 864774699392434200) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215908654132681342992) (lf 8412724213885960978504) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132505178595533) (lf 999873890375434248) (lf 132505178595533) (lf 132505178595533)) (node (lf 7919747134) (lf 891820484265033796) (lf 7919747134) (lf 7919747134))) (node (node (lf 101165338640520) (lf 8412697168098940895260) (lf 101165338640520) (lf 101165338640520)) (node (lf 9076653868811560468630) (lf 1080987063925211232) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287234073) (lf 999876089398689804) (lf 53332287234073) (lf 53332287234073)) (lf 3309867))) (node (node (node (lf 13221798021) (lf 94565113888779) (lf 13221798021) (lf 13221798021)) (node (lf 55528894275589) (lf 864790092555223092) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907840344261) (lf 16443326496) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911075) (lf 936833390794637338) (lf 16040911075) (lf 16040911075))) (node (node (lf 1433739) (lf 123152416636939) (lf 1433739) (lf 1433739)) (node (lf 26941055131685) (lf 8412724203990356328502) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167939596) (lf 134703462678598) (lf 5167939596) (lf 5167939596)) (node (lf 16175177937) (lf 8191246172719034187814) (lf 16175177937) (lf 16175177937))) (node (node (lf 117110136283283) (lf 8486511163792654336024) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174817457) (lf 981896877006602316) (lf 16174817457) (lf 16174817457)) (node (lf 8855446076609906933904) (lf 111063023550472) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3178761)) (node (node (lf 8043492070650799079562) (lf 7084360466799689891884) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12752142506) (lf 1103486371437723656) (lf 12752142506) (lf 12752142506)) (node (lf 122060489244874) (lf 891789697939456012) (lf 122060489244874) (lf 122060489244874)) (lf 3342663)))) (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 2080595991) (lf 8265042159511796252716) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 134699570364428) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008928926708908190) (lf 7305649324896429572116) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 13490069641) (lf 98965375615028) (lf 13490069641) (lf 13490069641)) (node (lf 125906229436549) (lf 8486457135990288580660) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736546106338197510) (lf 1103489671985922086) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1974501) (lf 999903577189629984) (lf 1974501) (lf 1974501))) (node (node (lf 9731940489) (lf 9329115242) (lf 9731940489) (lf 9731940489)) (node (lf 1433647) (lf 8412670166292385923136) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 828743704423596040) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 936845485422542896) (lf 1859795) (lf 1859795))) (node (node (lf 10256524826167014998022) (lf 7822230220953321111580) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 29140480991253) (lf 1026937270387376212) (lf 29140480991253) (lf 29140480991253)) (node (lf 48384216547348) (lf 1071931485487562760) (lf 48384216547348) (lf 48384216547348)) (lf 3227925))) (node (node (node (lf 1597575) (lf 900803497418096664) (lf 1597575) (lf 1597575)) (node (lf 53328528777241) (lf 8412724198492798189612) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 134700240994326) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 828753600967917590) (lf 1859683) (lf 1859683))) (node (node (lf 81000834017453136398098442) (lf 1026930675263766600) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12416508069) (lf 1026919678201331764) (lf 12416508069) (lf 12416508069)) (node (lf 44535120437257) (lf 1103490772168654896) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856929895) (lf 828753601907441700) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161191059) (lf 7379508360984463310872) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 918844282260521032) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192783) (lf 7305604282303086018568) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023607) (lf 130854232637528) (lf 2023607) (lf 2023607))) (node (node (lf 18143619751945) (lf 864776898415689756) (lf 18143619751945) (lf 18143619751945)) (node (lf 531458844581576742) (lf 1035947769116541018) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 122059885166742) (lf 8191020978444014092300) (lf 122059885166742) (lf 122059885166742)) (lf 3326241))) (node (node (node (lf 2483200005) (lf 1026906486007955484) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 8264961099116549947444) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 1103490770692259866) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778798116) (lf 999881586957287446) (lf 6778798116) (lf 6778798116))) (node (node (lf 647185) (lf 116557293109332) (lf 647185) (lf 647185)) (node (lf 1515657) (lf 8265060179407863906358) (lf 1515657) (lf 1515657)) (node (lf 120410416455883) (lf 134703731949630) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 882806693175001126) (lf 1974385) (lf 1974385))) (node (node (lf 29139004465157) (lf 900803495471939608) (lf 29139004465157) (lf 29139004465157)) (node (lf 106114751783085) (lf 1008916275747618888) (lf 106114751783085) (lf 106114751783085)) (node (lf 132505178579145) (lf 7010501413119470108680) (lf 132505178579145) (lf 132505178579145)) (node (lf 17248952513) (lf 8191291225207982391364) (lf 17248952513) (lf 17248952513))) (node (node (lf 10404098780955983101962) (lf 8412724189696705167388) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953526455) (lf 126451891126374) (lf 12953526455) (lf 12953526455)) (node (lf 12691792317210304249880) (lf 765688908372852748) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3309873))) (node (node (node (lf 188423) (lf 864790093561856052) (lf 188423) (lf 188423)) (node (lf 10773348927598900822020) (lf 8265042163909842763828) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377247941) (lf 134706147213344) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911047) (lf 891803990382395424) (lf 16040911047) (lf 16040911047))) (node (node (lf 1695879) (lf 123153356161035) (lf 1695879) (lf 1695879)) (node (lf 26391299309604) (lf 8486529194683838267446) (lf 26391299309604) (lf 26391299309604)) (node (lf 114912724082829) (lf 134706147967086) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303419117745) (lf 7305703380186586021930) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 99516071190661) (lf 8855464059666025971736) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 8486529206778466173004) (lf 1466419) (lf 1466419)) (node (lf 5704933443) (lf 1071957875511640072) (lf 5704933443) (lf 5704933443)) (lf 3293449)) (node (node (lf 15944730714125) (lf 8412526040109193527340) (lf 15944730714125) (lf 15944730714125)) (node (lf 104465551409306) (lf 1103496267042521096) (lf 104465551409306) (lf 104465551409306)) (node (lf 999919527894007962) (lf 6051207677487115059220) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260753)))) (node (node (node (node (lf 286739) (lf 109960223064075) (lf 286739) (lf 286739)) (node (lf 6375596055) (lf 8412634126500250615852) (lf 6375596055) (lf 6375596055)) (node (lf 4362469408) (lf 1103472078591655956) (lf 4362469408) (lf 4362469408)) (node (lf 53332689952801) (lf 909820593149657108) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 221195) (lf 100064618807350) (lf 221195) (lf 221195)) (node (lf 10846928735012479320070) (lf 8265123228703135580212) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893165251) (lf 134701315194918) (lf 13893165251) (lf 13893165251)) (node (lf 7382851682) (lf 999906875724562464) (lf 7382851682) (lf 7382851682))) (node (node (lf 14026940553) (lf 131950724448368) (lf 14026940553) (lf 14026940553)) (node (lf 7449485359) (lf 981890278997311552) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 6493929528659879837704) (lf 14027448519) (lf 14027448519)) (node (lf 2007269) (lf 111063829250116) (lf 2007269) (lf 2007269))) (node (node (lf 10671562903) (lf 8486313007608072929308) (lf 10671562903) (lf 10671562903)) (node (lf 3557064724) (lf 8855473099850629562452) (lf 3557064724) (lf 3557064724)) (node (lf 134154714497220) (lf 666609712812425228) (lf 134154714497220) (lf 134154714497220)) (lf 3227927))) (node (node (node (lf 1335443) (lf 1026904286984699928) (lf 1335443) (lf 1335443)) (node (lf 87045020344130017658339344) (lf 1026915280154820652) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161600707) (lf 134702523662358) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 111063023665174) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552868493) (lf 1080973870792310856) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450151) (lf 8855473082258443518004) (lf 1450151) (lf 1450151)) (node (lf 114912455614661) (lf 1103503966308384816) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584210991) (lf 855774095059959844) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013756563) (lf 810731502924365848) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 8412670170690432434248) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192777) (lf 747672307484590088) (lf 62128917192777) (lf 62128917192777)) (node (lf 991320) (lf 8191246185913173721150) (lf 991320) (lf 991320))) (node (node (lf 396334361072549908) (lf 900805695434719260) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 105015777091751) (lf 1026943867457142880) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568218308758) (lf 828747003226963980) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3211559))) (node (node (node (lf 10000343173) (lf 810742494416699399) (lf 10000343173) (lf 10000343173)) (node (lf 15235080355) (lf 819754096281436212) (lf 15235080355) (lf 15235080355)) (node (lf 97926681115941660810297348) (lf 134701180551200) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 936833390257373210) (lf 15906676933) (lf 15906676933))) (node (node (lf 647215) (lf 116557293224020) (lf 647215) (lf 647215)) (node (lf 58826892337187) (lf 8043735279319965663286) (lf 58826892337187) (lf 58826892337187)) (node (lf 927853687049044106) (lf 1103490773510832196) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129789599792) (lf 101166210547750) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 83418980732527781374738436) (lf 8265096191712208519192) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132504104607919) (lf 1035937873511891016) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178579089) (lf 7305658325498614562824) (lf 132505178579089) (lf 132505178579089)) (node (lf 3187075) (lf 111063962681414) (lf 3187075) (lf 3187075))) (node (node (lf 10671595675) (lf 1026906484061798428) (lf 10671595675) (lf 10671595675)) (node (lf 106115288703129) (lf 1103463281693196296) (lf 106115288703129) (lf 106115288703129)) (node (lf 6308978770) (lf 891813890684928012) (lf 6308978770) (lf 6308978770)) (lf 3195205))) (node (node (node (lf 1237127) (lf 1008905281637974068) (lf 1237127) (lf 1237127)) (node (lf 15369281699) (lf 8855337974269622157364) (lf 15369281699) (lf 15369281699)) (node (lf 8412670172896167502018) (lf 1103486373316771876) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 127008828350631) (lf 101166881308704) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7600842271574581133446) (lf 1080989262411497483) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390292645) (lf 100063612059702) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 134706147213400) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 891806190613872682) (lf 974899) (lf 974899))) (node (node (lf 117108525670533) (lf 1080947481506611224) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691405347) (lf 1035940072535146572) (lf 3691405347) (lf 3691405347)) (node (lf 14295916739) (lf 8191210127429340741640) (lf 14295916739) (lf 14295916739)) (lf 3244301)) (node (node (lf 15944663597068) (lf 7379517379178834346028) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362592303) (lf 1103463281961631756) (lf 4362592303) (lf 4362592303)) (node (lf 6510338127) (lf 7305604288900155785236) (lf 6510338127) (lf 6510338127)) (lf 3227993)))) (node (node (node (node (lf 1106053) (lf 9060565003) (lf 1106053) (lf 1106053)) (node (lf 14966579355) (lf 8265096202707324796972) (lf 14966579355) (lf 14966579355)) (node (lf 106115624272048) (lf 1103486372243030036) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332622835744) (lf 8191237155624174780436) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 1400971) (lf 1035933476472012864) (lf 1400971) (lf 1400971)) (node (lf 88859811120685952352403462) (lf 8855419039062914973748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 1103486373719425066) (lf 1646665) (lf 1646665)) (node (lf 16175177957) (lf 999907975236206624) (lf 16175177957) (lf 16175177957))) (node (node (lf 1543675923) (lf 8412417942723020161048) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 1008911877701107776) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 7674521149379438624776) (lf 14966972619) (lf 14966972619)) (node (lf 991351) (lf 936857586492899398) (lf 991351) (lf 991351))) (node (node (lf 6715326495144419672198) (lf 8043600157037493141532) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098979476296319140) (lf 1080980466855444564) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967005383) (lf 6493920523659648335884) (lf 14967005383) (lf 14967005383)) (lf 3162395))) (node (node (node (lf 1089541) (lf 1080947482513244184) (lf 1089541) (lf 1089541)) (node (lf 87046201075363972919787536) (lf 1080958476085968940) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8338874188302428700867) (lf 1103503964563554326) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789635) (lf 7305793441184017317910) (lf 15369789635) (lf 15369789635))) (node (node (lf 112711552966797) (lf 112157300195339) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879620745) (lf 1080962874669400116) (lf 11879620745) (lf 11879620745)) (node (lf 114912455614601) (lf 134703463465030) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927759) (lf 111061680980004) (lf 7449927759) (lf 7449927759))) (node (node (lf 29138736029715) (lf 7822284261949826400280) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446959) (lf 954873080219074632) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901350691461298487312) (lf 891787497707929608) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17181868268) (lf 999903577189843006) (lf 17181868268) (lf 17181868268))) (node (node (lf 828746454143238280) (lf 8412670146501176623132) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015642841239) (lf 8855473106447699329120) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426865737) (lf 101164465258508) (lf 66526426865737) (lf 66526426865737)) (lf 3326247))) (node (node (node (lf 11074117765) (lf 1008900883591462956) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 8265006135112823734324) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 16443179040) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808365607) (lf 909835986715328538) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1302673) (lf 119855828107354) (lf 1302673) (lf 1302673)) (node (lf 11611234467) (lf 954863183674900534) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 1103503967650562116) (lf 1679437) (lf 1679437)) (node (lf 17248952559) (lf 7305793449980110340134) (lf 17248952559) (lf 17248952559))) (node (node (lf 99516071190675) (lf 8855392002071987912728) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751766673) (lf 8043735291414593568844) (lf 106114751766673) (lf 106114751766673)) (node (lf 8855446076609906966728) (lf 7674638242969750470664) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3260675) (lf 999913472794493008) (lf 3260675) (lf 3260675))) (node (node (lf 14698127515) (lf 1035913684256079900) (lf 14698127515) (lf 14698127515)) (node (lf 12819259563) (lf 1103472077786349576) (lf 12819259563) (lf 12819259563)) (node (lf 122610245066955) (lf 7305793435686459179020) (lf 122610245066955) (lf 122610245066955)) (lf 3211591))) (node (node (node (lf 9739988966106397196292) (lf 1026919680147488820) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148121765) (lf 8265060178308352278580) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172895966150788) (lf 1103496268921569316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 108863999754272) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473613) (lf 126451891093511) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 8412616123096857378880) (lf 97318390243469) (lf 97318390243469)) (node (lf 936861435992506508) (lf 828739306377019400) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 64877763379250) (lf 7305766433879904206896) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 7822122132367603810436) (lf 8264916049926136627228) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170915) (lf 981901274113589332) (lf 12148170915) (lf 12148170915)) (node (lf 1728659) (lf 882780299661443080) (lf 1728659) (lf 1728659)) (lf 3162383)) (node (node (lf 10537353356) (lf 8486322023603420708908) (lf 10537353356) (lf 10537353356)) (node (lf 11732417495893667069982) (lf 1103473177566429196) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12913153249393756454942) (lf 101165002129428) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211615))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 2214846487) (lf 864785693569187884) (lf 2214846487) (lf 2214846487)) (node (lf 12819292319) (lf 1103490769752735756) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 999880487445200916) (lf 15101321375) (lf 15101321375))) (node (node (lf 10268778629) (lf 1080962875676033076) (lf 10268778629) (lf 10268778629)) (node (lf 15369281669) (lf 8043735278220454035508) (lf 15369281669) (lf 15369281669)) (node (lf 98531217785703672605851654) (lf 1103478676869480486) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974503) (lf 891817184522125344) (lf 1974503) (lf 1974503))) (node (node (lf 3288604689) (lf 8053932039) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693907596) (lf 918839885153534016) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465223) (lf 5682263782215928414216) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 891809489148756016) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 6715425576528734748700) (lf 1237015) (lf 1237015)) (node (lf 1466531) (lf 8855446078252865290324) (lf 1466531) (lf 1466531)) (node (lf 46734814781461) (lf 999910177078231048) (lf 46734814781461) (lf 46734814781461)) (lf 3326223))) (node (node (node (lf 1138823) (lf 810731504870522904) (lf 1138823) (lf 1138823)) (node (lf 35736342749213) (lf 8265123224305089069100) (lf 35736342749213) (lf 35736342749213)) (node (lf 1597507) (lf 134700107235348) (lf 1597507) (lf 1597507)) (node (lf 17181712606) (lf 82469277925398) (lf 17181712606) (lf 17181712606))) (node (node (lf 80999653353768227677749252) (lf 1008916274136809479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503646887) (lf 8855446060660679245876) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453641) (lf 134702523875376) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906480301) (lf 122052099637280) (lf 15906480301) (lf 15906480301))) (node (node (lf 10134659219) (lf 7822194189957278826520) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 105561170198592) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 6051225685288554807304) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 13557497944) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619768329) (lf 8043645193033766928412) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307581975) (lf 1026940568922259546) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577716375) (lf 909808497984700428) (lf 16577716375) (lf 16577716375)) (lf 3211553))) (node (node (node (lf 1409392645) (lf 954848888546885643) (lf 1409392645) (lf 1409392645)) (node (lf 3422855203) (lf 7527091336166825705524) (lf 3422855203) (lf 3422855203)) (node (lf 55531042021443) (lf 1103478676064174106) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 8191246163922941165590) (lf 1876069) (lf 1876069))) (node (node (lf 7527046286980775231620) (lf 1008922873824018516) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416589961) (lf 8265042165009354391606) (lf 12416589961) (lf 12416589961)) (node (lf 14027399305) (lf 134706147819630) (lf 14027399305) (lf 14027399305)) (node (lf 131957436039342) (lf 828759099599880230) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 46731190542357) (lf 7822320290746845429784) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124826914795126800) (lf 8486511190180933402696) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085573321) (lf 1071931485487104008) (lf 123709085573321) (lf 123709085573321)) (node (lf 7919616062) (lf 8191246189211708604484) (lf 7919616062) (lf 7919616062))) (node (node (lf 101165338624136) (lf 981870487788011548) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115288719541) (lf 1035953266674679908) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526963769369) (lf 738667310608580620) (lf 66526963769369) (lf 66526963769369)) (lf 3178801))) (node (node (node (lf 7231862348606289805445) (lf 94566053412871) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773132750418740527108) (lf 7527172400960118521908) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112713432342661) (lf 134704133701664) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007367) (lf 891802890870751264) (lf 15504007367) (lf 15504007367))) (node (node (lf 1695883) (lf 1080987064931844192) (lf 1695883) (lf 1695883)) (node (lf 26941055131661) (lf 8486511180285328752694) (lf 26941055131661) (lf 26941055131661)) (node (lf 43985633050636) (lf 1103503967784779846) (lf 43985633050636) (lf 43985633050636)) (node (lf 132507057660081) (lf 936839987864404006) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 86321931657349) (lf 1008889886529028120) (lf 86321931657349) (lf 86321931657349)) (node (lf 16174686353) (lf 8412724216084984234060) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609772716176) (lf 936849886690279432) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3211529)) (node (node (lf 1286173) (lf 7527082324569524437036) (lf 1286173) (lf 1286173)) (node (lf 12752142490) (lf 1103489669972656136) (lf 12752142490) (lf 12752142490)) (node (lf 122060489244826) (lf 111060070367244) (lf 122060489244826) (lf 122060489244826)) (lf 3178833)))) (node (node (node (node (lf 155659) (lf 83571943604235) (lf 155659) (lf 155659)) (node (lf 4228112411) (lf 8412616112101741101100) (lf 4228112411) (lf 4228112411)) (node (lf 4362584112) (lf 1103503963892465676) (lf 4362584112) (lf 4362584112)) (node (lf 1843297) (lf 909817294614724628) (lf 1843297) (lf 1843297))) (node (node (lf 13490135177) (lf 864791193073483830) (lf 13490135177) (lf 13490135177)) (node (lf 8412526040113556504708) (lf 954862084163272756) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512067) (lf 1103490771497566246) (lf 13490512067) (lf 13490512067)) (node (lf 1876169) (lf 891820483057057824) (lf 1876169) (lf 1876169))) (node (node (lf 11879456909) (lf 131949449314311) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 954868681233039424) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 666607517547266056) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 999895880608448560) (lf 1859763) (lf 1859763))) (node (node (lf 10256632915856673923078) (lf 8043591149838238384156) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3557179428) (lf 8855464092651374805076) (lf 3557179428) (lf 3557179428)) (node (lf 46734747664404) (lf 8781650052977196253192) (lf 46734747664404) (lf 46734747664404)) (lf 3326229))) (node (node (node (lf 1204363) (lf 918817895927611416) (lf 1204363) (lf 1204363)) (node (lf 53330676293661) (lf 1008900881645305900) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161584323) (lf 1103472078725873686) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 747680007421476886) (lf 6913040483) (lf 6913040483))) (node (node (lf 112709673787525) (lf 1026930675532202056) (lf 112709673787525) (lf 112709673787525)) (node (lf 11208532105) (lf 8855464075059188760628) (lf 11208532105) (lf 11208532105)) (node (lf 48933166948361) (lf 134703731834928) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211051) (lf 765702102512386084) (lf 7584211051) (lf 7584211051))) (node (node (lf 10403111059) (lf 7822230218754297856024) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 918844283200045128) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 7674539163777948139528) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121139288) (lf 7305793463174249873470) (lf 8121139288) (lf 8121139288))) (node (node (lf 48930482233365) (lf 7822320292945868685340) (lf 48930482233365) (lf 48930482233365)) (node (lf 531458844581576726) (lf 119854821359706) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 135254830104726) (lf 8781316788803793485836) (lf 135254830104726) (lf 135254830104726)) (lf 3195173))) (node (node (node (lf 4630683653) (lf 85770967531548) (lf 4630683653) (lf 4630683653)) (node (lf 15235063971) (lf 8412535051706494795828) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 134703731654682) (lf 55531042086981) (lf 55531042086981)) (node (lf 55531914428452) (lf 1071939182068957206) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 385035) (lf 116555346771979) (lf 385035) (lf 385035)) (node (lf 828759099600830600) (lf 8412634131997808754742) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 120410282221763) (lf 1103496270666399806) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856716849) (lf 891813892429758502) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46731190509573) (lf 900803496411463704) (lf 46731190509573) (lf 46731190509573)) (node (lf 132503030849709) (lf 1026930674257133640) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912724066449) (lf 7305649318299359805448) (lf 114912724066449) (lf 114912724066449)) (node (lf 17248821441) (lf 8781587035567761784900) (lf 17248821441) (lf 17248821441))) (node (node (lf 85232590831888008332066826) (lf 1008892085552283676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288719513) (lf 1080990362460094566) (lf 106115288719513) (lf 106115288719513)) (node (lf 12691900403601361141784) (lf 7305703363693911605260) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3309887))) (node (node (node (lf 319495) (lf 900818890580885556) (lf 319495) (lf 319495)) (node (lf 10773348927599370608644) (lf 8412616116499787612212) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 117111747289221) (lf 1103473179177041956) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 936839987327189024) (lf 16040911015) (lf 16040911015))) (node (node (lf 1433759) (lf 1035953267681312868) (lf 1433759) (lf 1433759)) (node (lf 26391299309580) (lf 1026920777712959542) (lf 26391299309580) (lf 26391299309580)) (node (lf 112713566560397) (lf 134704133767248) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445818464107209818288) (lf 792726998811541546) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 117108257235077) (lf 1026904285978066968) (lf 117108257235077) (lf 117108257235077)) (node (lf 3691421747) (lf 1026932872340865100) (lf 3691421747) (lf 3691421747)) (node (lf 5704933395) (lf 7305766411889671651336) (lf 5704933395) (lf 5704933395)) (lf 3326217)) (node (node (lf 18143888187405) (lf 8486313016404165951532) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 134699301928968) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 828744804740546580) (lf 1826911) (lf 1826911)) (lf 3342673)))) (node (node (node (node (lf 548883) (lf 112159246352395) (lf 548883) (lf 548883)) (node (lf 6375858207) (lf 8486421102795223040044) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389105) (lf 1103473178103300116) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332287299617) (lf 909823891684589588) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 352267) (lf 900825483422728199) (lf 352267) (lf 352267)) (node (lf 10847144907794593103878) (lf 8412697181293080428596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503777987) (lf 1103503965637296166) (lf 15503777987) (lf 15503777987)) (node (lf 60480320978986) (lf 111063962533920) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 14027202705) (lf 7379400274593406222360) (lf 14027202705) (lf 14027202705)) (node (lf 3154468903) (lf 981890279936835648) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 828744803935240200) (lf 14966989007) (lf 14966989007)) (node (lf 2007253) (lf 936856486981271620) (lf 2007253) (lf 2007253))) (node (node (lf 12282175639) (lf 810733701947621404) (lf 12282175639) (lf 12282175639)) (node (lf 101716973740181) (lf 1035944470581657684) (lf 101716973740181) (lf 101716973740181)) (node (lf 134154714497172) (lf 6051198665889813790732) (lf 134154714497172) (lf 134154714497172)) (lf 3277079))) (node (node (node (lf 1597587) (lf 1035911486239457304) (lf 1597587) (lf 1597587)) (node (lf 87046200935750735069642768) (lf 1026915281094344748) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15235342531) (lf 1103490770423824406) (lf 15235342531) (lf 15235342531)) (node (lf 7181459523) (lf 936849887629803542) (lf 7181459523) (lf 7181459523))) (node (node (lf 95118293049477) (lf 109960223457352) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515687) (lf 1035926878395613236) (lf 1515687) (lf 1515687)) (node (lf 13490512069) (lf 1103512762401538096) (lf 13490512069) (lf 13490512069)) (node (lf 7449960551) (lf 882795692824231972) (lf 7449960551) (lf 7449960551))) (node (node (lf 14161240211) (lf 810731503863889944) (lf 14161240211) (lf 14161240211)) (node (lf 8781505959783715651750) (lf 8486457146985404858440) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750363153) (lf 101164196823048) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105589) (lf 936853182003937342) (lf 2105589) (lf 2105589))) (node (node (lf 84122774184073) (lf 8412634117704157593628) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091735) (lf 8855464099248444571744) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332425) (lf 7231817308207136849932) (lf 53332287332425) (lf 53332287332425)) (lf 3227943))) (node (node (node (lf 11074084997) (lf 810742499986800684) (lf 11074084997) (lf 11074084997)) (node (lf 12013887651) (lf 7379562419573154644020) (lf 12013887651) (lf 12013887651)) (node (lf 97926681115943860034904068) (lf 134701314785312) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15369543845) (lf 999883785980084250) (lf 15369543845) (lf 15369543845))) (node (node (lf 81605370723245044590002182) (lf 116556286296075) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10994466657705893576714) (lf 8265096208204882935862) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 981897982156300426) (lf 134703731998788) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 62129789599792) (lf 999900283486847014) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 83418980840614172431630340) (lf 8412670144302153367576) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953460909) (lf 1080973869248757832) (lf 12953460909) (lf 12953460909)) (node (lf 132506252353737) (lf 7674593206973476683784) (lf 132506252353737) (lf 132506252353737)) (node (lf 3195139) (lf 936857580050448454) (lf 3195139) (lf 3195139))) (node (node (lf 120407194837147) (lf 8855464061865049227292) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416622745) (lf 1103464381204840456) (lf 12416622745) (lf 12416622745)) (node (lf 51683154083866) (lf 936849886958714892) (lf 51683154083866) (lf 51683154083866)) (lf 3227973))) (node (node (node (lf 1368199) (lf 1008905279020367883) (lf 1368199) (lf 1368199)) (node (lf 99517413499043) (lf 900818889574252596) (lf 99517413499043) (lf 99517413499043)) (node (lf 7822338331541218279556) (lf 1103489671851704356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726941351) (lf 891809487940616224) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187857) (lf 125353386246244) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 1080963974181027894) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 5460866824533992112136) (lf 130306155323533) (lf 130306155323533)) (node (lf 811091) (lf 936842186887659562) (lf 811091) (lf 811091))) (node (node (lf 117110136348821) (lf 6641602571436743295004) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691405331) (lf 112158239965260) (lf 3691405331) (lf 3691405331)) (node (lf 14295916691) (lf 7305793433487435923464) (lf 14295916691) (lf 14295916691)) (lf 3260685)) (node (node (lf 17594132365324) (lf 7527091331768779194412) (lf 17594132365324) (lf 17594132365324)) (node (lf 4362592287) (lf 1103466580496564236) (lf 4362592287) (lf 4362592287)) (node (lf 6510338079) (lf 7674539170375017906196) (lf 6510338079) (lf 6510338079)) (lf 3277145)))) (node (node (node (node (lf 1138821) (lf 131950455947275) (lf 1138821) (lf 1138821)) (node (lf 12819095703) (lf 8412670155297269645356) (lf 12819095703) (lf 12819095703)) (node (lf 1153027620231119024) (lf 1103489670777962516) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332220182560) (lf 8191291198819703324692) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 1663115) (lf 1080969472745799744) (lf 1663115) (lf 1663115)) (node (lf 11745419427) (lf 981883682867068980) (lf 11745419427) (lf 11745419427)) (node (lf 44535120453701) (lf 1103496269324222506) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177933) (lf 13556711456) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812111379) (lf 8486204919017992585240) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 1026926275271098432) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 675614716802023432) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 108863999901766) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 8264961085922410414108) (lf 1253401) (lf 1253401)) (node (lf 1098979476296319124) (lf 8412724223781565628506) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14967005335) (lf 828743704692031500) (lf 14967005335) (lf 14967005335)) (lf 3195163))) (node (node (node (lf 872488965) (lf 83571944390680) (lf 872488965) (lf 872488965)) (node (lf 87046201075363972785569808) (lf 94566053920812) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1613893) (lf 1103512760656707606) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 882787996242837526) (lf 15369789603) (lf 15369789603))) (node (node (lf 6346382602072256233604) (lf 1080976068271767563) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450149) (lf 8412580088802280210486) (lf 1450149) (lf 1450149)) (node (lf 13490512009) (lf 16443326648) (lf 13490512009) (lf 13490512009)) (node (lf 7449927727) (lf 936838888352776228) (lf 7449927727) (lf 7449927727))) (node (node (lf 29139004465171) (lf 8412580072309605793816) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416605713) (lf 8265123239698251857992) (lf 35737416605713) (lf 35737416605713)) (node (lf 101553901350691461298454544) (lf 111059801473032) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986864223) (lf 1071961172301512766) (lf 7986864223) (lf 7986864223))) (node (node (lf 84122707067016) (lf 954848890023739420) (lf 84122707067016) (lf 84122707067016)) (node (lf 9076653869361651925158) (lf 1035951067651424352) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972287513) (lf 891789696731185164) (lf 48933972287513) (lf 48933972287513)) (lf 3162411))) (node (node (node (lf 13221601413) (lf 1008900883859898412) (lf 13221601413) (lf 13221601413)) (node (lf 29140078338083) (lf 8412580087702768582708) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840311491) (lf 134702925594656) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029808136231) (lf 7674737332057157451802) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433745) (lf 119856096542810) (lf 1433745) (lf 1433745)) (node (lf 11745452195) (lf 954863184614424630) (lf 11745452195) (lf 11745452195)) (node (lf 44535388872717) (lf 1103512763743715396) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194321) (lf 909835987520634918) (lf 16175194321) (lf 16175194321))) (node (node (lf 117108257235091) (lf 954846691940007960) (lf 117108257235091) (lf 117108257235091)) (node (lf 132504104607917) (lf 954875278302806092) (lf 132504104607917) (lf 132504104607917)) (node (lf 8265082710607389065360) (lf 792708307113869320) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293443) (lf 1071971067906162768) (lf 3293443) (lf 3293443))) (node (node (lf 10671579283) (lf 85769960898588) (lf 10671579283) (lf 10671579283)) (node (lf 12819259547) (lf 1103473177297993736) (lf 12819259547) (lf 12819259547)) (node (lf 122610245066907) (lf 882782498684698636) (lf 122610245066907) (lf 122610245066907)) (lf 3227975))) (node (node (node (lf 79791760533807327459983364) (lf 1026919677798285323) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611185285) (lf 8412634130898297126964) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172896167501956) (lf 134701180977188) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16175128805) (lf 13557497888) (lf 16175128805) (lf 16175128805))) (node (node (lf 5435957261) (lf 126452897874022) (lf 5435957261) (lf 5435957261)) (node (lf 130304007577741) (lf 900825485704495168) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027697804) (lf 7305541231908302716936) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023669) (lf 855780692129726512) (lf 2023669) (lf 2023669))) (node (node (lf 7822230220957885309074) (lf 8412490002516081475612) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148170899) (lf 981901275053113428) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 909835985507368968) (lf 14698569923) (lf 14698569923)) (lf 3211535)) (node (node (lf 86321998758028) (lf 819749697295401004) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953575607) (lf 1103478675124649996) (lf 12953575607) (lf 12953575607)) (node (lf 15101321435) (lf 882786895388737556) (lf 15101321435) (lf 15101321435)) (lf 3244383))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (node (lf 4228128799) (lf 864785694508711980) (lf 4228128799) (lf 4228128799)) (node (lf 864796144030826654) (lf 134703731539980) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967070927) (lf 6125057704176870785044) (lf 14967070927) (lf 14967070927))) (node (node (lf 10268844169) (lf 1080962874132037643) (lf 10268844169) (lf 10268844169)) (node (lf 99517413499013) (lf 8265096207105371308084) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 134702523793446) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892553) (lf 936853181466918944) (lf 1892553) (lf 1892553))) (node (node (lf 5436088337) (lf 9060679786) (lf 5436088337) (lf 5436088337)) (node (lf 1062944631225090188) (lf 8043735284817523802176) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6376005711) (lf 666607513789169672) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 8191246178216592326704) (lf 2023635) (lf 2023635))) (node (node (lf 30238650327059) (lf 7379508363183486566428) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466515) (lf 1008922872817385556) (lf 1466515) (lf 1466515)) (node (lf 48933972254741) (lf 936823495189987336) (lf 48933972254741) (lf 48933972254741)) (lf 3178773))) (node (node (node (lf 1204359) (lf 864774695634010119) (lf 1204359) (lf 1204359)) (node (lf 53330676293663) (lf 981879283881033772) (lf 53330676293663) (lf 53330676293663)) (node (lf 4765294659) (lf 1103503964429336596) (lf 4765294659) (lf 4765294659)) (node (lf 140752589668560) (lf 1071939182068498454) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 81000833945388945089052676) (lf 1008916276754251848) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127005875298467) (lf 1008905280631341108) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964745) (lf 1103486374122078256) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080994217999302828) (lf 130849266401312) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10403094675) (lf 8264916047727113371672) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 1080969471739166784) (lf 16040468655) (lf 16040468655)) (node (lf 53331750412361) (lf 6125012661583527231496) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023655) (lf 114361558040656) (lf 2023655) (lf 2023655))) (node (node (lf 48930482233367) (lf 8412580074508629049372) (lf 48930482233367) (lf 48930482233367)) (node (lf 65425170161703) (lf 8855464095949909688410) (lf 65425170161703) (lf 65425170161703)) (node (lf 16577519767) (lf 7674512144379207122956) (lf 16577519767) (lf 16577519767)) (lf 3244321))) (node (node (node (lf 2483134469) (lf 981870486713761803) (lf 2483134469) (lf 2483134469)) (node (lf 2886000675) (lf 7822239241346715402292) (lf 2886000675) (lf 2886000675)) (node (lf 46734412161093) (lf 134702523695130) (lf 46734412161093) (lf 46734412161093)) (node (lf 55531981545509) (lf 936831191771381782) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 139275) (lf 1026937272333533268) (lf 139275) (lf 139275)) (node (lf 1515697) (lf 900819988146356278) (lf 1515697) (lf 1515697)) (node (lf 936859236700815496) (lf 1103489673596534846) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1080995317645164718) (lf 792724799788285990) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 29138736029701) (lf 8043681219631762702360) (lf 29138736029701) (lf 29138736029701)) (node (lf 11216124835161333678096) (lf 1008916274808094792) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132506252353743) (lf 6125057697579801018376) (lf 132506252353743) (lf 132506252353743)) (node (lf 7382745150) (lf 111063828463684) (lf 7382745150) (lf 7382745150))) (node (node (lf 1269787) (lf 8855419025868775440412) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 125352379498596) (lf 12416639157) (lf 12416639157)) (node (lf 66526426767385) (lf 828753600296828940) (lf 66526426767385) (lf 66526426767385)) (lf 3211569))) (node (node (node (lf 1105927) (lf 94567060668460) (lf 1105927) (lf 1105927)) (node (lf 10773348927599370608674) (lf 7822320306140008218676) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125908377215173) (lf 16442392608) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007335) (lf 90165859352608) (lf 15504007335) (lf 15504007335))) (node (node (lf 1302663) (lf 123153356161031) (lf 1302663) (lf 1302663)) (node (lf 24741897609229) (lf 1008906379203444790) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 134704134701136) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248952529) (lf 8781587019075087368230) (lf 17248952529) (lf 17248952529))) (node (node (lf 99516339658901) (lf 1008889887468552216) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607889) (lf 1008918473831350348) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728595) (lf 101164197281800) (lf 1728595) (lf 1728595)) (lf 3227913)) (node (node (lf 18143888236565) (lf 8043591158634331406380) (lf 18143888236565) (lf 18143888236565)) (node (lf 12752076954) (lf 1103490769484300296) (lf 12752076954) (lf 12752076954)) (node (lf 122060489179290) (lf 999876089399148556) (lf 122060489179290) (lf 122060489179290)) (lf 3211601)))) (node (node (node (node (lf 286731) (lf 100064618266635) (lf 286731) (lf 286731)) (node (lf 6375596059) (lf 900814491527741484) (lf 6375596059) (lf 6375596059)) (node (lf 4362584096) (lf 1103512759985618956) (lf 4362584096) (lf 4362584096)) (node (lf 53332690018385) (lf 738671708655091732) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 7379382255801213173892) (lf 900819990092513334) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1368103) (lf 8855392017465150701620) (lf 1368103) (lf 1368103)) (node (lf 13893181639) (lf 134703731752998) (lf 13893181639) (lf 13893181639)) (node (lf 1974473) (lf 936856480001851424) (lf 1974473) (lf 1974473))) (node (node (lf 14026940557) (lf 131950456012912) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 954868682172563520) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 675614713043927048) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 1071953475720118320) (lf 1728691) (lf 1728691))) (node (node (lf 10256632915856606773254) (lf 8264952078723155656732) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557179412) (lf 1026937271326900308) (lf 3557179412) (lf 3557179412)) (node (lf 48384216432660) (lf 5534689831825006821388) (lf 48384216432660) (lf 48384216432660)) (lf 3162391))) (node (node (node (lf 1335435) (lf 954846692946640920) (lf 1335435) (lf 1335435)) (node (lf 53330676293657) (lf 1008900882584829996) (lf 53330676293657) (lf 53330676293657)) (node (lf 15235326147) (lf 1103473178237517846) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 792716003695263766) (lf 7181475939) (lf 7181475939))) (node (node (lf 95118293082253) (lf 1035937874518523976) (lf 95118293082253) (lf 95118293082253)) (node (lf 1368229) (lf 1026919679140855860) (lf 1368229) (lf 1368229)) (node (lf 48933703852041) (lf 1103496269726875696) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584211047) (lf 792723700276658212) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013723795) (lf 8264952076524132401176) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 8043735289215570313288) (lf 12819226791) (lf 12819226791)) (node (lf 62127843418185) (lf 693629115311538184) (lf 62127843418185) (lf 62127843418185)) (node (lf 991350) (lf 7674737351848366751806) (lf 991350) (lf 991350))) (node (node (lf 48929945329673) (lf 8265042150715703230492) (lf 48929945329673) (lf 48929945329673)) (node (lf 531458844581478422) (lf 1080983765390327898) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 135254024700054) (lf 7305586270103599759372) (lf 135254024700054) (lf 135254024700054)) (lf 3227941))) (node (node (node (lf 4630814725) (lf 85770967646236) (lf 4630814725) (lf 4630814725)) (node (lf 11476983971) (lf 8486322028001467220020) (lf 11476983971) (lf 11476983971)) (node (lf 97926090784102505085681668) (lf 1103496268250480666) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778552356) (lf 101165404782618) (lf 6778552356) (lf 6778552356))) (node (node (lf 385055) (lf 1080980466318344203) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 918834386655871030) (lf 1400875) (lf 1400875)) (node (lf 120410416439491) (lf 134702925807678) (lf 120410416439491) (lf 120410416439491)) (node (lf 7584202832) (lf 111063023796262) (lf 7584202832) (lf 7584202832))) (node (node (lf 46732801187861) (lf 918817894920978456) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460911) (lf 1035937872572366920) (lf 12953460911) (lf 12953460911)) (node (lf 132506252353741) (lf 738665111585325064) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303352131776) (lf 999906875724726340) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10404368998033204142090) (lf 1008892086491807772) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12416639129) (lf 131949449314410) (lf 12416639129) (lf 12416639129)) (node (lf 12691900407449987383320) (lf 7674638245168773726220) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3350935))) (node (node (node (lf 581639) (lf 954862086109429812) (lf 581639) (lf 581639)) (node (lf 11611185315) (lf 8486403092794760036404) (lf 11611185315) (lf 11611185315)) (node (lf 125907840311429) (lf 1103478676735262756) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781959) (lf 891806189405683744) (lf 16577781959) (lf 16577781959))) (node (node (lf 1695903) (lf 125351439925259) (lf 1695903) (lf 1695903)) (node (lf 24741830492172) (lf 1026920778652483638) (lf 24741830492172) (lf 24741830492172)) (node (lf 130305886871693) (lf 1103503968455868496) (lf 130305886871693) (lf 130305886871693)) (node (lf 974947) (lf 855777393594843178) (lf 974947) (lf 974947))) (node (node (lf 117110136316053) (lf 1035911485232824344) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557187619) (lf 1026932873280389196) (lf 3557187619) (lf 3557187619)) (node (lf 1745107) (lf 7674701293364533772296) (lf 1745107) (lf 1745107)) (lf 3178765)) (node (node (lf 17594132414484) (lf 810742498040643628) (lf 17594132414484) (lf 17594132414484)) (node (lf 35738356211743) (lf 1103503963624030216) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690034767) (lf 675621313871790100) (lf 53332690034767) (lf 53332690034767)) (lf 3178841)))) (node (node (node (node (lf 548899) (lf 123154362793995) (lf 548899) (lf 548899)) (node (lf 10671579287) (lf 918828889097732140) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744825) (lf 1103478675661520916) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332622901328) (lf 891813891221798932) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 1155211) (lf 954868683179196480) (lf 1155211) (lf 1155211)) (node (lf 10847144912192639614982) (lf 8486484157588052852788) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503843527) (lf 1103512761730449446) (lf 15503843527) (lf 15503843527)) (node (lf 7382851626) (lf 936857579513495584) (lf 7382851626) (lf 7382851626))) (node (node (lf 936845489248239752) (lf 7822122132363240767512) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4228243499) (lf 8412724209487914467392) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 7231799291609604079624) (lf 16040730831) (lf 16040730831)) (node (lf 2007221) (lf 107764488273988) (lf 2007221) (lf 2007221))) (node (node (lf 12282159251) (lf 810733702887145500) (lf 12282159251) (lf 12282159251)) (node (lf 99517816152213) (lf 1080980466318524500) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098995421161226388) (lf 6124985642184786214924) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293463))) (node (node (node (lf 1597603) (lf 83571944275992) (lf 1597603) (lf 1597603)) (node (lf 87046201075363972919820312) (lf 8855473077860397006892) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 14161633475) (lf 1103496267982045206) (lf 14161633475) (lf 14161633475)) (node (lf 7181459491) (lf 101165136805910) (lf 7181459491) (lf 7181459491))) (node (node (lf 112710479093893) (lf 109960491892808) (lf 112710479093893) (lf 112710479093893)) (node (lf 1368201) (lf 1080962874132480052) (lf 1368201) (lf 1368201)) (node (lf 110514274869385) (lf 134702926594110) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960527) (lf 7674737337554715590692) (lf 7449960527) (lf 7449960527))) (node (node (lf 7748434236364146507923) (lf 7822239225953552613400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 954873079279550536) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 855758700152094728) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105581) (lf 8191291221909447508030) (lf 2105581) (lf 2105581))) (node (node (lf 101715094462613) (lf 918820093004709916) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802505339063) (lf 1026943868396666976) (lf 135802505339063) (lf 135802505339063)) (node (lf 66526963769429) (lf 7305604284502109274124) (lf 66526963769429) (lf 66526963769429)) (lf 3260711))) (node (node (node (lf 13221568645) (lf 819749699241558060) (lf 13221568645) (lf 13221568645)) (node (lf 15235113123) (lf 7527136372163099492404) (lf 15235113123) (lf 15235113123)) (node (lf 112713432342723) (lf 134701583253536) (lf 112713432342723) (lf 112713432342723)) (node (lf 9003074083391570215076) (lf 828753601236353050) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187979) (lf 119853881704459) (lf 1187979) (lf 1187979)) (node (lf 90068884478223274941366282) (lf 8412670160794827784246) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981896882577490058) (lf 1103496271069052996) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7583957040) (lf 1071957877524906022) (lf 7583957040) (lf 7583957040))) (node (node (lf 83418980840616371656237060) (lf 8486457120597125791768) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11879686289) (lf 109959216709704) (lf 11879686289) (lf 11879686289)) (node (lf 123709085524113) (lf 747672310840082440) (lf 123709085524113) (lf 123709085524113)) (node (lf 3227907) (lf 122059347443800) (lf 3227907) (lf 3227907))) (node (node (lf 10537361555) (lf 1026906485001322524) (lf 10537361555) (lf 10537361555)) (node (lf 12953526425) (lf 1103466580228128776) (lf 12953526425) (lf 12953526425)) (node (lf 6308978714) (lf 101164465717260) (lf 6308978714) (lf 6308978714)) (lf 3342661))) (node (node (node (lf 1630343) (lf 1008905281906409524) (lf 1630343) (lf 1630343)) (node (lf 125905692565667) (lf 7822338320538517733428) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412634141899923931268) (lf 1103490771363348516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143297191) (lf 96762929217568) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1140957193) (lf 125352379449355) (lf 1140957193) (lf 1140957193)) (node (lf 95119232770189) (lf 7822320312737077985344) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 5682227753418909384712) (lf 130305886822541) (lf 130305886822541)) (node (lf 811059) (lf 101166881636400) (lf 811059) (lf 811059))) (node (node (lf 117110136283269) (lf 7527046286976412385308) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282405043) (lf 1080976068808933452) (lf 12282405043) (lf 12282405043)) (node (lf 1794259) (lf 909834885995724808) (lf 1794259) (lf 1794259)) (lf 3293453)) (node (node (lf 86322065875085) (lf 8264961094718503436332) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228309039) (lf 134699569905676) (lf 4228309039) (lf 4228309039)) (node (lf 6376087631) (lf 747678904554356756) (lf 6376087631) (lf 6376087631)) (lf 3342681)))) (node (node (node (node (lf 1204357) (lf 9060679691) (lf 1204357) (lf 1204357)) (node (lf 14966579351) (lf 8486457131592242069548) (lf 14966579351) (lf 14966579351)) (node (lf 140750441922744) (lf 1103490770289606676) (lf 140750441922744) (lf 140750441922744)) (node (lf 141302345490641) (lf 1071938082557329428) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1155085) (lf 105562176946240) (lf 1155085) (lf 1155085)) (node (lf 12282290339) (lf 8412724202890844700724) (lf 12282290339) (lf 12282290339)) (node (lf 48933166964805) (lf 134701583630378) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177901) (lf 114355115524128) (lf 16175177901) (lf 16175177901))) (node (node (lf 3422724115) (lf 702645111867277336) (lf 3422724115) (lf 3422724115)) (node (lf 7449600047) (lf 1026926276210622528) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 8191029983444245594120) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 999907981276201030) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619768341) (lf 8412535038512355262492) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098977826827436180) (lf 8486511200076538052698) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14161600663) (lf 7010429357724455305228) (lf 14161600663) (lf 14161600663)) (lf 3244315))) (node (node (node (lf 1409359877) (lf 810733703893778460) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 1080958476622889004) (lf 1335331) (lf 1335331)) (node (lf 46734143692867) (lf 134700509429786) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504007363) (lf 909835986446893078) (lf 15504007363) (lf 15504007363))) (node (node (lf 7526974222789667537028) (lf 112159246712908) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416491657) (lf 8486367065097252634678) (lf 12416491657) (lf 12416491657)) (node (lf 14027399365) (lf 134704134553680) (lf 14027399365) (lf 14027399365)) (node (lf 131957436235982) (lf 999889283538681892) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 46731190509587) (lf 864774698452910104) (lf 46731190509587) (lf 46731190509587)) (node (lf 62126769446957) (lf 8855419050058031251528) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912858317001) (lf 936823494652723208) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449862207) (lf 909835989533900868) (lf 7449862207) (lf 7449862207))) (node (node (lf 101165338640532) (lf 8855392004271011168284) (lf 101165338640532) (lf 101165338640532)) (node (lf 9076653869361651925142) (lf 1080987063388291168) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865689) (lf 936825693675978764) (lf 66526426865689) (lf 66526426865689)) (lf 3195179))) (node (node (node (lf 11074183301) (lf 1035922479140667399) (lf 11074183301) (lf 11074183301)) (node (lf 55528894275619) (lf 8486367063997741006900) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182403) (lf 134703328296992) (lf 125908377182403) (lf 125908377182403)) (node (lf 531485236082262086) (lf 891797394520850458) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 1695889) (lf 1026943869403299936) (lf 1695889) (lf 1695889)) (node (lf 783720904639398026) (lf 8265123229802647207990) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5369339972) (lf 134703732015174) (lf 5369339972) (lf 5369339972)) (node (lf 16175194289) (lf 7674737338654227218470) (lf 16175194289) (lf 16175194289))) (node (node (lf 99516339626131) (lf 981868289704280088) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030833297) (lf 954875279242330188) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855378520966094717072) (lf 882806691161735176) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3318163) (lf 8781650092559614853200) (lf 3318163) (lf 3318163))) (node (node (lf 14698143899) (lf 1080949680529866780) (lf 14698143899) (lf 14698143899)) (node (lf 12819194011) (lf 1103478674856214536) (lf 12819194011) (lf 12819194011)) (node (lf 122610245001371) (lf 909835985775804428) (lf 122610245001371) (lf 122610245001371)) (lf 3260743))) (node (node (node (lf 9740205138888510980100) (lf 1035926879402246196) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15369347237) (lf 8486421107193269551156) (lf 15369347237) (lf 15369347237)) (node (lf 1630279) (lf 1103503965503078436) (lf 1630279) (lf 1630279)) (node (lf 15504023753) (lf 114361557975072) (lf 15504023753) (lf 15504023753))) (node (node (lf 2214731785) (lf 126451891093515) (lf 2214731785) (lf 2214731785)) (node (lf 130303739076749) (lf 900825486644019264) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062962225558880396) (lf 909804099669688328) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007267) (lf 7305793455477668479024) (lf 2007267) (lf 2007267))) (node (node (lf 7822230218758660702340) (lf 8486276978811053899804) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1499315) (lf 8412724220483030745172) (lf 1499315) (lf 1499315)) (node (lf 14698569875) (lf 7674737322161552801800) (lf 14698569875) (lf 14698569875)) (lf 3244303)) (node (node (lf 10537304204) (lf 819749698234925100) (lf 10537304204) (lf 10537304204)) (node (lf 12953575599) (lf 134702523580428) (lf 12953575599) (lf 12953575599)) (node (lf 123710025195727) (lf 891794094777696276) (lf 123710025195727) (lf 123710025195727)) (lf 3277151))))))
set_option maxRecDepth 524288 in
private def p39129 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d415442df81360b7a2cac7150b29126603b8498833701cc0cd408f80e2023a05fc097017d02f604b80bc8187025c06146578e26195a2ccc7150b31164e38a85928b2f1c542cb439d8e2e0e721d0c71707410e6e38b839a826b026409a41e38132078a824c1b720913e4e38b8f929ecb01d47b250ad866640aa855c7250df542a6350873aa14f06c411a5047a08e01ea852c093023a079c0e540838c2a12bc04150a38be61d0280fc101203d42863528302a01b0c44082840b06851efe80687bea13f0834820903f0465427635284f8a083083403683a52081426e30588018aee17a23e6c8010f9938ce76783a51c6542662a584f88f3720243cd5097812203ec17480470149425601a847aa127026410d9084a12300dc23d508f892216ba7bdc0571ef5423639186faa1170cb4364429580da0a523c0c7210e8103563c080d4a00b01b41d29004a1130454843c51301e5421608a851501e51dbe3b780a8a1070d3c079435186a203ca840c0950eb141fe3ec8762a0fb40fc11d5005a00a03527efc3151fbd41ee04d832101e5135604e84d48ef701a406a877b10121d8c03f800720751f761af80f28eff03543bd877f1012201c3b187dd00fa0024241507581aa1dec3bf8809100e1d8c3ee90750905136604e84d8a0f301d419180f2a0ef12ac29b40838106409411d5071841a024c8385075801201fa839c3a51fe141c609183a50eb141be01e80a8a0db1d9c3e0506b80d2129424250698fca14e23c2c78501a9419e06a877b10121d8c03f506580d206940c54f898c263e22831c7670fd141863bd80d4a0773f8414a47b9a0761ee282bc06920ad417e3b387c8a0bb069482dc0ff20b301a40415057808201ea82ac1a501fe0c3c7f8505380d23f6a828c40b068d404e309853c9fe301a480988010f720a4c00980071fe1404e034876b0f2e404a802d0050531413e03481a503193fd606a8ff504754136804879e9ff3006406a8ff90ea91f5640387d4a09709241825049824a409a3f1c7cf0fc51dbe3b780d48efb1df406a4f8981aa14f47c4877aa08f4094119504580d203dc052807d20871d9c3b950418246062216ac09505a940fe80487a6a07b1fb43e787788f871f0c81dc8010eed3f4e38d8fd2a037025c08682fb20351d7e3af87eca07340e40a18149137940e64ac814f123d1d763e1801910021d7281bc6a90cf540d62b485bf0b151e0e3c180d4a0671a14364503185820c22817c2c707791e263c4880b0ec940b62b486faa057145c07947b182161ec2814c6c90d0a1b12813c073043a0ed40cd47bd90121ef23dac8070f6940963d38767900e1d9a80fc06d203d408e0d282328eb301ac3ac5021885614023c9cf6f16491d6606a877f0eb21e4c0c7501f807e01ea80ecf6f14791dc640587708f8b1f141a2501b80b602f2802d0050f6928ee0368a3a946f1ab451b476f8ef620243b7500381f60ba41a247b1812e014405e476192fe264c13089d08ebf03543b087848ea71ec43dc87530ebe1d8c3f09002a0331dfc06a5003a00601fa80bc8070fb940563dc88010fc128ee1238294946f28dc35a8a3aa02701ec0028188a02302941a1900f8ee2403640587c6a017027428880f2a00f401c06a5009900e1e4a803c793200b201c3bf47cb8ebe1f2a801c009090927b635a89ec8f1f20243c7500180d6010407f81a51fb701ec06a8fdb0ec51e8640287a09fff12cc23b4fed9fda1ec27fec20b03113fee40487b08f3b202c3ce47d990121f627fcc80b0ef93fde3d182349feb3f6c3d14ff381aa1dfc3ac879303151e563ca88050f6d3fc60c4807b1fdf1e3c7f6c8090ec53fae3d28fe990161e227c8c09d1f213f9e3af87b89fcb18bc3494fe3820e08ca7f0c7b901aa1d7c3c14fdf848e0a4a7eec3430f8b03543e28fdb90121dea7ecc71b0e853f5e39087429fab0a0c7d14fd38b821cb27e8c71508c2164a129c25104a61c427e7c08703853f3637c85d49f9706541e04fc9816214027e3c71d0e593f1638d87449f831c5c7e04fc3866e10327e0c37707393efe12580389f7b15a42ea4fbb8e461d127dcc22f081d3ede38a856f02d216527dac139071d3ece116840e9f631c541bc816f07390d9e1f283e7070a0b7a1a9c36706a603ca36cc6d90e753ebe12b832d05bd3eb605881fa9f570ca416f45658d4211ac27c455b8ab6037c2b24f018e460fc41d54ddd9bba0ba47804fa987ca0fa404d824906560b7a7d3c5a30b3604da7c3c4311f0d3e9604e8519086213627d1c71707a20e6a7d0c12502f13e7e3d888090f893e7603b872709313e6e3ef8f99900a1e527cbc4991f2b199433787109f270de41cd424d81ca03ac01c424b8496093438845ab8e4e16ac03b851909313e4628d84d89f1f148c0794f8d8e0a1c2c2d647f990121fe27c5c5150ac53e2640487e49f0f027428c84d08b6316c438385aa9f0b187c39d4f838e9a1cea7c0c5ad0b561c9c7bf4f79813a10ac7bc4f7f8a2601dc259842909313df628a860a9ef701c408984c1011d3de6273851109a109e62bc857b0e1e1c041cd828b04f200e27bbc71f0e6317143984f758e021cea7b9c7011ee31a9439d45458a8a155c0794f6f8e361cba09ac13503c53db638f87309ed715cc2ba80389ed31bcc1c64f67867e1b5a7b2c24f06520aa27b1c33f05d53d86297853316d1) (ReplayFast.packedGroup 6 0x487e6d481a91b1d48762e787f70ed9457e03b85b0875f1414252915f09110ea61d486f3075d486e17182d4a43312bc2558e3ca42f017c0bf5215a18a1dca909d0430149439602690e4a423026c19580f2a41f040403d520d895a161c2e54789895a161c3c4807ca417046c0918d90a4130c9420347898f12054a7f9c06b1fe541b683682d4a40f0b94902c24705a9480e0318038a403090c17382d4a3ff18fc39487108f7f0c341a187bf05a947f632b86a10d46031216bc30d04860b8c16b51fb8d9a0d1a8ecc51923b1401e1029007031947e634a91f787da47d616783e2a3e71bbc3a051f187ba447a8f7c3fd06fe0f8a8f6c5f70d6e1d028f5c62d0c9547a61aa8422a3cf059c1ce51e584f60e6a0c1c16f07a60e720bec183003e05f28f1c6ad0e8547861958406a3bf17fc26951dd8ae2164a47fcf6f11fd476e0878560a3b310c424c51d78c5218942119119083d47562da858ea3a7024404a847d84c20bba239c473004611f28e8c10f0181473e02e84ed085611d28e6c36d0719472e3868656a39315c42ca51c786f20fa28e2c5710b2d470e1bc839ea38302ec0ff51bf8e5616ca1dfc72b077d46f62db872ca3770a0c1d051b98e9a18828dbc7490e7546d604681c4a3671d242aa8628a3630db41f883aca35f15bc2ca51ad88d6195a8d5c72b032a0efa8d4c6ad0d2d469e1f683e4a34b10f42c951a38e5606542d651a183b617928cfc36b071d46762f885d6a3371d2c1b18422a333118c28050a98e2642a28cbc74b0e7546562c586f10e59464e0b98596a32318f431d8038a31f149430e518d8ae2178a8c5c1db231315dc2f247dd869a1f728c3c6fd0e7546160ba839ea30705a42ca5181829e07ca8bfc3d7084545f638a873aa2f7092416f5173812245ca8bcc3d11f2545de04a916ca2eb0d5420e51738a6213828b8c22d03e145be28a855901e545b63178698a2d705d42ca51698ad217628b3c06d0fc2405c7f39019001e0a528b2cfad01e6025c0fd516380ba02fa810c4d5204213626e7c10301ee04046e75161890a457e83f807e8f9b07b405243fb8f061f341fd515da0fe01f28adc051017d456630391578aee178a8aac6a509fd17762ee8134a2a7037c06e86c4a21702948858234a2a3085c8a7c1b703354536388824b007218ec146514b8816081c823514984220e940c451478aee17f42f15145838a066a8a1c0fd00921374054514181e2157a89fc0bb03f544f6020807ea277190c3885139864a0da289bc43508661c4289ac7e3090541061d290410f2a0a4a719ce331e2144ce2898498a1a315bc2c942fd85fa43426b1c2c91ac544c62b485d2a25f090482b8fed052544b61bb839aa25712d424c51298a0e1ffa893c073043a03ca892d043014d448e10f819a9fef1e3c7fb46e58dd61b9439d512181ee00f403d511f880e44761bf83e8a23710040795119864a088484251178d3a1cea7c7c2211f1d44560bd818302520e6a889c56f1fa1444630a8536a21f109c24150ad843a01cc856510d846a029c885c7710f49442685c8478a20f148c8714f8f86663e3a882c78b0ee5440e257861520b23d6681282349eaf3d642878f56a203137405350ff8ec643f63c790caa1f7185411a50f98a26157287bc6e70dc61cea87ac2ff0e7543ce20b873aa1e300dc23b50ef895e4162876c009090540fe3088235207e062a875c7ff1fed41a63ff9068a1d300cc14650e782be09c401c50e58b0e054a871c3330d8d43860c5904d03991f0e3e180a4a1bf167c7cb50b5a16a416286ec24b0519436e03f8fed1fbd43663b3807ea1af10a424c50d58e2e0f62869c4270909434627a80c0a19f0874866c1250335432e10581230315432621484b508f1431e32a8478a18b1d9c03d50c3821e13cc06050c1885211e285fc07b217b1d8c3c7880aa17740240c550b9885e10b43884ffd80f63fbc7fe50b78666101a85ac7630f1e062a3d7c2650f5e1f02808c0fb008e0ba480850b3889242c629784dea15f15a42238588a1131edc7cc818ea0ef06947fe50718e560f0a837c72b0779405680a8484a0d7048c0c7408380d2020a808c09120211dbe048876ea07701b481d4f9780ee3e5a3a9c06f0ea5400610290008b5716ac2d65065820641da809c507202541461889050a0c30c6c83850458122411282ac0772111202e10290649013081482a48078a0a41aa402c09120dd01fe034807e80f701a403d408180d2020203ec06900f9072e04981ca852701b414940a9812202a216bc09505ad073604981cc83a3024c0e8448780de121a242c06f0909029604880a4890701bc241448b80de122a244c06f0911073e04981ce852f01b414b429b80da0a6a14cc06d0531063e035818e831701ac0c5418d80d606320c4c06b0311029e04880a68157024405548038a62137a3abc8070ead1fce40387f28f5f201c3d7478b900e1e2a3ffc80920c11d4640487508f9f1f3c40147f78f9e1fda3f6c7cf0fd91f5e3e787d68feb20143ff47d3900a1fd23d4c8050f511d5640587548f5b202c3e9475b90161eb200cc75b00311d5e3ab80188eab1d5400c47518ea20062823c0ff00d2411a7efc06d1fbd3ff6091806b1ff9429610190a49f5f026c7d74fab81363eaa268c09d09a1031604b80c48183025c060439f8e2e0e7a269c09d09a5135e04e84d68553)) (q (ReplayFast.packedGroup 6 0x41ca75ec2c71e15347e99384a7261e149c24d80eb01b201d468f85631dca0b0475e804104820b1c7858101061e3d4441e807b225e0f5c1e7876326163fec14a4f5180e6391c0d28e9e9a3f4c9c25384a10a4e126c015801b0d0a23f468f8f510d1611e498487190e813d467a492871ea1347e253849b00ea19746498d1f1dc94c9e993932f0b8216d42e188d3107a05bc98488890e5649cc449532f8a4e126c07580d900ee3d546718d72a65b17042da88d326571c9c98453298e6623f2993c5270c2e17042da91af11a54c9601e8fda9a3f4a0c68f530f80e64c3c2e18e37034a3a02987c527093603ac06c807700e601c40e1883d0b823c7479384a10aba3c5c2738f24a18f00ac00d90c69a3f1b9c39d452780ee01c468f85271ac212bc78e5215a42a029a882c1ed220939469878e5103d636f2987c1ed03ce36da803c68b08ed149e80384af261e149a6f7c1a51bdd4c8603b80731c4606846ff480f80e601c40de45358e361d02293d007095612bc68f85270a6a126c40787331079203e03b802b00363d0c74c9321101e11e2990c07300ee390c10280751dc2195475c90570ec61e3c405818d001a048c1d290011cbe3cc418a83df1de5203e03b80751dc201cc72180e901ce4c24395880f07ae41862038f30a00f347c03b8071200e185469d50079a3e01c403b8d809b1b177c3054d858d4a02ec2804d1f8a66347c2518733121d34be12092ea9a3f128c25290070e961b6c6c28d2f1a3e01d40388d569a3f15dc0388d1f0bbe360a68fc0e901ce01dc03980711b1a16cc32e872b0e4e101c68f88909a5f14d429384a3094a401c3a58d852312039c074807500e601c468e8d57260234bc3959061080e35c26c2c0eb01ce182c03880eb005613646c25007a00e4c82991c0eb00564c6a990c071093a12942518d7aa00f00ac00d849b200e1a2c23c500789364c748be480f80ce0e9418d880f200d3416433888904c223d267cccf91a0e33d40f48d0499f34c8467c81eb1a454c860f681e719ed4c7e130864ea63b00ac00d869d0ca611da882c0a7220a054a98dc69d09a5458600b800722c14c661b6929088a3010c03e8451262f1eb43b252fb80e601c497d53158ec61f6424153138056006c3298478a62305242c7530f80ee01cc2528e43034a3a626a9c07700ea01c425184af1aa54c3682f8344a617039c03b80731c8e3d541d2865d1e6a42dc7ae530181d6039c03b80732602182a733ce291a9e0694733530980ee01cc983c56f0b5d4c1639093038d5e1d02980c5770b5d37ee6fd807300e24bfe6b381a71a294bee6f692fb1a1601cc03892fd833e345297dc0731bda37ee0388d349bdb37ec0d281ab1bd937ee6fd81a11c414226844829aa50703ac06c9282a5f303640758d73a1ee158a68fc07300e2347c1d28d7291370fc444d52f787e23eea95cc1db03f1210e42192b8a5eb0dfc1e151cba3960e6a979c07500e60ddc1e0528781d6036494352f18ed21f7c25292ef8906002403e52ed9fde0632975c30f20751d4e3a98294a5d30dfc1f252e7884e127c24152e584824b8e18e8294a5c312140698294a1b314dc86c87e8a5bf0144085808ea5bb008c0158031006e4b6e7b585968a43148424c52d981be037436452d789da4b5621584d0a5a70c4c07d9018a0d7082c83552d18af210e438852cf8bbe3e1a966c31505354b2e2659158a1c3082c09181e7033e4382964d2c10e214b1e2a88626a58b02ec35284fca58708a420752c18a3a10e426952bf8796107a95ec0af03f54aee015801b0e9218a48d9854f08ed4ae6410882f029e2092421d2b9107e052442152b9828a050c43752b78ade4ad63958710a5671bdc1c852b188964abe3178648a55b1cac2d643c987923f02955c4490c914aa6377872ea54f496437a86928b0b1bd42c2864ca54b07ec0fc805901814a8e3168648a543028c272529f8e5616a294ec6ad1fc94a6e1be8163073d4a6635592978c661a4a94ac6a501760c1284ac01f21293c861f8840e9e3301740624d6b9e3235ac2508f20a527098417552918e4a18cc37d528f889a193a946c52f0d9d4a2e04e80990bcd4a2629986cea50f1b742b152858a62185a941c6e30ac54a061308390a4ff1524314527d811a070a93dc44d0c9149e634d873aa4ef16dc3994df19bf637c40f48d9ca4eb0db4937527386da0e3a938c3d707a205e2847c727211d49be0a1838ea4db16dc8ca526b8b7215a42c55269827207f2933cfb503f949962b485b90292162a931c5ed0ba9198e3318710a4c318e4388525f8e3e1cba92ec62f0c95496e2b492598be2174a1d6c71f0759495e2b184fca4ab17c42ea4801813a02644005253807a01f48218804a4a31c5c39d524f812e02640fd524d812e02640fe524b8b6e3db26dcc1ed03ce36e2924c3370da9491e02e80c0a48b1ad47eb524384aa095c38852418e22095c1f4523f885a15bc23d867f08e948f603682410ea144ae214912aa47719742445239a312136291bc24104c948d61e9923382d60e82918c059245d3a4e0d4818c9d233a4430786151d253a467a786131d2148be08682f50181015602a808ea45b112c32744358af2168421a8710a2bf01cc8af516b8ade45aa915c62f0c9948a60319108a44f4844079809907d148968f083e8a4470cfc20646d3867e1b4a910d15d0905) (q (ReplayFast.packedGroup 6 0x30d424d92f89afb20c425881ab01fe00fc24d80eb01b235f42ae856309b6378c87b8139093601dc0398713266630d46698c0503fe046c0f691050896212a6f1c0eb01b2126c2b1855d00ee13ac66f90f69afb20c425881ab01fe00fc6be8ddba18a1e9a6bec60d106212c40d580ff046a34ee03b84b1106234ec0f6849b1afa207c6ed84ad1bc535f603b8c05266d34ee0f381e501ce0364013801b017e13cc2758d3b228e078a69dc0771cb212b472f483180ee01c425888311b01149e30985269a3307b468c4d2b812a091c3aa4d1981f2029a418cee90b6a35f4038807700e634640d1813901ce009c0de8d3b106234ac2d885fd03c535f6774858100ee01c42c38d751afa04e40ff4d7d893601dc03891cf1af934ee038807700e634640d181391a7606f40f388209dd301c403b80731a32068c09c8ee5837a46bc4174ee3918a17044694ee183da443269fc70b0b2d34e669c8d3f093a34ea6bbc73701d6036427a8d770abd3afe1d288089d7b069475ccf5900f502a617480a89d4b106439d4e9f8ebe14ea74cc7850f9e17ea6fdc2410525379e357865e9ae301dc039870b0e0a16ca6b6c6af1abf0fc47eb4d5b8e1216ca6acc4a7093e357a6a9c22d0c3912c62588d4f8bda457a6a4c0e901ce1d342034d1f82020c3c51dc7ff1fe61d8c002807a90af01dc6fd8857094e22762528f2690af3c74408c4af1e3513a667084ab19a512c640884b109d24c3a414c247207514a6130839289d3126c25084a710ae14a4274882890af4ccc66c44e9894e128424d873b103e13a47a34829894e1284252849b19da3d2439d931d0ca64cd498944b1a61e204429484b10c51207618a8a3a896320440398077103a390c74c81a501fe3c7468f84b11e86010c03d807300ee390c74c8205034a03fc03a8ee101d2039c3b487a9047610241638f051012102c1d1906089632074292843d0961207e07580d909e24c742af481d902212b4987881d103e01dc66990f6903f1a2c95d481d902212b498785290936207403b8cd30e7613a479f481d81b2126c07593390abd14a603b8529103e2074414861f058e3c1a414c077058e3c0c2578f04903f1294253881f0c3e3af4793481f9e520b1c78645298e92126c07580d900ea01cc03381010a52129425084a7103e20a47948f4f1eb6392c160855f1d7e3a9426d84f3008208146a48de690531d3407480e700e6187c74f8e4710120e8c1d284071e69207e774861f1dc914a603b8075103a14a4771861f1aa5207678e8f1f095e187c78d45298a520c3c40e810100ee207c1608eb8903f06a4257881f042241ca40fc74d01d2039c03b8829080e3f141e7883c8a530c3c40e81010e9a03a407380770a52207c74c81a9095e44bc1d183a5080e20a240fc30f20023dbc40f481d80ee01cc7218e45095e187c7204529861e04043a680d10a52227442b881c913b1d3407480e700ee227474c81a920e644bc4148d4d8746101a44ec07700e6388a42bc30f02021d3407480e700ee01cc2058829080e0e8c404912f0362390a414cf2f0c3e3cca40ecf6f113d14a63a485291ede243a408d30f00ee01cc03888571bf620746c08d531afe34641608d4d048218a43a68749058e34ec6ac81a7020e20a46a7840b102214a444e4d4f80e201dc07480e71ada0f3c203481d9bf601c46ad8d870a0a0b046a7862900ea01c46ab824100e6347407480e700ce1d343a482c71a8235741028107061e20446b8840707460a4c3da9019103e20743668fd890230c3c1028067074a102c14988111fc1356e6fd807101d2039c03984a31a3618a43a682c71a7e356c0d388291ede227c20583cf080e35ba414c829107a102c7e24dfb80ee01c46b08d670946359242bc07300e2215c0e18dfb1ede20f242bc85701b2126c075855f200e4cea99ec2e90f894cee99e90f6a00f036424d80eb0abe00ac00d90069aef006c8e88cfd8d3e1cea42bd30f22be126c99d933d10ae33f47c24d49861e0904174876f015212043b987b5052933f603884e91b05215e987915f26764cf4160861f01d201dc0398071005235dc68c8d3b034e0b1c6ac873b0d4a13d416f8cfd1a92208c1ea88569aef126c24f8f8500e213a46bb533d80ee01c45f68be7093e2f9299dc49b26734ccc278930f266f3e148af485790aa0f3c93988569a930b941748d48a66b4cac34853338056006c38a871308f14cc60ed92e889d303ac06c86e309d2157a997ce7f094a39ea996ce8d094a3a3a750cf5920ad3a6e75084a51d354ca62dd8732a5eb1cac97a53278de60e3a987cd1f1ea33dbc4744d5380ee01d47708d531dbd35ce34084789a3f01c43068d1f1ea235cc6864d898fbe405c7cc9019001a062a6b9c60d1a3e149c24d80eb01b201dc0388d891afe2f9c6b94f518c1a347c29380eb01ce01dc03980710b8216d42e188d3107a3edc2d8860b2392362430d8d6107ae3d426c4c5271b12186a985c70b0e0a16ba6c4c0eb01b2126c68f8d890ac61b9c941930b261e1c5487b530f804e006c928817ea61703ac06c849b1a3e36242b1928726164c3c2e085b511a54c3e03a80711b16355c32e868526514c2e0398071038605a41eb8fd31ea3213c116889e9b13149c07580e900ea01c45f58d551b0e170499688fd0cba362436386d98db61b6268fd327094e1ccc68f4f0b8636) (ReplayFast.packedGroup 6 0x23be47988638122025448188630d3611f44774f2981ba037c16f803709a53c7e291832d01e53c6e04a868511ff23fc786c6330d313c1e35380950d3218cc34088fe91e71a8c34f917711e5218e481869f10c53c0e43e8eeb11721cdc048917309c2238c29286289df71c241f14ef182720e4a45ec1db1c7d22ee16c80f29173025445c869b0d4222ec8d488bc91733bc445c869d11e63bac4774ef1a3a63bec3528ef09dff0dfc1de4efba2ee218a778d17711753bae04a91a890fb3bac443869b110645dc43e4eeb91063bac47f91770d0221f2775d299110505562c381548eff1dfc001801124413ba6092801f006a46bc23c4ee58022120a14bd161052d3b8e0d28f0a9dc33fb403d4edf9fde01f276ec1ab007e452a76dc37907c93af621384869d73043c0614eb785c64032361c51d065a1b0a3a9d1610ea53a5629182210c153a3612392cc9d0b017c0c04e75889a48aa739c14f125616ec49a4915922e24542dd892096e347ac325862f16e139be35786ad169d39ae1f482f31f5139965368b33029e26c272ec72b0b460f0272dcb95089a2dca711c03d1c45396625786150a79392e3ca818c9c8b090418d82929c87042c8ad4e4180a604940da817a92f325dc4be844d12f138fe2b885e49c7b1c4485c8e3b8c8200e2718c71b0e5938b63a586ec8a4319ac2904e29849e3eaa711c0f7242601ea6c6c51b1b19378e096902699fb1d2467e4d17807e483a67dc1250762453a360c21d080d1afe35f80f10d8130e6357874290af41340e8481f80ba02f23dcc0570986023a3c8c71d0e5d12c61b686fa89031974971406781d6036403a8073093612c4033885709021e44253803f094212947168e3d1c8e33ec1638db11c5e03dc40f855d250e136c726865d058238a405487b925c9207e039848100ce12c43c884a70936129472384a11c7a207c61c8d4f1f0a392a3c8c07300e204e424d8d1d0946127c68d8d17103e1e448af807300e22f547c2481583da20526f0c7270d21374e0228ee09b9b04e48d74d778bbe078a6acc7011aaf1bf42d94d49840a356267dd3331b9920362b485888903203424084b1034233ea406c48100ce129c3994481890212c40d1880d19f701c409c8073037a20f2406c48100e212c40d1813900e616ec7724791a35e3b8c2da85bb11d11206258811b00ce04e424d807300e233ec6a081bd040a203428284811b0e20d40c58d8326561e446a4882f0ee235ec223804d105a34642758d00901b33ec03884b1027201cc0de880d1a82215c102807500e2355c08d82c71aba0c3c6acc1051fe533ee03884b1033e350242bc4b100e2215c67d81a10346359a67dc06700e601c468a84a71c6d215e42b80711aee019c67d8d591acd33ee80384db096201c46bb849b17c2373467d804500e6345408d8d35040a346485d87729b9b207c07580d909e615746e4d1b70abd35de6bb80ff020239cc6bb80f700ce1284253849b01d6036442b86e90abe375c2798f169aef12c401f807b1aee12c403384a70272126c6e48d491e49372625880730ec61e3c03384a51cfe38d46dec2051b5f046c0c54d7d8426062a6bbc0670942129c78b4d498056006c61ac4e71ef220c68e48474902b0ba405244e9867e104a033c07700ce39ec27482c71ce9149e1088f0a89d312c403b807300ce388c08d80751cd639ec09c88312642407c18787630f7a1e3c8a48e8509d2149c6de8e5107be481c7374527896220c403380771cf613a40f280731c46046c09c932100ea39ac80f87630f1e45243b587cb061e040406c801b017a0b84207834289d301dc0398e23023604e499080751cd6407c3b1878f22923a143b2875b1fd21dc4080803f0936054c2c084e91d2e149c7468447087e029c6de82c11cca48f440a84eb1d29149e03b802b003611d426d84f3014e36f2274c07500ee39ac080849b01b200ac00d852509564cb4863847508f2399426d86450482029c1348dbd05c20b8c05e8e6f07be07e2033c83100ee01cc61a80671a9213a41028e41095e390a274c831096206ac03b807500e6149c76f8e411e06046c2744527906212c40d580ff007e149c75c4d4980ce20c407f84b1007e01dc0398d490a4e0b1c6bb8e308a4f18342934d49986a20c4258807300ee390408d81ab01fe00fc85f4067986a20c425881ab01fe036403b807500e6006c0f281ed03ce019c76f8e411bc2397410280bd05c2352480d82f51d6e3bc482b8241062a41b26a4c07300ee390403a8edf1e06378c80f90730ec63cbc3de83df240a3bc2033c4b103da0794418807701b201cc00d84ab00ce36bc71d80bf09da38fa40bc2250685019e0f284b1106212ac0f6807701b201d400d80671b923b6c05f84ed1db9019e258811b03ca20c42558d7d03da06ac03b80671ba60b1c6e684e9a17a407a033cc35106212c403382c710ad019e7228de301b2006c05f80bd0d4a039c01381e3040a12ac0d580ff00ee13b42ef84e91dfe3d1439d88090c26141c83983a300ce3cb46a488169c8b12bc03b8f529bc701dc187831b062a3bec1ef8eea80cf08140d580ff007e019c7ed4d7d83ce079403b80d90036394472c80bf09da396a6bbc2051d7934ee10280ff1d7930d66be820500e601dc1048e45186a20c425881ab00e204e424d8de31f0a34ec0de8d7703fe20826f1c07300ee)))) (q (q (ReplayFast.packedGroup 6 0x4db63938f6493170b3c9b68df91aae1c449a98ea9132e26144c5936f9c3a3db2754c2cf045a45b43938a9521162aa42f886b51d514db65468a99132a29845518e1d26d717c49b4c22d0c314d9e1f292378e1216a21d6d23707594d7e99b8b131c3a3d2e8b68abd1eda2c7a70dcb0d164a2c642db8f4a9bfb45b470d4df9a2da29724e1cdf71386267c2f88fba9bef053c1168e051bfe37f46fc8df71c02141c037849d061e41a60849068875b275c1d6899e9c372abc52683ad87e20eb258ec35916392c4e5898b0c963b20fc9af9364962745b45854afd93522c6458e8b0d16262bf40a785f10896386a9b2c4d9006a078c10b842b086e3e9428093639aae43da9b0c54f20414d7e41f84d9038e008c215843926a20b3c04f82f709d647f48dd935926af4d5c9add16d26b64d745bf917113754d768c0916913854d6e58b919d16214d663a48626a6af4d5c9ac89bd22e22e0a9acd18122d227129abcb19233a2c4a8ddc2cf23761d249aad35522c245b454a9255153d4d565468a99154649562b49254a6a745b454f535185b202743a5835d269e1364015842b26a24d4c8cb85010e06154c88d83e4a6a70d749a7809d016603cc8cb84010e060f929a8c3df08414d3e2a1851d1c5920fe8c5883ea69b017c184483f907e46229a5c2490cad4d261aa83089cdf39bc5aa53478a4a1bb29a2c68f08f14d0e8b691a917914ce62328500a5f3053c2c551fb88de22ce1448656907f20fc424c2db03c2132c4248749099a02748fd82cf25f245b48d488f100ce1a3445952f99ede241a963c6f7071d47ee46280390aa202cc8fd520793be053c5cd51998d5e3f5a472c54f0c4d237e1ae8e2c90931784265809d0e76212496388c4907f20fc90388a789961334167809d11be4be447088a723522392453c067114e152c8cc52f985b6078497c803923a711bc28048df85b6078426584cd059e027499c88df118a00e41af933f170627340a791d286bf154c1af850100c60c228e9d1d32683096c1c9533fa2da46a45da533b9ede2f0299cc2cf22a14cde8b6869916fe272c37b933491bf23848b688dea66b053c1c7530f8cfa2a82903c83f0b56481a91ec14f0725232e13f86568b5748f426584cd013a16ac97c88cb01b2158c37592b6a5f30b6c0f088c5007204541448308919748f4265809d0a9a457c46245ab85b6078491e84cb099a0b3c04e85ab11964be2902d16d23522e322d5c2db03c248f426584cd013a16ac987856301b24812999c5b50b6e2d32990c5b50b6e45b45a653138b6a16dc5ab530fa47a16ac16d83e10bc2132c26682cf013a1534462930f0e324c4c8b691a911e14c4e8de8906a61f1cd438886870c8516ae2f084cb099a02742a585530b56231297cc8c5240b481401c52f18d324b8e7b78ab8a5a7112c91552cd8caa0c2295dc35508354ade13f8308927b08ac49e523d85b6078428085e1099a027491e846308de00e42d5c0730b554a9e0338840a47b140426584cd013a48f416d81e10a02133404e846522be00e2943c0671141232e465916d118d48f623c801b00c6474c462523b845a07ba91bc14f045a380a909c1270301483e34786c2a40f20fc2f084cb099a02740f082db0e762124462803923f6481608a827d061147ee280806323a70d5c1844e91981230343098bf690931bf4748483f8996133404f84ed09d602e4059883f013a071c42488c4a2a32a7c8b68aa2918b0b640ef80f2909321cc4249181118920fe17b883f22a146ee3769173865a40ca8add15b0c1e18546345161951245b45465151859e02740f082db0072232c8b688c71ae2195a41fc2f7107e195c12b809d03c245166b8803890971ad4559483f813e212c41f50298b16213637c838e9097071c167809d05b2077c079884d230245b4425484da30221327a5c73316493a4603980770b653a3e19686c4907f17840f0883e9c3b387430786151d22161c7024e1d9c3a3d2c3088e8e907f0bd404f82cf013a40a48b08735107e45cc01c92430e3245448a25173910246a4442483f838e02743a5883f05b600e241fc83f22e221aa8b0c6ed059e4544399910aa2b7319c3098cf0a2a316dc8855029865a40a28a7c5b50b6e29d28a2c72d22172aec8d48ab8a20b1ccc5314e1d8b0e38743088e00a1b3040c86c510381f2442a880c21f2289439e14090e6a07f082481f50c58206440a041c1030105055602681549cb3040c72c4815820a20526e9c0f91ba5379e3908de6a17f040c97850bd8aee468a853c09125a541b622492a2a0c304248fd505181fe429a1d7c103075d410618d90408153011c0544d2b80da34aa826c6ad254d411638a92b6a03f010491b50138a1a48ea803c0fd22011f3602287cca003041c8094fe1820a41427d5c03d2089363610d8d8c9eb7086c6bb4d19808a34627acc221216d3d4e09691509e370f448dd42fd821e0bf2402c0f710093c1e1bc83e28793059c1e445dd84361772781c69f0d3a23bc78180df01860304481802309ad3c0e34f869d11de1354269890300460312477cf291e8a030245cc05b051921f6342868f0931218e43e8f0310c622e426d88ef1e363c1a7a7c4d509a615c421585969e8b00840118f3f85be03c42694f1b90fa3c0c78d4f338cba1d4a78dcf1b10c53cbe37a85d89e5b076c2f3490383b623ce2f2870f07d1) (q (ReplayFast.packedGroup 6 0x3bc26c53958856164a455c571115617928c9c46d23254e4e7b78bb69157132c26682cf013a3d2c2b88fd111564e462358592a553019c45a48ab916245b403388aa9163019c4585267827248ea7a5c1e105b615c44628039016611b42808597022a4d325d3c0ef03350eb601a802302fd06461d6883f059e06445cb92a924cd232e5cb82d9059e232c05d937f174e46a48b68f4b24b62ed2933cb97059e22048d48f0d0d022f32440cb97110202ec1678ba70d321bdc54d81c724cd4e3e1b68390a71b1be42ec4b979ede2e5a9c2c54d01e53d2e04e81fb1e96188a465c2db0176232c9bfc02b27092e5e5d6937f173125562bc8038918f04e48e04191907e0eb416d8fa5059e4e0c5cb8a7316f24e1c9c5819117262dfa0c8c71b0e5a231c04e85c10b8a2ccc4aa854b03214e2e167916ca70f1c6c786925b22da1cb45c99035976216ec3418b429d37052481a4b799e1a45b43428bc494e70b6453982db27060b3c9bd8e9b22da2de274dc71b1d360b3c8b691bd17394dee8b68ba8972f20fc1d680bb05b622049bd88e1172e467492c81c70df2499a470cfa5172623829c0c1c722d123869c0871b24b61cb4470809d246e16fc2a58965032336142d8842b08ca06429c0c56924b22f029bdc2d914e62dec5d6871b237a3a6c5d0535f86b20c22885cabb26be2a9a7a5c5110aa24dea465d3811b0a144426c843911953cbe39183f10e852a3e21e92ae950b496c5534a738176027428e84d9005610ac6c285532715220616d82d9059e3cbc9c1888122162a3c542867f23524ca453949d58b6e2752440c0bb013a2a644408a8d0ad23d2c88593871b0a15042a8938b81e64e260e981faa70f10f42318a710b7616229c1c0bb270611749c0938581d613629c1c7130176262a9c0c09d08ba11bc01c81d703f53cbe1679161059e3cbc9bfc0bb22d24df60e381fa9d37153c3a48e9aa6f7074c0794f2f953245b454a4ea98e4e19ea5d3d16d23522e9a5cbcb8317271d244724ab39ede277254dcf2f0d312a168d48f0d156525ae5428ea915190eb61d6896b059e2a6c5c98f6f172d4aa69548698972f46a45cc4b93859e2e5c78686811725481639385a895372a6c1d6883f12d63dbc90252378b6e16ec5a34191832200e2902c2db059e48148d48bad246e27729bcc3ed07e24ba45795237a46e1a045e553778e161c142d452378d5e1c840a7927315e645a40e3936725d148167d28bcf175e277c2b4814f1e1a2f342c5890f013a18e433f91fb16b216f44b985b103221c9c902803895370eb41678a9b151a2a3e8d48a8e95370b3c1d6883f22164ddc54d91a90e361cb42dd923714e52a6e8d48aa524b62a6a9bbc2cf22163d2c71885bb246e29c29bac6af1fb14dce10b9343825a078a902c4370b512ab60a786990c561bd437b83910b1a096c21e865693ab1a64377872c92d70eb416c883f1f4a0b3c97893730e9a4dd4360d1a9155a4d0c4ea916d240a2e9c0a790350d8225aa9bad2f125c62c4c7b78bc7175a27742b4814f0b1a112c5ab92378a92188a360c5b1032606440ca86c103c60f943879236a6e71cec9b1c6fd26c54db637e85a8a6cf0fb43a153639ee616a2978d2f116264d8699d927724b62eb29afd04d15394d4e8b6869926a6275a4ead16d13a94d5e993872ea6ab49cc57953538dde46f2556d16d155926169258984a67f4b4426c5321845a07d2978d33f240a46a48b6925b174d4b362b4858ca56f0dac1f2518f86aa4ada7a5caa3151a496c54c4ea9951e41345434d6b8d6a35aa5a8c6ad0d6a2d425ddc6ad0d6a2eea425c6ad10950eb641f89c307593a6e1ac86ec9cab06542034e05a4ee2aba6fec039070e37e62bd871093871474264854301de03ac1ac89c2963b496c55149c3a6a20b6c7d2809d0dda1d244e18501017200e43458b1c9b870fb47e24d43953226545308aa314e217c41168e9b1a852c761c3809f05b22c741f28d57880e15ec0cb91be963b0b3c0e3935726a92c4e7b78b98938713b4966830900c64d121d6c359075926866fc8bc0875b20fc26c842b08720eb4389865705ee262e87b8500875b20fc58e898b04470bdc9b084d9004600d40c0842b00564d4416c82cf013a268407985010a96270c6fe8b1322da088c5bf8b9d13962edc5a18569029e16ec2c54223859e45b426c80350046060411189bb16f208b42f88dc31caa07ac7024223859e45b404e82d909b200ac07984371f4a4c84111912726c5088e1f292e904460dac0c283ac96270b3c99b8b13059e4c846ab84051e9537f657e8dfd170627345d98bc1168e053c22585bb0b1d37f66ab83ed138b3ecc4e289dd0be23f126fcc5f11759355e1f2870321ed270e26c936108564d444e182cf26a24d846fc9353013a0b6426c802b01e610e421b8fa5059e37f41ed91271aae1c4475489910c5e4bc26fec2cf07ca4ba4111836b030a37f24e1ca8d132a29845518ab9045a16dc8c785009343154c1618116931720fc7d2935109b200ac21b8439085600d40118181163a0c24275809d05b202cc079935904020b3c26d936707da0f6c2029127131626849af916d13862dfc4e5936f15c5270e4e18b7915ae386e2f892f693871b2c2d9936d1385268670d89a1170627349b8cae726df053c93949a193423ecc4de49a18d96136c2d9937113ba4dbc4d053719bee) (ReplayFast.packedGroup 6 0x2c7a748c2231cca38147a281e503021a2c16788811d2228f45ba8e8f178d3a4674882cf22da2edc3a486249d2308b4167916d029e23bc6c98a3501462dba747c26101460bba732c2230d1649dc0f28e6517730b3c44391890bc23a3c2d486fd0e4e1cec3a4879117713a3e99b874926da1cea732c887059e49dc7148df722da1a5c34c8a9f11921aa43158749230e19ea702c033006a3cfa6fbc9ef15562a046dbc44d069b028c2714191869a06442034b11845a355c209836b066e2c441c64db5845a3c826a1cd43072135ae1ac83029ab7275455c48c58c5e49ea43ac5110c41088e1118875118a06441a68d5b110e35a694f85ab8b5616a42038efa869b0374078834d09a60c1401180be83231d2c1ae898b06060c1402d80bf01ba043c0c84d5b8e1e17841f44d57845a0fa41f181c707da45c4208809f066e0c126a1c6f90b1933de08780be972f053c9364b1184b60c0a57eca7d14fe29ce35a8fe493ab2a8c9258a50918b1a2c46249c584b60e324e1c1c72311262e288851d0dd923fe3a48f0d0cfa2ad44ea8aa091c715fc0f085e491c31a64377872f171d23362bb92049197027c18448c995563c3455448c5859e088c4438577118a23248b68b1291932e2c7869205171123162bb88c5059e088c4438875119245b446585a90dfa1cec3a488cd089a235c4ee85b71399235e0a788cf909a1632466cb750b6e2d9a465d16d119611342c7814f0e662772465cb75119626da464c577118a0b3c111888710ea23342d486fd0e4e1cec3a488c9178e16dc5d948c991923c340a78bc524da2ec2466c8cd119e2f1c46589d2919f3c3434c86f50b12162c223814f1cca1a0c4e848cd96de26d4465c14f232923269a989ca918b088c44388c50e921cec380936c918b0b3c4409161118a49dc55148c5a2da230e39985b7153d229e1bf91fe910f10c428c84d291032abc8b68ab890eb076c2f288f30afe10dc16d84d3049a02d40fd41c98d160722424c27f060520fe0f1911e83932e4c0e445ab907e16aa423c3f10e8921161f88fc490330dfc20283e28393088c0e480ef09b210dc0638fa5103220fe10c821d1ab60fa240cc0ef09b210dc7d285ab87c60f9c38482170b650726063822310323e9436584db107e0f9c1f483ed0e061c24386837f070e16ac85b840701e20d3419784d906060c1433d842b04b63a1404f868f05820b0c0e48845170649745bf4845908a49745c48d6b166521165bd89bd161a2cdc2f8822d265e35a20e4c84503924cec92e8bb70f222ec20e4c8471c3a4974424935d0e66024c4eb8ba9039237da438c71b0e422f12424d25b1621211e4e28afc908b350c422925d153d211692e8e04907f031c11188191f4a078c01a838709b20f8c0788d5690331d2c1ae8303060a4d3c87a84d90e0600d41f483e306bf08640f14223818e23cc0ef82230bc20d7c039807701d220641f191bf080d206e1ac8304903323cc03b80730bc2356a2d5c4eb0dca0c121afc09d018e132c47981df03c213341af44518fba00e405c830486bf1f741818305017209bc01c42238996465c1ae8703060a0f8c27583ff032340cc46f40c78322031c41f822306be0b3c5cb88cb2352233a1afc2db2705088e111883f1102031a111c83f018e064416782db044629cc5bc938727162322111c8d711c22332063c191059e0b6406382231f4a11441af854f0b561b063a6862488a3031c111819101260b3c22886c11536230a360c2cf0322031c11187130e761d2422886c1012602448c08a9b108d1b068d4888688a3024c46b916911990d7e06382231f4a0b640c882cf06be11442d5c6c11ede2422228cf830e9a4d8a1afd359018d088e4249188818f064426d835f1f4a088c32287131032139c28884eb09b200d401184390302195c161898b10e2031c2d5881a818f031c0088093012236d46db8d9119ee12842288149028621122d5c71309ce13ac288898b059e16ac2b1867f11fd206640c887504461c4c441c74f0e7521d6111918f06be3e9411180b926ee229a438c871110621d48268886914f0bdc27691fc9033088c1af89c309b210e4215939a84470d7c40c88a7118a1444275835904460c22453c35f1032231428884d9006a078c27588a690332064462c35f059e4bc2453c0ef26c920661af88190322024c04882cf13861364215850105ea46ec9ad881b91c6235c92d88cc90330d7c167935125e116ae06d939886bf0b6c04e84cd231207841af87130e7616ac17b84ed0172451432b435fa3120f7c0f084cb099a0b6c0c88091059e027440d84eb0b561cec6068c01103200e4462835f1d1e1cfc60745ab8b56462240dd18903c2133416d8191059e027440c80390172206c39d85ab8b56229a40dc0911d22238c99b9150903320648b6881aa74f139c28885930ae615c426c53a5845a08a44b05375813a3dac2c985950856058401c48ab85b622ac9d293a09097212c7ec4ab7956e2ae49ba8ab0a74b02749bf93a51ed64e429d0c2db013a22ac9bf93a51ed63e949d053a5804611b405c93a389b2144428053a1a22602742c985b108da10ac7748038927b24f44d3539f804611b405c84d90a8614029cec0ef080d4dae4ee8b25175a4dac5e0491f845a247a9cdc65705ee14029cac09d27294e660f180df006a13629cac595024e4e5401c539783c6))) (q (ReplayFast.packedGroup 6 0x21ec5c9918b24ee273243dc87b029a04fc1118b93130a25ec4c3d38b120525ee39985bf0b6e24644bd8577234627444ce4985a316381243dc14d1e7e053409f84cb10f6261c5c9862f0d320b3c4818985131d261e8c5899090f721ec3178699059e4ac4481868f130d21ee1bf899110f6076c48183e5065610144b0cfad244d053609f8223029a258485e9186a37f098491e5187829e2f1c2948a3ca17b42f45c98b9726e145467148efe90a738a442950bd829e2e5c8ca85bf172642f44b249d586c638b24b0c223027e05340a7896113aa2ac62948ab093ab27540a78d5ba4e62bba4eac14f13aa45b416791ef1ab614a45034d5b86fe2904558cacf0d06293e9588a0e93ab053c265809d13aa293c58f8e9107fa077c47a83530841293e1bf8a351483053c1c9838f0dee1a6416782e705c6460420681c707da0faa4eac7490e962c7c5db89c3938648ea4b0c223027e0534499c14f26ad214e1e58efe86cb053c5cb91950b7e42f44b0414d829a0d9455c932914e2152c2fa862113a917d63a48d5a86cb2ae41b293290d0629c21b2cab11f8e16fc85e8932829b05341b285f51482214a526c32d07c529068fe84cb013a45b47f282cf0d52215434192b114aa290c436919711e61bf40ef8f6d06a616dc376854f22a1215652085b710a929067e38f6d149d214e55787af10a62aa2461d1f70e85214e341932914d917d64298fe5237e4514341927711ca29ac2fa8a4a90a729341f8924515521a0c5368aaf0beb16ec7b643658e921d2c2fa8a4114b6492c531435186ca0d422fac8c322da3f9416788f3038e17842fa8a5313e22a9c1f884108beb17d442983f11495214e2db822d0e7e18622fac8530bea10445258f6d0b7629ac4f6c72713c312442d4485393c2492c4f445f593da1044429414d829a17d252fd16d1fca0b3c8f786b514be1a0c9588a548beb17d48c391fd9fca46fe8dd8683256229d28ddc6b51569461e7f291450e5249dc4729151a56229ac24885770b51451693b885591ca214e35a8aa08beb2394461414d8e921d2c0a68a6324ee296a0a6c74906fe238c26584cd013a230c8b68fe5059e23cc1f181c70bc20fb40a68aa7082227c20a6c37f059e0f8c20183ed10320c643a4873509b6053420888730d6a489c55085530e521c443208039015a2a3c2804411845a45c41728410829b0fb442a885313d2489c35b8fc522e248ec07a85f5029a1dba461c8c3155d26de392872e932749cc4fc413f827e2c4c345813f04463dbc5488a2313132e3c4bcc26124b90fee7f286b515164aac3418a66827f0fec4818223027e26244bc89b7130240dc34589d292f31a2c11183fb120604fc4c48887132645144bc508d86da42328a2c9b91652275a4bcc97d12f24aba4c9c903119a264a4e8c261239923364da8b290f5e23344e849b5936a098429487330b0e48aa4c9c90312ee23144be498992ea26544c4867d0f5e264a4c4c99513122644594c44d22da138c1738e74827f1a2c11183fb027e2ca4443814f142e3a3c0519181038e49cc271844d223a2bb2747c52916d9285e0a78a171466113493989fd0b1a2ee62b3929e96532a044f780a31bee138c223868914e104fe345813e95fb0d8c4c54acf8f5e28e209fc13f07f6088c7b78acf029e2bf459480a3118a460427081f5038e14942f286270ace162c30a8bb6965314a45b74afd829e1d243a588f3038e46040518b0524762da2567ca19118a28d252ec0a313864602508c14f14221cb41c985bb04c218842aa8b289423053c5cb839304c22d92506c72d071e16ec37c86210b1a15542268a0c940328441168a00827f1a2c09f48e18b7629ba43cc72724c11ebe31986b50d2504fe09f8aaf05a718bc93d8a8285a31ebc8b6413f87f6088c4708a5d0e961cec4798703038e0f8c1f6813f0f5e299209fc09514fa27ac43c871b05a20b4c051874503e207cc27184e10e860824083814d027e11042848ff894bb238452e8acf0f5f11347f2831909c639d405180a104861ebc9004acf94ba299657e86832562299252eca5d14fa27ac05184e10a4a270c8b89359153d238693b916d0d2e29f44f58a9f0d52028c3a482ed09c20cdc9a343fb84461a2c1fd88e1159e462c4de4acf859e45b447789bb03b607ea470c3fb04461a2c1678bb9159e0b3c4704bb9859e1a2c1fd9160959f28845ae8e8f171523868b688e087f72ee43a5903307f6088c3458e29110e2b3c85bc995130226dc4e9903784c24a3a819c1db1df71cec38085e4959f0b3c5674e05a4ee272a567c73b0e021bf437f85e503b645b47868697206e27421fdcbb9044638143458f4503ca06041fd462b942e2b3c130938e87f71d2c71482cf110e18ac0a788ef1c52221c1fd4e9186fe0ff41f24e658e523bfa1fdc4090e761c0460f8c15184e2fcc2f2806f0a1602440e383df03de306c939820901f20c6c1fd48c984c239d2315cdf70d2e1a648b686a90c563aa44644bb984461a2c4778e29059e221c7328bb91d2227745ba8bc703b607f422685e50272159c2c64e91a2da1a6434b89d70c5618cc35481db1d222f125dcce6504461a2c71482cf110e3bec8c58bb90f2223344ec4bb9859e4d4c5dc4efb910e3bec79fd18b13293bee34b869922da1aa431589911192076c748c67b0e0e1792732c68b059e39947488b2522da) (q (ReplayFast.packedGroup 6 0x2d8a2d5c0a112663e9426a84d701e210dc2d58a85153916ae93b8a9f14f62a4c2b488e10b7629ac94f85ab0d060b3c7868aa09267072406388ff86b24a52470c44d0b11053634588ff029a02844bb8933029e3e944708b9309aa135c50b80f1006e0b7c74791ef24e636dc576497d8a9e13524bbc14d014223fc499814f12ee25f42a788e192fe23824bec97d26b225fe2948a2724b628b24bed35911c125de0f284d509ae03c40778037006a0b7c09f4933953237dc92d8b93154523fe05081e50392135c01a84d501de144428e88df029a008c0c081e308563dbc47f874913160cdc5929379081923fe9b58e1d178123865d2925b176523360e383e690c716dc571456d85be0f8a0a6c68b02990b4e3d78bbd24b62eaa0a6c56d03ca0b4c0e4814d01422e4c0a78ab110a9217e514925b145d21565db8697a4b62ea22b6c933029910461bf83e91032078a1fdc7af20690b4e05084d509ae03c4288851d006e00d416982df13aa03bc07881e5027d0b4e05084d7085610e401a84d50a3a144407780f1029a079446f813f059e3dbc169898b066e0bcc32b916d163e2ea434b85690ba61cfc20642d38e922ab48b681e51752496c99b414d81420534169898523fa0fea169c2d30d162aba0a6c0a1029a10243a584110ada18bc8b68fe514be0b3c958871b10aa1a0c42f8a69107f4e041f447c38df6071c1b583e88adb02840a6841107f619f434487330f5e2382208c74b15fa13520a6c1e501420534317856d039245b495887c30e36217c208868314a9104620892770d06239453544118e92104441f485f86d61bec2b4868314d1104616783e907c6071c1f6916908222a4a41fc9e724b627a23e1cfe50f5e2a5c92d8aa10e9245122b6c1e509aa135c07880ef006a45b4167813f83c604fa0a6c0a1029a1a2c1fdca9524b60b465c98a9e829b079426a80ef09ae00d40f184d7085610e421b84d501de03c47d2814d0cfa195c34482d1080e0f9c39982cf0b763c3453742d186fe0fa473582cf11fe262a0a6c7af240a2aa209fc83f07cd0286050813f0d3a1a6c34f8737231605341688b5d137a28840518b8b04c20bbc17884e1059e0cdc29288f3038e07cc81c9359170645c48bf8b0c85a33dbc0a6813f01421a6c5c789790d3e288a0a6c13f0d3a028434d8a8d151218bc1fd8a76814304fc34e88870d361a7c8c580a1216e1a7434d869f029a37dc0a78529142d05365b68aab14ba28ca050c0a105a22ca409f869b0d3a462c2b6814d0142275c44388cc8adb0b440a680a1027e1a7c34e918b1e06218c051814f11c646040e384e103ea17944798203020e10dc1678e291e8a134c78682ed05de06042818d2f1b2d0b46050814d027e462c168869b0d3a26d44dc42d1829a028409f869d0d361cdc8df8b6f0e362842050c14d05a202842b6875d889a3f948b686b91cea138c26f8263240203f43e1456d85a202840a6856b829e0d9622688ce81430b4409f869f0d3a462c0a680a126461ce439b8977029e238c8b682cf11e6071c0f78365114e49cc4fa43658c4a2802168c13f0d3e1a748c5814d0d361cdc4be8a13146a053c4c983650e362832050c8630d3e0b444e180a10f5e25fa050c44d0d3e053c27180a1089a3f948b686b90d6a217c73a858d04be48042b5856d0eb9270e34e869f14e62852168c69b0d3e1ebc518414d829a0b4409f918b13862ca434e869b14c9270e34e869b14fa264405189c2914f1ca404e8e9123de17847a29243114e00e24e1c69d0d3629f427184470d0629b24cec405242105360a682d1a31604fc34f869b0d3a25d44f582d113c9053609f869d0d36053409f92970d3a1a6c35a814d94fe2ca4554413f829a04fc8c5898f9ede270209fc13f029a3dbc5cc87af0cfa2e524c4c41313120bc2111c3ed1f8504fe09f8b93044526260f683928447088c0a6899d1386263c4f689e113122e624f0c9e117162c345c18261232e171438089592346473456d49e18f5e25e45c48b0b16fe465c2e087010dfa278459949ed93da290252cc3630839263e511898f0e65270e111813f029a2674265809d10de2a345448a59232e458438087031fca0b3c2f283e30d52077c1ff835301e6154c716499d933a270c5cb8b83173208b42e289590aee468c7908ada972f270c4c78f6f1311263e50e8a211446286c7f285c10d6a28244c78a1e9387270c520c7331731270e4e189ed8e6626224e1c733144526765468a89150e2a447f286b515161ccc2e08a67131f15dc4f6414d827e2e4c0a645f5845e18720a6c223027e05344c786890bea267439985bb0b6e26ba4cec9dd0f5e19f44ed498f83b61794385870f1f52195c27681fa8beb04fc5c985f4930f0dfc4bdc729078117d60a68713232e17d44bd8b250f5e19f4591497b930e053c2fa814d0d12263c939897b15d1263e0a789c292f70dfc4bd49878bea053455c89858f5e19f455a45f5829a1a243899197130a053c2fa926d26522be22fac14d0e2617d439d4985829a1a2493b932914d525ee389897a8beb053411185f5029e2e5c8ca85bb0d1248dc505919f148117d60a689850bea19f434491d90aee4a7a4c2c14d0f5e49dc987497b8aee4a7c395926123b121ee3959260829b21ec0a6897b231627724bdc87b029a088c4bd8987132e25e44c1497ba316275a43dc14d027e) (ReplayFast.packedGroup 6 0x28ae51789d115d1289e5708a1793a228a2509cba9176e2c7c70d8aee93f31c541bf89f90d1622ac506862f22da0b3c56783e904c2071c228938d0f5e2eaa506c7af178922ae39486410e21206e050869d1ede06445068a1711560d7c40d8597027210445098a15144b17c492c919d0de2071c4f28744942f25e43428ace942b49cc5744a13a4e62b82508c059021a02f2506c0a113ee3dbc0c88fa50d162ea45db8b1f0be24bdc92c8bb915dd280e71483e29403206c2c9441186fe104409383e893f31a749bf809d06fe27e44fd81d714023dac05b846d0a01280604e9193007210ac28081f70b2d27ee1f483e506560b7a4fcc51109b210e482249f78e2a27d634e9196936326c405049e18df2496247fd37505b623fa1afc70f0aea27841af83e893e7279c1f349ed88d643424f5c13f13cf0b3c34c49e587da0f9a4c9c62f0ade264a4f0c70f0ae615d49cb83ea9363135c21584370b25264637a85d290371a74276881a90830dfc822419181421c542b888bd0bca071c0c891970d3e1a747b78841132e2a0c47489f090833dbc050857103221c548cb869b0d3e22f4420898313ae0984317916d08a20b3c1b691ef134525fe29684de914f0db4228c39108a21932440c62f04c2469432648418322028438a91970d3a1a6c991869f0ae217940e388e3130a210445388810c5e25fc4bc92ab0d0627ca4bfc97913e922064fc88e91599210638a9197130a1ebc34e869b0d3e21048b682cf23de25e44fd484196d623a451847c38ae2164c8e4873d88560b46030847683e304e493941918d16028445e81910ae2179416881f1110226443e1873d0ae217945c981c712fe28bc13085711081264605088bd032215c42f282d103e226443e14881814222f40c885710bca0b4451a888117262c7c45e89d70ae217940e3897f176d220658f89d7038e1a5c5b7899f176d07c60e389f113622e4c4cb8aaf14c62a9c440822d03de07c409c82e7136b165c21e922a9363265c53181c70d2e2a0c553899f814645c24b1c7270e212106915845107250b460c880a105a2267c4b180a1117a15c42f28fd1108226c48b68791059e164c21e846d24564e5412d8761070a0a843208258936326c439985c1274e4d644e549638ae23f444b189e515f63f4c5c98b1692c715c44f08b930ae217940e3896303e648ec1c9838f14561bdc1738698933f028445e82d10ae2179434b899113ca15c44e587330b8a246c8d1899e9323064405085710bca071c34b899113c22c044748a02932302844f285710bca071c4da8b6511d228aa168c0a10ae222f416889e11321264e8d2864885a3064405085710bca264c1688fd114aa279c5c98a5a93cf170488242d1936a0b444f2c57113c32a3c2c949b58ae217940e3897e9327071c34b899312fe295c47489e28d2f1a5c26980370056008c9ca499393d229ec474c0a309c607cc228c43d0272165a0c8cf6f0322132c266869f01421c548db85710bca077c47188bd013a4e8422888e9163e227c4c948e9813a23a44da89d7109e264a474c09d11d22edc4c9c7dd1325114634f888914c62a9c22889969083019c7e8884093271a7c4c949c386fe26f620183e2936b1a7c58849938606262e12d925c88a311441c28d5692ff258c91d47818f5e2ef20c8c781014225fc0508191131615c47f286b50d0a261455f498b93262af20c8c69f01421c548db85710bca077c0e388bd131645b4167819123920f8c09c919e9317267c4c5899315c5267e4cf899386da0e3c09c91c89317499c8e4498592c649ca4bfc8870ae24a7a4b1c1390b291e067b787809267018c02f8596829b071c8d340a18142053458948df87e2103243ac96305bd217e34f88de829b1a2c0a680a11ede3f9435a82d290ab101c1f1414d81420532169c685172905367b78b8e818f19f43d78a8a81430284063869d0e6e053443a84d4829b0284063869d0d361a7c49980a1018e1a7c34d869d09aa135c01b80f105be0534077885505a647bc4bf898510be496c5948b68930b2d8c5948a2892ff18bc38d897f0ad2496c4c28b290df60db456549858c5e12c44fb497fa4ee2d845948a2485a71a1416948559ede21524bec44d08962caa063c0c7014225de41f935892c718f49a5493392662c7492d8bb3145a40dc5b34933975a49dc5d040c78142031c9b048e58be20fea41fc51112f91f0e4c1897913ad1cf64bc8a06818f031c3a488e50e791e06557868523763f9239ec0c70142135434bc51126b116ae5948a828b07018c23c42d385a6160c7d2809d24ee16ac74d87af22d2258c0e383671caa16c22d5c7af173d160e2c1925b0f5e2a822c1c7af152d0fee35a8780818f1a2c063438b888e16d440641c9854a3992063c0c7014207242c18569071621543178fe522da0b3c2e991690e7a1f0a1c5c5690e36496c1fd862f26ae0e2c39943fb87f61cca2c2c5850df5160e2c18a2912f221522c1c71b0b5618bc9ab87330b060e2e37d8587071648aa2d5d277173907260e48a850ad21c6c92d8a9f0c5e1a6437d82cf06d620fa0e4ca9324ee2a720a6c14d0ad2072492d89e9165229ea0e4d259153d053654a8a791652279a063c0a1029a1d2c1ae898b09aa07240639294829b053405085ab12661a5a3aec36b07c51a5e1708f6f0d2e2edc3ae8b688d2f0b8434b925b0eba))))) (q (q (q (ReplayFast.packedGroup 6 0x35c67e484f9099203ca595c1d703a6076c04c863d0c7609345958b009ad3125c7544b9f8e1a18f44fd4b09973e2c225dcd18b0aee20043048bb90e121cac9124bb98e224c045734bb387ca0f9c012838516392e9e0bf81f8974b2e649228b9497432e8c2b48b86950f16345c34a6794ce29d455385b51521299e543914f0b82299a543ca6b0b762a1a5cfc5c115ed2b5656a85bb15892e76854868b0e9d2e5e4b3894d0b6a25725bcc0e114d92db604b809d01ae039492b4b6b80ce20aa012c099004a2c2a5b2cae707c52d86014825905ba03ca58ecb1d16012ca604c80e101c6101c5854ab1813200bc4fd4a7181b229c2050c0a1213129c6075937f0ac613e24a3c63d04e6195a43bd16b21a229c44a3487390ee21cc5804a718ae222f40ed85e90a362ac24a3c94721a2119c5b08b111f6e2ca439985c114e12d864a390d108ce11ac5b08fb716ca19f45b58a710b82170c49a4b6b96ca29c45b5852d16da2ae43d78ab496db185c2f88a499eda29225b5ca83148b3db45224b65954e2ca6594892f0b8e29aa5b0d0d108e2117c1bf856f0e5621049278aa913f62c040e980eb165529c653889e514d12d5631986ab0d292d3e3568b3f8e461d02595c60b1ae12ca63998aa6963b03a416f4b11a2162ae2585c3e507ce026c5734b038132026c1f34b0195ce00e457ec1d713f52bee57d8f370c2a3a2a57dc6110c1e3a1a576ce891e6a184c79d4ae7870a0e1c01c4ae39f4a13545d385b2959f4e8c27f4acd86420b7a563c3e31f5e1c4255fc1531fd608d24a3c9470ae2076c2f488bd0a362ac42c94abd979e4a145ba4ab188d62ab621584d295531c4c1c2863d0e2129be5e18b6921622d2a4a3d0d108ce11ac537894715522ab44f28ab108ce2af4298852d167d2af654c8bae956311ac5b14aad8e261a6c8cb89e516c62d0458a852d0bea3edc4af45f58b8617d2554c94721a2119c235843d14de2aa45d68467087a17c45568ab109ca027c0fd81ff038e04e442685d4956314c42968b54955b11ac5ba4aa98e261a6c8cb8b75175a2c945ab85f10a5a139430d809f045e07fc0b48970928f43442338a6f1552279439985c50b823edc4a34aab8c661ad48fc8fd695531c6c396894b8b8a17047db894a95431bc41f686950baa233616788cc953f1cac77f4a6f94ee4cec7b78a6f14ba2f0a54cc6ad0d9d2a560e38a8b859e2a6a3aec75d07192a268d482cf07c62a161f68a32950304e49a04a7f8d5e1b3a53ec37f23e929de7b78ba294df29bc99d4a739ede2da2537cf6f0cfa1e02536c0ed04420d9a532cf6f170d297e7b78bae93cb17c48ce9259038e1bd437886990e8a0b3c4f24a5d8d5a46a45198693059e0fb437a83e714af071c2ec4a418dee0e32519c6ad0d261bbc3a1485387fa47bc3958852940b0cfc4c442ef87220bbc500c09f24d127e659b8fd3173127be1f692e889c314c405184e093a71abc36849b1867e1b424cfc039070a38f24cad1ef07fa45424c0c2e9072525de0e38e908c57016405e435f8c5625dc1af48ff84c2473457348e98be21d121afc35f0c5626c21afc19101420d7c55c8aa3222629021afc0a10c5623a434e939f11fe0d7c34593a1140123fe474869d014218ac47f48e98d160644050862b1f4a23a451e8bc704c24734579856f253d23a62b788e90e6617142e085951fa2252c09c91a324e62b1a474cfa5145a2ecc13091cd253e2b9a34bc2611b9a0e4a1afd37f013a0d7c16d8f6a8c57028438a862b0e9215c42f291170d2d22c611581ee8c5702842b885e5038e22f40c887151162267c8cb869f0c56265454088e913dd18ae2b885e50e2a465c34f81c7117a27e43158b7513ba23a451e462b8e2a465c34d869f117a18ac4e9898113b3098477891c88c5715c42f28715232e1a6c34f8887038e1ccc8e48593027210f431581ef0c2a137a315cb6d253e18aa4cfc0a11162267c443857111c647242c980610856134c078824d05b635a24cfc0a1032222f42b885e5038e22c44fc89d916ea2774592899f1479276605081910ae222f42f281c7116227e444391c90272281490289d8940b48ec0f98b03014628124fccb67139a23a451649eb93a22bca4ecc79113b122c60c880a113ee15c445e85e51fa222c426584cd11c60274345933b13d611b42768039070a27e45198ab914833f4c5384a33887a22c42b885e5038e1c5404e8a33239204e45208a558e4e38f2520ca4113ba48ec5924a418b821e445a74a338e662f1c98f8a3c93f31a740ef87dd1e960c124f5d1dd014111461308450903709849154191832225dc7b7881b13231ebc3428ab4903706447b7881b09ae10ac21b84d50a3a144405089f91322217c2cb868b13d60b3c5bc4a318c662f124f5c69f06b203bc078830513d607dc88f49eb860a07dc1f349918322206c26a851d0a2227e442f84d7006a03bc0788f6f027e0b3c518916d26f62edc4f585f1132128c60c8881b09aa147428889f910be03bc26b803501e21a7c2158439086e028432b825b0b2e04e495989ea93f33dbc3458685141a25e4567481b9ede206c5538191014227dc5318a9d0be23e9497b85d31772294a40dc81b13f21a74050819111ff4e7c9bf88fe93f3206c0508f6f032215bc4fc4a2b95c20fc458a49f993ee27e43458a130c5e289c51589e108a209845038e1b13fd) (q (ReplayFast.packedGroup 6 0x2c3c207822f160e2572525cf6d14953cee2c383929e6f0db479acdcd071d280e1bf8a031dfd2bf60198afc9e5302dc0ff416583b613340b28ae69e1b1c8c7dd86fb07da4ada760c6af1d813c0e1c389fa9d1f017c8744e8ba3e61a52744c58f1cea04e412d839e9d0f08bc7904e6b8be20f8c1f483ed038e1d14732c6f10ba939562f88618954317c431786ad0e8e2a843a04e3d8b72052481448cd87da2332716d0d1087a193a70dc1490725381621e864c9bef1ab45ce4db78e321d126b8c26105dd30e69938744977303040fd4bb3a48227ea0b2c165016e07f2277c1db15622b2c53685e709de07ea5cfc261071a1bdc3254b9d8c5e1a5255ecabd13f52e1629f938496cf09841c64b5b889620325a4c14924e529be226880c882f16b42d7851f0c150a2e0fc81fb04e701640bf401984e600640ed8b9f06f23b6c1458fa913f63e4c01b8a6f2152105c5ad4a6f80320de40ed8edb07d20cac4fd8b49231629bc5bc840696b7076c3898bb89693076c20092a501be3ca484d8f2c968f170c59d4b4581de157259ec1c724c52cae2c58139078e0e72583c3d523cd0066346801894bb0de47ea4a4387a6479a30cc5b90c31031e28d84d4803300641bc8fd5018d27e62bc871090ef144426a4781838e49521c5c38b24a9031e5ce80c68717071c1f68eda818f00641bc887707161e045c18a89170a2aac0634781871627e43c08bc116ce2d1c91b90ae93f32cf49948ba28f030e2c43b801906f227e49948a8914861e024fccb490d364e0452e438b90ee00641c58b0713ca27e21c5cb2b26260e2c3998bac87174c4c3998b5707162dd2595c01924b60de41458bb30b6a2cac3998b62965716d4223873316552cbe7f487da96572ac438988db165616242b38aab0e221c9c5d54b0796fa2c1c5978b5b0b823db45a283c915a52ece93b8b4096932d1c5448b4897031ab43694619845e186258ec379156200e458e80e9080e3c1a145c17105160e7a5b6c05d03f92d1659789510a5a17d256fc6ad1e5d2b2e1f491e107c92af60108033174d2ade17384e2952f0c841f14a93867e1ab43684a7b8b6e1862139c27310ee006434581db14f63a448c585ed1ede2a4c0ed8b9f152e2adc55e86ad0e821bbc3494abd95ea3eec1fd872307da2f343a083e707ca1aa4714870f0e1219ec44385e8956f2f3c55e9305262619fc5e54a9797322e6c5a78adc95272f045e18b4f15d129ee13980192316076c5bc8a7b254a035c06e8a87880e0d9a53dc1db06fe27ec537c5770e562aa2534c51b09a529761f483e5065630e2524c5311531291e1bf872b07d238a4522c3cf1f95290e33e8bc285ab090c3ab87c105a90066346801892ff0f5c0e2496b845e104a063c67d17010066139801910ee299c0638a8314ea2a448578a9c818f00641398877018e299c4b58a49148a42bc7b68a4292d7006443b80c714ce3db45234019818e09cc43b896b003249dc92d8b4116c6072e223897e803321dc4b581e514ba2ba45b48b4b11d6239c5d08ba317822a7c1b684470e46174c37d84e3150e083c31b8635008a05040e587a10031297653485bb246e2cf452e87af169219f45a24a699eda2b2c56290af15bd25ae532896b165e3f4c5be496b96da35c2063c87714de299c13980c712d60dfc53d8a69153929ee2b492550b1629e60e3813903f129a653c8a69088e3f1c2c48bb3152d25ae53d8a6b215e2a4a063c877151a031c4b54a6f84e63dbc5374a9f974217645d14a6f90ee36dc55b8e91153e071c1e688e514de49545b18b4112be111c9884ab790ee36dc1bf8a6f156e38a46fb89fb004200dc16e847510ea1a6c702856903f204e42c593130b6a29745ac4df786fe071c1ef925516c62c545a0852d0bea257c0ca9070956f0dfc1f483e3038e0fb492a8b6316822adc22385b510f6159c2c44a6f96d22d2c5e084470f0219f45374db796fa2e1c6b8c9e517312a7e8f78e2907fa2a7a61cc87505be008401b84749767159c43dc71310f52db639985c1165e279459b4b2b8c7a18ec58048e59ae22e5a425c5b70b7616fc4a442738d1a2e741398fad0e261a848cb90a910ee2db4472918b0aee4b2c30485e90ac613344258bb307fe105c079912703f2009c0388a71838605fa472cb9d04e621dc237868111ca29c421e845d17660fb40fc81391ede4b3455b4a718d421c4c8cb8b6d08de3eb45cf865714e23ea416082bd0e1e2b9c20d83ff080203cc2648db691cb1a047b788e490971a8405b91d284e7076c139846f8d42008c05b846f159d09ce0ed87130d422e748cb8877165609cc425843d08c61a044298df714ce1ccc5538a9d157246ec61c8a529bef3dbc4728df71c0a15a42c48ba50b6a4c4c1b6929116a538165d68b41175e1ab49444df795d22ef45d09319178123965ca8b8716fa23945cc4d718b7216f45a5484b8d42195c16082bd083509ce38986a1173a465c43b8273087a118c340884a98731c8c2f8874090970ff41f681db10963dbc55b85690b122e941f68d710b6a2d6461c8b529ae30fb45e18bbd18731c8c61c4ba595d216d45644ab7975a49145d5484b9ede2e92139cb9d07fe2cac0e981db01321c4c35091970cae096c346868104e629c458085791ae236dc27581ff02720fb40ed87130d422e748cb8393156e212c8854db79ae213fc21d80b1210d) (ReplayFast.packedGroup 6 0xdac387845109dd26461db83790d2e2644588469783220edc1bc838506d61c3c45e81db0bd2181c34b817314da1144433937488a318bc2284a6d91124dd24cad24f06fe0e1c1c2870f117a076c2f4860903f22a1c0b980e901ba00e42668bb88d2f165c0fe84ed1e9d0ede7b78995076e28bc34b8a4694b31c9c388863f8c7e38ea523cf6f0321291639981908f031c542b881db17661cac3c049fd83b60f9249dc93b0f0126567b7899493cb116c2cb4995876e2a9c1db8191178205d41cf825b0c5e20062b7880092c3071c7e6495b9eda27f24acc3cb132925461e5874b14b10ede7b783b69277076c2bb918b07ca27ec2f486090c0e100c014803712c2134a49bd1ff11562c023c0c1db0f02462a1dbc191076e1c542b785f121620f945d983ed1b6d229e130888187260e3409c86f7100338142cb43b783220edc400838b153a28a45d682611102214c57048818c5e15bc453480183221c541db88010ade1cac5d981db153a28a44408bac90030edc40081910ade1c541f48acb17660b3c5bc8727117a2eac5d688f38d6a2e72400c1db20711e063048aca876f1e040c89277076d1e060ba839d07a205d41cf8fa903a60e7457e827105020f1c58e85730b2916ae138828100710ede0c883b7148642f42d589591eee2b6a2d5c5ab076d1ae62e28e308b57262c7d143b7876e064438d85ab16f62c342f8874507da0fc456d83c7216d16ae1db81910b560f2439985c512a22a844ad8aab0d0a255a2d5c7330b8a24ec49b83f10e3623a456943b79562076c1f48fa913f638a42d583b687172ac435c40a18d3a02842f685d285a70fb47a54191803206445db8bc705a61c3c1bf82ef067b2bbc5e391a10bda0fec5a78bc50d0a2f22169c19100322edc5e382d305df27945d442d391ea076c1f283e913f600dc8c5857716f2181c2f4838b242106460c88a2f067a2a9c130925d1781064619e82d303220bbc4f88a3d0c5e1e0438787030e121c341bf89ff100228a42b4908c900328f443481db234217a42f687af147242641b383e7065a38a45a7867b147e27d44434781900228a42f887811d220f9484c89fe900321a435cc1db07d23ea44fd8e290b57076c1f48257006e0f94200918b0aee181c2f48b6107173eb426942ef83220b4c19e82ef06fe1c0c1b5870f16ce2ae4529862f0e460e2c8168a9c87172ae48d085ed071616aa2c2c3d723350bbe0c882d3067a0bbc2c28bad0be249540e38e9107ca426457945858b0a4e2c8f745858c5e1ae4130916d059e39ac570836d0e4616141c846b994a62a743c085f121320f92177c1db1d220f941f685f915722bcc13082ee8bf3076c9c583e8871727d45a78aba832306441c58a3d09df2794514438b83220cf41c5837f13d6279481c438b85a60cf40c8838b15722eb493289d124aa25c457981c7148d0e2e169833d032217e41c582d3067a064427781c724aa25e454e44ef85a60cf40c88ab107d23ea44fd8e2909dd17e64f28e7504c22a72277c62f07d20b3c34a86a907ca0fb412b8aab1f5a13bc2028b610d7217c43a287190de635c42fc91ba8d7335a45d545f9892e19ea277c3e9059e40e42b485f103f63c3404f847d14a5064619e81db02ca0fa40c882cf22da28f20b2c1db0e1e0dfc1c391a10bd220043038609150e03a406e828b02ca134c0118bb883230cf40ed8abd07d238a40c88ab913a22bcc1d4c72b148906460ed83e507da0b4c19e8191231607e42f68139071611343a286f10b190e2e4bc8a8283230cf455881db07ca0fa44fd82571c523ea47d68191080a4b2c5b041919562076c56584ef14da179c81981910e9d0cf61bc838b067a23cc8bc8fa9038e2a7a19ec38b178218bc517837905a62c6c8438ba317422aac19e8ae91f920dd69c08fa886e71a74280433d91d61c8c1f892f71e5e1bec8f6840d081e17e435c837306ea0cf497583a91fe6067c0d3858aa10f0de41dbc1db1f523e4c1e3837903b62ac45658a6d23150e2e16983b711e642f484389ff071628a2843c2d3076e23cc8438bad15e60e2e2f8838b1f75421e16983b706f2421c8bc87811f51421e16983b711e645e412d87171cea2d8c4fa8baf1e7f1ab47e94e558af218fc4b148f386f23cfa1dbc2d311e60f241db9087164a2eb472a8970a10f0de45588aab21ce49540e39086a1cf1c5c46d8bab078e0e6c1ce90e7215f15e48ff50879f523f261e38f92876f0de438b81db1db63ea47c983b70aee2eca479c2d311e63f2457989e515c13f261bc9087164a0fc47e45087a10e4e2c783508791e60fb44c58379073e04e40b38723210e103c3a2822f0be2257a843c94324d62c52479c37903b63b6c1f483ed059e45b47e442d394460b4c8438a9113a2214c56e42ef83b61c8c1b682ef0e8a0b3c2f688f2a10f0b4c5c3908716fa42bc56e90bd87fa0f1485bc72b140542be85790b1838e4672857c5f11db642661f68fbaa10f0de41698f3f83b63ea47d142d3970e0b4c5488a2312f22e62169cb9906f23cfc5be8aa117362aac1694f3f86f2076c76d83ed1e7d41c681e853693d727ac55c5039944e2a7281bc72d0dde192a744c44d1d1140d61bc83e91fd70b3c5ce4fd3a4ba1b441718b9c9f932c94207822f160e25c249bcb07126d24ee583893a95a72b4c7b685c5160e25427e1c97915213d2e1e38a029e7f))) (q (ReplayFast.packedGroup 6 0x20e650485c7124920de41c89eb129627ac41b89d11e7e2bd2551c01916f2188a550c72307e21d1454fc5ed0c49293e130922c946f0f944fd8a3707d120e68b5883910ba2a7c5278a3c953f2a7c5798bcf0d2e2c9254fc379014245ac41c885d160e3cfc544cb590b7a25ca4c8cb9912e216f45ab4839a2d60de400c85490c4621742f68781159620e457992f7164920e60e3838b1071252e5038a3f0d5a264241ccfbd1295031e8bd8f06814300640508715018e1d3439d8a890d4e006438a874d0e76493c2b791b30c5218942c985470ab21b943c0931d10712a2605080c714db006438a874d153e1cea52ac5af224616a24dec64303a607dc921899f937a2952063c733018d22f621e90d0818f29b405080c70e1e0e141bf859502d205cc14683d91d6234149ba8f24907f076c2f440c781421c5400c80c70e92445c8d7856f02e6164c41f872b217246cc23b483f94da028438a80c700321d2488b8fb7117a0f64314883f1e49135e1748e22818f29b405087150032031c1bf8ab115fa46bc2b7838b0e5641140b9859317664c2485c899f0c86074c0fb914d0d7e490c1f1840314aa135c5448a3d15722f3c5e582611d812a2675d8aa304c22a2451f4a5582ca288245ec0190ae2076c4fd8037117928de0149210818f29b4050871500322a848d7856f1f6e0e2c0b981610b260f6451b8709018e3c9251bc43d13d62ac4551922b1a0a098452a8a371fc92a8e5448aba954327ac38a8aa115622bf48d7856f1f6e444c0b9859307b24aa441b843d14aa48ac35f8261146e3caa550c70f0b263f448c9845b25522ca45734a9fa1a213c431448bd917a477c2f44a8d81ba036c2034a879472098455a4937956224da4f5c9eb147929be2a38559244d29b68b580a094a300a416f493b803223263a683fd257d206e1e8919a81431ccc05043758b560e6a050c01901421c0c1bc83750e92445c40d8a5114da23245ba8a6f1759232646491b312750ede22683b694db2a0c5378a9c903700645118b9916be2a448d98b3b0892206a528c74903b64a94523c5590c51232651488c916c50dd61ba80a08d332e6494e8b9a86eb00641c5837f06f21a645238375144d291e55c883795763cfc4f8469994462a444e88adc867b43dc31440a1803202841c58699106e2eb42b4833c907303cc1ff8420906f028434c8019071620e400c838b106e24ee5378b5b165920e641b8a6f15561a1c5b9483794522d8c73a82611d122a7234cc0a114462d7c5cc862f106e2cec2248699156e48aa41bca891fca2e6c35a868317290e2e2fe918a81430064050838b106e20e4050838b0032265449d854910e615a49588a46949728fc1308aba948f18bc53a908d10a62b224cacfc3144520e6050838b003220e441bcb99175a24ec2a488369073028438b89f50b1600641c588730ad21d34928893b09ea20e40ff493b901a0062439c80d0a922652406c74d0c51162e4398a22814324ec42e80a1175a0dd62b4858b02724e040fc40a190ba24ec00c83750e921a749288a470ad2292c406843d089602845074a4b927621741ba80190d3a1d249288a470ad220344bc843d0896028453a4a4794522a741308a4725a62d02523d1b300310dd642e8375148b4ac45078aab0d0e28e21bac93b10ba0dd479f8a2d92f22aea515c85d1276006454e8baf04c24734570872b245a2d042a4833f153a0984515809f05e128ae00c8a218c4618a430187370e6a4cfc27e437586ea28a451f86ad270240d24c8cf2f13fd0dd600c83750a4a15244c889950ad216242258b8116b126569588b4093234ac457f437586ea236c2b48b2a91b71cac38b8afd1562236c1e3839d07363ea42d581f725a242e427d4375929615a42c5813906ea0e7a4b4c4f912b71cdc314494b94562b845d7892f8e46478a47fcf3f164d217600c8a23173221742a788739e7e2e6a42ec01910ba2e6c3a4862890bb288c79f8b9890b7377475a425795620f944fd83e90766095c5b048398272162a41bcb5b16ad1e060e98b788d2f0fc491144ef956200640ed89fb1f5a00a407984cb0bfe3cb21dbc44b16590cf65cc88e116e90bbe3558fd282cb15442a080f280330edc00c9393076e00640b28bc705de16dc2e28b8b1f6e25a2177c019076e05943998bc6832318cc34a41659ede00641db81650e1e0dfc17783b700320cf20b2c165076e00641c582ee82cb0edc00c8b1f03220dfc577872307e205944748ba883230edc00c81910f020bba228c59503e22bba1dbc4ef076e0de42288aa3145a0dfc47f445189de0edc1c383850e1e291c22886970b2a164c0b48173087a20dc40d885b10ba249c01c85c708b2282a41bca47076e1c3c34b859502e605a42c9845109de0de41c2892f10e6171c22c8a6a8d2f20dc5238697076d20de1db837909de11441bf8a4a88a313bc1db8379154e1c3c5238a2f06d61142277c3b7070e0e1438784ef132a256c2ca859302d205cc4c8894b0b8a116441b883915cd2646485890712e200e42e1845916ad256e1db84ef132228841bf836b071a09844ad4a21932213bc51e8995076e1c3c453499189de0edc1bc89911571265627783b706fe0de40c88a450b6e2a3456d89d1144126461bf8f6d14a1031e0638ae289df3dbc277469786d61c3c7da859482cb0de44ca816489df264434b8191076e) (q (ReplayFast.packedGroup 6 0x44b2325c62f1d6a192a7dac06315f13dde27591da9e9f0f9438183e701361cec35283669e9707dc0f14f3f80d2419a79ec67122553cee01f811d03ce03fc0e68d0b00f936be1098dae9e63142c9734f0d8a0a4b9a4c2c09b065203ca44fc11d0406073244bc61104124142446c12d1eb521ae28884eb108b02fc01184d28f1300fc3c44707884e127c2c3844e83e314c430d40e9820201fa073c0e70e0e3d4407485b7108a21ac44b872b235e07c4446484581d21cac393915f0bda21143c8889081d31c1c44f915f0bda1cac97b889281cf1c1c4c2889f01d603a4073807700ea1cac39392a9112623f420383f11e623b6432e8f3d0d1e1b1a53dc1090825261638c872c90df14341208e028e6303fc119902500f91c1e398870711121cac79b88928e0f1cc4393872b0e0e21bc3c88985112121be3c8887e8e633d44398888924ee21ba398cf511e761cc48af85ed081201cc038802700363cfc0e1817f105e29ec2db80671c32359c71b814f1e193cfe1eb9277105d29ee53d882e8e633d4479d87190e613cee7a8807300e2234c79d880f107a16e456d4f3b80e601c4013801b02fe3cb61eb81c29e1b03fc10282330f4e1d9c804807d000a062a760c72b078e4bca75dc70d0e0a0f0275acb9d04b60b3c1814eaf8d4634fc32b4815808a2052756c505217d3a8618990609b7b067c6de4e8981764552739c6a523f539ae35091ac815303ec05447cd81f21f3271dc1a3217538c63a691d69c4b03fc7504e05828a39ca6c4c06b1b11380e32e9015090137e6255804300f91ede3db876900f6001c14a4def834a42fc2528f991016005400292209bdb46dc00c49819302104a1adc35b069603ca6eec053011d374603084749b970b641f34b838bfa2e0a6e2c19503812e0e91b8b370b822e0a6e1c0ed01de1b126dbc097013a13fa6b8c099013a17a26b4c1970b5e2ac42d64d41832e0f02521c99d148504de3838709026d009604c809b01c2038c88f80249a3f042c0604d0da2b203ca685c79d0ec929462f185e922b2086c079483794a220da5dcc12b03f92e960ff81fb024e485a5d0c06102fd2e5e01c81d716152e2e2bc843a97030dfc43949f98e5627e25bdd2d90dd92de62fe918896b737b469a92fd1a152d1e22f92dc968b1c9c6fc4b3d8132026c1f44af9813a2be2595c60b1b1a2ca611083e4963b2c747768dd105ce3aba58ecb1d05c60ba46e54b1d9b8a0b9475644e9933a2c420ecc1d909d12c462bb92b4961b426c2f34b0981b62d12583c049200d2c061bc839c95fb085c096819a95f310ac01c4adb95b6380c6f78d0c95c7062c00687fe95b72b5468e81ab1c492b560cf81a11a812b4e21b84d094a32b542e08a508eff1d147dd877e95734c048af4ab786661b22558c51f09312a8e39191b09513133427c4a618afe07645308a6d94d217a2530c5e30bca134c0ec824c83ab07542f24a5195862b142db8ac8949f1ca44ce8710948b10a45154a438e5637e251bc15f007128b650585b7141128ae1bd837d007126761c0899c9443017486149bd941e28bc2da8a22933f03bc24c499d870600e24cac995128a171459849958b7e16dc4a4499180da347a49bc1b1218923964728b97168e2e1a47fc5a50379236e7b5803902c21652439c72b1f9521760b383a0906f2e9456e481990322bfc58785b51635206658485bb0b6e2be23bfc72115e11a66037877e8b1704a4095871089df14bc36b42d38a5a0b4a274c57f0bc90b4e22385b51e91095e1ff911a816302c449d80b104ae00643a686250f0217b431485410aa2493c6e18421083e0b4c38787030e121cec27a81fb03fe3d4c2d7834f20a90b4e21083e30642294483d425780320284058874d0c521524536825705a62e6451e8ab9149e2d5a169c3791486264212bc01901621d34312838b0c52153c3c085ed0a821544536825705a61c0c34c873b10e613d42b481fb038e1752169c019071628dc4ca81c71f7a21ca12bc019014202c43a686290a9e15242928a6d06f2290c2c58a99151102c600c89eb106e02c438a825706fe2ac400c91af0ade1cac82281730b262ecc984893708b626f2058c2d3203a3dbc1698bcf0032028441b82570e560b4c0588b9909d20dfc558833f120e2ae41308f6305e20b3c04f8819133d13a653082611e76193a169cf6f106e0dfc1698a4514450b4e42e80a1106e02c412b837f09d223fc516856906fe006419f82d30a4a2e02274ca2b1629095e1bf801903b6095c7d683e913f60f942a0802913390b4e20683ed07ca2cf4311425783b60fa44fd8aa305ba13ba058c37f156200641e4825705a628f44338a3f144624a4356872b0b7a283c2a48a210c4602c43c0860301e6100c7f58f0685a7095c00c83c90e2e0dfc1698b99179e2c944b88bad0b7a15a45ab85490e5613a2169c3c905a6217455b8a890d5a236c55ec5250da5236e395825700320dfc51088db0c4602c42f687810c063ef40e38a36956f2bfc2de894284af0dfc00c81db157a3b6c7d68fa90a82101412b839a85a700642a48abd07921c5c1bf872b10ba3cfc5938973175e15a455b82d3081d2af61bf81db1db62a8c20184ee89d313a455bc1ad24fe188c2c687370c0610f499f84f8906f006441b89eb8e92252e2a78628899313f481084c91f2120de7b78836907320e42dd85bf1245) (ReplayFast.packedGroup 6 0x1a1c16082c70f9a079415a849b033a1c4c38a8739098e017445d81e71376458c78c847b01ba037c1708303084a296c01f80810ec61dac3ec87cb24b22a966558c4b201a0f7c6644a5b97ba2f6c5f3886f0d8e2fc24ddc8bb09b613b45f48975807e337c67386150a0a436245dc05d0e261c546308bd9007e02043b187d924b21d8463147cd827206f48fc807309361ce425a84b90b4625d426d84f90a3247ec4dd87cd060602cc45d49bb98d2317c5ec8c65009a456c28390d892eb079438088870bc64dcc63181e718991f3639a86290e2a1f3453289178c22185467747cd8e6a18a40f281390e2e161c0a78e1d195225d4552833f14b51d86276847a891f13cc8b14065833a126c0468139038a123c01f80810eca1dc403282c1058e1d8460381ed18c51d8663c8c07212e32b2247c13903fe1c4c39c871717b22f4434382c1058e07b45ed830917be1d841748791130501960468139038a06f424d819d007e02043b28771122e019470187cd091e0b0416385a3180a31dc84b8caa891f00fc24d80810eca3fa408e815121ca1da43d4813903fe1cd43128c3f137612d45fa8c0480cb04e40ff91f900e61bf43808217111a04b42d4848f091a1bfc38184b5056a0b0416380650972045c5b08038987f336c44b8c5e922f04e40ff808d037a1bf4380847f122e22342d44917833a126c01f80810eca3fa43b88139011a071439a8e030f9a047448b90e50c52149461f80f709be029a61fc4bf1805245e701819d093600fc04087651fd2023409c81c50ee21f3408e815103fe245c2c389bb17ea300c5fb84bf040643146044bf5a63e388a4ddc7131376275a3e6cc3f17ea0b0416387cd18820ba46224917807e02043b487d302721c542e6925f122d4966212842b090614146735257896a2f9292ac1031bf1492e3b492278fa646c67b785cea1331bf43808fcb897216a223ec68f08f92d0e39a8a478c0a18924a5c7150e2e2cec53a814f136511f68fa8fcb1686291c09c87130e061c5c59e83e507c60b3c84c86050c0617f407982d9129646c42d1934303fe027c8c08f6f169a29d423e8a0ea1331cd43124fcb9686291c84c83cf24821bf4381870123ea468c7e58603065e489a920c7350442189284cd09916861cd431290fb87da43ea4a5c7130e6a1c544a58472a30346046698cb9094e0b2c5f25181893e12b465d82cb17cd42665a187130e6a1c5431286290a8e153c239918119aa161c38a8add0bda42625a1c1390d1e2d0c8d8c1bd059606fa5a1c715032a20dc0c2871714ce1c8c2c291b11031291e523868f1685291e39a8a46a46f1c5c38a8a670e2626f41308dc5971e4ccc5db4b438e2e1c545338139010e2d0c41b8585103206f40c28aa296ff16ec5bf4b43879e3712599cb4326662cca5bfc5c116fd48b602b90c0a44b1c4c38a90c0a4431c5c49a85bd14e9481649a826112d9480638a8717152225740a189c0a3fb27040a48996a3f7064c0de49bf8b6e26fa4ddc7130e2a26ec2db89caa3f31c0c59e51f58dfa1c0403980770b5d47ce4b78149156947b62398be4a3c3013438351df892e16c2563c3e10bba2b1a783c1271eb5088e18182231e0d476e31784b0a3af0cdc32551d3886e176c26c50f185b60fa2521c02121e127a6080905693c7290c01c497593c625d411689e89653086c59451bb8aee2b4a8dac36f071d08e63098238a35b01a4080830d01a940462058311202100a601b802f005200845b2505fa0be415a8d4c56f157f1cac0ca85ae9333046c1028abe922f245c4cc89ad079e46d268fc0511a3d469602d91d0a33f15bc8d15193a35e01842c94e598d5a1a52727c5231c5d36ce8c98e4f1b6518c636f86c287df0024081807f0eda1fb43b587cb002214243668ea11e7e39641f7840e88870ba400b80090f661dc43ad80a904d218c4221864885af0b5c355881ca33701648e85195824e04ac2f2519383da36ca799c50d1e65462607b807e8f0b081c0838784a30f17c473287409c07380c61f81ed17e9380e0f581e717ed37ce6f98da29bff0b242114df39bfe07a46f94dbb8a1a109c24f8e029b6736ec0f38db2a30317f426a5161848e14347014e4f83d6393a71bc04100f938be19986c49abb4bfc0d881a51c6d344e68981b1034a38ba689cd13034e35728a8c7151f05453e0198178a29b00c423b5145807a0292896c1230399447e28d85df25a9376e6ed823c8e6308140d28730a23717440f1505fa0be0d0a888c6a305bd442e1888ff4a20b1ea411d50fb8bda3f12874c31b0ffd439e3d390c38fe6172a85fc03d00f942f606d80ef0abd42ee2888aaca16f028c494507d803e41f23dfc24305c61efa83ec03508ed0626102907d031142c612082948faf1f5c3bc4f7d843e3df257dc10721f52bb657d8aec9f43014c7d04bb180a605fa5c4cbb1171216dc5e2503b8022005c81d50a389464442848c42b14d1423639b8302a10f1a7c18146b18d62428a833c5e50bd2146c215825716154186080930d00fd40e60319091051940d6031828ca06728ac01c815b07393f060ba8fc0a0431c2c2f285e9087229a280ac51b09a13f4e38787090b59249e7e989270b6e2492803ca23145e16e44944fd38b8a16fc50d47fb8bf607343ce87fa9fa33dac2c94fcd85063ad27e1c57b0b5d3eee7b789ce878b0f147e04eb5878a)))) (q (q (ReplayFast.packedGroup 6 0x107663d86e918dd0ebe16c83e2810b1f643f7406586b61082025c0650096161c04281491ede1c4c4b692af12e10e9e275810f0a22157a12fc109068502163898717010a48845578687037b4a8c55a40858e2e16ec2df80851255019638a871700ca04ee7b78a9080cb01940258715027606b40d78c5b05962f620a3c26123d504ee1d7895c80cb012c09d80650e2a051a032c065009604e40d681af03fe4b7c5ec413b80961c5409d81479ede257209dc7150d1e1a1c0a3813b09361c4c7b788d5171e2e6c2e48b9511a21fc40de8755254618b42138de6837b1c4c38a825f171d019602581bd00ca10720dec04b0e2a1c5c1d3847d037a24b21d7c5c1128a1a1c1d7447d80960e9c0a7841d9ede48021d7c79112ad0e9e38a8921122a1a1c3c8891c837b02147024087869e1072042c717126a1a1c3c8893080cb1c5c2df8149028a265a025c04b07ae04e40e283d70e6a37fa025c0650096021404387150e2611e421582cb1979021e03282cb009611f40328087037a1c4c34882c3056e0b2463886591972127c2548cbb197e321c65284970abe090418784db052a1ecc3b880a917fe13ac65e41bd80ca06f41658cb8837b019402587030e2a161c59d82cb056e21cc4a54065833a0e9c23e804b00ca0ebc0de88e711d602043b18ffb0fb20f3c38987150d220ad416082c70cb21c1c48b85871676252e92f8ac2922f19646698c8b18ea19ac48b90b091d712b42578cd691cf012c1d383af037a11f40ce871311ce23ac25686910ce219ac16082c70cb2322c66e8c7519524b947f68d1691d706741d3847d0096019404087690fa61d8c7fd88e70a260ebc0de87130e2a1ce434886710cd60b0416386591296322c642858716722bdc2e5833f0c1a23aa4a5c715122e0a5414c824118ea161c92f8b3a922f0c741878cb491cf012c1d383af037a11f4032819d0e26460404087630fb23fec34882b505820b1c32c8707191a31dc65588bb84821f3618782948e0f3af424484871916034c00b8294837b11f403287cd0e2a1c4c23984f309b610f40ce88bb094e06f43838c61180a1d943b88d18837b1c54389847309e604e40ff81bd09ce136c0ce87350e02144c2d191fb0c4a178c2b1934301ea380c03d87650ed21dc43d480a717ee225c60648bb8e2a1c4c23984f309ce136c0ce80810eca1dc46038d1918c51f3638a871308e6136c0ce87cd122e12bc47391cf12ea22ea473c73909fa04e437e87350e2a1c5c38081bd0c5207fc533894b11ce16a42db888d1c0626b248bc19d00ca10f43e687070eca1dc438a871308e6136c67084a705820b1c63d8caf137602a460447cd8e2a1c4c23984db033a04e439a8717244a01740de862903fe168c53387cd11ce12bc6328c0919de08246e948e79662053c4d743af874e11f40258065033a239c1d747078e261c54040807b095e129c07b8ce119a61c1c60243af8e261c5465c869108e6196448b8cbb075e32fc2738cbc922f1964912866b0ce201740318cc5190e2ffc63892e501ee3b82473c3a700961c542c384ad122d0e9e025886b074e2f845f2858717b611f438986910cb21c5439c82b5058e2f745ef830f04820a543d987bb0ee21f8c4738a5b09522fac5b08bd106120ba4054844914392d86289810f0abe2a962758be894b71c5448bcf6f167523ae50485630ab602cc18448e797ca2f9c8c08ebc874f21ac5ed847d00961c4c34886590e2a11cc26d8be1056a0b1c5ee8bdf061e090414a87b30f761dc43f180a917a201741d390c917cd21ae1608be0874f1c4c38a83a7093e128c5f28beb0e0f13cc23943a78e261c5475e848717ca109423c40658e2a00fc022804d17ca2f448e78be8809704e404681c50582019401f804b17b50196046819d08fa04e40de81c523f2019415a82c1058e0e9c383886b122e131c389871500ba126c4dd847b1176239c30a8ce117d6496483f808091cf02340ce847d027206f40e291f900ca0ad416082c7074e1c1c343886b122e131c389871500ba126c4dd847b084a1cd431487171ede2e1c47588e70b9e2a9c5db8bbd0fe205043aa825f84be47aa48bc4b50b46495c62f8c7519b61f341048e2490d71cd43148139037a1c5421e8587098e168c53287cda2b6245c63247078936043c25c84bf0f9a013438347cd97ca317c6458ca919a603fc1878f331dba33748568cc68e0f161c3838be718c232ac63b8c8d010203fc1878241225e1d8c3b287891ff61eb400a8121023e0a54229862d21551c1e2c3810f0f9a136c27587068f9b1f340408bd917ba2f6c5ef82411b7604145f890ad0a2e2f8c2b082070816183487382328f9b1d8c3b487d90fa64b9c2e58503087718342b043a7811a04e40e28065058e0b0415a8687037a47e424d847d033a1f3452d810f097e10ec6308c5f18b231545ec8c530b0e0134080830f048236ec897808118d61da485687d318ba17341d3872e8877043c0f291f900e6126c37f87030e02079c43584db0a7e13ac21d8aa5042e04b45b0803900761c1e383808117d12f5e3ec87d08e0f1d943d68cd50e0e337a552cc4917ae312c0268707262e0202435c10f23f21ce475c80bf05c20c0c01d886b1892310c6208241154a02045eb4aa58ed61f2c5528c4d0d8636ec628486b821e01cc10b934310d60b646864a5b88fa023409c81c500ca) (q (ReplayFast.packedGroup 6 0x62c18e87990fee3f642e75005834e36a276fc9911b4e3fbc1488edf19ea03346c98ee11b2e01b4100831b01aa1ea48028d8f043e36ac3099201255608ea900c40b240140167708d971322369c7f780cd04020c6c80240cd9322369c7f78ee11b2e024c0668d91042e08646c7829b1b3d3b7e6c989911b4e3fbc7708d972512024c001800d1b22085c10c8d8f1b3e069476f9148a513364c4c88da71fde0a447708d9704024afc3bd8dab06360c3c3098d9f259641643b487a9081a08ea7f7c10325650a4695992b71dc2365c18d82911b3e4b2c7f79288a56f19649668da301de4adc969d12b1b414ade02192b6a59b4b4c96652dd893a443a966c9911b4e4b346c78d93043e36ac3098da90c464aac251819312914b4e4c88da70a0a4b346c782171b22024c1008ee11b2e01b46c98107043a367c18d9019202e087c6d580ef01da126c7c486cb0912404c32c86c71b594aae9558da8a59b26446d38d930a0a041c6f792b2a4730e947224991a56648e46cf821d0432364c6c7920b132235f67cc880a932348e46cf82211b564b2c10e8d8f0432482c6c980ff25ce26446d192cd1b22024c7708d9700da08043b490571b2a35f406a52cd8a1e36b49698da49afb3b846cb830f2599264691c8d9f043236440498d9301fe08846d5821d1b1e482c9658ee11b2e08042858d7d13223e646cd876920ae4b72973c49b097e36840218edf1af948e691c9088a5a710c42905239a52e4b4c6c78d9301fe087c6d58201081648e411d86111b5148e69698d8f1b2603fc10b8d910126087c6d58ee11b2e0c6c03682010f461ffc28592391b454b4e94b8ee11b2e0e9418d8d9301fe3afc89792d2a5bb0af46ca52d39b2a4b3615e8d9a9fdf3fbc82c52cb843a487a95bd2971dc2365c03682011fb6024c6c8821704324ada95fcee11b2e080410f82211b1e3b8c6cf52b7a0c6367a771cee31b2548e606580d31dc2365c10080ef0bda36942189063042e48e295ac10125654a2610e82191b264a246c7515da2ba367a959cdf119e94aae6c98d9d03620b2c67a52979b5206c46c9528f856a365a944d0771b210ac61588d9ca3a7040c79f50ad8566366a844cd9b0f2b0b1c6ce47599b5a14240848659061612446bd8d8f0536365c1948d990e7e36946d587951f490a6e108806b074a422480c87590f6a004c14d5089801a003c8444f9f8d9a0424185832f0656365c6cc90ad1b2a20747cf91d28f2b2e0c2d185fd1b1e19642ef8d910f2a366c90591c91b520254185884b033a35246c9479586160c8c1928d971b3e091c1d2829b0f2a41aa834c6cd20d12e0e6d6850d0a1e368c6d58da51b5212447d291af0bfa1adc5c18b57178216d45cc5285a4d608ea839c1151b4e141428390731b453fb67f6807ea4ef10547ac526b833a06940cd8d8ea4370c3490d4f898a0e3e22934c1b120b1499e6ce82ab1b2942ae8558d9495c7004c14a46df8fd21f948048ae2852f129414b86590dbe1b1a931c20706221ffa930c095062e406214ccfed053149661498fed20b1480e85c9202a4af14746d2525385c63662912c01305251f866c3865d0fc23f9c9725221820601fa900cd9b058a36728fdc4a31b5147e6196851d0d91474e1718344a38f0ee46ce518f8a1a12228b0c51b23a545761d98d9c90530254414511d9b32439e1ef8d90a15b42ec85650d98cba143480b87b5090a431600b8480a177042418e84a51e6542c627390baa15b33d4855c2bf1b3941fe6c790738b4636aa831cd8f243e41ca821c7c11b3941061558d9ca047366c1898109094a3ccc803cd971dc30ad46ce4e819b3a06e60dc8e7199ea39462538da88f83364c1018209040e36446d58d9f15fa06740dc85a319ea36a46d184a70f82405c3b392ee8f830f7c6cc87c10f9239446cb82ab056236546cd8243243539462d183df1b32368c57e81b919ea36a4253819d013201cc7288dad1f1e3d6420484151b360d1c36591529ca34584809800922b938962408da29be30b2c6ce4d878cba109c286848a9af7168c39f8daa932b0bec51046638cd2198a4a9c4b50a4123964728d7b094a3d22472c49d0942361a425c8e5132a212c2e385c112a5239e34f835911cd36ce6d98df09c43102c7384e1d8b3616841294e059d0234d40d48e209bd306a40d781b11bd12fe663d8c7509ba2fe2701c0ff204537fe5ef840b17c537ce58789ab029e298a493c927200d377663e8dd38096304a6ddc0f724a534fe02c81808ec3017438987150ec1345e03081808ec310ac3b04b0d961a0c1a686c241208133be08184af0a7a418c03e4cd780962f4a634c05d24493186215847898bf077c76d4c519fe6362400a8482989b0fa410c83e29897182c52d80f29893044c6ee4c458ade258a620c175249930fe2f6919e97eb028c0a781f496731a8459c4b61845207ba59cc46b1b6d2cc6351918e961b0074017835905192bde23390d094b70394070809d01322c3250ec25b060126ee1168412935f026c04c911c92eb39446f9495783d208d23c2c7e30f09252e04d8099238d25168ec913309f924c62358d3f1cd524b649582db16c924ae01c81e1161522ce351847111652476183810d017d245e31e82771cd5239e13d830286e30dc409e838e91ab1cd431448d192ce14c44a74707a08620122e4c67b0d2111f60818101195d) (ReplayFast.packedGroup 6 0xb166ce928f0f2a366c6ce8d93256a1b7418782cb058233d46ca82411b5206c482b87630f7a3fec14a8659243636643618da4831310a44a94137822a3622069cd9319ea069406580d101a604dc03a81891b2e366c6ce82c51b3e49dc1d18ff0858b032c06880751e16365a09bc18f019a04dc1939084831f02746d24189834a032c06880d5019a01d46cb88091d7e019c1d18d9f1b4a41647ac8769081206243d4920b1b224a1430682c4826f364c67a8d9b026e140c066818f1b2e19d43be860b22de19b4363460b8746364c67a80d10a06033430587830ba2482c6c88857209d1df66cf840b19ea069406580d320823654336905f1eca494a33acd9319ea063c6cb81370cea1df43c1cd8d1b491df690582c51b2119d60c28503019a05948b791070cee19d46d291bb0b5d063e09b81a50196034406980d5019a202475f83a31b3e3d64204818f24163644162860d22de4a1488387a90cf319643db42c581a23a542e888571015063e06a8da5031307fc7ad413786620ccc6cb8ebf1b3d0356066802d004e00d406a8d8f0efa368c09b8d910312140c286850b0a0a36b46d58da51b4e177c2688d8d1b26059419883270666365c6cd8d9f1be23afc67a41899fce1df46d186791b2e19741628dab03123fcc06a8d8f215a1efc24541898cf2365c3be8da301aa363c8568fa70312408c6d6865d0536367c192832b1b3636647cf881d1b4e1eec3f18d871b4a3de46d0418981e219e46cb82c51b561df46d180d51b1e04640648fef256a369c6cd8783064e0c840c78dad1b321e5c32e8188a04719e46cb80d51b1e42b408c8333065a367c6cc8211074a42027d3c2c51b5604dc6c885df1b4919e66f88cf50cf20c8c6cd92b501aa363c1978d9f04220ca46cc8095215a3e9a33cc6791fcf3f9c6d64679a0460adc67a877d0cf2368a811c2c51b563fcc06a8d8f004e00b40668da70a2a364c0798205022633d40d282c51b5604dc6c8877d1b4642b434c84a11b4a36842ef8f789fe7009c01680cd01ea3fbc07985151b4d0b168038d931fe6366c3be8da31fce36b432e80d51b1e42b46ce902301fe0b12811c21309153f9e09b8d91006a3f9a162c2c519e93fce95a80d51b1e084c3be8da3026e36448568035091619746d68fe79b4a14740f084d89f4f046490f8ff28917459c81d848a826f03540e381370efa3f0a712c66d1b591df63be866f0cca00d400f8027005a00cc5f98dfc8f0703546c78027005a033488c81151b3e41e41d28d968efb00d43be84990f0612e46d3478381aa363c3c187bf840a364a3d0c6cb0d9a441c6d645399fde14e46d284db259d1e0e01a877d01aa1e0c67a921f1fde126424d8d8f023242d23c1c0351fce1df628c8da48ef74ad482c43eb81d2001c149420d8562365a0e8c2a9074641aa098c3a50525035606a81311b5a0cb4199812d025e0faa098c0d50262366c19083231b32365c0e887b3041a196440e420d83a21ecc06a81311b360c8c6cb83211b32091c71280d50262366c1918d9700da08340968d91012642b40e88fa70efa3fbc6d380f1006a12e424c41d1825a364406a820d01e2046401a879d234e0742098c1311b2e03541978d9f065236643bd840b1b251dee95a87bf24cd04c695a820d01aa03c40968d91012600d43d08dab0a1e04c467a87831b461dec32c8fe7897a12623bdd2b50ef51e0e95a865d0ef734bc8554131841a01b40968d91012642b480c90170f063f9c0988da30cba47ec2404131841a04b46c88093215a03540788131025e00d45f9877b09363e5a3bdc77b1e7e196402192d28f433e9c95a92b3041a01b40968d91012642b480c85a31b46394486c420d81aa03740968d91215a009c01680c9041e08346d58d9f1f1e37c41978dad19ea365c2d18da31ca23cca06acd9322ba36b47d3812d1b22080c8118d9700da04b46c88093215a00b401380cd218a03cc07a80d50f42369408c803503a2174426c51fb802e122a8aed0c522ba367c098812f17e6198c55b50c5a18a37c467a810121114316281915d1b3e42b48628d9d076a1f02862c5032046365c036812d1b22024c856878320323f9c80b92571b5a369428c85111b46369c32e90c50a0647ec24251a78ba213646d2515d825e04b48d34fa7825e04b4287850d1b563e9c6d15023a38e457233cc2b3204519ce33986790e214576098812f00660aa45f987270cce1c42856c30b215a36b401992b722ba19b4154515da56e0ac46cd831122b942b695b831321594ade1858027005a00cc0668d97063a0c3c18a8dad1b36366495b80f305be1f748a952b79b2e0c7492b8daca513033c10a87c1076a367a900c49b0c1e141c7f787ed0f9e14dc26d8f870ba240ac2fd4df9a3b233d430785071fde12d46d08df920561d8c3b687f90fda17ec83285d109b63e1a815c2091b253e261048f88a00b14242868da71b46369404e90549fb3142418f90189dbf14dc26d8f871d1b17442fd4d89864e40aa4c8c0ff036201f2148cd89090506267f38e8c819b4acc06689911b4e12bc6d440cd9322369c7f780cd0a0e36ac0c492bf19e906266d48ee11b2e26446d380cd0a0e36ac1108d9f043e363c1d28d930436482c7f78615034e48040c440cd9322369c7f78ee11b2e08041488d93019a3b7c6cf821d043208846c7920b1b56184c8028da91fe6))) (q (ReplayFast.packedGroup 6 0x14246d58dad0cee0742069c00f1b1e37c4282850d0a16369c6d680d31b55063e121921a802f4aac00b818f012a024c88e418f801e363c0c38d93040a03d46f88cf500d228ea06acdf119ea010c0c380f51be233d406a80cd077201ea00bd007001e363c6cf8211030e03d46f88ee319e9003e6f88cf51b26003c0d88da8801f091c0c78ffb030e005c08a8da701ea037c06e8df119ea2fcc0dc83a30e5608346cb83571fbe36641bf800f063a36b47d78711052e167c6d1400f841a365c0c78ffb03720e8c7ef8d99030e005c39582471b2603d46f88cf500d244bc1498d95001e0ae43ff8eff0406439a123c18720e6005a106d1c70373005c10680cd01aa066c0c380171b2604546d380f501ba37c467a81b91b46168c6d481c51b5608241eb82b9080e020c6ca8d9f07e60fc489741b9831e1f640c380171b2604546d380f51be233d406a84a50a0a404c2448dad1b4a19643188d99062a1a6410487c107dd063e3b18187002e364c08a8da701ea37c467a8da9095e49a200bcda91b36063c6cb830f1be233d40c380f5037212bc6d380171b26182c3d481b10cf106e66f88cf51b36063c6cb832b0f4e005e00b8da30b4636ac6d48d9b1be233d40c380f51b2606c4104861104763674204840b1b3e0ed454640179b36063c6cb830f03721d8c3ec8ffb048e094c36c8295002e121a129cdf1022e061a123cdf11ce106e66f88cf5030e03d406a80cd0372066c0ce8e8120b106e66f88cf51b36063c6cb818701ea036406b80d517e61cac0dc8dab0b3a36a425383eb00fe41646ca80430762092c9018da083730c3c285902b030e03d46f88cf500d2122c36c8da7094a06e20c7c0d5019a063c8e3819a837341d4001849c831f061c06e8bf3032a063c6d1859f0b4e094c33882a8831f06740c380f51be233d40c7876320ae499a0c7c19d1b36061c07a8df119ea1f646ce81b90556365482b83b30cb212242868e24830f422495a82471b46063c19981870a3e1df46d541878536369c1238da300ee37c467a90891dc2365c95a80cd0562367c9088d99030e196440e8ffb0ec636a494b90ee830f0a6c6d382471b4637c467a90891dc2365c95a86751b52487c257818720b119d614d8da7048e368c6f88cf50b4636a46d592971bf23692158c333048e0ac46d143338536369c0c782471b4601dc8448ee11b2e0c3c6f88cf5256a03341998d99013619d46d0804309560b1479f87630ed6003c7fd87cb1b4a0a4c28c921101e6367c1968dad07e23a8233ac3331b32026c14d8da7048e368c03b9089019a369428c921101e6367c1968759048e368c6d2851922550cce0c782471b4642247708d97061e37c467a92b500d2025441490190cb20ccc8ec8da4866737c467a90891dc2365c24d832a858b010c255922085370b1414d8da48563084410a907e8537091c6d182b10cb236b41998d9f048e368c0c79089256a3b846cb830f053635ec6c743b181aa03340ce819b07623672199c2471b46144c03b8df119ea42247708d97019a48446cc84b923b21964858881d1b423fec021876301d212b46d4418f848e368c0c78da70ea63694158c4b923b1063e1998dab21123b846cb830f256a37c467a82b10cea367c1238da300ee14240c78dac8ea72e0c1998dab21123b846cb830f256a37c467a82b10cea367c1238da300ee063e0c78f8e866742247708d97061e4ad46f88cf5056219d46cf82471b4601dc06685070a1e369c6d68da50666402a158c2471b46168c6d585070a1e0ac46d346d98cba0ac2123cdf119ea39441238da721123b846cb830f1be233d495a8f3305630b146d6424788fe42247708d97061e37c467a92b5019a42ec15884a50a0a36b43a98659048e366404d832d01e601cc6c786d90f2a204c9078da48db3084436c8d9e848f3b846cb8df119ea42241878505256a12943a98659217636b423f82b1048e2adc6cf46d997e6084c6d586d9220d1e560349074848f3b846cb8247012a14146f88cf5094a422418792b500d241d42828df119ea12948448ee11b2e0c3c3ca82930f763fec3b180e9001244d23cac2111b1e42247708d97061e4ad41d190428efb1df46ce478385c20d123bed2890426363a3bdc4bf0a73139c2af449d894a48821dcd26b1b250cc60208fec85230c4c80c40118a0a08140d384a3052200446284291834e128c10282908653141424e90d28563368c6cb92571b5a42ec95941d1856236a4257851f00ea01a40668bf31b36168c70e8d8f243e1dec3b187670f1e0ca40e88d9101320ee407943299fde0cbc19483311b3e36646d68211012a3f621f7d1011b550ee61f780d5019a366c6ce83b3033a487c1dc819a87670aac6ca876b0f961d8c3de83b31b3e1df46c783b90a711df63b187bd0766367c1558d950ed61f2c3c782110a720e8c0c645399eca366475b8d92876703741558d9507660aa47b2823f243636621f7d26707d7010407a807e86570c3c95a80d5019a1d9c3da905907d6067490f83a30335061e6d2876d0fda1dac3e587630f1e12bc18792b5019a14648ec912b1b4248046d585a31b1e19d46cf87a1068e10240c3832b1a9a3a4a195c0d1041614e46c8418780861d8c7fd8765095e0c3c95a806906560ccc6cc8dad012a3f7c28487ff07de061c69546759b1e0844831460b894e12b46d18f7f1b41) (q (ReplayFast.packedGroup 6 0x342c7df4ff1835242d2753c1a91d4d2efe3859377110e178a5ddcbbb177d392e28e84d2826308441d28e4b02613c7e04d8f1e9fb7040403483130a1a3f6a7f7c0db01de158a7f6c35f23193a5674a8f8c941716ec2db8a0a9fcf15dc2d64fdf8a1241a27eccae715953f3e22b8a889f373e6c8654fbf807e03fc0d5807a9f5f025418690189d6304542b1428f9e563ac47938f1d051e3b4a7d3c70f0ae615d42d59184903f13f440f84f89f4302ec3528ace9f3f4e443858e6a9f030fb47d94f438ade164c8d48f43233d287604f8a1c9eef06541e783be9e9702a480790029e8710a45584f418ade46bc8d48e250852164a79dc4b521a13c5e00e914c9e1718e418a4eff8c061892681c1a71a053b8e01681789dc300d401181809ce3006c01380711ce13a56558930a95232a443d34e939f0e2b4c2d74e8180c619548644e7183020702728c4b90a412c66137827d00712a4680490ca939b15bc7c08592828b27348fe814502862a424e6c95d1242053c49a4965977a0fec5e0431786360c5c76140e781ce4c22324c6491632273411489649c771c242d74e2582ba05b401c436796060d9a3c1c2030f051986390866095c7080c5714e1d87ae3f3a42bc04310ad04c618d81308023041c0084e19840a413a3bdc5110ef5311638a8c449c0708147014e05812a46b2530c03314c102c632280b0814319140504df98e961e526f8c50525b937be3529250837304540dc4dd7836a3e826d7c0f7217d36b61ae90869b5700f48c44da98a223dda6d3c1a31b5d227e0f3889e930b01d44c24025806200926bcc56f2325123e087848e9657046c71d4ad58a362caa528c57714a11dfe7e2877e94c3007c53040838362020a4abc1a315a9009600e802491570e0445547e38d3a4d3a3ddc05f1f7d1e0e07c8956893b40243da922522910ca61729144851f0ca41478dd6865309042408ffb0ec6011c24e8d6704ca0b2477b428f848212043dd87e30cba0ca478b87b50f920c7412d828f1e4a13b46bc8ef7059a042436687831a3d35fe02e842b09da11da6bcc65d25ca3fec3b18d7f001212746bc4d7f8cba4b943dd87e3100e35e61648d668a73144429c4d7581f64cf24d4c219242124fe2ef8f90865b0cb48bd48e5834e40fa1d8c3b111ca129c251849f1af10ec61d8893f095a12a46bf493f9e8212bc6ba43b187623d0a48fc17302c218fa37ac4291ffd1926324822b045e26a2324c91f127d16262c486f50c9136967b880189b471c4c93c4da1830a16b26cfc6a90a690a9e15382588d8b1a948be45238a461b126cec69f1f05366e38a91b687630ec47aa48498d460d544244d9985523d941f14d97829e07ba6cacd95179a1ad45e74d958d5a1abc5e54443812201a407b932484cb090403682e9008e02443d984430ee21d6c3aa909706e209926c9c7270b5d198631986b50cc1075630481d485e3028c1784d918bfa451c85886229b1f16bc0928a549b1339a471581a51aa1361e19b842285530cbc1544d818432101a67dc62d24f510be2b791af0b26018423b8035085e10a42d485af043e06dc0cd8cfb2089287e1fe837f23552826504860d0b6e26f43438a1f147135f66b689fe9af714942638d5d887a4a8a50fc6af0d9e183c9824a099aba28245118687143e1abc53f860f0a693576306849b0b8226f23ebc049089e1f5c0534d4d87da1aa4680c5ed0e8d33de7b792a899eb06940d38d0098a314146f74bf3840a08d25c1c1ad15f52e060d690e495c706ac79d4a4580ee291255cc021006605ea55bc17102be18fa51dc399242d27961e9839a8197172c3f787f30fb21e9c24180d1019608d24aac50b0c22120c04285ca92a712e487c4857895a20a644b90251321207608e8788902712742829314901707ec02c81f8901301a41878fda8f830a7c43947bf889a16323dbc12b12a91e8630186230a2616c23cbd08b156e0f8a3cac69f22f91df609381e28eb3016467b475380b202fa370c2a517011b660ed92b9246207ea34cc5310d9d19e634e91b6891305c424446778d3e09f49af467588da165a318ceb500be0f12305c27b1f91122e352830889130a1c8e143ef892216c21f5c035004605e21dcc51109d613521d9c74d083d0ec647284ab1b010cce34f86a50abd0cae6ae8e04864f1aac36743158d46195a15cc74b24a10ac61438177073d0aae01c8f6b13c90a6e39b829789f213fc149c10f01790a460738ab884a7141c10a87fe848f049c7a5420d820a0a420e8c1ed202106e619386e106d1061e083912881ab017457c40d390963862066c4eb0185005e2769246801f401c6ce800f061e0b1c6cd400f802e37c40668187022e36946c980d31b46003c6c78cf50372365c06a87630f1e3fec25c91d90cb22b8c40540d59b2606e46cb800f1b1e37c467a81a5019a061c08b81d1002e034c6d180f500f603540028da11efe19646be87b68373499c0078d8f1be233d40d280cd1b36061c07a90570ec61ef40dc818f1b3106e60e8801701a6368c3388f64819b074400b80d1001e363c0c380f501ba37c467a80cd022a40146d38d931b5a141c0dc81a51b56365c6ce92771e16367a0e8c017074607446cb80d1001e363c0c380f51be233d490f8ff083a30e8c068800f1b1e061c07a8df119ea41046ca8d93034a4bb482b41b981a6368c6f88cf50a0e) (ReplayFast.packedGroup 6 0x22fe00d91909147006c62548a18036420a449c01b1fa1224600d8b6486b7006c1ad488f8036419a444c01b2065221600d8a5090df006c57c44e9803613a212bc01b04ad21b600d88da90cf006c515416580360592430c01b14dd216600d899c909f006c5c245ab803616aa421c01b15cd20f600d8b0a9077006c83d483580364842419c01b1c611f7600d87dc905f006c8b2482d80363e3a412c01b2231208e00d909286a7006c1a94279803609e2079c01b01e5151600d85448073006c01c482180363daa407c37907aa4792355c8c724e513de5ac8b2d034613dc5a546799ee202c229ac33f137513de2988f4888c31c5c33c443786aa40ea216c6a501760c1a20cd1d70da10dd6387883e846f0f547c941a396760edc5a640eb870e0de40bc40e782b601d206cc48900cd01d600d837480e70f5c20d407185b602ec038842d086e4552038c01b172e00e41ef8bb880cf006c48191a105b615fa015c45b0b25009e00d8171146d006e03382bd003603640758027005601d40bf402b80e2036467b802b003601cc03bc68d08f501ce03991f500e21aac0d1806703fe13dc752407380e601c421e86ab00ce0d5407592fb1046209403b931f106501de3468cf680e71aac03383d1083101c603382c700e2019c15e807480e3006c07580d9004e05fc67b80670d560d8c19b807700e601c42638b5b0a4a1b5c41d40d9a1a233dc355853507a2068c07386c10bda019c1aa801b01b2118406081ff0b220d8c23383cb265608dc40788210f22229c430482191e24104476480f80ce1aac1aa8d05207e224a29accf70d5614d425f880d01cd14d603381a302ea106615e83a08347019c15e80eb0d56068c1e8807700e6009c00d83a11f4605ec384930685233f5434841a3901e006c01380eb02f2036403386ab06aa02f40d1883d109e22240a1800f014622fc954911311a64bec1e58b491125068e0d180eb106a068c0758b6b00ce1aac1aa88251042203c00d802702f2036405e882f108649b400785351ea2028c20c927f1059068e00d802701d605e48d7801b004e03ac0bc807300e2210c0d18290901f006c01380eb02f2019c355835510ce208c14885bf235e216235cc427089d185e213886e852301cc0388ada81d71aac1eb901280eb1aac03b807320463e8a033c61700ce0a44355874d0d8243ec2104067a552185c03386b90d5603ac06c88a30d1e1a1c34683cb0582243c47e8893207e341481d85610d8217b498240678c2e1aac0398071004e006c033884f111201d40bc883d16b60f2c93a889280eb1aac1eb88a32551019e355807500e2019c12d880f059a21b41e588910e5d203e033825b0c2e2214407807500e2223c1664885804e006c45040678c2e009c00d8067110a22860bc91ae910b203c447901280cf185c00d802703021ae429286ab00ee01d40398071110a21b41eb82c100ce1a3c4218d091c12381c7058e0f1bd6040418781a91e661b3c41d48858036009c0c0807300e239c45ad8843104a14d441746178d560f446fe86b901d6036430b88850d1e444c2b048858d5603ac06c85632506221230bc6ab0d7203ac06c86171142206c2b146179ea2149447a8d4f0c2d23d67a886ab00e601c42e285b71e5a20ba448c71f0e3a1a1c44846b99ede1ae403b807114e2131c47a86871aba23f2538c68d0d71228e03a8071059a1a34343825b11ea47ac47e48a18d1a1a1c47a88fd0d560f4403a8071059a096c8f546b98d722034355488f8d56009c00d9270910b1d2c8be482b8d3a45f235cd2a9111e019c4428f510d7220aa447d2a910da1aac6fe92a910da40947a8888f1146228476085b71ed9228e954886d204a223c03b807300e20ec486390230735223e436807300e2009c00d8a7090db1aac033928707ae0f2c1e88b6b111e21b474d927511464a9c1c58290a04b01cc03881c100ee01d4039807116b620ac16690c7076137f63a68422915f17b43604885a04a46ba43fc8af073d0ae60ba8dfd230908f634e82b8846f2214982887e819308f406482369d2f128474b41a39bd2340c0d1504382ea165a6cfc7491b4535ee7fd876301d1241e282848289a3174426848b58ba20732457c70f0b2d226e13d91848d57019c3558907115e226c45a49078d561a1c44d88fc916b1a1c45a489b8d56226c03b807322be4c2c2f68d9e913701d4039915f0bda3f141f6889b25ea2242355c791209e1a3c48790430d5623d20d1c07300e237a468781a31a0d1aae483807700e21aac6bd86cea09f1e4495450438f221a3495450419a9e4c1281fd1cd111140ee05d848aa05717b497b502582de039a41ad32b0f2220d270bc209046914d68af85ed00ee01cc98583890b0201c40e1807700ea009c00d817f1c2e38446cf88350cba14d2811c70f1c7540661bc89fca02701cc03881c29edb3db44474d9f80ee01d46cf8ea896db01845b64e0187c21c420c1c16f030637f638785949b7f0abc2e44aa98e262aa46fe41eb9b7e07ac0f48e009b7f003c0f38dbe8f6342743d850118e6a108a807cba90be22eda569c0a3001d176e2ed851b15a53d567aa86cd1e0927e622684e493c727e44f1500b976e2f245e3904d1751256e4ad8304a00f1c442bfc57f0afa00e21e9c3d3083540161028afa9fff1424366853c9fe73a1468b86569a171564376489f913e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b342528ed0a193018423c4b47968e39fa7fac0f91fe9431e7558dc705ce3b0a862c035004605ea851c6a108ba472a803c5131d613c6e51192b11469358607f823a80ab01540478177074111a623485930b2a116c0b1867500e920464088d6509463582408c4a710212b3e2348f1b159e164a73cc24104ca1f32735ce0b07392ee62968b76968f12ac73c4acf8caa401c1cd45898896162248bc72b032a2ee22b2c8bf10b2411226cc931167211ac3508b47159e016c00d8917017a037c08784d90ac929b62b88a6d085617a2469d1ff0c7e234a56bcb39126239ac0ae816d117d218e4318ad6a0c7076c810505f926211ac48b828900353d4e04d8097060d36466c890d0961b1a7c04d8097161a0c1218ccf9316f2451c2fe88870b623d4c8e14237850608da16ad1771fca45b418c82d486a30d443764e778d422ce42359391128e39da752c46b238938fe01b8359125a1a7c7524a6d8ae229b471f504f8d42117454446398c723112145c1db0515410e7c8835e9fff24c47358eaf82e6058445f4b5d9b0a21bc9624b3797222d748368b369c131c24827848d10cd363e393856f1b1d2c5e7b282cc933b2674821493d8d4609fc18a8eaf128e18ec0b98e089237246c9d2893d162d19d6387867481cf0de407341dd805a07727efcb0320c53a5631c8e9495cf10145734deb929637aa0fec17503f9019e94580669a171d246854fa382123ffa194c0f70651272e08389ca8473041c11c4c5181fe3142799c5911f4535c6302862294c300d45304ac787be2b1a447cd71111d202608088088dbf01ac36f4ddb86263f7a3fdc0ff1bb5083e10787fa90271294409481d835e2072516c10524c5061e1048186918f2c0c4634a0b8202417a18ec31d1e65272e28290a28473082411c4789835e1e224deca0b1379269e4f3842c9237269c48d822f1395286e2978f66941728b450585c1143542fe34f8d9a90ab313442a5013a386252c0bb8379202542ee85c90b580c211ea22cc4590b2535d60488d74a15b059431350ab892a19ea394c3770e520f1c15283c10e2e065c85785aaa1270a0403083a0a117252c0ad50839c1616ac1d04579806a12542bc467586f6382c33a88669a9f353c7c9457587aa219c841446987a21c3c2ba857300e9116623484591c1620842ca50898e9e45f2843c25716c941fe3a686c10c52181430185570a8a095c1a78b6485430a8483f5085a35e43448c9816108b2210c496803905b60fa40fb830099ef33dc00c5083911200cc03a40e787aa039c5805081850248d283fc2db04b1236e352850109f202e405984cb04ae236a83dc3551a090ebe1d780f2a0f311648685075861e4182839c1d700712bae38f871d15d519de05a8676a0d7077c44885e70e1e2ca2448c1df0bd1077601a801f112220f416c81dd01e541a61af85e695cb064c59485b095b32b942db8ad89e0707847814027a0820a041388026a0cf17b48ab5063908627f22bcc57914a9413e387837d14a941061cd83a102e2219a013c02710ce0e7281fc221043a16c26c0c3791f2640cc6c08fa8a0670de47c9917b07c5409602f803894a30dec528501994ae0fa21a6c43d0699404e94d887e945718e4393856f1af2434422f8a2aa00f117c1bd8e0a90ff1c5443f4fe7925646ba6c7d1af1ce212546c74eef82fa003a063c0ed0802031a0adc3d50e2e0de47c98b0104e20a040ad863f12c53bb62c5817a9c433bbc7108eec9fb315fc2f14fc985063f227eac3cb1fa30d546fe4fb586fe2aaa7d3c6a31f053e8e0958ba09f1f037407885609ad31cac6b44f6d94d20d7a7b5c471117d3a5631d8e949ea3154c2a180f29e8344cc27d4435886a2ac24a8c3fd12a107562bb81d49e3f464c01c4ec180a6165a752c2db06053a76201840501e5382e0bb8e0a9d3739dc2ca859308b624aa73bc573104224ac23685989ce335e423b90d09c63088407946e1879e1b82712c5450c51383e42c8d4102f1382e0b180389c13058401c41c987fa0f2c0e44e07892246a2630c54f20764b146c2806318c137ae1e88b0106f23e8c138828119ee1c5c3db896311fa23d40b1815b1ab9258e3db89629ad715e447e4d5d86f23e8c1e88d4f85023ea45808d3d824e05ea69dc43d1a2714c49504d0987ae2c2a682c3d71bf933de1bc83d123c9312e1eb8832988308a47904999833e266206cc1db06f2406406c822115952ee62fe8fe6933b31044ce4b978d3e35aa5c2c8e916952dae1aa8b658e9a10825adc6ad16ad10663568418963318bc5ab4b0ba49e20ca57cc0411a752b9e1bf821b07c92ae61eb917490ff15bc47e42878b2e21fc2ba8573050e09d401c4ab781ba45021abc34906ae03ca554c2c10601122624481a9034e34f2244ce9d034a360a155d1d10c5107f605d81fd03ae493424491c304ea0aaa538c175160129be6898e7694b308640fc4a5195720e7a450c3611141006e00d92da949f006c78f4a378036401a2bfc01b0afd278e00d89e29457006c55449a980363d023ddc01b0f75267600d8fa6925b006c58c492b8036389248fc01b1fb1243e00d891e9207006c4d4435180360d423dbc01b0f6d18fe00d863e91fb006c52c48f580362ada06ac01b01a923c600d920291db006c7da4137803604da155c01b0555019600d806491b7006c49648d38036293a463c01b1255) (q (ReplayFast.packedGroup 6 0xedc0ad8f9304b62c0442e8237011a252c0738035006e0de404387170f6e23f44cf868f047a451c43784c7073b3dbc6ca85250d9e0e720adc3b702b60de438b894b00aa039c89b8431006a08dc043866f0d2243dc6b885aa82b701540ad82371f6211cc7c9825b0e2e1a1416190f707623dbc4428b4c82b7015411b894b02b61a421dbc3c10d1e252c02a80e706f20f0484582371f622c047c9825b0e2e0b0c1db91370b4e070a1dbc139076e11cc87b83b0876f193c1db88371666497c8f58b528c9f2cd459d89b715850ede3998b4d076e163a1e0c055101e021c1e08f8f1b010f060438055101e252c073823712fa1a447c982c309360af41bc8fb110ba0314580813904b610940ce8717091a15d421e842b21721c641e0864f10c63652327c863115a26fc327874314230fc458f49bf93fe2b445748d13134522b63278bc890c7497c56c91eb10c50f063998d830782359c3b187d9115a3d542868482915b0f042c788ad0d9d267e2468ae492fb422c02a491d961e4bdc56e48ad970e2e6c2988b5e87a311cc1e848898d5a2e6a396c91d06051ca6394872d171d221692e864f12fa2cda42ec2812465213e7b78d9516463cbc578481ba3d648ac5e54811891a16a2396c44708962dba394c44908962d7a36bcf6121dd05ae1158229163501567c9828104f60154043816b01da360222cc96f1272250c6b6897280ab01547c982710502252c41084588d33259c11689428c632bc497b8b2282d70de45808d3d159501561bc8b0103063e4c140894b00aa021c318817b218a049c5658b2902d6188a318c0550e2e18c419ec749067918c6580894b1f2609c414088211c1600ac1418d8f0d2116ae8a3823c89ef3dbc57f83f1159105ae38b8fd31f1a16c403a8b45226501560b5805506f2353a02ac0871ede0de47c98b011f52360409c8183038e037402a832b1242259c91d894288d30b0c19543d3923e267c81f43d19ede13da1e2cb471a6909e607680db06d108f60f18aca83072bf486783e4810f0f4411e827907a20de404383fd2355031e3568bc6810f09e41e881671bd61a3c11b880f2102252c67b80e71f26031c01a83791f52078c043818304b60f146ca839d0b562edc34c8b6e873b2f3c92e8bc8810f133422b839d05360ffc04343c587a209e40c18cf7101e08dc6f5871b0e5a0de47c98fa9038e2c0409c825b07a60fb41e285ab08d10f1638d83c503de1dfc3a1861117750f4e13c880f06f2252c073803707c62b341e945aba4ba193c5b891eb089a2e42234d19917110f164df8fba873b115c234427984f20f4411e43979fca28c4349427987a20e5c1ce9179078a252c14082788aeb0b0c26344938e42478a1cbd17904f600641cb44698536213c73584fa872f45e413d83971ab90f065bb8bc9179a33ec5cd43a1889a2e6a1cbd179129609c41e8816702c641e4841437b83aa434c44242919ede365213cce0902cf0f440b3416b84f63e4a0b3c16705863e4a0b3c3d102d62c2c40d81671f9a059c0b583d11f820f241bb86311d6a1c5c13c872b2212035c07285630062096c425829107621cac15790df07810a4645b9037115909e60b3863106ee05ac1e883c502be09e20b3ca5d07a20a440b3874b0845059e0b583d102ce0e740b8815f129609e2154d2d109f61a9a13cc7170d2235ac013416782d6059c1be87090e1e252c0b583d104f2009a148c2bd06c60f440b5839b1296217482083a102be1c24387827984f229520b5c3d102d608f611e8dfc851f180c3114279892a1a4211ec2bd22f105ae40d816b047a3f24348416b8d0a08f40b58fcd1d6a096c3948097013a035c072856309f610f47b7864f11f108f613c823d02d509e613c82a912960a441e88495051e0e841ce837d0b550a3e148827907a21c5c147805f072e09c433290fa851f19c41664279852205ac1e89007129609e41d0839d20360df484984fb086216aa13cc16b04f20a444a58deb23b20d3c1aa8a11051e0a0c14090c109f63fbc82a428fa3b20f441cd828f21263d02148c81b129637ac0b582910e1e1c241be8a55210215d489a828f87a2428c348427982d60f444a5846882d705ac40d8fc90d223f2475a825b0e523dbc485925d11f105ae8a0834f06c237ac13c8acf057a252c1e883a107361c3c384837b051e05ac444849301e6064c796428fa22a008c55884991c8e16b213ccacf1bd645041a7894b066e206c1e882bd0d220acc1cd82790e1216a42f6828f16a21b5c59f88368daf1ccc87786d716b10a3e1e8839b0e1216a4291855b10220a3a567cdeb10360f444a58acf0d21450640d8deb05530aa489ac2830d210aa61e8839b059a0dec154841aa127424c52248138086204a897c6290c4a045437285150abd44a65ab8a9916b10d4e302860306a54476393817b0f6e3bb409286650b6544662cd8622938310a47ce4915922a16f42e389c0a1f72d146b58038907320e478dca230b7a24a2723c0ef2199370601a84789a3b391c90c8d1c9b633c6c51e4cf59b6233d46e0416782ce25fa27bc55b09ed43be5ac8b2d0a622d2a873c82b08ed43669728295061e3c3a44ec8111139434e26780f29cdf434c6a84e6ba036108a5a8cb511cdd219e4338e6a83533b4c0d48e2a9b9f3dbc4a64d679b9e4162169cf6116ee2e6c1698bc2913b3c7444e8d66a1a7) (ReplayFast.packedGroup 6 0x1c7c56c415f878e021a06cc68f1095031e0b58433045e273a043c0c70d16031c347805506fa057c0438f6f1296060c06c827b018e0d6481d871719fa0de434f8309238607dc11e8acb01de13541ea889b11ce0b3c18c884b08e64b7c58482ef11e62d4c9588b9485df25c45ab84891a3908f65068bc68307057c13d91c3018e1a7c1ac830900b20df40c18461017e4b64685418382be09ec8e180c70d3e0d6418480590272021c7b7805511ce0b3c177837d07aa0de44a58717067a4a6c70583d30d1e02fc3ac8e4301b62b2c11e81c7076e060c1e8918d0bda10d41fd8630886b2c944ee923b17810f467b7842b07a10f4e19e911302be0bbc13d91c312960cf4705845b010e01541ea8f6f018e239c167869f06b20c2438b92df21ee42745448fa507a2284a19ec15f04f6470c063869f06b20c2402c837d06f2252c02a83d5010e431469e83e50d1e0f4a0afc0c702be0cf400c415f810e01541ea80c70582057c3a484351b361b8c314443588c2470c1bc90c514a215b423484d3228d057e02a808707aa031c1be868f0d160b1c16082cb0ac61c5c1bc815f076e10d21e8c3d122da192221ac5711ede0de418c91dd0b5e16c421e87190bda10d47b792af0b1e1d1221acaef25ee2c7a1dbd1d9086a46320afcf6f23860de418c83b714a2212c4fd8d3d00b213dc22c815f1245158e043805507aa031c16091c306f20c642348033006e08f40778b2910fa16c2234c9fb07621df2219c94302d626aa1e8c3d115fe3c8456443d19a724cb42558e96876303b416f8c4c86fb1a14063415f90b60f44219894c818f031c0438f6f02be2c9c57a8d951e5d0bbe16d837c82bf021c7b780c71b2a057c1bc82ef07da163c1f883e315e20e7e167819085df021c0639199109d057e0438f6f164a031c591863315821c8c35683790e860fb41f182cf1cb1031e340815f010e3dbc6ca80c706fa0b3c1778bcf173a2f22177c08702be031c1be82cf06f23dbc6ca82ef072a0e7c7b78d6d173a2bca1cfcb9d17950e565e38adf15dd0df613d91c306f2021c42a83e901ba0d24850830103ee1d4a177cf6f164a2aac59140c79ede36540638bcd164e357c57a40c7818e3dbc6ca8f6f06fa0bbc4d88d7c85df2c941778a0686fb2c8c5e68af10d2e28e21b4c48d0b610c6657e8acb043a0f920c1cf6f12362bbc7908b1e818f3dbc0638aef1e5e2c7a0afc68702be1a420b8d1af08e5057e02a82cb03060c6402a83d505820ad40af839f22d611cc1be870d0e121c3c9268f29148a19ec6e1819b0b5d057e38b839502ea05c40af90c9006235aa0c1c18304f6470c02a8319030609ec0b883950e2e252c47a82a112c5060e0c180550582470a132c11522722a5c1b44183863201541ca80871ede267413283d5058e0ec4292912903063dbc2b18469014229bc5e485a7963e0cfc51a43b1872a1c5c7b785a70762188c5ac8ac916ae17b45a745a7a2323e522c7cb2507e22bca2b6c0f1055215b2234cf1b0b7a2e6c7b38b0e818f031c5e4431980aa0b0418c91c287a333d473382e914dd0c66043805507aa099416382c1072a0f4418c442f92e21ab44b943d182ee4a6c4a5887e863329441ca871712963dbc21783d108d242f456583190ef911a639483b702720ec4332866f110e1c442b38f47122a11a44b6895d0f7e253a1e8cf6f085e0edc1e885630b1e3dc4352861f0612016488e458f885e060c4fd8d3d00b2163c23489148b1f399c67a8a6f05d236c22b1c97112da10cc95744f79b621164219885a88d316f456e8c41161d11667338cf514de0ba44ff89831882281a219c96d08962572217cdcf09ee26cc9618afe87a30ec4332866f07a23bb42c587370d4a016431089fb1eb613ea1e8c50100b243ea132c2650d210b4e34c892084cb01541658055010e1d3c1ea8717058e0b0415a82d31ee21d3c38b8659202636948e18a5106f21d3c6d283b7218a212c7b789fb1a7a049c02c83d104ca0f7c58e8db1141d09961f18dd91db23bf475982df04ca090421990d887a327ec3a78da507da13dc1f182df01ba03b4078823d0ac60ec427d85e11f2d0b4e02a83d50ab610bc425847307a21ccc16987291e9110be02a8727085d0ede86290c8873b05dc4494055873a015419ec717067901567c98055010e0edc1bc8b0123ce060c7b7846908b110ce0788e2f14990f066248628876f015438b894b06f23e4c58080270502057c6b5439d86f201548f28018855303c49ce426da5464abc5e5426784ce001c136429b81ba037c363415b804600dc04e8a3709a9039e36e855a80ab0de438b894b00aa039c0ad913708660aa401a880f010e3604076823d0b42178a11bcb3316fe37120adc2a912960154073803506f2021c0ad914715ca08f20adc15b1f26096c4a5805501ce00d401b8b01046e0de442e87170f6e23f414d808d08ae131c347839c8537252c02a885d1602039c154815b027208dc7d8880f010e0a6c3828719171610f41db81b50b6217b41e08837108e20621e0cf6f0b1e24721dbc08700aa2174407894b01ce08dc0ad829b160200dc3db82a9006a0de4572823d0bc616940e142a982b6252c02a80e7006a203c1bc8087099a3604076823c8537252c58080370f6e0de438b92d1217216a414d8d8101ba1cec05e869d1f160aa20adc94b00aa039c0ad848d00aa))) (q (ReplayFast.packedGroup 6 0x2dca039c4e5148a01cc5de8a5d0a5a2a5a52eca5d08922a5e5a9868f09c9297651c8a5d2542276a364c143045607d2272ca5d00e62ef45448bcd0d922dcc2988a3913b62dcc05188bd09c91b265448a97178a009c36490d0952f27b4544ca3114ba1c6450d927315e101ce0138ab514ba276c48080730286312c4b74073804e2ad450d8af106da01cc5e28a87072129fe6ca874280e7009c55a874d14ba276c50d8af11b462f346ca872324ea01cc4b74a5d94ba28c2538c34f019242b2537d0d11cb5297652e8b9514363cdc5784a5d8032286c5788d09169225ba528c3cb23d129368f991af172929266c382f0948b1a2c5e24a37a58e1a5250dc72b143528c60138ab494372564509c3fd07964aea506d0a901622f12190cb650e9a202c0fd810d16d60f9c06083211e9d21562f68f56905f268c0a78adc9047009c97145738bbe405214ec5151c61094614e825110a90806010914e81930b2410080c907ae0d8c24d889d0a2a15cc1d98eb081930f5c1b0834f06c6032441185150ae60ecc7c58561011a28344174573a49e2092100d24f07ae147c50688a08193032410083d71ac5032610083d7033a0794204857320b21da43d48a1301923c8c30a8f2494270f5c1008e7c941b087c0e1457381fe040c73f420187ae027428d88a1043e080403c81c284030b2410044619ede2bd2100c40906c607941eb809d0a36228410082210436087c1d981fb1b520acc0ce8573141a34545098d231a52349c7f184610f4d284e5488fe31a6e34346994a0d9aaa35bc68d8d0d1a5915ce1eb809d0a36228410f840906c6088410d83b303f636a4159819d1aca079415e8d4b1a8e344469285731a6128267b7814494072dcc9828b7693ab1c1c4f849cf844220d24dfcf690e5d26de7b78b58934f095c0ed92bc933f47dc175499d8e460eaa144c28904ee00e24becb530d6a2d5a4bdc30f1bf525d609290b90f7518c64d7863092c7166c7cb49578492009c146494ba4ba096c4d3492b8e060fa248ec2611239248e3a690a8923b009c529491b859e37da48ac5fd0d8123d62ce85a504950bfe8d282ff1f09239e0d7912091b71a0455848d1808601f492a80ff1cd9232e56d8de91196255c0d68d0e919737a46818d069167007c6e041eb99f207ac2528974915b0fac70748ab824a0caa363c5170d8d226e57c8c32911f48144944885a0aa19ea433c033003e0a32431cecd0a163b52430c08f0f723b02153c2db054d2176468897290b702e438f41eb83d6394c0f58db91be9213e2c9845f1255208638588b31041211e8d4848d12551b5e39586d690372d4c51c8bcd14362dca407c80f125101ce3a687410e8617b41f6862700e6149492448139b2a1afc70f480f929e05f40a280c315a624823f1c6b50e811f067a884fc8dc71c543718f428f0b3dac1e3471f9ea20dca2f0c6ad14921b4446083370d4a178238ec9dd029e2e6238ccb95029e276a383ca23029e260a371c56f115626a236bc3831a811b2621e81bc8b2f05cc5b685968d7300ac436846d02e6166234cc53314fd1a5e02d82928cdf10f412d881a8c9f1a747a8864f25b22752327c69d1ea203cc3f1881e8c931b5c5e18bb916b100be0178038837b06f49518a38837b4c7c0de4641854a25ea1c0c3810f8118c61bf88d28c3f1b9427e460b97ae1ae22f0c09b012e0c12018c01d006211e46db45b381da03bc36445ab8e1e278a05bc0b72671163e0eb83e882b3075c0ac81f88aeb13c47c14573820e427a2b6c2c12691116622c8ce28acb41246f181f88aaf1c9c2d9870b056a3aa229fc72f0e3e1ccc0b58687106d0ebe4a581670d4a155c4a5837902ce14fc2a6825718be0eba2b1c3d7011a0d541818687162d155e7e788da8a8b0fb447444f78226157a1bdc03106f500be0178e3e854319041504461874a1182153c641054d00ae2b9802a89b315bc84244c7804e437224ec1071f110a861c282a08913493c83f4071813601c2230c31b093911662508cd8886b0f7c0fd44338d5e4a3220bc785090502262ab8089022d100e4378fd887ab036c0e9924703f50f4e0138af71e860e6a1e8c37f1eed0f1e3858eaf0b2d0ede2b7845f1ad211c422f8564854f0e0415343b1a1f600e438784950b650e862b7872b032a105a1cdd1af1af215bc1f58d6902f10df60ca8e9485df15fc44742b182220c22151c34d21a10a0e3839120850342e4138427b805e00c432142758b46131a09ac13526e616b2138c24b227505ae0b5873282c70ac41cd827510cd057e75284d8810f2edc4eb822d163d01d608a855c804f021c4a5802706ee1c5c1e382a512f642bc0cb8074804f009c7b780870c160f1c7e4872b02c60bbc0588a031b2a21c49b34055866e232a013c16302be2c047c9828304e20de48f2894b004e29c438b80550e5642ec89b8019076209ec17784030d2215142ba416382be1c5c4a583791f262c048f2827105060a041be857f00aa1cac4f18fa90c8644dc151815f00aa1cac1bc8f93129609c40b18b00873b2824517437d82be2c041bc91e51f2609c423441a38e52068a19ec3a116ed0c6601c87b7024a16b2177c72b1406100c1bb8f9304e20ec400c874910c218a2151cabf1a7905de261859282c7058c0bb8717007242e41ce427b86ee40cc151906e847b2bac3974183884e204a0b5c72f0e3a) (q (ReplayFast.packedGroup 6 0x35440878dc7007a39a408a8ec501ea036c767846f1d9a0bc425f8ecb1e623b542a380a5212e0ca417085308a8f07940f48e57024e35da178c1351dae149436e82f08a633aac1968ec288df04d476b84311ca10a6e335829a88bb044c6a88e69082306c476941359da604d476581151d8a0c4c0898d5100d2043c6e3803d012239a407a84ad13221d8c2088ed50a1e08243ff441181ea0454089810f1b8e39a409a8ecb1aa200f425689910ed21ea43b287710ece06c40348ec501be321c2088e5703d2080c19480a70466429c7678ec309b6102c28685db1d923b341ed843109723e5a208c7650ee21d8c08a8ec50626044c6a88069021e371c0488e6901ea104451687ff1d9208147158ecf111a079419483df1d85104607a81150226043c6e38e6908221d943b880df01ae321c2868ecd1d9e10c496784db0a9a34648ec8f9d1c22166c332858b0f7510463b587cb0eca1dc43b38ec5062635440348eab102a425c1748e1103ca07a41a18ecf1cae089409390a71eb6143c76a4135822a3b1418981131aa201a40878dc7007a024473480f5190e04d4766850d1da6129c4c887630eca1dac3ec8a2d0ffe1dc43e58ec90412080c1028ed51cae38ac2088eab212e0ba440b4411825a044c06b841122021cac1dd88f511e1104609680d70b4a167424184250f7504d625980df08523e747bf8e69026a168c7158ecf09ce3de42b985d10bfa395c2ad90e10cfa0b447084135822635447348ed303620454762831300d2043c6e3809101ea036c76a86110a1e08248758e9903ca07a42e881351cad0f4e7348d511b1206ac8668e108643212c0be814510250bc636789b6850b481c55d40738b660a148e0913f024e026438980730512117474483e125a101ce8e0913f024e0264143846f117e01ca143c1db227d0a162d9913f0132470409387051ce609fc039c31508ba01c616d8038803701cc591807113b60a145ca801b177a08b40138ab50e320a1a02ac22d08260154990401b9462006c190828500e21c644ed8b95266a2f2c6ca836b0de6230c51b42879f6649cc6cb83ed15e2071c9744285850e27b41424287803601cc5918bc5050e0c845e682f115e20fc439191e317950bc65e2801b050e0c845e58d951fd636440388411235d0a1e0398b2300e2276c5de822d00360a1435284db05c223ec7d98f2107da0fcc1fa8af108264ba41bf81c71796355c91d91710c5e0b3c02280fb0d2a1adc3b7428580e6006c591807113b60a145de822d050e1a7c1788bc51e422bc41bf8d5727162f2a178c28700e62c8c03889db050a2ef41168b730d122d4c29685f51e42186c4b78c3f15e10a1e5e68b73050a2ef42988073164601c44ed822d1e42186c57885ed0be221045df8baa850b2f2c00d8321179a01c40398b2315be2bc41e9801b06422f343568396803728e403889db00362e540138ab5237e2f140398b230d162f346ca89b0803701cc5918a3900360cfc5e68a45004e2ad4543838d07261bdc111c1391001006e0138ab5147201cc591807113b6006c5e28a871311006e1118b73004e2ad448086a108d6251c143825b050a3bc400d428784462dcc0138ab5147201cc591807113b62b5c498896f027207d6114898103e9088e0138a3900e62c8c03889db09b60bc45438bc50d1a1a2c40d4071850e01cc5918071179a28e419f8223178a009c55a8a872526103416783ed0eb90a1e1118bc5050e2a3c5e5428780e22f344fe8bbd0a8e2dcc14388028a8f009c55a85470d562e52337c62f1295151e03989fd00e21d3c3624287844629bc5e2422393fa01c400c86a30e2601cc4414071948a27f45e5807116e6088c5ca80191cea4e2c12d8b9684472f2c4fe80190d3e01cc59189010d162f148b682cf0a8e088c0ba866f050d151e33b8bab03b6151c7f683e907da17b41bf877e8cef27f45128bbc80e327f400c868b178a29345ca81fd156a0d6433b9295207601c412d8880949b27f400c8a310d5701cc4fe8bbd1646283471e86ab07da25bc1e88af093fb27f45184a1b85b602c24fec9fd07da01cc59183f115e20dfc1f182cf07ca071c50d8bab071229742ea873f07a2293451b8bca949b04e45264a5d8df215a41c78dcd1729286e1f6807316464cc41f88af093fb0e244fe8b7314ba2f1450d8bcd06422a1c1c686f70c9a11248d98b5294bb367c5e68a1b94662f2a4fec073164627f45e6922314722836206833723822a0481d49fd86421d2450645b384fe10b22a3c073164627f499881db0e1e2bc481585e4864301cc5918a1b07da0c841f88af106fe4b642d983e30f2e293c2a3935894370c843548d010dba4d62190c3590d3e366c3a486ed0a4a15542a78b9516a62dcc22384de80e701cc190874b0f2a2e540138ab50b0a1a3c345896f16a62f142de844b2621139616c83048643009c55a832113b6286c578927512de0f5c52e84e5083529761aa807286432f34272807306420d2c5b28bbd05b20f9c0ed8bab209a2f2a190c4e5179a01cc35f8a5d01b603bc0e98321177a44fc5b985610a6213940e983e714363d941908bbd07ca1c3c5788d951dce3ce41d28e49043e46847af85f1175529765e58a5d09ca2f340398901177a41345d589fd03b61c3c95e91a10c0e03ca52ec4e516d601ca272ca1b15e21c8c1f68a7e80e72a24272807313ee) (ReplayFast.packedGroup 6 0x60e0448ecb014a3b446a881a903063b320d4c5a3035102260528ed10112142428282331dad056e6a8845d20b50226769815b1aa202240d88e6882b7015c00180d71d9e10ac42140898112000c22e80a51da235447348615061a38ac1dd812f0b46440476680611d5a1ea43e985cb0b021534101815a8a9b2bec0f28417804e0602186ce6908ba09247cc829b8ed2416a124c0032196056e1ee8e56811339a476482491aa2044402b841b1da609246a881111d8a102c188820702b6371c048800308ba029476880db01ae1854044819d035a069c7088e2b0b464334766885900de109420b408981223fd444c88950112209a124c20702b6371c048800308ba029476880f500d200f47698615036226443b187690ffe1ea418b878307c2395a0adc0a51da2042c0868d511d8a39a4205820701063b4a001c45d014a3b4407a80031da6167c6a882491b8e04347628e690c2a06c40ad8ecb0a9a0a6c18689911d921da420582072209153664385090a0a3b5c7668ecf0b36168427692c8861b09246e3815b1d960174769859f1aa239a40d880a51da218540868ec50006117407a8c8705362644677876d0d961b343f68ed70a6e441c26d923f0cc50a6e0ad8ecb1cd2167c6a88003014a3b4406b8c87000a00fc0208e111d560a6c7668c511c5616942ce8974853739a42cf8d511da6000c22e80f50b4638ac1028ff082b73b4c2cf8d510492371c73481b1014a3b4430a810d1d8a000c22e815b11a21da43b687a90fda0a6c0688d610812102c7648e5d15190926734859f1aa200f4769800308ba02947688615132206c43b287690ee21ea43c18e570a9a3b2c12484db061915362cf8d511da600f422e89910eca1dc40528ed10006036c26e8b071a3215322cfc00301b6042c6e38e690b3e07b42a6459f8216371c0528ed10bea3b2c26e859f1d9a3b4c73486150006117407a8b070eea1de43d487ed0a6e034457d81a70b4638aa2fac59f1d9a000c06f8c87085212dc4b1459f9da6000c2cf8ecb0bea136c8488ece8beb029476885051cd23b4c001845d13961fa43f390170ee243b42edc10b1b8e092473445b38efa395a2cfce690216371c0528ed109ba272c3f490171e1915ce72b830da23e3b3a124c0f501b634642a680a682b7042c6a88ecd08ba03d4021807d0ec6029476880098fb237c2001c0a51da23b54001860f1da5000e76a80031d9a00246e38e69012201bc0528ed10a0e117407a80df02b6061c3f2853709b613747678aad1d95056e12480a51da2141c2b98d5102223b14188830d1d923b0c0ad87e70ee23b3c0528ed101ea03742cf80a91d5645ec17083df0b1602aa2cfc4db09ba392c2158eca82b711740528ed101ea037c64385370a7a136c365815b1d9d15ce10480a51da2141c22e80f501be14c43f487fd0a6e136c26e8ecf1d963a3496a4531807a11743b3853084933b5c1248ec5022239a4037845d014a3b442b986b320021fa435e845d202e463a2b9cd51007a39a404880a51da211740c387630a610926048806f014a3b4422e83130d9a1274734400980063b3476a80091d9d022e17b865512ad00260868ec5014a3b44283845d01ea00243b1876d0fb21fb412485371f46109426d8e4b1dad00267348209021a3b1403780a51da2141c22e80f501be321c04585370a7a3e8c26d86cb1dae056c7618faf0012405c124415ba582392c361866902b50026734810b1aa211740048530849311740528ed10a0e120a045ce6900de0294768850708ba1fa43f2901701163b940c3408b821a3b140858d51014a3b4406f83131dae022c2698425100e19643cb408b82163544052808b1da1000e0528ed11daa141c0018ecf086209246e3810b021a3544762831305363b5c3f48e4b0ece022e276808a84933b540528ed10a0e09243b987790ece1fb414d8ec5022215cc6a842499daa000c767843101ae167c6a881111d8a39a4189830d1dae3b0c72584db1f4a02a468c8eab1c22465412490248b3f3b3c06780a51da2141c22e80f50ae61d8c3b687f90fda3b7a2c5c1e91cad15ce734803d08ba14c64c88ed281170b147654003814a3b4476a85070116371c085810d1d8a0a6c6a88e69014a3b4422e80f5082201a43f487e50ece061c001807c853711740528ed101ea14f47d186cb05363b5a045ce691daa082404880a51da2141c22e80f501161ffc74c87e50ba214dc26d82f08117117405280691aa2022c31188a488bb029476880df190e126c76984af0952128c6a88ecb1d9a0444085842903123b146e38e691dae1b3430a83130ae63b5429882091f2e11742cf806b1c5515ce0528ed11da612bc6a881111d8a128c76684a91d96062476b83130a1239a430a810b1b8e024407a80db0b4638ac03581a7040a04d4875854d9c22151e2a38ece8a6302947688ed309523b2c2578d5100ae128c766842901ae210a22ec0a51da2141c04880f51d3e3a6426d85d105e33e1c767413583da3fdc6de40a5821e044c6e38d5108ba448409a8ed70226354405282f11da511be4ab8ec285e312b42538ecb0467062476640a5826a3b5c73480a50412081c76a8d4d1d9102963b487a90eca1dc43b1879b08ba044c6a88e69021e371c08a8ec501ea029470881ed04660ca42058ec31d920f7c8528e56814b3b4c3b287710ec61f6409a8ed70226)))) (q (q (ReplayFast.packedGroup 6 0x20a2124c1850bda06347658183096e16c211cc49b0112040c3b190588353060c00881a924fa011a10ac011011234f42c58918835306347658011024a03aa0c6ced31da2060c24d80110112092476a860f0a0e39a40c68e2b0006354492a88570eda07943f6821520c9063610481070a0e183c04482390bf617440c68e570246432c472879903ca1fb410a8536831b022409381a9042a078c29b82190fd21b7c764900907ee06320d4c1e503ee06a46e34239820e02243fa87cf0fd61eac29b823917e50926734843d030600441248e2b04ea000e0928053036a000a124c1830492354414dc08d040a3b4c76880110112009c0be8bb103ca049c57d8a911cad09260c28ed11da618540838011011201e492a81c30ed21ea45f981e5008d08e60f2821484673e6c6f842158002136c26e87531b8d060e09c80111da6009c533884b071e49cc1b58873106d056e308921d132103ae0138d1680d701848608099024e22fc21484750d4201ac0fb8681128901ae03090c1085211d435080271fe5004604480eb1da23b4c0ad80111d9a060c71581e900d608540e18948842b03ac76881771da501ae0758ed11da6056c0088ecd030638ac0f4806b1cd2041c30a8205115208542188ece842b0b242908ec51dae3e8c28483130ebd07a60358001095212bc7658d510b220b0c164818910c23aac7628ed702d239a428483130d9a08146ba8dc722c606b62768ece8307056c76980eb1da200040c184a9095e3b2c6a88591036a21820c1ced301d63b440ad80111d9a168c76a860f011225240da8d511da603ac76884af00223b342c080890b463b5430785cb0fa60a6c73440119da603ac76881830ade3b4c0758ed1094611fc0ad80011c5616bc39581ad1aa2014c0478e6902de18540088a6b158a0fdc1b6899c835b3144734418382ee3b4c0758ed10946056c2c080891292172c0da87d31d5a35420adc49b1da603ac7688581011200042b78f3b1d9a056c8c190d10f72060a0adc0eb1e763b34889849b1da63b442c0808900021d4c6e3815b1d96130c0c1cd511d5a1f4c2e581778c2a39a20adcdf100921374305412f8f6213ea075d0d1097e03aa042c0850b9903ae0978c8701d504d61748282825f43442738ece825b06d47bd4111a196395a044c0891cd103d60be81790256164a075d0f70ab502ae6a880a5895e3b4a04acdf11d9902260448232801300243e8408b89ba1f5a044c4111aa206740008089025a1ee476981ad01163842044c0891c2206b47694089882235440ce800100a60494013808f176202242ce8176811306742088d510002014c0478027024a2ec404480951e664a7c2d490cf0e120f9204ac125033a10446a8808b804e43445d84089896e4342023c02702f9000e013817e8003035c06d80030e1239a40008dc70216354402381e5011206740d583d31c220ddc02c88ac811300046e3810b1aa2043476280891daa39a40528ed108ba03d4048808b1d85024603482090a0e3ebc3b3905a811700046e3810b1aa201a40868ec501123b547348209014a3b44309850700061c34384870f01ea321c70083db1cae3b24049840b2215011e0008dc7021a3b140858d5101123b547348209014a3b44283845d01ea011c3d387a90ece3814761809111a238dc03e8ecb1d5600ec0454091800600046e3810b01b606741bf83d2808f00046e38135021a3b1408580891daa39a410480a51da2184c00180f501b608e411a840b033a3b241dd83d28003022476a8e69014a3b44309850708ba03d404880eb0a6e1f9c3f287eb0ee21ea404a8239014e0004023803d030e3aac6a882bb1d8a0ce4055409582223844734809501b607940f485b281d7029476884dd01d63b2a088c0a51da2022476a8e690c26141c22e80f5008a07b40d48ecb01d641c405340eb812a037c26d92d51d9d025604480030e1e17442f280a51da2022476a85070006036c1ee8ec907c20dfc10a8ec3012a371c085810d1aa23b147348e050c26102c3d48d61033a0f4a04ac00307ba3b241f08ec301123b5410a80a51da2141c07a80951d8a04447348d5100d214c49304095800604bc0f283e11d8602541ee8ec9062e022476a8215014a3b4407a81831aa239a4309815b081607b411d8e11033a014c0754183814a3b440448ed50a0e117401e91d2825f39a40528ed101123b54283800301ea036c309820903063b240978e2b0bf61f3c3d58235034e3b4a0d4c4dd20e22c1a0c1c0891daa0294768815b0472102c76281111aa2225c769415b81123b540528ed108ba1eac3f690010e7e1b2c8a98ed6825f04bc10483bb033617ec0ce87cf0f5608d209ac0a51da2022476a8e690c26042c07a8e2b1b122fcc3d3876702b504ce0918e2a8113000c0528ed101123b2c0c181351aa249543b187690fb21e3c3d48df11d9a168c7698e2b0492432c7648e57042204cc734861520a207947ad8ece826b060c0448ecb000611740528ed101ea044408581a91d8a371c7348ecd012213742d18ed31c5618540358205026a376c7088ed700a60c343b9877520121fcc3d490cb0b962fcc72b858103ca0de4909430d80061c240528ed1190e2c1c8a181e503d20b841728e57158e3b0a0c1c1831cd206a476685a304673b4c0d38e2a83530224765810b1b8e01240528ed109ba37c43ed87710bb5) (q (ReplayFast.packedGroup 6 0x3b3476984a302ee183404480471aa202546e3924b1b5d011e0558ecd01a203ac7698005008e39a44e584db011a3742075c005004e3b82068c1830b023b3476984a30a0a14940bb860d0112172c3f987e91d9e188c2fe851b202a4b5c26d8dc701fa14da055c0611da600140bb860d0112000405580d11aa212dc04780eb036a160471581231da2188c0f485cb0fde35c42fe878f0efa0442091c0d11aa212dc0308001011e06d4055800501d605dc6438123139a13c47c240d1812a371c055842900c200140448c8701a23b447bf872701d6164409184db27220a0c17084c7218e3e5404d82550071048e2598f7f0a26018400086f50cfa157a068c0951b8e02ac030800501a2136c767809d0a3221bc25a912b01d628ac52140d181123b4c2578daf0eda1fb43b487a901ee00140bb860d0a6e141c76a8ecf1eb6060472b40ab8126371c04ac0050359024e0928e2b024e395c105811902ee1834044818b20121e9c0c040499da2144c7cb400582ee00146e380ab0112012476580931da239a40fb8e57040618340f28107046a1e9c80b80d105e20252068c08900923b2c0498ed1000a371c73481f71cae080c0bb860d03ca041c11a87a70ece49546a887a50f3a17448ee912d000638aa055c0890092024c76880051b8e39a40fb8e57040605dc30681e5020e08d43d587ed0f4a1e7426d8ed312d2272c76681cf0ba23e92049c0491d9600146e38e6903ee395c101817703ca183404480931aa2010c07f82350f4e1d9c03e84ad1da5024e0028dc700b205dc0008c870126144c25d80ab018233f42af40ab89d63b3a049c0051b8e01640bb8001190e3b34049854909ea023c7c281b50b61024e0248ecb084e3b4c24f806f000a371c73481f71cae080c049805903ca05dc0448001190e030467e80ab05fa0bec9178f851d563b0c76a804f04863cc44aa87db0b021d5400181328157183404480011d8a041411a87a7202e3cc476a8515098a157a024c0051b8e39a40fb8e57040601640f281770002321c02484f3144202ac67e80d11aa20b24260812d1da63b142af8e2b020a145409188e51da90346766860d011203fc11a87a70f521d9c0688eab1c6e129c76940d1944213cc643899505ee0bfc7628ec310c63812024c0051b8e39a40fb8e57040607940bb860d01123b4408382350f4e1d9c02480d11aa239bc82d40d19da201247668505000a371c73481f71cae080c0bb860d0112079408382350f4e1fcc76984a3049238ac00185810b9501260028dc700b205dc00084290092354425b8623011e2ac40b480a58d024302024c0051b8e39a40fb8e57040605dc306808903ca3b4408382350f4e1d9c82d80a51da100160bb81e50c1a012476580051aa239a40688ed1014a03dc0448daf04721da476a87a91c2d03460688e571cd200146a880491d9601840bb8ed3013203dc0f2860d0112000413a80ab1d9a129c6d787650ed21dc43d48235112e081c76a8ec90a2a240c4128ec306523b12055c4b30a2602aa13ac03d01ee321c26d84f1014e3e143ba8ed50f52225a068c09f26f902ae2af8f7f0cfa1bd2035c0ab1da1001673480051da205dc0248ecb01a20004769809f03ca183404481fb00d63b342518505049238ac0da87b8849308145f981a90f4501ae03084b700d605a4047400580923b2c0968e2b03ca02240bb860d01a213047348bf30f4a1dc43d39009040a3dec0b4818b000a029c26d8dd1030710ac76740498092034607c8e6880933b4c21e80d11c5601240c681831aa1063672b81770c1a02242568daf0ed21ea40c0c7831cd101260688e2b087a079473481811d9a127c213804909b613747688ecf0306354442b8ed50bbe21da0c1d0d100050126024808904f21f5c6a885810005060673480d11c5601240f281770c1a02240c184db014e1dd43d4823504120922068c177161601240f281810fbe1dd406880a71d9a136c0c1c8871d9d06060f281770c1a02243d48bf31cd10346213849f009218340448f0d090e120c768865901a214347678ed71cd2440c17081b91d8a0b948fc8ec282ef02240c1849b02ee06347658ecf0302079413a84db09d6371c0248279098a354213ccdaf01ee449213ac1771d9e1444000856102ee321c87b41819d9e05dc000818109d61d4a0c0c183002206046a8808d008d06060c68ecb030605dc25c8ecd0936371c0448daf0ec61f647698f311daa1dac3e587650ee201e47678511002200040c08eab04ea158426d8dbb01520b848638ec5107609e410f80271e5a05f213ac6cb0dd21b747628ed70626400a0c0c18302ee022476785110022000402f849b004e1a3434781810ac200cc26d828d05c236ea124c5a31da9085609280271a7d084e18580f2810335440448080831b05dc25f818282ef3b44769817703060044734818d00060a6c71541a98fb21e3c2418015031506367688e6903523b540c68ecb00c2060c24d8d51042606b46e382150472070c10f8546835b00040d68752842735447688e6903523b540c68ecb0306126c0f282390426371a11cc107011200f46d787650ed21dc43d480a70f06136c2b9421383ca35447698ed103ee395c101893683533b4c7688011035207941098e2b000635447348209126d084e0d481e51da23b4c0c1849b0112084c1248d5104721e3c0c58e69000a) (ReplayFast.packedGroup 6 0x2c76584ed012a400403d84d28017041c3078089041208d43d587ed0f4e1e2c3d1809d000a384400084a917024004005800d00f6084c0c340cf80a6371c0318ed1014a3b4c3078507000a384404481e51c86136c2768ecb0b0e12a4067853721861fa2067c0631da2041c73440a59aa2040c035406380a6371c000851109d6018c0f2884480c7014c6e380631daa13ac2888ed31cd2134c03ec611000a38440448425085610c47658ecd0b0e127c06540638bbe0ee2029ced3000a384404f80451cd203e40f6807d00c63b540298e570bbe3de47658587014a38ac4cc860d1b1902960ff888c80a739a40028e1103da018c769811d0406024c3c58b8100a63b2c3d28f790f3a22d2040c5df1eb600d47c8407d814a001470880451da602240008c8701f208240f68611221a018c11a84db01021e9c76590171e623b3425d807c814b354407b806a80fb10c428c807d0abd022e0008c87097213ac2188519074e01f62ae931b236d01ae0358ece80f71f6476785190a3a3b3476b86af231d01ae769806b1da2183c6a884af01120014708803f249601f2035ced3000a38446a8803f01120004288806b00f6157424d807d0ec61f6425f80011da63b2c79889531d9901ee0028e11007e022426d84eb09ce371c76584ad011609e2035c60d1da600147088d51007e022403d87690fa601ac9068eca80d701ac000877a80d735440358eab0112000436586e90a9e1b747628ed702020c4c4f4876b0f96400c1a28dc705c2491a035c655000a12fc0b880051c22136c2798dc700d6022e0f68e6880d703dc0028e11007e022490a406381a23b140678d510116029403180890caa01ac7d582e105ca11ba068c2bd0149033e16180a581a23aac0028e11014a047472b80991da203f4022808900020b2476282e9212e3b4c73487770c2a440c0e887cb019e082476483451daa20b409640d181a235440448e2281a304446a880051c22029408d8e2b023a395c10b801501163b4407e8045013e022400090c7107601ec3b187d91d9e048c28c89071d9902960458ed1000a3844022809f01123b4c767842b012a02946a882791b5e3eac26d876505c23fa40a981510b020e2406890c702663d1423d41339ede1a340e2894c81a3195481c40a581163b3c002805701a212dc8ec91af014904be21588311f0d0346768808b1da63b3c04a80051c22011404480d109b604bc0a9878d0fee424476a860f0b9504be767808b0856034426d80570b02130c23a40d19da2022c76780fd000a38440228089014e1dcc3c581530b02034204ac4a3012a3b32096c6cd1dad022e7688ecb011612a4769408b9da23b2c04480051c223b4c58387730f1603f42c390e5002a022a095c68523b1034626180d08247126c00080951cde1ba429c41119aa23aac04484d71d8901de00291af000a044402e84ed085601da088d1af239d03468e78dc708563b340028e1100ae11d426d8ed31cd2346481e89ca812b126c21591d9000a000404a80d11da214e433e817081a3149424d800500d646bc02b8474812b126c8ec842b000a139c03591af00ae35ca029c0051c22079c08e80891da6014c8728d5101023b2a049c0051c221e7c85240818856015c2608c3480a70014708820317063b4402980ff112e207476a8ecb0b463de476685d1094e2b8a029c203000a384408e8e2b00a6354407f8b2b103a1e7c76581cd0ba23de2029c005037e38ac708811d01123dec76590e521fa1e1a024c0051c2204742858089041e17447bc8ecb008f3cc459790e4800b011c02990d1009238ac0238ecb1da600147208d51095a02ac7344053809238ac0238ecb1da600140bb860d01121da43e990d11c82354425691b08093011c765808900a6049c72b80490126354402190ff0101024e02980d1012a3b340008177008e001409380931b8e2de43a98fa5025d0346029812b025200d404a8ecd190e144c25d8f96809304ac0948035012a3b340238ecb1da6321c24d84a90091014e0238ecb1da6001406884ad00a503460c28047000a034472b811100a7014c6a841119cd2011c7658ed3000a05dc3068089000201e405581c30ed21ea43c18dc7012e0164315875302f605e4015867502c503ae013817881a3034476a8ed3008e3b2c00280891cd2014c6a880431ede056a029c05321a2105a068c185008e00142ee859301a2070c029841681a305f40bd805f1f2502ae0218990812b025402390d0812b00140558dc7012a08547154095830a025400080050156371c31586a508fe011c76581770112321c2d885fd0c0a091c7c28e5704663b42055c47f000a05dc3068089015638ac2d885fd0c0a1df473480d11cad02ae0558ece812b3b3c00080050ea6371c23f81770c1a02240558e2b012a218c73480d11e0e395a068ca910f0502ae76980471d96127c00280891c8235446d787630fb23cc476a888d0319025676980471d96127c0bb860d0112443c91387de808f3b3c0238ed101563b347698001012a35442538001008e3b4404a8d510856139c002848f1b8e02246d787690fa603442c084bf1ba1034676981770c1a02242e540958856139c7bc84c11ba21f0c3458538808f02ac7668ed3000a022400085050946034402387e90fca1d9c76780951b8e36bc6a880031c5639a410281a8812b13b43a940478156))) (q (ReplayFast.packedGroup 6 0xd7a005c00b00ae1a7437384f880fb002c00487490032015c52d869d005e02b403e86e7103d01f60058749005e002404a802700321a2c3a4835f004624fc3a58f6f004227ec1b585ed0d0a006c390874507da0f9c1678f6f014a45b403e40ad81ba036c056871e805f009c01740a5963e2bbc0438f20812b009c0058057238a00bc02c86e706e500be005874900ae002400c869d005e0a5a03bc2dd1385015e004800b0e92296c02b845b012a11b4421887f00ae11ac0138fed0bda002421e80a480af002c34e805700ee002c3a48a5b001202543458027087a1a143478479006e100c2f680a59ede06f400d83fb178d01de02e86e709f9015e013800900161d2400c80951a2e1a2c21e84cb099a42c4276802f06be015c232893f1ede1a14895801b00ee4a8c0f589d6812b00cc781402f80161d243a58735001200bc1af408b95562f1a017ca5b0aee1824266893f10862ecc3958aca8017002434e802f0116002a049c71310f1022e0ed809480171a74004802f24a21a2c0058093011624fc04ac73b0e063ea2045c0090d1600bc34e925100161a3c8be869d0116160c27c40938d3a49441af8f750bc5022e34e854b0b061a5c27f402f8d1600ba040c25707c501ee39d870307c500be34e8009005e022c04086850d1e01ec4fb919706c641ac018870307c60ffc327407b9ede01ea045c1db125637b203dc6850102002434e807b09fa022c40f873b0e0220fa045c10d16f5022648e8aee80f7020403d408580563c7a03dc0090a9e006434786851056419c00d896507f601ea040c69d005e49441af85df1256445a03ec9dd25c64cd45cc407b93ba2e64592931326d101de4be839716ad00be34e802f001201dc39d8efb09961c0c4fd82dd01362ca47a8869d22e60d4203bc5df0e761c5c1af402f8d3a1cec04d869d09b61c0444885e3005e13f427f85430aa63d444c2883b149e0c2c36586851efe32b46478c7900ee3d2c6024077848201dc3d987c70902400c60740778ee202a4603402f8e02178c41f8891001200bc2a185530526123c4c28a4f004621f466f8cd518f233ac3f08c8e805f1c0441f80090d3a207c27c80dd015a1c5416f80372689002634e802f001241ac03b8da31bde2c341ac807b06120c0c05982d9149e3d44376407b80121a7403b873b1b4637bc586906b005e01ec16c82f70f8101ee1ac8703161a17b434e830507c602cc1f6882d0dda150c74e86850efd01de004906b0e6a1d2452d807d017201dc0f0807b01021f748508085051243dc8274085804e01ec39a80090e92296c03e80b320d600bc04088a30fba428405d80b900ee078449687490e6a1a7436d90f70d1e0abc16182c109f20cd422d83dd242648a447f8a0901a50206004915880f700243a48a5b0e6a01f483580b305b2456407940778bd21c3c878857e801300bc34e85df0996002403d80770e7501ee381835916520f941f488350166154c03d407786b20024266809d0d3a24b4038c309211a02e40384009805e458426684cb0bbe027434e8033003e0e1c4638b2907d220d43ee82d90166154c184871f00121cd43a5891f09d21cac0cb81170ca209c415f82ad130d002600f8da30d1e0022017c07711c64a2c2f187010afa01f405c802e80fb41ac34e84fd0c3e13947a8407b8d3a0c14184837305b623b203bc02706bd01ae1ba83e880c7181c8c5405b828a3bba029c23114f61872028c7131f4d013616c83ff07cd01260e389ee808f016409381f702f100367b78934801700dc011828c8013439c2c140058a2600146e490f8800b13d419991d080033b3c00280531b8e0124028800900023b2c27684b7025d000603180531b8e0124028800d1daa002c72b8ed3000a38440448001017e13ac2768ed11d9612a430785870b960014708811d01121fc47f4805b21c900260298dc70092014476980051c2200047668047017e136c27584ed1da200247654047801a3b547698ecd000a38440058e57023a014c6e3808903ca011c03b8eca8093003476a800b1cae014c6e38ed30002321c6a8806b014a04047688ec50a2213ac0458ecd094e01340f280490dca10ea026c0051c2202242478f6f1d96161c0428f30801b0014708800b1cae04740298dc71da6003427584ed1da23b2c0268d510206016c3c4404d801a014c6e384ed1d9613ac76884db1da60014708804d00123b32026c00d00a6371c02680bb000a384476984ed1d96161c2758ed1095216640058e5700f612f44d6407b800a384402dc1e71cd1013600280531b8e003427685991d960004708800b1cae047426d84eb1da2013403180bc809b00147088ed30b0e0134254808900a2016c6a88eab24aa1d943d68fe923c211540aa8ecd04c224942d181c0801b00340118a68801b003476580531b8e000405f806383ca39a40028e111da6002c72b811d011243943c58092801b014c03b8dc6801300248f0400b80163b5400681e5010100360298dc700163b5473485df0a364b5c76580631da23b4c00684db127e12a40028e110b0e01342128431089e3b343ea87e9139500360298dc71da6018c768800b1daa39a430a85df0a364b5c76584a9000a38442c38089202a4b3c21280cb1d99002e0318ed100a6371c76980051c22022430780cf1cd2082403e8107046a1e9c3d187ab20121fb46d38e2b042e) (q (ReplayFast.packedGroup 6 0x223c111839284632a0c4cb80a313e1084e0e081a7036234820dacf6f0369078e8df80d2837b2a7c2eb41b5921245dc47b868b1dd624420bacc23182e1b34614413f9ede068a042c7151096330200ec01d1dc500ae09f8623003e00ac4f690d102c63644345845f1af246bc0088759217a1df404286811efd04fe015801f13da43440b18d910d16117c6bc91af002218143be88db02ea0216109883c805742fc0478d910d4a43440b1802b1afe139c26486228057007c008808f1b2246bc042813f0c0a1df46bc802b02eb025c48f413f811e43442798622810b023c352871509fa3e1404786a509fa00446c890d102c62734774808501360384071813e810b023c35281630ade1c5404286910e4e092c118408f811e4342085ca1501a1023e085801f011e46ba085d1af021600440b1801f0ade06f4868907d02ea1cf40da8f6f217e084c8a381e315922bfc10bc9b715be2d5a109c2a9151a40fc2af88352412256a0f1c139042642f40f18edb15960dac1c78a5325c605c456f8a6284272274311860503c63b6c5658dd71c7506d60b191af002215bc10b8213036a3dbc043823320da006a0dac1751b2606d444e86850ab508ce4dc8b05045a2da2109cf6f169626cc1168afe837b46bc73e81630e7a43420bac42905a105ce2d889c10b59042e0088e4302c6007c8d787530eb2036c0858173219a4344168832b085222746e74173a35e042c00887590272390c0b1801f02de43441688429113a3dbc564927314e9042e868801f011f06a40db81630ade10f416884291b263dbc0de40118ade1654047856f02c200442cb8163003e05cc2b785931f6e058422f84291bc22952047c56f0b26058c7db80110b2e023c0ba8161003e1a2c6fc90bf161a06a47b7810b01d600ac2148a55113a1c245848aca83ef4af4026837a8217373c57f8b4b1d0e2b22047c08f021607ea0b9d24f01d500460088099235e05cc0b0863f003e311404c81730e4e3edc2bc88428023004404c816303ee24f434841f78022058c34891af03ee00440b081731f6e007c57e809902c61a8c4f6845f0512084c7b7832b003625cc4a784331b9d07de7db801f035246bc0fb835515523edc00f81a9235e07dc1aa83df08421cdc2b6401186b246bc34f817522fa1d240088d8d06bd00468d7869f03ee0c2410583051bf2007c8be81631f6e06a43a483df02e6058404c803915fa1c541f08e551b32004436d8f6f03523c4411c8e391d060e9411942399ede006c0d4897d0cba08e473d82c321ee10a41e24239835238cc119cac1127208bc57442179ede031a10acf4d095a3d720b1c68702c5082e825830882c73dbc0b190d1087a09b20b1d0d108ce009c00f856f047a114455740eb8072210c878401f8e2a15bc395837f02c6007c0758281208a092c13d8933112503ae00f827d003e03ac152820a81d70dfc0cb887f235e493c075420b85821b5a0cbc37f032e3d0c8d4856f0e2a19cc1d44197a352065400f816306fe1cac2b78715211e1234138401f82c60dfc395856f0e2a065c0ca90d1003e423c8d7820b0302211a00fc01f032e058c5218f171351007e0cb81950ade444c35290d10b2a11b400f419782c60dfc395856f0e2a08cc0cb820b84f61c420cbc56f032e434410a819721a21cac2b7820b096a16ba105c197042e46bc1198139033243448b5816309b20d5c301843d041606f210bd1af0ade164c8c9821684671a1c0cbd1af0466058c0cb86a50ade0dfc38a91ff1ce108ce0b181970d3e1a420cbc2330042008c0b180591082190c18481970cce0b1c75d4233832e434400fcf5306fe1cac2b785af255a10a4558856f0e2a4114469890f003d065e7a9816306fe1cac2b78715032e434403090b908ee00e4921842d042f009c10b4231a4860c1a0b1c6a321a20dfc2b79045012619447a98162842f007c0bc4215896a4a7a109d2df0562023a107c6e90ab500b62b781610b26007e00f81970e5600b2063c0c705a5007e00f857b032e0e0c395802702fa1c547e18f95073500b625a8fc2803f0f3c0cb86d7006a007c019802d0e563f0c18c851f1e79082e9ab8733001a1714068420398321cea0f5c25707c90196032918b0c0e269a02ec47308f2017424541e980da43a20eac4350601057e0af907c839f009c0b841cd806605840948468838335147538e26837f0524467406b83b601aa0dec01b254606b63d78bc682bf00cc0168e9b116503d6104850f0419017e235815f1f3e017c07a41a9804e0f6207ac0f50b3106362f887468317170c2de8a6481fb0fc446f840f068203f2059c0b31ed9020659e8080819b043c06640ab895a02aa0c1cb3920bd06061e7838082f70f3450f417784de0a820b8cf6f157505a639383b082c7119c1db415b80e631820aac49b107104ce0a48364825f0ba4990412d828622c2032c1d52316181c03241238cb60eaa083c1070237046c069411d967a41cc4fd411b86fe1a047b78b571556006a088c0411af625ea083cf6f159103f61b68f2f25ee4734780850f041234ba07bc3cb22e9034e7b78b4c81a33dbc55340cf84c22812065c6a5204102f649489f10292288a044c08913fd02ce0049042815b28748b840a5804e29d204ac82f14a501f631d865680af253c85b8920805f100421040098012009c017807d00420dfc4fd800b0bbe) (ReplayFast.packedGroup 6 0xb2c164841a80bb160c02e40c9819245fa097c12f072509e60048ad506bd07a679792f70a1e0fc41b6840d081e47347808105041207a213bcf6f161d01f622f807c84d7208412ec277054d094e2e08a64839b0dfc38a856f235e35e400f8d91039a23f20dac6ff0e26172207ec1b501f908f60da8fda847306d4404420d836a08320c3c1b5030d08d60da8252842b06d424e420f836a3fe20f6c1b51e7d07a60da8d2e839706d46a441b9836a1ffa0abc1b50ead054e0da87c482a306d47ee40df81be33020a0c55b08e619240d18f14823f076c95e807320c61a8c4248b3104fe0b6c05a82ef0cad045e1eb805a821b2084427859481f32e8c4dd8b1481eb1a1c00d40e7830226a206fc04b183101e639a842121a901d621884390cf501163358690802b28ec1cc8e8e802706ac00a8013093601e407a820903da03e47df87690f5208d4309860d0eca1dc468c84db112e388c022904708860ce403a80df041e3be203ac2c71e1d00567df87650ee208240f680f90ed21ea411a8d191c460114009807901ea184c30684db112e3fa43b180690a06137c0e5843d02ae043424d8f0f00ea0852009c1b5041207b407c8fbf0ed21ea411a87650ee2346444b875b1fd2388c02290470ece00540a8815700260484470826b01ce103419c85f320a5039e10480692296045c1754015841207b407c8fbf0ed21ea411a86130eca1dc468c8fe90f5a1d8c7118045208e1d9c034810d081a039c00a81178be6498200ad29305d6097400a40e78c26137a00ac0e7002a050422940e7836a039c0a9410d836a07b402282e9023e0e340a0836f09be039e220875080f306d410481ed01f23efc3b487a9046a184c3b287711a32136c44b8e23008a411c03c809f0bda06e419b82e905ca3b7419c90530a06142c2f7889f0c1a0b8408b80e7021a3acc1968e20821b043425c8ef2821b0f7c72f810d1cc1045e08b8e6315da240c77a411f82a6055c08f838c837308240f680f91f7e1da43d482350c2606e402281ed0412411c20682c7041207b407c8fbf0ed21ea43b287711a32136c44b8045208e1d9c0f482390a163c144438f0884730fb403492611c4107a60da81ed1f7e1d943b88d1909b61da43d48897041203e43b1823903d2142c782810d1e1108e60f68fbf0ed21ea444b8e2305c238a476340f5836a08240f68fbf008a411c3b380690a1e03d411e84428373037c10481ed1c46011482381b9047108f618f840c83730b847df81ed0ed21ea444b833908123bdc20681b9063e3caa11cc1b5041207b407c8fbf0ed21ea43b287711a32136c44b804520a6143c2858f1d1e4a3cac086c4311c95037e10481ed01f23efc3b487a9046a1844793402f81da10040e9802f03f207ec7a7923107cd031e3a4924f101a1b0477f83530ab2421a062c9df0d5a277202dc057018a25cc02d885d153225c2062c23900b7016c063894313ee25c421780c51fca25b2062c057018a01cc00c40c580b6009c02f405b80b60b3c4b880df12e61a2c06240df80b60b3c4b8916d16aa090c4b6405b818e250c02d895d00ae037c12d8dad021a25b41aa90a10602253c42e809f13f1043606389431092016a06fc05b01be031c424894281bf031c4a1805b12da0d544b8895d004e003473a894f07264a540a240c5a2da25b202dc0570032009c0a2805704f6223c34586810d1a0c8202bc027047a09e4140827d051224a402b828b028a05f4407805b01ba037c062810d09aa008470a8e0d05be0b8c709428b851224a413c828112420a8c4a7428984f2253c0638943051201444b691510d3e25cc0b190b31b9d0a261408921018e250c013800d12ba4dbc5098938850309e41408a61051215c40ed8a6d0b250a26013828a8503031c4a1895f050225742b488af0ba50a0645e828103b62de4140c279129e0a040fd809f09c50a060e3895f018e250c3a681bc84fb031c48a894284f308f4063894304f210dc13e80b112d909f60638923128509e60638943004e003413c827d142649cc49c427d818e250c4918279004e00344478392847b08f413e81390512470401380c712861d3411e82891ee609f409c8971050225b412d89b502890a26140896d12e2096c915843d129e39d4868895c847b096c013800d0726009c140896d018e250c09c823d027207fc05891a510190a06013800d0502096c0638943239a214c49c42818e26031c7d3894284fb096c13dc02707260032136c44d0497290432642398d1625b44a7868500361a3c8368dce818f009c006897104da25b41258409047219bc063424789b6023a063c26d12da092c013800d08122484063894f0ad6023c4ae40c7848e25cc4f580c684f3009c09c823da35e0512063c027001a09b449082470812259c11c80c7047a136c209831104f2373413ac275072509e62048027001a09b4490823d018e104c188823909b6259c123895d028a48f413acf4b264109b6123826c8497091c4b989710d1624a4013800d12f225b2123c027001a092c4b6824704ea24a406780b11241091e125824684eb25c4352824b083225b2138c6f306d61bdc137ce5923ee478a136c68b12e509563528418849725c456f893904930dfc5558242848f009c00684090471090e340801a847b250c063840e8473253c4b68971047223144ae423992da25c41c4862f011e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4c34884b909361494080807f0ed61f2c0b5819998ee31cc62982071fc206c411e86ce82d71c4c348849b020201fc3b18ffb001a1cd4210816b18ba316c15a8c55022248e41d18c2b036e43520b5c7130d22126c080807f0ed61f2c3b487a909721c0c0b58cc9196e0ad4644831d19a2332c36183e282d706c408087130e2a0c44103840b229608ec13b80fb03ca18342db816b010e08cc323927a832731f45f68ccf19c6319c0808311040e01fc0f6876b0a1a1f2c6798ce91d6e1b0c64f4145809631f45f68ccf18ce0c4420581d11dba06ac5058145181505ae6638c03229640340a2c1e505c23ae2066c1031826306c6088bd3184a0c44103840b0362282c82382e105d2079461080cd001d02ae0068735084201146548bdf196231646538c6f01561d8c7fd8ca5056a32147229239074630c486a804b036e305a081c10317ca013c5ed409f8e2a1c4c348849b001a1ce404f82e901523d2c18487730ece36ac5f68927073a2f841e7816a826f1c4c25f8690808b0b0402241218e261c5425990c0808b011465c8be10e2a12fc74080651976129c6604115861e0a640744045808a2f841578001022a12e403284ad198104560068ca50202331438986ff0dfa36fc65d849b0639011600682af008a1bf438187150e2e32945f080011976040402184a1084e019407486870ec61d9466087d91e62330c88383bd196e32f43618c9921b634ac1d281191866087c0cd819d01be3a140f2914b18b5011638984b90089041e65c84f317fd040e021804118e903fe0c3876280f73dbc02d400d85660b24006834f03961a1c032807b01ca03bc24b8137058e041a03dc00d0e0601ec59e88a080f7072c34380650592051400680e100f606741eb88331fde03fc65f407b81c2072c34382c9001a0d841a7873503c6183415e82c718e22f8403d841f18b60794893889a80f71cd438a87390e2e05f40cf400d83961a14381800d04ca01ea07fc2bd0cb22f840008c710206129482b8cbb0ec619ac7fd92e5198901ee0e5868700ca0b241638cbf02422f82006c07b039604540cc8221043a086415e82c70d0e0b240c98717010a30cc6388be118b6311c30681a5008203fc57c800d1ffa079c939419380ca1c4c38a8b431fde064c0dd8d59197e12545f084ab219232e20ccc349080d01ee16381cb022a066465b82e10e061cd439c8f6f07ca01ec17982f517fe0a34149828905920acc5f08c710cb21c4c38a80010636090414a86870f6605043b884db10090a26145828885271c4c508428d8e2a0fc4587428b8d0e072a144c7130e2a1c5c032844b197211cc45982891a2e037a144c703167a0d2439a81d306ae085e0b286030c4d06667b787130e6a1ce457a8aef00f6246c5794115822a06640e58703042d045637e8703022a0c94191902e822b05140e58703054a1a1c1d4811511aa078a08ac7130e2a1ce408a813701ca00c42af41378dfe1bf409b8884842f0b1c32041e3858e02120e5cf6f028a0b1c35f8d95198905161648144833f2824101415b8e2a053600180de828b0b1c5f086e90d1e32fc0328121895e330208dc0612181041e5f080fd997e129465d40d38e4218b42588f2f24e60fc4551840f11be048435e86bb033e072a032cf6f00c9023e6b680fc80cb023c4db8b5b16ae01947f280d280cb0194322810680cb019457f808f042d01960b38a7500ca26cc0a28a0f029a2cec0f18645029e49cc08d8ac8829b023c4db8145141e059c53a8065136622dc0a680d302362b2493a91cd00b6096c56b8c4b165a13845a5414d82ce29d40a28b9f141d051604789b7028a034c94e8b56828b05140288b4a828b2d5c03289b302ce29d404789b70d5a02945649273169e4dbc09c85f1167647245a040a5a3de007c0bd82cf028a28da032cb57014a00640a68065231505360528b4b011e26dc8268b40814b023c4db88c9159202941f6872323c62d5a052cb650e9a00bc45b8eff1141023e0138a750d16034c0a68a0f04c2023c4d991bf07262cec09c838d0dee2002047c0a50e922a7c0a68a0f0d16034c0138a75011e2d040ad8b3b0ba6159c453415b8d16034c0138a75029a283c130808f16823ef453c8392829b029434580d3004e29d40478b41217e2cec2b4814d19fa0d640ad8b2d0346238402588ce829b029485f8b3b0d16009c53a89b3051217b446b8b93034502960478b41169602940138a7506fe0a2c507868b0be2034c130838d0df21bcc2ea814d11d10a2e0478b41169617c4144c0a5011e2d04898801f16750296052828b15921c8c0478b4106da0a248168b3a85171a2c58c80d285130a2c3a5879505110a2e5648aff07e21c8c0478b41170a0a243458ac90e46034c0478b41217e2cec2b491db16ad0a26564868b01a6283c01389d114e9023e052808f05120e2c00c42898d1626cc0478a0f01a646fc4ec8b3a811f02941c48b570d16034c1448aff011e076c83485ed25ee2b241bf85f8811f2d5c345828901a6002459689b30ad6023c59d428981a600245968df9118a2cea032c5ed0bfa181c3048065136e0a2c14489b28517076c02692bd11450a260b38a75260a006c0e48ac924e64dbc09c91c9167501960b38a75116e00243a5868b1bf22cb403280d3167615ac4d940fb81f60ba41a14281a6de2bca13ec2b51981094e2dd825284f7) (q (ReplayFast.packedGroup 6 0x29c03780a9007a0c3c0ce90590ed61f2c1a282e10e2e1c4c7e28100800f0c3c82c876b0f960d1c00392f724b100f6006847d192231540818115008600f46458bfb0ec2323a08ac07f0ec61dac3b6878f0f961fb47f090011912325408a83cf1eb2325c18985091f463a8411381ec822b43541d183b51c3230ba081cc5500ca003439a840907ae108400a807f0ed61db43e587ed1d42400464b8c950d0e441a00ac7130e2a1c5c01d803f008600f40208c1519162fec636817f02fa011c00a913f212904065e48a4b0e2e05c43898bc90202040c4e88114820700fc29441018e2647ac5e440e985c23dbc5e480e9047e274492c40fb81f600c45f587350c522fb45ec861501fb3dbc5e140fb81520194053803117d61a1c36686bf17e102a6053806f0e26126c0548bdd01f62f9407e8bdb0d22196473c8bd10ec22fa207ec0a910d503ee01880a917d612a45f640a9806202a407d88eb19d903ee01880a9093603ec1608cbe81f71c4c01886910cb201bc64880a718f639e4604876119cd02a624d80a700de1c4c38a84ab094a02a46458c8d08e631a4740818909b62fec6368c9706261b347a540a9894a12ac05482c119721c547408cba8153029c257849b0e261a4463e8659094a12bc255849b11761ecc3b88cd90e261c5423984db0152338c6348c0a814f00c40068caf17be11f407d87690f52029c07e810103ca329403d800d036e32c4618900518b1040607e8031001a32bc5ef806f190a11f405387150e2e05f40068caf08fa32940db8cb1186231642938205081a020a07ec00d182e012c65840a781f61d943b8800d014e305c0d78cb0814f067400687130e2a1c5c1d6817d03ca03f45fe803d160e029c65484db216903f60ce87150e2e0034139812518b2069461840fb801a1c4c38a8717058a32a407d913d1b5601fc82c8c6f17fa00fc0ce8c17194a00541d6817d017642d207dc00d095e32c204fc06f006200345f58c91195e31ec23e8331117501be018806f056a32fa037c2b5055e00340cf806f0e261a4424d8ca518e2027c35f8cc4819b1c4c38b80cd163d03a63898bc90e2a1ce438b9035117232e4280833c80df067c018867100dd027e02087170d9a05c418987130e2a418407482610eda2f245c687ed0e3646f47d1406f8d0e0ad407e8064808b3204639910718fd00c6018849b00de011404f8c7d097e12e466c810101f609f464940fb99c61bf4380861701f633ca04fc09f006201140a28157097e040c0d8849b03361d8c3ec8ffb02d6126c00681191956321465484270331046624d88bb02323af464541b1808a00c404f814502ae12fc081849b056a066c3b187d919763af465c419b801a26440748c5882d7126c63b8ebd18e9055e25c8030828b00c425c806f028a1bf438085af0cb23dbc025806f1b2a30a48248cc4828b196437e870101f7441c2d4409f806212e404f86fd0e0214542d4409f806212e425f804500de126c34390e317e2067c04f403180de0114006871300ca1a4432c80fb17be2fb45ed803117ca127c5f3867117ba39e45e883a717d100c65ed8bed001a2f7c38987150e7211cc27984db00620c245e880ab015215042a8877324821ed407988bb065e2f7207dc713008a1a4432c806502ae03ec63e84ad18ea04840308dd281f71c4c022800d0d2219640ab867101f605140908c6900c2012c0078c16828b019438980450d2219640ab866b0ce203ec2568193191622ec7fd8763028903ee00680fa82af019400687130e2a055c0b5819a833f0ad45f04119801a32ac45d8c8c80df01bc34381188203126c32c800d17da32c467184bf0082040466c807f084e1d8c3ec8ffb090a1434679866d1926066612092e0823304640378659008a0034389871500ca055c0cc8bed033732c467184a119b211cc2798c0b198239e415a8c928333019402287130e2a05ac5f3849f17ca11cc2738be882d7019400687130e2a1ce425684a719a632ac23984f309b60c2460282e9050606740aa415797b631dc2538c7c8233011438987150972019408c8bdb18fa12b463a84292192374a08cc06f0e2612e403286710cd6144c32c87150232055c2af8473021e05ac0c9c00d17be12b4654415780ca01bc32c800d0e261c540ab8bdf196a321425692e519523fec279842921921d8c5fe88e7182d055e03780650cb21c4c38a8157092a012c00790c902d705ac2568bdd1cf22f42007cc151cf2003a0b5cc8b1cf2300a0abc065074e31a40ab8c8b095a2f720abc65904821f347fd876317d2051638a84ad13d233742e385bd026f22245cc4119801a01bc25c86710cb203ee6588c931cf2302c1d38ce88157019438a8253246d01be03786fd0e261c047e58690813f2f945f38bdb0c2e2f72037c045026e040c29287130d22126c25c80ab032601bc2a4809f020201fc3b287690ed61dc43d487cb0332136c0068735084202a408c80fb17ee13ac6314119980213ac66540fb8362040438987150e2e081c205900d229608ec13b81e50b6e021c066c26114c5027e38986910a92136c0228be317b60c4404f8aa517a101be02281030e261a4424d84b90156064c0068145019a05ac5f28bd917c62f9c5ed8dff00de109c5f082b517ba090407d87c90f6a055c722923902320e8c5ea81b7224503ee188900d01f60b848cd8bd082d7) (ReplayFast.packedGroup 6 0x19401d8031000e1c4c38a84ad094e336c672847309e63a0426d854f181a010463f40478e021bf42d484b900610116018909900ca00ec38987350e2a330431284ad094e021465c8cbb02360712020c18b026900ee37e87010b5a00c401d8bed007f00345ef80070e2a1ce438b804b17a60494139921717a20c245ed82e9124e05542aa806480772f840db8cd717d900c601d803117d900ee0188ced000e005400680070e6a1ce437680310dfa1c04255803b19b100c637e87011b42003401f803108fa04245ef403f800e2fac39a800d0e721bb437e87010d1e0194475803b831216a2018c7350c4200c45f7803f0fd61ea438a860f14ca1c5c0688bd517c200ec0db8bd917a608240a78b82807f183c28380070d961c4c38a853d0a76126c25784a909b647b201dc0070e2a0362018c007095e00563478064800f02a407d800d006211f400a819d20b21dac3e5803b07ae0f3c0038065014e01bc46a803f0d0e010402380450d9a1c5438b806906860c3c1888c97191214fc085910722b501a67b780cc808b01bc054803b002a0f3c1eb803111aa00fc0208047001a01e407d847d033a41643b587cb014e324404f830f02220d0c392872f019901060548065001a01bc03c8687007e005401880fb08fa067482c87650eb61d8c0038069014e0cfc022804119220444939901e8083029c00380310152005446a803b079e03ec006847d033a416401f80690ec63dbc19d87170082042c2958227037101060548065001a01bc03c868700620054053800701f611f40ce90590eca1d6c01f80690ec60114020807f1ede006c62a8083022101fe19f826704d209141c740458676314c63d840b0d9a061c0224079858200ea023c71700f2298c9c78ac0807f00ec16080310152019400a88d501f600ec1eb83cf000e029c03787130d0e00fc03c801b008e3154629811100fe169c041c0310152005400380a70e4a1b3407d800d08fa067482c87630fb218b49518df10cbd01fe3668c6b001a1ce408a8302808f235402380798e2a14fa023c7150e2e006c0238df31ada0252023c139001a11f40ce90590ed21f4c3b181e503f23b7402383df199e18542e740478d9a011c64b8c891906441c0488c94808f1b343de8069061e061c023818f0089011e64d8ca3220e328201fc0a9001a01bc07d8139006211f400a819d20b21d8c7fd879b0f7a00ec1eb8007014e32446328c7b1ede00fc0f281f91dba33341ef8c9d05ae1b3a01fc00d0e2a1ce438b8df3067e102c4ea8ccd06060f7c8528c4e802b00ec003803101f602a403280a700de1c5438b8015007e0b0434380471922319463d81ab0222016c1d181a9141214fc20481e50c1a1fea023c00d08fa00fc03f876300d21cd438a87170d9a011c62a8c5318d60c3c08883a300f228242b291070206189c0d0853f00b5011e0d5807a802b00ec160803b000e003401880fb08fa02a403280a700de1c5438b86870106315400a8c6d182a01fc0be87630eca07943c78771212e2fec1398047024a310c6179077034a497c02d408381d2003423e80690e2a1c5c187808302fa05d46088c13227a04443b183a3030e01e48838c2681070c3c07486cd001a11f403286fd0e061cd438a87390e2e04646298c81182603fc210807918e60f0c103840b024a020c139817f174202dc5fc81011f8e2c1207fcc5300d215948838c2d18fe03fc82e411983ca0c3c034800d227a04443b187690ed60e8c3d487cb035201e4204856506860b8c0818e0318d6315c08ac6c318c5040e6158c3d030e441c61d40e9801a1c5438b8c9118ca308c63d817d008204440f283a3035201e420485650e6230da01ec68700c900ee01d876b0f961d8c018806f014e02a407d8007001a0b34032868701d232fc3668cc500020c3c23e80690e261bf438187150e2e00f462d8343030e0b846618867220e485c65b83bd22023afc619403b806201bc05380a901f6001c00682cd00ca1a1c074847d0e6a1c5439c871700fe416401d803f040622ac0bf40e9801a11f40ce905920221dac3e5825b001a11f4074871700020c3c1a1810102061e4453141038e2626fc5cf8b1e82033dbc00d40e980d200f619d833f0ed61f2c3b18cbf18b61b340c3900d198a330c8838cb6800f003401880fb08fa01a40548065014e01bc389871702e200f41668687197e000462d830f042a04040ce800701d241d2080c00d202232fc62d81150e2a2c9c13b8941164216fc7e3403d8e2e05c4006803101f611f405480a700de00f4187810108120f2c1a384610f921d9c89e807f007e4e3a080c0a7006201bc05480fb007a040486a83a30222040c08c8115028b3dbc59341198582314a08ac30f00d208542058fc50e6a016c11786291785040e1608c7a8203029c018806f015203ec01e830f001a11f40ce83cf20b21d8c3b587cb068a11840818c651fc204547e28100822b1c5c0b88ffb0bda188c8e6871702e21c4c38a826111762e345e48bb50e4a46f2081c0a7006201bc05480fb007a0c3c006847d033a41643b587cb068e1d8c0348103022a08d42074115879e1184006847d061e067482c876b0f964bdc1a34101801a11f4187819d20b21dac3e5834505c21c5c38981008207003401880fb08fa029c03780a9007a0c3c0ce90590ed61f2c03482151fc2003401880fb08fa))) (q (ReplayFast.packedGroup 6 0x193421e844d0b322df200ac4490029003e3458baf001a00c45b1400d8016003c5d7868b1752003446e8bad007602c434580431f42010403091c0808300047d080bb0d3a46dc23c8843008207f413c861f0415010e0588037006a008c5ae86eb131640ea020cfa110da11e201dc0b10a9636149628457004e02ca007c001001e2ea43508bad0d5a002c0398a2900323e0c4d88b14801f4a745d6400d8002002c33c90a91751002e7b78043001a002c5708baf011e003a005c0431ede2724006800b16c600ec5be88d7266a15ac22386f71752019433f8bad1b2a1a4a01dcf6f175a3dbc02b8ba9001e010c5d788dd00821ab401d89b11451016629780648077043412e803a80af3dbc00789c9001a010c5d78041019e065c514400b9ede2374020800b03023a6a005c0431ede2ebc4e4800d001e015c5d480cf14521a9400540579ede27240068b7d247a096c46b843d00821a84346837d0cad010e7b78027153a1a2c7b78041175223744e48043030226a45be814f119e112c00a40439ede003c57080430cb207a2021c00f0d163dbc5d48ae101a6006a007c00f0085012e27780648083012c7b780570081012e7b78027153a003c58a89c9028649d45708049a58601245b04047809207ba022c0d303d10106007804100873dbc58a404194ee01043458f6f004e2a744e4800f00821b2c5d480f91f660c440218b7d029e15ac13a4043804e3dbc4e4800f17522eb407c83370c5e2a740218a2904c2088c0974043804e27247d983ed153a4e2c1f183e706d6071c056838c8083003c02180411ede2b8458a8db51745010e020899b004e263400789a5011e271a020c0411ede2722020c00f1ede2c547b78ba3001a3dbc52f800f06fe08b47d983ed07ea0fcc1f283e3038e0b3c46c8bad0d5a1a540f780f90dde18d431b814b027a0d04358820e807f00047b840138e9a03da007cf6f0026003c5d68027153a25445d786ad0149004e5148027153a003c0098ba904922eb201dcfb50035004e13091eb0392006a007c0271ede2a74570803b1752285c007806502c6004a007c00f1ede00ec5d4803f175a1ab4946825516c500fe7b7803b1752009c54e8b9f1451004e7b7802700262a7201dc68d00ca00047b78681003600ec5b186a1007e3e0c5d1403f8d32003a01dcf6f001e00c634680650866090a007c00f14bd004e4e48ae126de2df2007cf6f001e00345d48a2706ba1a7c5d686850c961ad400d400f9ede1a2c5d7400d804e3dbc54e400b88322eb2003c44d0c99000e1e3863b0c7a11c408e4001800e1c540058003000e00c4000400b800e0b2c06f40018026019401d800b000e00343898715198a32941898043197e000465d849f197200fc16184730d9631c426d8f4b020d00060038043197e044c0208065001e144c65c82c3001a32946388007056e0004120819d0e261bf438a87390e02056c61985ad026232dc1108835060632647b782e3146a112c511404380ca00ec25184a91976003c65c40418076001c39a871510960f0406f403f8016001c37e82b7036900ee00382cb198100c637e8701097a16ba005c00b00270b2c003400f800e1c4c38a922c8017004c032800f197e002c38986910cd632ec2518cc08027001c25e80070dfa1c54380814d0b5d003e00384c5000e002c0068ca50e260b0c3488c71056e19640008e7917fe0e9c65e400b8dba32fc660800f001632ea007c007031212f465c84a900c9002e2518014800f002c34780068017004c00585a3007d002e007800b00ca00c425384af000e00ec2a78ce0807f002c0328031095a1c4c38a800f000e00fc2a784730026147c37e85fd1d26335201fc00d0e6a1ce4020400f8016019401884a70026001c00686fd0e6a1ce4380803f0b5e003c020c6ed031223aa007c6fd00161c54380801300ca00c4253803f0b5e012c38982370e2e299c425800f12a6070c0878529008a26f2007c00b00ca00c437e87150e02004c253803f0b5e145402584ad001a010460e8c1709e6435c7408f3d0cb2003c6ee4041801601940188013094e00fc25686fd0e2a1c042d7804b0e2608dc38b8a670a5226f40218121197201142758cd4807f012c38a884b0b46307c0db8cba8063002c018804117aa00fc0258bd3036e2f82020c0070062061400985150dfa01042fe854f1d262fa2020c00b006201940c2804117ca2f8438987150e2e299c11b82530e522e7c4de8aa5008b003439c90308087003439c80592699010600587130dfa1c54380804b0b5e046c5e9403180160194003800d0e6a1ce43768beb094612a45f3818917c9002e5f6800b000e04ac674400b80ca1c4c38a800b006100ee03287130e2a00c62398030801701940188ce300ca129400980070dfa1c04676854f09ce16bc0058f7c80271bf438080130b5100c68c0845880271cd43128069000e00c401d804700261b74022805d19e6336402180410a2601bc2188855006a1bf438085ad056a324c03c90270e7e333a03cc19d04720824633405d80ca1bf438a8701095a212c025805d0b5901be342849880bb06dc60e40138082011c01d8031001a1c4c38a847309e610a4864858300ba37740558c0b184a004c6334069808e019401d80310a4a001c00687130e2a32c42538193195611cc2148e81083a153c02e80aa808333c40068cb3008e) (q (ReplayFast.packedGroup 6 0x3e7b7801b173201d4039802f015a1a940078bc1010e284c2b1401b9ede02b44858df9179e02dc5ba800f22262f040328699003605dc74d40b7815a37e40b18f6f179e01cc01790b300c901d67b7807504b601cc716802e80eb018c12d882300d73dbc5cc923d13b9019e5098af280c73dbc056890b03b6013495e8067016a4e2403180f280cf3dbc056890b00ce01ac41f82db0afd019e7b780ad03b6013405580670a4617b495e8bcf1216146c12b81eb227e02dc7ef870908364c1400d82b500e901ce7b780ad1216047c0398f6f13ba02b4013835514262cc413f88490d024b8c5798e431eca49d408b82cc80e73dbc05680c725c601cc05d935480e73dbc039813903061c72063c3af08c6059a05dca13015b009c7b780ad178202ec4ee885315e64b8c063805b169249cc6e68b98818f3dbc57987230e9a3edc8bf803b001a4d9a062cf6f016242a401740bb9ede02b45e0885315e64b8c7b7890b24ea312c02d40ad90a6208c7b7860d003227740568b991ede0a02056cf6f15e60db4306801913ba28f42b780ad01762f3c8d781390722098401789ed16ea34ec2c940bb9ede1d2c34589f7005e2dd41308a48815b3dbc1b6860d003227741eb926f00b502366e580f2810f01949898588808f3dbc57986ad15e900367b7802706c600341aa808d026e021c0178261008e386c02d40479ede009c1b1800d06aa0234043802f04c2011c09b83d7161648f4062408d9ede28fc3568a3c808f3dbc1b18d950d02011a043cf6f06c61a046ca40479ede009c1aa8363001a04dc6ca802f010e04e40a4805b07ae02342c4804700c902367b7814900b604e42c381c5011a4c7c4de40879ede00bc1aa90290d0e01944de844b04c2350a006c00d02e1020e0ec800a80a30dfc0214047811a25fa01ec5e700150016831807e800301440088fd120f60d545b285650e9a009c0078489015a00140ea80af016a00042af880c8003180c8dc80010a2e155c3484033889600f2017c033004e00ba019c04700b6009c557808313ae050c0058033163e021c9398aef1d22007c07a4087808e016c0138aaf0106275c0a18033163e49cc4298aee8107009c557804700b600cc04180f915de2d241b68f35171d020e00c8bb700160044043404780662c7c47c8c4b0016020c8079131171d00ce05d8047001600cc4eb81ad01a64b0c00d81e912da1b8457740338812036406380f7227e00ca063c0d9018e2f2451a922301b2031c5e48bc715be2bbc1bf804700160fb41f28a9507c5029646b868f0345022e4c09320805f00bc0668bb7008e2c7c4eb8aaf0116016c0a1927315de25dc458408b805e275c5578047163e022c5c7814f02f6356a045c571155e47248c9813902ba23e4939838f15de0dac052808a819b011c48a8b1e808f00bc4eb80cd008e08a44b68027155e0344939891715dd022e045801a808f02ec01789d701a249cc5778047081d034601780d0819b03341f88aef06fe0fb45db8027155e037c5c78e3d1eee25b206fcbb7019a0fc45778027155e00bc20489d711f2007c51a80df179200245b780a30d92039c4b640cd805e2edc7d989d6805f00bc58f838b01b100be066802f00310336143857703b6468441f81f714d102ae3a580cc805f009c3a6802f11f203a40558a711a0902ae557896d081203e4577874d16922e3c86880ab0c5103a607f80e900c103fe20480f915de2f1c0488bc916d60fb449740f9963e3f5449d8b1e81b303fc20780f9176e08bc4b683c9155e036407f874518721bc409c85d3020503e6577872301fe2edc47480ff00164bdc2bb85ed01f21792081d2b9001503fe07f8011003103fe1f683f115de0dfc1f281c72662002c5db80d91f7a2e3a07ccbb7038e03e407dc1db001503e62f88e6511d103de1c5800b002203d69c08b8e81d31a9c063c38b001627ac3a480c70066071c0de403381ea03a45e4869f178e1ebc01980f701b64a92019c0f501d22f245e388f90d3e1ebc00d837f039a0fa44fd80271c52008401983a9174d03de58f8aef159607a41bc8aae81d32c7c1ca837f07ca0fb407440f580c22c7c07b80f507da0fc41f2837f15dd03de0e3806100f22f2458f838b00162f1c35685d70bda03dc5c78011146a2af431140f7838e45a400540f580f22f24074ca33178d037e29a8b1e81b318342f6918b201d021e92d8b8e8107403c0418065010e1c8c4388e0715dd021e3a0868f17921abc07a40838936036457787230ade403c47c808721a23a6c8c9815f070a020c00d87e3178d021e5db8b6f0a5a3edc807861b010e161480540d987422b9c8cf40d387da0fc4577837f25d20f8c54a8bc681a3275c09c814f23922e3a066c69f00ad02ee0138aae816f076c36c83e680bb26bc1bf826b10f5001602e8ba48003000400240b3800218c2056c0011b3902ae0008574815300040b440a7800244ba052c00111a5027e00090f28123000467e40858002278a041c00111f901fe0008b1080f300048db406f80022eca034c00113e901860008f8280bb000487a405780021cea021c0010e210106000870b0b5500ee1eb83b280630044532400f8e9a00fa006c6ad25c5002e7b78031001a2d8c0078ba900160104226803a8083003c5d492af175900ee0088b7c8063009c54e800d16c6003c5d48a2904c20e341c986f70272) (ReplayFast.packedGroup 6 0x25e939838f08c21bdc1b586f304de001200ec027003a0022023c047264e1d0200ec01d0bda00ec3a68c3907da108200ec02700761d3419b836306aa0d841a7801d058e1b0404b806302e2029c02d815b05da0b3c0f981c707ce030c08f8221053a38940cb40a7804e047c1b081070436066a04bc355014e00ec939803b07261a040e48088803b1d34523801d249e059200ec147082a009c0b28099012e047400e8db282cb0d3c3a682171141051e1a78b03028e05948dc41479606066a053c14700c21a843a6868d014d067e9828460833345a407d414786aa0d8c19b802702020664017814713a602ea0ccc9d302e100ee0138dcd03322824682803b07da41ec42980950e4600343a141998d8204e40fc821b0332493c1e58dfd0337180c45041998e9a032409c81f9000207fc57e807b0332347c465405982e2016408641998e9a00040624197821a056c02c8dd48327084c0e08e4d034a362a028c72b00a1063e087800a80cb129c032418b8b7a01920c4c53300c9061e2da80648017179400541858bd2002a0c1c5eb00150606265800a82ff077c005417d899e002a0bdc4cd001505de2ff800a82eb180400541698c0e002a0b1c609001504f62fe800a8257078400541238afa002a087c577001504161278104820f000495240a98c7e02a2082c29f04a10026073800902e1039e00280df253a00ba06fc681000a03663d7810081a72aac0804009800a1ebc00440cfa4e60442065d273021901fe8ea806480ef009c086406b8892019202fc10d04c2043a02ac3ed0d0a013e080804ba48a0012024c3870b1d00a6345802e801f00144c9802e80131a1408040058012001434580e6800b00a400486a3000a003c365802b211100260078009000a01240838029007e00ac3a740098092041c0078029000a00ac004801f01bd01260148005001e091a014c00f0f26407402480e7009e2acc014802f019e208a014c68d0052041c80e800f0f260124073833f0095013e80e800f0f260124073833f081a407400787930092039c19f800507da0fc406f837f07c60b3c027802f25260bac971825b0571013e007879307e2037c1bf83ed07ca075c00280d90f0a2102014c005001e1e4c06c804f15661ae406983ed07e2037c05880c5005201dc017873708d621d2027c02703ca001402480e7203a003c3c992e3019e00bc73b805e80934074013816b25c50026007879325ee0024095400596260014559804902d2037a024c027001e00143c98ab3009e002c971813d00aa012448b807a80ab041480e8b13001e00145598793266a0dac035825b027a013c005933b2476015403f81c701950416589800f000a1e4c559802725c646fc017868b0d02039c0808291260a1b4c2f685250a6a188c99d4005801e1e4c08280df07e200140694105800a013c005933107da034e0ba8822800b0b84007879301a6009c971800501be0fc439181232676103420787450e86023c0f48105044e17cc35e81528247001406f800f004e4b8c3c98091011e039a002c04f00164cc41f6837f001e1e4c01392e3141a0012027cb13009e17449b0408b845a022a027c823001e1e4c5898569009e048c06f816302eb003c3c9901d2446039c0b5c68b173e00ba091c3f10e46048a027cb130ad2003c3c9804f01be0fc4391802725c6048e25881e906da048c3a14169a6de208a099c6810201013e0078b130f26009c971860d009e02440738163141a466408381010d021b84017813300f5058e1bf816282bf0f4403d404f9626003c3c9837f01a62acc035813d11ae013c0af816387da4e041f2415fa66a1bcc8da837111ae15a497c840d081e30e43a181050626089411485f7041a083c3f9843f236100be7b7802e814b3dbc052415b9ede08c20a0cf6f028102567b7809482173dbc08540899ede022205ecf6f0179055e7b7882e82ab3dbc142414d9ede280a0a5cf6f0bc105267b78a4a82873dbc383413d9ede1c7209bcf6f240d04d67b7864882633dbc19e412f9ede37ca095cf6f134104867b788c0823f3dbc445411d9ede214208dcf6f10c904667b78912822f3dbc48641159ede2c6a089cf6f16bd04467b78ad0821f3dbc50c410d9ede2a0a083cf6f16e9040e7b78b7681ff3dbc4dc40f99ede277a07bcf6f130503d67b78a6281d33dbc52940e79ede2f3a06fcf6f15e503667b7890a81a73dbc48240d19ede2b02066cf6f15b9031e7b78a2281773dbc51f40b79ede28ba056cf6f140d021e7b7886880eb3dbc57440739ede27fa033cf6f1355018e7b789f080b73dbc4cb401b9ede268a009cf6f1735003e7b780ad0026003c00580011782496c0088b9880273dbc01392e313ba02b4009927500b6006c83d8bc080373dbc01392e313ba004c00780ad24ea016c00d81c70e46002c48585f111d21d041f686a907ca0e14031871d03ce186c2928e9b10be2dd40f88bce8037009c971801306da006c1c74063804e4b8c939801280373dbc4ee802725c602b40a1805b20f63dbc007800b233a2f02009cf6f004e4b8c0568af31d220ff40e3817b00b6006c4ee812d00262f0200dcf6f15e605ec02d802725c6003c00580ad00022f0400892651731003e4118f6f015a018c007805b13ba050c9398066801f3dbc03a806313ba01cc017801b1732003c5ba80870ad64b8a043c37913c9)))) (q (q (ReplayFast.packedGroup 6 0x9c0b980590bda49cc0234043801e0044001804300f606a402840438072003c01e8d7102ba000c311813d22362b2a01cc00300ee156c09a8639020204e401382910d7e042c7ae80091d4649cc308819e801f01bc03d83d700de01ec868845f02da01dc008808300723f4c811851f001e210a01cc01100de01ec0e1801100ee01bc03d8e95010604d4868845f087a05740b68039049a010c8ef82b7004a0962021c56f0bda147c6c984df029900e603b808321a2117c2b78173001e00e403b8e950ade010c2d0827b056e387481f883504b1020e40687a109ee070a037c19d003a01dc008806f00ee059c01e819d04020fac2b7919302f204a4093883d07d2027c1ff911080df156c09a80519c6a3c9c0d38e7e807b005c32990d08023000c4f6803d00223edc03790cc807b0014001803d02da27b42b78051070a024c06c407d819e0432032c0a31bca33fc0328dde80a3434422f8fe70136048408e834d010e1a8c396403d824a2bf486790cd1db603b40bc847107ca1c3418a8366805b1a04012c2cf0079007e294802e801f026404e80e12135000e001801f10a5000e6bc91af005a01f4007802702f2007c2b78051004a000a03ed1af00ee003c0ca8e950ade1cac021836b0272009c371838f023d01de346800e80d70014957802e809f041c0fc403d80ee040201bc005027615a42ec81c725320404340806b005d00d60df807a802f008400b8035007a00dc0028001003201842b4804f01a204cc555836b2521013e0278037000a010454984611e5e1ad40f481ce809f1a2c010403786fe00dc1f283ed00421a040274077800a0a440c84037838e005c01a9169007900d600080370042000c4208021006a096c03e8001006e000c32b84711ffe01dc00c806107aa247a03bc001004200d412d807d006e000c32b847103ae006403080050072210c345868102020a44082839f04b1000e3868002806b009c000803500421a2c02091af02720e4c07a817124463d8c1f68a7d00ed01e62c2807a80430084018407781d20fc407a406f81b6074c9524015802a092a010c021005e0004058406b889a1efc50084e28043000403580fb002e1cdc010870f00160614534802300dd008607d89fb004201be15581fa80d701ac03b8041000200bc050806b04c20e4c12581390b0e46bc089406b805e0014020806b04c245b41c682cf0df20dac80c406b800a00bc020806b253a073a035c7af22da040492e82e709c61a0c0354041800200c4020807306fe00140138063010e2aac08086e1039a01ec05e80c720521a1c0c540418002009c0318041015a01bc017868b011e02ea037c001004e018c02080450159013639b80010189012620683ed07ca0f8c0e38a8b01f501060618030807b00040638027027600f4009803100c209dc19f8041005e09848e680cd06fe267c0009223018d01060998001018e00f400987210d5e010403089b104ed00f600080c7004e04ec00b80790d16299401785f1007a25845b3404194ca005c2f89302807b000400b80c716ce0dac379854507c9005e07d8016806f009401ac0610031005e00b809d01ae038407180e5004a00f403088a2802f000400b870b0e1a1c1403740178062005c09e803c802f00c401a80610002005c005878103f6202c01b83e902c6210c06e817b018100de4778fad02f620d441e4017806200d4000870f02460fa47d489fb09a6286c7d6802f03f6005c32b403582ee063a018c0190003001401a8031000203ec0e38091005600dc8b48012806f2a140188001005600dc1f182cf01be01040174037806a03ec018800101220de41bf8009006e15a413b8013011e033201bc03514ae03ea01ac0df005e00d401b83e6808345b40024035806200d4405800104420094024870f07d22b2c16d80408093202c06f802f000a18bc02689e700910136018809101be000401a82211c9e0fb4012802f01d6013456584070e121c3419790ab00af04041488fd6809b00141bf80b307d20a447f54035a27e00c4000809103f602bc02682a9006a157c311404d81be00bc1bf83e9006f4e2c00240358062202c01a805700020094565891f0e12204201ac04d0062000401280df005e03bc202821d14b244fc405803509a2210c07583e902b2058400282cf035242d478988f3027e0fbc08040358062202c00080250122037c01b803501520da4348405780620004012870f07d20b6c02b8a5910161eda02bc70f006200040128acb07d20b6c38581fb016a0212026c1fb0062000401280b5015e015c0bb804d02ea0232026c0310002009405a8057015e013202bc0830016048c075404d806200040a38177139e056a018c031028e037c01780050c5e00c407d804d00aa27ca026c03101f6013401880fb0e9e015c0cb816907cd065e01880fb02b605a617c81fa82b7001407d83e90e1e1c24386837f030a002c44381631eb21ebc197867b020100c601880df005e00140ad80550c5e27ca0adc0df005e001431780e7006203f40ad846106fe279c1f4415b81be00bc317872313c21bec2b48011002500c60e3919d22d200c2026c04d257a043c0ad800a82cb009c004416387d20f9c11091f082b7058c0b488a2807b03ec01e4115822a011403a414781f644fa083c1c70331030e684801d803a1b02053c74d14a2009c00480ab0076) (q (ReplayFast.packedGroup 5 0x7c1bf83e3059e00a40e38a9b0009007e0138029038e006401780010012000c00f884d0bb100a600180150002006401780551db64ba400483e506d60e3c00fc095008a04ba00ac003003e0014013801480433f5c3a181010de200cc2c6401f800a007c7da8100803f007c0028027003200bc317800906fe000413786f3071e1b84504401f80320014017800105c203e408b802700120dc4001813700260e4c4678263088a0b5200cc165003e00640028fb50265006600283890d16005600a8018803f1a2c1c48005003e0dfc02e80d2803f005400280030033004c13b8adf019900560008009002a053c04b4015805603e2008c0a7000f001c00880c3003100460038019002e0054010869b0d42000c0088027021a00dc0b84011800e008400b869b000a01040018011003e004c13b80cd067e0dfc024401f800e005c00c80150e6e18942f69130802b043c09e80fb00150046003801706da1cdc00c8003154209dc1c78139009d001e0018165003e00e400880070d3a018400a868b005200ba00ac68b005e000c039801b237e0332003c0390d1600bc00f81650712000c0038015005202540668089089a0e4437b864c80530db40228389015a04bc94040158712044402f91cc800f00e4008801f02ca0e2401d807d0d16000c00380f7018e4dbc0394007805e000c13080150dee0db400380cc802b00bc130803b0721004601c801f02ca000c014803d00861a2c0178011008e031c1308014808f11341368261028602dc347807e80230e2400880ca808700e40348028807b006c0668075007a01a4088403d80e62fd411580788053000c0b28389003e00a404a801b00ea03440458072805300e40b2800306da00f40a18b67005100f693981648073039c00f84610006059409b9272803f039c0b283890006007c0a1816b02a9007e395895906fe039c0b28003003e03dc056803d008602dc01c8f812355010e001816501ce1cac4ac801f018e03dc05d868b13d6029201ec0c701760f3c03d90290d1e062a01cc07b0452031c08d80b7124e06cc0298fb912d6354c30c821107e6141c0a9401f81ce059400f80f9028a00e40fa807a80730dfc0ca83cf0dc20efc08083ed0095007e345801e8057006c04780668023044c0a780fe801f025c0044003a1a210f403591af21a2195434589ed00560dac00780110272000c7e985ed071e009c07492f701e900ae007803d002204e403b803921a200ac22f86391e32040402189cd156e14543639133027a13dc2688291032601ec0b78051021a018c032805a808700e4023804280a3000c2f69273033d011e8688011027201dc001856f051e) (ReplayFast.packedGroup 4 0xbc9c5908d084610841ee8185110e1ebc08082b50cf500961aa80188043002438780190d4a007c0bd818507c20d54181401f807e1a941c3870f108601c405c835b060e060400dc3e10309003e3868315070a0e1c387884916620f8406a81848013009c0048001003202ac0028aab0202000c0aa81c9001d002600c80090156001400086ad0036007c017862f0d5a00640008b9d059e09bc8f783e30e460fb400181570042033200fcf0b0cfe1b3c21e8189026a3eec23588d714c9006e002801901561024170801b005e1a8c00286ad0da20cdc01283028037040431986ad0926198492e83270da2379c036830f04be042428287c902a21ed41fc8e448033009c00f810f003200bc0028001002a007c048800900060154581801b022a3eec532837f25d23ed42b588d707c604ac0bf810114e610f416c885b0165006e000802f001201540148067131e011471e815f003500a6000802f000a00243178055005600dc0229369045a17b40198028806f09dc0979028805700140008091001200ac13b812f103216e403d803707f604042488abf24e6034201bc5ed0c2200ce1af8d97038e060a015c005001218bc022822d005617b41af8183038e365c09680cd234601ea015c05507f604040148687030d00a6066837f13ce0f8a00fc01500aa))) (q (ReplayFast.packedGroup 3 0x29c03d868707ae050200cc103000a004c00b802f1cea096c098800f02020a4402b8191004e0d541f682cf02e2423455c8034802f003c003802d109100560268016801f0064003400b94260052004c155271d000600c800102fe036c07781eb0e1e0d5420083e7000a0b3c1c2870d03ba061421087370612035418a916d005d000600480dd00320d2c16c90a100020c0405f802301e2002c04040098032004400c8009001e0d54005c019003e1c3c00d873700160f74210401b8e1e0c0c1f0800b830a29a4005400f804a008c004870f0002008400780f3017e05f400d8300801f00640559153000a1c34384870f001e) (q (ReplayFast.packedGroup 2 0x17c400280090d5a06348c388cd1d15002e00780310e9a007468280c90c4e0cdc00685250daa002600780090156001a004c013002203f492d80070016118400b80150232000412d8027001205c2008c011001d005e0818013000a005c0178e750032009c0a44019804e00640098017005e04c40078171037e) (ReplayFast.packedGroup 1 0x302ca003c0038a130022002c0008a651f764dbc03a4001801a001c004800504e2052c4e28000801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39129 : (runProg 6 (evenMask 217) (s39129,get4 s39129 0) p39129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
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
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h37 h46 h54 h58 h61 h63 h64 h80 h84 h93 h94 h107 h108 h110 h116 h117 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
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
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s39129 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z705,Z5236,Z705,Z705⟩,⟨(R u93 Z1582 93),Z6066,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2431,(R Z7077 u80 80),Z2431,Z2431⟩⟩,⟨⟨(R Z165 u20 20),(R Z4298 u117 117),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z904 84),(R Z5369 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1771,Z6398,Z1771,Z1771⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4704 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1123 u94 94),Z5602,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1976 u110 110),(R Z6727 u108 108),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2952 121),(R Z7708 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z491,(R Z4933 u117 117),Z491,Z491⟩,⟨(R u121 Z1276 121),Z5769,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,(R Z6865 u108 108),Z2136,Z2136⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3974,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z751 71),(R Z5273 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z6146 u37 37),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z7192 u28 28) u80 80),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩⟩,⟨⟨Z265,Z4474,Z265,Z265⟩,⟨(R u84 Z947 84),Z5398,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1822,Z6482,Z1822,Z1822⟩,⟨(R u126 Z2815 126),(R Z7480 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4749 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1158 71),Z5644,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),Z6763,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7753 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z548,(R Z4962 u117 117),Z548,Z548⟩,⟨(R Z1340 u94 94),(R Z5819 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u107 Z2232 107),Z6893,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4074,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),Z5314,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1717,Z6238,Z1717,Z1717⟩,⟨(R u121 Z2548 121),Z7273,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z296,(R Z4548 u124 124),Z296,Z296⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5441 u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1857,(R (R Z6554 u28 28) u108 108),Z1857,Z1857⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7563 u108 108),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z450,Z4835,Z450,Z450⟩,⟨Z1202,(R Z5685 u124 124),Z1202,Z1202⟩,⟨Z2058,(R (R Z6789 u80 80) u108 108),Z2058,Z2058⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z7798,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z596 u108 108),(R Z5019 u124 124),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1391,(R (R Z5848 u117 117) u124 124),Z1391,Z1391⟩,⟨Z2259,(R (R Z6942 u80 80) u108 108),Z2259,Z2259⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4234,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z882,(R Z5348 u117 117),Z882,Z882⟩,⟨Z1749,(R Z6322 u80 80),Z1749,Z1749⟩,⟨(R (R Z2635 u52 52) u179 179),(R (R Z7384 u37 37) u108 108),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4658 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1076,(R Z5486 u124 124),Z1076,Z1076⟩,⟨(R (R (R (R Z1948 u37 37) u46 46) u54 54) u166 166),Z6634,(R (R (R (R Z1948 u37 37) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u37 37) u46 46) u54 54) u166 166)⟩,⟨Z2914,(R Z7614 u108 108),Z2914,Z2914⟩⟩,⟨⟨Z473,Z4883,Z473,Z473⟩,⟨(R u84 Z1225 84),Z5725,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2080,(R Z6841 u28 28),Z2080,Z2080⟩,Z3328⟩,⟨⟨(R u93 Z644 93),Z5193,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1490 93),(R Z5990 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2339,Z7017,Z2339,Z2339⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z714 7),Z5248,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,Z6082,Z1606,Z1606⟩,⟨(R u107 Z2440 107),Z7084,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z185,(R Z4306 u124 124),Z185,Z185⟩,⟨Z909,Z5376,Z909,Z909⟩,⟨(R Z1790 u43 43),Z6414,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 Z2704 116),(R (R Z7457 u80 80) u108 108),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4715 u117 117) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1128 u94 94),Z5610,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1987 7),Z6734,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),(R (R Z7719 u37 37) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z514,Z4941,Z514,Z514⟩,⟨Z1288,Z5774,Z1288,Z1288⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6877,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3998,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z770,(R Z5290 u124 124),Z770,Z770⟩,⟨(R u65 Z1689 65),Z6166,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z7211 u108 108),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩⟩,⟨⟨Z270,Z4487,Z270,Z270⟩,⟨Z969,Z5403,Z969,Z969⟩,⟨Z1829,Z6502,Z1829,Z1829⟩,⟨Z2825,(R Z7487 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z421 65),(R Z4782 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),Z5657,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2036,Z6770,Z2036,Z2036⟩,⟨(R u121 Z3059 121),(R (R Z7763 u28 28) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z555,(R Z4987 u117 117),Z555,Z555⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z5826 u124 124),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6897 u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4094,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),Z5319,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,Z6262,Z1724,Z1724⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7286,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z304 7),Z4567,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5452 u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1898,Z6574,Z1898,Z1898⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7588 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z456,Z4842,Z456,Z456⟩,⟨(R u84 Z1209 84),Z5690,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2067,Z6794,Z2067,Z2067⟩,⟨(R u126 Z3304 126),(R Z7808 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z603,(R Z5034 u124 124),Z603,Z603⟩,⟨Z1423,(R Z5860 u124 124),Z1423,Z1423⟩,⟨(R Z2263 u43 43),Z6964,(R Z2263 u43 43),(R Z2263 u43 43)⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4248 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z887 u20 20),Z5355,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1753,(R Z6338 u80 80),Z1753,Z1753⟩,⟨(R u116 Z2644 116),(R (R Z7413 u28 28) u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4666 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1088,(R Z5492 u124 124),Z1088,Z1088⟩,⟨Z1953,(R (R Z6658 u37 37) u108 108),Z1953,Z1953⟩,⟨(R u116 Z2923 116),(R Z7627 u108 108),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z479,(R Z4890 u117 117),Z479,Z479⟩,⟨Z1232,(R Z5736 u124 124),Z1232,Z1232⟩,⟨(R u57 Z2089 57),(R Z6845 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3355⟩,⟨⟨Z654,Z5201,Z654,Z654⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z6006 u37 37),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7038 u80 80),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3923,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z722 7),Z5261,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6110 u80 80),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2461,(R Z7097 u28 28),Z2461,Z2461⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4350,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z935,(R Z5380 u124 124),Z935,Z935⟩,⟨(R u107 Z1799 107),Z6430,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R u116 Z2713 116) u124 124),(R (R Z7464 u80 80) u108 108),(R (R u116 Z2713 116) u124 124),(R (R u116 Z2713 116) u124 124)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4723 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),Z5626,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),Z6750,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7735 u28 28) u37 37),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u107 Z523 107),Z4946,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5779 u117 117),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2171,Z6885,Z2171,Z2171⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4022,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z778,Z5298,Z778,Z778⟩,⟨(R u65 Z1698 65),Z6190,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2515 57),(R Z7250 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z288,(R Z4498 u117 117),Z288,Z288⟩,⟨(R u84 Z1001 84),(R Z5408 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1839 u52 52) u164 164),(R Z6518 u108 108),(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u63 Z2833 63),(R (R Z7527 u28 28) u108 108),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4794,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),Z5665,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2044,(R Z6779 u80 80),Z2044,Z2044⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7778 u108 108),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z564,Z4996,Z564,Z564⟩,⟨Z1370,Z5838,Z1370,Z1370⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6913 u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4116 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z851 65),(R Z5323 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,Z6290,Z1735,Z1735⟩,⟨Z2596,(R Z7300 u80 80),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z315 7),(R Z4581 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1027,(R Z5462 u124 124),Z1027,Z1027⟩,⟨Z1919,Z6598,Z1919,Z1919⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7592 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z461,Z4860,Z461,Z461⟩,⟨(R u84 Z1215 84),Z5699,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2071,(R Z6808 u28 28),Z2071,Z2071⟩,⟨Z3317,(R Z7814 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z625 u29 29),Z5042,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u84 Z1431 84),Z5954,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2295,(R Z6988 u108 108),Z2295,Z2295⟩,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4283,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z892 84),(R Z5359 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1758,(R Z6362 u28 28),Z1758,Z1758⟩,⟨(R u116 Z2649 116),(R (R Z7430 u80 80) u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4682,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5501 u124 124),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1962,(R Z6690 u108 108),Z1962,Z1962⟩,⟨(R u57 Z2940 57),Z7668,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z483,(R (R Z4899 u117 117) u124 124),Z483,Z483⟩,⟨(R u57 Z1245 57),(R Z5743 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2115 121),(R Z6852 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3373⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5206 u124 124),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1560 63),Z6026,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u63 Z2404 63),(R Z7058 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3951,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z745 71),(R Z5266 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1650,(R Z6130 u28 28),Z1650,Z1650⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z7133 u28 28) u108 108),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4441,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z942 u20 20),(R Z5393 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1814,(R Z6454 u28 28),Z1814,Z1814⟩,⟨(R (R (R (R Z2744 u37 37) u54 54) u61 61) u181 181),(R (R Z7470 u80 80) u108 108),(R (R (R (R Z2744 u37 37) u54 54) u61 61) u181 181),(R (R (R (R Z2744 u37 37) u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z387,Z4744,Z387,Z387⟩,⟨(R u7 Z1145 7),(R Z5634 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z6757,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,(R Z7747 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u107 Z538 107),Z4956,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1328,(R (R Z5784 u117 117) u124 124),Z1328,Z1328⟩,⟨(R (R Z2188 u108 108) u110 110),Z6889,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4036 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z782,(R Z5305 u124 124),Z782,Z782⟩,⟨(R u65 Z1704 65),(R Z6218 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),(R Z7256 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z292,Z4531,Z292,Z292⟩,⟨(R u84 Z1007 84),(R (R Z5413 u117 117) u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u116 Z1850 116),(R Z6538 u28 28),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u63 Z2840 63),(R Z7548 u108 108),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z440,(R Z4811 u124 124),Z440,Z440⟩,⟨Z1184,Z5669,Z1184,Z1184⟩,⟨Z2053,(R Z6785 u80 80),Z2053,Z2053⟩,⟨(R u126 Z3204 126),Z7790,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z580,(R Z5010 u124 124),Z580,Z580⟩,⟨Z1375,(R Z5843 u117 117),Z1375,Z1375⟩,⟨Z2255,Z6927,Z2255,Z2255⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4214,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,Z5342,Z859,Z859⟩,⟨Z1740,(R Z6306 u80 80),Z1740,Z1740⟩,⟨Z2613,Z7370,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z319 71),(R Z4641 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u93 Z1051 93),Z5468,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1923 u117 117),(R Z6614 u108 108),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u116 Z2905 116),(R Z7601 u108 108),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z467,(R Z4864 u117 117),Z467,Z467⟩,⟨(R u84 Z1221 84),(R Z5705 u124 124),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2076,Z6832,Z2076,Z2076⟩,⟨Z3322,(R (R Z7839 u37 37) u108 108),Z3322,Z3322⟩⟩,⟨⟨Z632,(R Z5047 u117 117),Z632,Z632⟩,⟨(R Z1443 u124 124),(R Z5970 u80 80),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R (R (R (R Z2320 u37 37) u46 46) u61 61) u173 173),(R Z7005 u108 108),(R (R (R (R Z2320 u37 37) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u37 37) u46 46) u61 61) u173 173)⟩,Z3642⟩⟩,⟨⟨⟨Z141,Z4289,Z141,Z141⟩,⟨Z899,Z5365,Z899,Z899⟩,⟨Z1762,(R Z6378 u37 37),Z1762,Z1762⟩,⟨Z2659,(R (R Z7445 u28 28) u80 80),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z336 7),(R Z4688 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1112,Z5591,Z1112,Z1112⟩,⟨(R Z1971 u110 110),(R Z6716 u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2947 57),(R Z7696 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z487,Z4927,Z487,Z487⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5762,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6858,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3380⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),Z5216,(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u63 Z1572 63),Z6046,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u63 Z2417 63),(R Z7071 u80 80),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3757,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z707 7),Z5241,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1590 93),Z6070,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u107 Z2432 107),(R (R Z7078 u80 80) u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4299 u117 117),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z905 84),(R Z5371 u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1787 u43 43),Z6402,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2698 116),(R (R Z7452 u28 28) u80 80),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4711 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1124 u94 94),(R Z5604 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1977,Z6731,Z1977,Z1977⟩,⟨(R u121 Z2953 121),Z7713,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z492,(R Z4935 u124 124),Z492,Z492⟩,⟨(R u121 Z1277 121),(R Z5770 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2140,(R (R Z6870 u37 37) u108 108),Z2140,Z2140⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3982,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z754 u80 80),(R Z5275 u124 124),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z1658 u80 80) u94 94),Z6150,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),(R Z7195 u80 80),(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩⟩,⟨⟨Z267,Z4482,Z267,Z267⟩,⟨(R u84 Z948 84),(R Z5399 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1823,Z6490,Z1823,Z1823⟩,⟨(R u126 Z2816 126),(R Z7482 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4772,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),(R Z5645 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),(R Z6764 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7754 u28 28) u37 37),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z550,(R Z4964 u124 124),Z550,Z550⟩,⟨Z1341,(R Z5821 u124 124),Z1341,Z1341⟩,⟨(R u107 Z2233 107),Z6894,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4082,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),Z5315,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1718,Z6242,Z1718,Z1718⟩,⟨(R Z2556 u117 117),(R Z7274 u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z297,Z4559,Z297,Z297⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5444,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u116 Z1860 116),(R Z6558 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2874 u117 117),(R Z7568 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z452,(R Z4836 u124 124),Z452,Z452⟩,⟨(R Z1203 u20 20),Z5687,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2059,(R Z6790 u80 80),Z2059,Z2059⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7799 u108 108),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z5030,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1393,(R Z5850 u124 124),Z1393,Z1393⟩,⟨Z2260,(R Z6943 u80 80),Z2260,Z2260⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4239 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z884,(R Z5350 u124 124),Z884,Z884⟩,⟨Z1750,(R (R Z6326 u37 37) u80 80),Z1750,Z1750⟩,⟨(R u116 Z2640 116),(R Z7388 u108 108),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4659 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1077,Z5488,Z1077,Z1077⟩,⟨(R (R (R (R Z1949 u37 37) u46 46) u54 54) u166 166),(R Z6638 u108 108),(R (R (R (R Z1949 u37 37) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u37 37) u46 46) u54 54) u166 166)⟩,⟨(R u116 Z2916 116),Z7615,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z476,Z4884,Z476,Z476⟩,⟨(R u84 Z1226 84),(R Z5730 u124 124),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2081,(R (R Z6842 u28 28) u37 37),Z2081,Z2081⟩,Z3351⟩,⟨⟨Z647,Z5195,Z647,Z647⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5994,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7018 u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u7 Z716 7),Z5251,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,(R Z6086 u108 108),Z1614,Z1614⟩,⟨(R Z2451 u127 127),Z7088,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4308 u124 124),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z910,Z5377,Z910,Z910⟩,⟨(R Z1791 u43 43),Z6418,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7458 u80 80),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4716 u117 117) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1129,Z5611,Z1129,Z1129⟩,⟨(R u7 Z1995 7),(R Z6738 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),(R Z7723 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4942,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1296,(R Z5775 u117 117),Z1296,Z1296⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6880 u108 108),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4002,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z771,Z5292,Z771,Z771⟩,⟨(R u65 Z1692 65),(R Z6174 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,(R Z7217 u28 28),Z2507,Z2507⟩⟩,⟨⟨Z271,Z4490,Z271,Z271⟩,⟨(R u84 Z998 84),(R Z5404 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1831,Z6506,Z1831,Z1831⟩,⟨Z2826,(R Z7491 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z422 65),Z4787,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),(R Z5659 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2038,Z6772,Z2038,Z2038⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7765 u28 28) u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z557,(R Z4989 u124 124),Z557,Z557⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5830 u124 124),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6898,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4098,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),Z5320,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,Z6266,Z1726,Z1726⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z7287 u108 108),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4574 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5457,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1899,(R Z6578 u37 37),Z1899,Z1899⟩,⟨Z2878,(R Z7589 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z457,(R Z4845 u117 117),Z457,Z457⟩,⟨Z1210,(R Z5691 u124 124),Z1210,Z1210⟩,⟨Z2068,Z6797,Z2068,Z2068⟩,⟨(R u126 Z3305 126),Z7809,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z620 u29 29),Z5036,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1425 84),(R (R Z5864 u117 117) u124 124),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2264 u43 43),(R Z6978 u108 108),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4262,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z888 u20 20),Z5356,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1755,(R Z6346 u80 80),Z1755,Z1755⟩,⟨(R u116 Z2645 116),(R Z7416 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4667 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5494,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1954,(R Z6670 u37 37),Z1954,Z1954⟩,⟨Z2924,Z7636,Z2924,Z2924⟩⟩,⟨⟨Z480,Z4891,Z480,Z480⟩,⟨Z1235,Z5738,Z1235,Z1235⟩,⟨(R u57 Z2091 57),(R Z6847 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3357⟩,⟨⟨Z657,Z5202,Z657,Z657⟩,⟨(R (R u93 Z1499 93) u125 125),Z6010,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2347 u125 125),Z7039,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3927,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z723 7),Z5262,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6114,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2463,(R Z7112 u37 37),Z2463,Z2463⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4362 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z938 u20 20),Z5390,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u107 Z1802 107),(R Z6434 u108 108),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R (R (R Z2740 u37 37) u54 54) u61 61) u181 181),(R Z7465 u80 80),(R (R (R (R Z2740 u37 37) u54 54) u61 61) u181 181),(R (R (R (R Z2740 u37 37) u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4724 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),(R Z5628 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),Z6753,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7742 u28 28) u37 37),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u107 Z526 107),Z4947,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5780,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6886 u80 80),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4026,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z779,(R Z5299 u117 117),Z779,Z779⟩,⟨(R u65 Z1700 65),(R Z6194 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),(R (R Z7251 u28 28) u37 37),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z289,Z4502,Z289,Z289⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5409,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1845,Z6522,Z1845,Z1845⟩,⟨(R u63 Z2834 63),(R Z7535 u108 108),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4795 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),Z5666,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2047,(R Z6780 u80 80),Z2047,Z2047⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z7779,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z5000 u124 124),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1372,(R Z5839 u117 117),Z1372,Z1372⟩,⟨(R u107 Z2241 107),(R Z6922 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4189,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z853 65),(R Z5325 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1736,(R Z6294 u80 80),Z1736,Z1736⟩,⟨(R u116 Z2598 116),(R Z7302 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4582 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1030,Z5465,Z1030,Z1030⟩,⟨(R Z1920 u117 117),Z6602,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z2901 u52 52) u54 54) u184 184),(R (R Z7593 u28 28) u108 108),(R (R (R Z2901 u52 52) u54 54) u184 184),(R (R (R Z2901 u52 52) u54 54) u184 184)⟩⟩,⟨⟨Z462,Z4861,Z462,Z462⟩,⟨Z1217,(R Z5700 u124 124),Z1217,Z1217⟩,⟨Z2072,Z6811,Z2072,Z2072⟩,⟨Z3318,(R (R Z7819 u37 37) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u93 Z628 93),(R Z5043 u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1432,Z5958,Z1432,Z1432⟩,⟨(R (R (R (R Z2316 u37 37) u46 46) u61 61) u173 173),(R Z6994 u28 28),(R (R (R (R Z2316 u37 37) u46 46) u61 61) u173 173),(R (R (R (R Z2316 u37 37) u46 46) u61 61) u173 173)⟩,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4286,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z894 84),Z5360,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1759,Z6366,Z1759,Z1759⟩,⟨Z2655,(R (R Z7434 u28 28) u80 80),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z333 71),Z4683,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1103,(R (R Z5504 u117 117) u124 124),Z1103,Z1103⟩,⟨Z1963,(R Z6698 u108 108),Z1963,Z1963⟩,⟨(R u57 Z2941 57),(R Z7669 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z484,(R Z4901 u124 124),Z484,Z484⟩,⟨(R u57 Z1250 57),(R Z5745 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2117 121),Z6853,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3375⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5210,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1562 63),Z6030,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u63 Z2409 63),Z7061,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3959 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z746 71),Z5270,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1653 u80 80) u94 94),Z6134,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7149,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4450,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z943,Z5394,Z943,Z943⟩,⟨Z1818,Z6458,Z1818,Z1818⟩,⟨(R u126 Z2809 126),(R Z7471 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4745,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),(R Z5636 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),Z6759,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7749 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z540,Z4958,Z540,Z540⟩,⟨(R Z1336 u94 94),(R Z5786 u124 124),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u107 Z2226 107),Z6890,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3441⟩⟩,⟨⟨⟨Z35,Z4038,Z35,Z35⟩,⟨Z783,(R Z5307 u117 117),Z783,Z783⟩,⟨Z1706,Z6222,Z1706,Z1706⟩,⟨(R u121 Z2541 121),Z7265,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z293,(R Z4539 u117 117),Z293,Z293⟩,⟨(R u84 Z1008 84),(R Z5415 u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1851,(R Z6542 u28 28),Z1851,Z1851⟩,⟨(R u63 Z2842 63),(R (R Z7553 u37 37) u108 108),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z443,Z4828,Z443,Z443⟩,⟨Z1191,(R Z5670 u124 124),Z1191,Z1191⟩,⟨Z2054,(R Z6786 u80 80),Z2054,Z2054⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z7791 u108 108),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R Z593 u80 80),Z5015,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1379,Z5844,Z1379,Z1379⟩,⟨Z2256,(R (R Z6936 u28 28) u80 80),Z2256,Z2256⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4226,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,Z5345,Z864,Z864⟩,⟨Z1743,(R (R Z6310 u28 28) u80 80),Z1743,Z1743⟩,⟨Z2626,(R Z7377 u37 37),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z320 71),(R Z4642 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u93 Z1054 93),(R Z5469 u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1924,Z6618,Z1924,Z1924⟩,⟨(R u116 Z2909 116),Z7605,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z469,Z4865,Z469,Z469⟩,⟨Z1222,Z5709,Z1222,Z1222⟩,⟨Z2077,Z6834,Z2077,Z2077⟩,⟨Z3323,(R Z7843 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u93 Z635 93),(R Z5049 u124 124),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1484 93),Z5974,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2332,Z7009,Z2332,Z2332⟩,Z3644⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4290,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z901 84),Z5366,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1763,Z6382,Z1763,Z1763⟩,⟨Z2665,(R (R Z7446 u28 28) u80 80),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z337 7),(R Z4701 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1114,Z5592,Z1114,Z1114⟩,⟨(R Z1972 u110 110),(R Z6721 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7698,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z488,Z4930,Z488,Z488⟩,⟨(R u121 Z1270 121),(R Z5764 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6859 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3382⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5217,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R Z1574 u29 29),Z6050,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2423 u43 43),(R (R Z7072 u28 28) u80 80),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z710 7),(R Z5243 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1591 93),Z6074,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u107 Z2434 107),(R Z7079 u80 80),(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨(R u84 Z181 84),Z4302,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z906 84),Z5374,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1788,Z6406,Z1788,Z1788⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7454 u80 80),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4713 u117 117) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1126 u94 94),(R Z5606 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1984 7),Z6732,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),(R Z7714 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z493,Z4937,Z493,Z493⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5771,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2145,(R Z6871 u37 37),Z2145,Z2145⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3986,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z761,Z5285,Z761,Z761⟩,⟨Z1659,(R Z6154 u108 108),Z1659,Z1659⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R Z7198 u80 80) u108 108),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩⟩,⟨⟨Z268,Z4485,Z268,Z268⟩,⟨(R u84 Z952 84),Z5400,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1825,(R Z6494 u28 28),Z1825,Z1825⟩,⟨(R u126 Z2818 126),(R (R Z7483 u80 80) u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4774,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1163 71),(R (R Z5648 u117 117) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,Z6765,Z2030,Z2030⟩,⟨(R u57 Z3033 57),(R (R (R Z7755 u28 28) u37 37) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z551,Z4983,Z551,Z551⟩,⟨Z1358,(R Z5824 u117 117),Z1358,Z1358⟩,⟨(R u107 Z2234 107),(R Z6895 u37 37),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4083,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z819 1),Z5316,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1720,Z6250,Z1720,Z1720⟩,⟨Z2560,Z7275,Z2560,Z2560⟩⟩,⟨⟨Z298,Z4562,Z298,Z298⟩,⟨(R u84 Z1013 84),Z5447,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u116 Z1863 116),(R Z6566 u28 28),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7578 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z453,Z4839,Z453,Z453⟩,⟨(R Z1205 u20 20),Z5688,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2061,(R Z6792 u80 80),Z2061,Z2061⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),Z7800,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5032 u117 117),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1421,(R Z5855 u124 124),Z1421,Z1421⟩,⟨Z2261,(R Z6955 u108 108),Z2261,Z2261⟩,Z3545⟩⟩,⟨⟨⟨Z87,(R Z4245 u124 124),Z87,Z87⟩,⟨(R Z885 u20 20),Z5352,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1751,(R Z6330 u80 80),Z1751,Z1751⟩,⟨(R u116 Z2642 116),(R Z7404 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4662,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1079,Z5489,Z1079,Z1079⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6642,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2920,(R Z7623 u108 108),Z2920,Z2920⟩⟩,⟨⟨Z477,(R Z4885 u117 117),Z477,Z477⟩,⟨(R u84 Z1227 84),Z5732,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2082,(R Z6843 u28 28),Z2082,Z2082⟩,Z3352⟩,⟨⟨Z652,Z5197,Z652,Z652⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5998,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7023 u37 37) u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3895,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z719 7),Z5252,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6090,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2454,(R Z7089 u37 37),Z2454,Z2454⟩⟩,⟨⟨(R u84 Z187 84),Z4318,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z915,(R Z5378 u117 117),Z915,Z915⟩,⟨(R u107 Z1793 107),Z6422,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7461 u80 80),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4721 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),(R Z5613 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),(R Z6744 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),(R Z7727 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4944,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5776,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6882,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4006,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z774,(R Z5294 u117 117),Z774,Z774⟩,⟨(R u65 Z1694 65),Z6178,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),(R Z7223 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z286,Z4492,Z286,Z286⟩,⟨(R u84 Z999 84),Z5405,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1833,(R Z6510 u37 37),Z1833,Z1833⟩,⟨(R u63 Z2827 63),(R Z7508 u108 108),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4789,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),(R Z5661 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,Z6774,Z2041,Z2041⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7769,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z559,Z4992,Z559,Z559⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5833 u117 117) u124 124),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6900,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4106 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),Z5321,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,(R Z6270 u37 37),Z1729,Z1729⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7289 u108 108),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4575 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1017 84),Z5458,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1902,Z6582,Z1902,Z1902⟩,⟨Z2888,(R Z7590 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z458,(R Z4847 u124 124),Z458,Z458⟩,⟨Z1212,(R Z5696 u124 124),Z1212,Z1212⟩,⟨Z2069,Z6799,Z2069,Z2069⟩,⟨(R u126 Z3306 126),Z7811,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z621,(R Z5038 u117 117),Z621,Z621⟩,⟨Z1426,(R Z5866 u124 124),Z1426,Z1426⟩,⟨(R Z2266 u43 43),Z6985,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4266,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z890 u20 20),Z5357,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1756,Z6350,Z1756,Z1756⟩,⟨(R u116 Z2646 116),(R Z7418 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4674,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5495 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1957,(R Z6674 u108 108),Z1957,Z1957⟩,⟨Z2928,(R Z7639 u108 108),Z2928,Z2928⟩⟩,⟨⟨Z481,(R Z4892 u124 124),Z481,Z481⟩,⟨(R u57 Z1239 57),(R Z5739 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2093 57),Z6849,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3359⟩,⟨⟨Z663,Z5203,Z663,Z663⟩,⟨Z1553,(R Z6014 u108 108),Z1553,Z1553⟩,⟨Z2401,(R Z7043 u28 28),Z2401,Z2401⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3931,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z725 7),Z5263,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1637,Z6118,Z1637,Z1637⟩,⟨Z2472,(R Z7122 u37 37),Z2472,Z2472⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4421,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z940 u20 20),Z5391,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u107 Z1805 107),Z6438,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7468 u37 37) u80 80),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z370 71),Z4739,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1141 7),(R Z5630 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),(R Z6754 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7743 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4948 u117 117),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1317,(R Z5781 u124 124),Z1317,Z1317⟩,⟨(R (R Z2185 u108 108) u110 110),Z6887,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4030,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z780,(R Z5301 u124 124),Z780,Z780⟩,⟨(R u65 Z1701 65),Z6206,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2524 57),(R Z7252 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z290,(R Z4506 u124 124),Z290,Z290⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5410 u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u116 Z1847 116),Z6530,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u63 Z2836 63),(R Z7542 u108 108),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4797 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1177,Z5667,Z1177,Z1177⟩,⟨Z2048,(R (R Z6783 u28 28) u80 80),Z2048,Z2048⟩,⟨(R u126 Z3200 126),(R Z7787 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z574,Z5006,Z574,Z574⟩,⟨Z1373,Z5840,Z1373,Z1373⟩,⟨Z2253,Z6924,Z2253,Z2253⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4190,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),Z5340,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1738,(R Z6298 u80 80),Z1738,Z1738⟩,⟨(R u116 Z2602 116),(R Z7304 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4583 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1044 u29 29),Z5466,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1921 u117 117),(R Z6606 u37 37),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7594 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z464,Z4862,Z464,Z464⟩,⟨(R u84 Z1219 84),(R Z5702 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2073,Z6813,Z2073,Z2073⟩,⟨Z3319,(R Z7823 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z629,Z5044,Z629,Z629⟩,⟨(R u84 Z1434 84),Z5962,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6996 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4287,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z895,(R Z5361 u124 124),Z895,Z895⟩,⟨Z1760,Z6370,Z1760,Z1760⟩,⟨Z2657,(R Z7437 u80 80),Z2657,Z2657⟩⟩,⟨⟨Z334,(R Z4686 u124 124),Z334,Z334⟩,⟨Z1105,(R Z5506 u124 124),Z1105,Z1105⟩,⟨Z1966,Z6713,Z1966,Z1966⟩,⟨(R u57 Z2945 57),(R Z7678 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z485,Z4921,Z485,Z485⟩,⟨(R u57 Z1251 57),(R (R Z5748 u117 117) u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2119 121),Z6856,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3376⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5211,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1563 63),Z6038,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u63 Z2411 63),Z7063,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3963,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z748 71),Z5271,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1654 u94 94),Z6138,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7164,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4458,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z944 84),(R Z5395 u124 124),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1819,Z6474,Z1819,Z1819⟩,⟨(R u126 Z2812 126),(R (R (R Z7475 u37 37) u80 80) u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4746,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),(R Z5639 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),(R Z6760 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),(R (R Z7750 u28 28) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z546,Z4959,Z546,Z546⟩,⟨(R Z1337 u94 94),Z5817,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u107 Z2228 107),(R Z6891 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4042 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z784,(R (R Z5308 u117 117) u124 124),Z784,Z784⟩,⟨Z1712,Z6230,Z1712,Z1712⟩,⟨(R u121 Z2542 121),(R Z7268 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z294,Z4543,Z294,Z294⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5437,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u116 Z1854 116),(R (R Z6546 u28 28) u37 37),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u63 Z2843 63),(R Z7557 u108 108),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z446,Z4832,Z446,Z446⟩,⟨Z1196,Z5680,Z1196,Z1196⟩,⟨Z2055,(R (R Z6787 u37 37) u80 80),Z2055,Z2055⟩,⟨(R u63 Z3228 63),(R Z7793 u108 108),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5017 u117 117),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1389,(R Z5845 u124 124),Z1389,Z1389⟩,⟨Z2257,(R Z6939 u80 80),Z2257,Z2257⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4228,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z869,Z5346,Z869,Z869⟩,⟨Z1744,(R Z6314 u80 80),Z1744,Z1744⟩,⟨Z2632,Z7378,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z321 71),(R Z4644 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u93 Z1060 93),(R Z5471 u124 124),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1937,Z6626,Z1937,Z1937⟩,⟨(R u116 Z2910 116),(R Z7612 u37 37),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z470,(R Z4866 u124 124),Z470,Z470⟩,⟨Z1223,(R Z5713 u117 117),Z1223,Z1223⟩,⟨Z2078,(R Z6835 u108 108),Z2078,Z2078⟩,⟨Z3325,(R Z7845 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z5052 u117 117) u124 124),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1485 93),Z5978,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2334,(R Z7012 u108 108),Z2334,Z2334⟩,Z3645⟩⟩,⟨⟨⟨Z163,Z4291,Z163,Z163⟩,⟨(R u84 Z902 84),Z5367,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1764,(R Z6386 u108 108),Z1764,Z1764⟩,⟨(R u116 Z2693 116),(R (R (R Z7447 u28 28) u37 37) u80 80),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4702 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1118,(R Z5594 u117 117),Z1118,Z1118⟩,⟨(R Z1974 u110 110),Z6724,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2949 121),(R Z7701 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z489,Z4931,Z489,Z489⟩,⟨(R u121 Z1271 121),(R Z5766 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),(R Z6863 u37 37),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3384⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5218 u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u93 Z1580 93),Z6058,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u107 Z2428 107),(R Z7074 u80 80),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z713 7),(R Z5245 u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1604 u127 127),(R Z6078 u37 37),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u107 Z2438 107),Z7082,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u84 Z184 84),Z4303,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z907,Z5375,Z907,Z907⟩,⟨(R Z1789 u43 43),(R Z6410 u28 28),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7456 u80 80),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4714 u117 117) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1127 u94 94),Z5609,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1986 7),(R Z6733 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z7715,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z505,Z4940,Z505,Z505⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5772 u124 124),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2151,(R Z6874 u108 108),Z2151,Z2151⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3997,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z768,(R Z5288 u117 117),Z768,Z768⟩,⟨(R u1 Z1663 1),Z6158,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z7201 u80 80),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩⟩,⟨⟨Z269,Z4486,Z269,Z269⟩,⟨Z958,(R Z5401 u124 124),Z958,Z958⟩,⟨Z1827,Z6498,Z1827,Z1827⟩,⟨(R Z2821 u117 117),(R (R Z7485 u80 80) u108 108),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4777,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),(R Z5650 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2035,Z6766,Z2035,Z2035⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7759 u28 28) u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z553,Z4985,Z553,Z553⟩,⟨Z1359,Z5825,Z1359,Z1359⟩,⟨(R u107 Z2235 107),Z6896,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4091,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z823 1),Z5317,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1723,(R Z6254 u28 28),Z1723,Z1723⟩,⟨Z2570,(R Z7283 u108 108),Z2570,Z2570⟩⟩,⟨⟨(R u7 Z302 7),Z4566,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5450 u117 117),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1866 u108 108),Z6570,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2876 u127 127),(R Z7584 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z454,Z4841,Z454,Z454⟩,⟨(R Z1207 u20 20),(R Z5689 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2064,Z6793,Z2064,Z2064⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R Z7804 u37 37) u108 108),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z599,Z5033,Z599,Z599⟩,⟨(R u84 Z1422 84),(R (R Z5858 u117 117) u124 124),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2262,(R Z6961 u28 28),Z2262,Z2262⟩,Z3546⟩⟩,⟨⟨⟨Z88,(R Z4246 u124 124),Z88,Z88⟩,⟨(R Z886 u20 20),Z5353,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1752,(R (R Z6334 u80 80) u108 108),Z1752,Z1752⟩,⟨(R u116 Z2643 116),(R (R Z7407 u80 80) u108 108),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4665 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1082,(R Z5490 u117 117),Z1082,Z1082⟩,⟨Z1951,(R Z6654 u37 37),Z1951,Z1951⟩,⟨(R u116 Z2921 116),Z7626,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z478,(R Z4887 u124 124),Z478,Z478⟩,⟨Z1228,(R Z5734 u117 117),Z1228,Z1228⟩,⟨Z2083,(R (R Z6844 u28 28) u108 108),Z2083,Z2083⟩,Z3353⟩,⟨⟨Z653,Z5200,Z653,Z653⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6002,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7031 u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3915,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z720 7),(R Z5256 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6098,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2459,(R Z7091 u108 108),Z2459,Z2459⟩⟩,⟨⟨Z189,Z4322,Z189,Z189⟩,⟨Z917,Z5379,Z917,Z917⟩,⟨(R u107 Z1796 107),(R Z6426 u37 37),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7463 u80 80),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4722 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),(R Z5615 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R Z6749 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),(R Z7729 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4945,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5777 u124 124),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6884,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4010,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z777,(R Z5296 u124 124),Z777,Z777⟩,⟨(R u65 Z1695 65),Z6182,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),(R Z7244 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z287,Z4494,Z287,Z287⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5406 u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1836,Z6514,Z1836,Z1836⟩,⟨(R u63 Z2830 63),(R Z7518 u108 108),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4792,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),Z5664,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2042,(R Z6775 u108 108),Z2042,Z2042⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7777,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z561,Z4995,Z561,Z561⟩,⟨(R (R Z1366 u28 28) u155 155),(R Z5835 u124 124),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6910,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4114 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z849 65),Z5322,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1734,Z6274,Z1734,Z1734⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z7297 u28 28) u80 80),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z314 7),Z4579,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1023,(R Z5460 u117 117),Z1023,Z1023⟩,⟨Z1908,(R Z6586 u108 108),Z1908,Z1908⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R Z7591 u28 28) u37 37),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z459,(R Z4857 u124 124),Z459,Z459⟩,⟨(R u84 Z1213 84),(R Z5698 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2070,(R Z6802 u108 108),Z2070,Z2070⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7812 u108 108),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z623 u29 29),(R Z5040 u124 124),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u84 Z1428 84),(R (R Z5869 u117 117) u124 124),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2267 u43 43),Z6987,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4274,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z891 84),Z5358,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1757,Z6358,Z1757,Z1757⟩,⟨(R u116 Z2647 116),(R Z7427 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4679 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5497 u124 124),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1960,Z6678,Z1960,Z1960⟩,⟨(R u57 Z2939 57),(R Z7656 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z482,(R Z4896 u124 124),Z482,Z482⟩,⟨(R u57 Z1244 57),(R Z5741 u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6851,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3372⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5204 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1559,Z6018,Z1559,Z1559⟩,⟨Z2403,(R Z7049 u108 108),Z2403,Z2403⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3947,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z742 71),(R Z5264 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1639,Z6126,Z1639,Z1639⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7130 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4430,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z941 u20 20),Z5392,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u107 Z1808 107),Z6446,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R (R (R Z2743 u37 37) u54 54) u61 61) u181 181),(R Z7469 u80 80),(R (R (R (R Z2743 u37 37) u54 54) u61 61) u181 181),(R (R (R (R Z2743 u37 37) u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R Z386 u80 80),Z4741,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u7 Z1143 7),Z5632,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),Z6756,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7744 u28 28) u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4950 u124 124),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1322,(R Z5783 u117 117),Z1322,Z1322⟩,⟨(R Z2187 u110 110),Z6888,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4034 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z781,Z5304,Z781,Z781⟩,⟨(R u65 Z1703 65),Z6214,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2525 57),(R (R Z7253 u28 28) u108 108),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z291,(R Z4508 u124 124),Z291,Z291⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5412 u117 117),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1848,(R Z6534 u28 28),Z1848,Z1848⟩,⟨(R u63 Z2839 63),Z7547,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z436,Z4803,Z436,Z436⟩,⟨Z1182,(R Z5668 u117 117),Z1182,Z1182⟩,⟨Z2052,(R Z6784 u80 80),Z2052,Z2052⟩,⟨(R u126 Z3201 126),Z7788,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z575,(R Z5008 u117 117),Z575,Z575⟩,⟨Z1374,(R Z5841 u124 124),Z1374,Z1374⟩,⟨Z2254,Z6925,Z2254,Z2254⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4194,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),Z5341,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1739,(R Z6302 u80 80),Z1739,Z1739⟩,⟨Z2611,(R Z7322 u28 28),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z318 71),(R Z4635 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1046,Z5467,Z1046,Z1046⟩,⟨(R Z1922 u117 117),Z6610,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7596 u28 28),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z466,Z4863,Z466,Z466⟩,⟨(R u84 Z1220 84),(R (R Z5703 u117 117) u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2074,(R Z6814 u108 108),Z2074,Z2074⟩,⟨Z3321,(R (R Z7837 u37 37) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u93 Z631 93),(R Z5045 u124 124),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u84 Z1437 84),Z5966,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R (R Z2319 u37 37) u46 46) u61 61) u173 173),(R (R Z6997 u28 28) u108 108),(R (R (R (R Z2319 u37 37) u46 46) u61 61) u173 173),(R (R (R (R Z2319 u37 37) u46 46) u61 61) u173 173)⟩,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4288,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,Z5363,Z897,Z897⟩,⟨Z1761,Z6374,Z1761,Z1761⟩,⟨Z2658,(R (R Z7440 u80 80) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z335 7),(R Z4687 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1108,Z5588,Z1108,Z1108⟩,⟨Z1969,Z6715,Z1969,Z1969⟩,⟨(R u57 Z2946 57),(R (R Z7693 u28 28) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z486,Z4926,Z486,Z486⟩,⟨(R u121 Z1265 121),(R Z5750 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6857 u37 37),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3378⟩,⟨⟨Z683,Z5215,Z683,Z683⟩,⟨(R u63 Z1571 63),(R Z6042 u80 80),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u63 Z2415 63),(R Z7069 u80 80),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3967 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z749 71),Z5272,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1655 u80 80) u94 94),Z6142,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2488,(R Z7169 u108 108),Z2488,Z2488⟩⟩,⟨⟨Z247,(R Z4462 u124 124),Z247,Z247⟩,⟨(R u84 Z945 84),Z5397,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1820,(R Z6478 u108 108),Z1820,Z1820⟩,⟨(R u126 Z2813 126),(R (R Z7479 u80 80) u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4747 u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1149 7),(R Z5641 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),Z6761,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),(R Z7751 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z547,Z4960,Z547,Z547⟩,⟨(R Z1339 u94 94),Z5818,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u107 Z2230 107),Z6892,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4058,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,(R Z5310 u124 124),Z811,Z811⟩,⟨Z1714,(R Z6234 u80 80),Z1714,Z1714⟩,⟨(R u121 Z2547 121),(R Z7272 u37 37),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z295,(R Z4546 u124 124),Z295,Z295⟩,⟨(R u84 Z1010 84),Z5438,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u116 Z1856 116),(R Z6550 u28 28),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7561 u108 108),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z447,(R Z4834 u117 117),Z447,Z447⟩,⟨Z1197,Z5684,Z1197,Z1197⟩,⟨Z2057,(R Z6788 u80 80),Z2057,Z2057⟩,⟨(R u63 Z3231 63),(R Z7797 u37 37),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z5018,(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1390,(R Z5847 u117 117),Z1390,Z1390⟩,⟨Z2258,(R Z6941 u80 80),Z2258,Z2258⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4233,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z873,Z5347,Z873,Z873⟩,⟨Z1746,(R Z6318 u80 80),Z1746,Z1746⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z7379 u108 108),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z322 71),Z4650,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1072 u117 117),Z5481,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R (R (R Z1945 u37 37) u46 46) u54 54) u166 166),(R Z6630 u37 37),(R (R (R (R Z1945 u37 37) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u37 37) u46 46) u54 54) u166 166)⟩,⟨(R u116 Z2911 116),Z7613,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z472,(R Z4881 u124 124),Z472,Z472⟩,⟨Z1224,(R Z5715 u124 124),Z1224,Z1224⟩,⟨Z2079,(R Z6840 u28 28),Z2079,Z2079⟩,⟨Z3326,Z7847,Z3326,Z3326⟩⟩,⟨⟨(R u93 Z641 93),(R Z5054 u124 124),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1487 93),Z5986,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2336,(R Z7016 u37 37),Z2336,Z2336⟩,Z3647⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4294,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z903 84),Z5368,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1765,Z6390,Z1765,Z1765⟩,⟨(R u116 Z2695 116),(R (R Z7448 u28 28) u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4703 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1121,(R Z5596 u124 124),Z1121,Z1121⟩,⟨(R Z1975 u110 110),(R Z6725 u37 37),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2951 121),Z7705,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z490,Z4932,Z490,Z490⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5768,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u121 Z2128 121),Z6864,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3385⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5220 u124 124),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u93 Z1581 93),(R Z6062 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2429,(R Z7075 u80 80),Z2429,Z2429⟩,Z3754⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39129 ok39129)
