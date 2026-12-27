import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s27096 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963869285632622644) (lf 57349) (lf 57349)) (node (lf 10773348923200854310916) (lf 1008905279020417076) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436465227) (lf 1130491477735243802) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 13556596806) (lf 2023543) (lf 2023543))) (node (node (lf 7379382255801213173892) (lf 1035933474257109003) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1351104630041640972) (lf 1008906378532257846) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 66526426865737) (lf 138002266832970) (lf 66526426865737) (lf 66526426865737)) (lf 3326217)) (node (node (lf 10134659219) (lf 1117019160754192486) (lf 10134659219) (lf 10134659219)) (node (lf 1396180759362289702) (lf 1053947873035190336) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6510338129) (lf 8781415867995595816972) (lf 6510338129) (lf 6510338129)) (lf 3359035)) (node (node (lf 7969714099905612644488) (lf 8486529178191163850776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 13490495683) (lf 8412697199984778100822) (lf 13490495683) (lf 13490495683)) (node (lf 61030076604459) (lf 909831589071503392) (lf 61030076604459) (lf 61030076604459)) (lf 3408249))) (node (node (node (lf 1204359) (lf 900819990360948790) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 8633977045384704884788) (lf 1368103) (lf 1368103)) (node (lf 5839167571) (lf 16442982432) (lf 5839167571) (lf 5839167571)) (node (lf 16577650871) (lf 1071978769856446558) (lf 16577650871) (lf 16577650871))) (node (node (lf 11611021453) (lf 1035937872303685643) (lf 11611021453) (lf 11611021453)) (node (lf 7449468971) (lf 9150611981338590085174) (lf 7449468971) (lf 7449468971)) (node (lf 136904298930377) (lf 855766401699463176) (lf 136904298930377) (lf 136904298930377)) (lf 3277077)) (node (node (lf 99516071190675) (lf 819738698957897752) (lf 99516071190675) (lf 99516071190675)) (node (lf 172627285327898) (lf 963880277192114248) (lf 172627285327898) (lf 172627285327898)) (node (lf 140752589619360) (lf 9932685332) (lf 140752589619360) (lf 140752589619360)) (lf 3162439)) (node (node (lf 10805747853) (lf 9150404810258172526636) (lf 10805747853) (lf 10805747853)) (node (lf 48933166964805) (lf 9150612001129799385178) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726061) (lf 96768163708966) (lf 15906726061) (lf 15906726061)) (lf 136348502523915))) (node (node (node (lf 4630618117) (lf 105557411708939) (lf 4630618117) (lf 4630618117)) (node (lf 11879620745) (lf 8634058110177997701172) (lf 11879620745) (lf 11879620745)) (node (lf 1761367) (lf 1130514568285077542) (lf 1761367) (lf 1761367)) (lf 2105533)) (node (node (lf 1433745) (lf 981902375571374166) (lf 1433745) (lf 1433745)) (node (lf 4362477585) (lf 125351037141050) (lf 4362477585) (lf 4362477585)) (node (lf 52232909840411) (lf 107761266884616) (lf 52232909840411) (lf 52232909840411)) (lf 3277089)) (node (node (lf 100615582834835) (lf 1116976278525132824) (lf 100615582834835) (lf 100615582834835)) (node (lf 21475369008) (lf 9150566955237920948296) (lf 21475369008) (lf 21475369008)) (node (lf 15772442787) (lf 855780696290361366) (lf 15772442787) (lf 15772442787)) (lf 3391829)) (node (node (lf 10625612834976808763408) (lf 8633977040986658373676) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5436416009) (lf 16845438984) (lf 5436416009) (lf 5436416009)) (node (lf 131407344681134) (lf 8781442906086034505770) (lf 131407344681134) (lf 131407344681134)) (lf 1053925882802143243))) (node (node (node (lf 73735) (lf 128649974464523) (lf 73735) (lf 73735)) (node (lf 96218878664867) (lf 1116992771199549494) (lf 96218878664867) (lf 96218878664867)) (node (lf 1108007568621101206) (lf 1130522265537675312) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3219847)) (node (node (lf 3288604689) (lf 1026943867054456843) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 1053968763756265530) (lf 12148170899) (lf 12148170899)) (node (lf 6376087639) (lf 972852292208951304) (lf 6376087639) (lf 6376087639)) (lf 3440941)) (node (node (lf 18143619751945) (lf 1026904284635758616) (lf 18143619751945) (lf 18143619751945)) (node (lf 1153027620096835744) (lf 1008926169741606996) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 61029808136231) (lf 10335338522) (lf 61029808136231) (lf 61029808136231)) (lf 3457381)) (node (node (lf 2886000675) (lf 8634085127377715462188) (lf 2886000675) (lf 2886000675)) (node (lf 14698504387) (lf 1130491477332590612) (lf 14698504387) (lf 14698504387)) (node (lf 2007251) (lf 104465416372272) (lf 2007251) (lf 2007251)) (lf 1026915279751708683)))) (node (node (node (node (lf 548869) (lf 1008905279020367883) (lf 548869) (lf 548869)) (node (lf 15369281699) (lf 864790090139303988) (lf 15369281699) (lf 15369281699)) (node (lf 5302214727) (lf 16442933274) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 15972810822) (lf 8121147447) (lf 8121147447))) (node (node (lf 352267) (lf 1116998268757737483) (lf 352267) (lf 352267)) (node (lf 130304007577741) (lf 8412679167994082541622) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287234073) (lf 138004682752110) (lf 53332287234073) (lf 53332287234073)) (lf 3260685)) (node (node (lf 10403111059) (lf 7379472332187444281368) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 8265123235300205346880) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332689952801) (lf 972854491232124940) (lf 53332689952801) (lf 53332689952801)) (lf 3522875)) (node (node (lf 972865490711117960) (lf 9150620972045170425880) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 13490495621) (lf 8412724221582542372950) (lf 13490495621) (lf 13490495621)) (node (lf 1630361895557480490) (lf 909815091028377632) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3539321))) (node (node (node (lf 1335435) (lf 963870384875814966) (lf 1335435) (lf 1335435)) (node (lf 10847144912193109417990) (lf 1026919677798547508) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698602707) (lf 137999447359520) (lf 14698602707) (lf 14698602707)) (node (lf 206716307161176) (lf 1071967769371164742) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1155205) (lf 117653516222475) (lf 1155205) (lf 1155205)) (node (lf 12819243183) (lf 1008911876090232890) (lf 12819243183) (lf 12819243183)) (node (lf 1117015867454570696) (lf 87970057289736) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3277079)) (node (node (lf 99516071190661) (lf 8043600154838469885976) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953559213) (lf 1035937872303784008) (lf 12953559213) (lf 12953559213)) (node (lf 7181492323) (lf 122055723565076) (lf 7181492323) (lf 7181492323)) (lf 3293511)) (node (node (lf 103364831690900) (lf 1026915279751823404) (lf 103364831690900) (lf 103364831690900)) (node (lf 5436416071) (lf 8486529217773582450784) (lf 5436416071) (lf 5436416071)) (node (lf 1957999) (lf 111061815083046) (lf 1957999) (lf 1957999)) (lf 83566776221707))) (node (node (node (lf 9463472261) (lf 9060384826) (lf 9463472261) (lf 9463472261)) (node (lf 11141415048) (lf 8634085131775761973300) (lf 11141415048) (lf 11141415048)) (node (lf 52232641372183) (lf 16845717546) (lf 52232641372183) (lf 52232641372183)) (lf 1153058959936815292)) (node (node (lf 1433735) (lf 1026938369496236043) (lf 1433735) (lf 1433735)) (node (lf 12953460911) (lf 981902372551442490) (lf 12953460911) (lf 12953460911)) (node (lf 120410684874907) (lf 122054918258696) (lf 120410684874907) (lf 120410684874907)) (lf 3227941)) (node (node (lf 819738705199775878) (lf 8412580072309605793816) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 106115691421873) (lf 9150593976835685220424) (lf 106115691421873) (lf 106115691421873)) (node (lf 1603336999258325028) (lf 111060741341206) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424599)) (node (node (lf 10625756967207516176400) (lf 1008900880974118956) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 118760746287240) (lf 1130525561388253192) (lf 118760746287240) (lf 118760746287240)) (node (lf 909361) (lf 118758665027626) (lf 909361) (lf 909361)) (lf 810742500255236140))) (node (node (node (lf 1122439) (lf 136347495383051) (lf 1122439) (lf 1122439)) (node (lf 783720904639398026) (lf 8412580088802280210486) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48934106603593) (lf 2007110) (lf 48934106603593) (lf 48934106603593)) (lf 3318163)) (node (node (lf 9731940489) (lf 1053965467436007520) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 7896107289032050409536) (lf 1482805) (lf 1482805)) (node (lf 105784551419033653416149022) (lf 855766401967898636) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211569)) (node (node (lf 10330573015638421454868) (lf 8265105198911463276568) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 5033746499) (lf 1117012562409111636) (lf 5033746499) (lf 5033746499)) (node (lf 135255434215590) (lf 972862187813519386) (lf 135255434215590) (lf 135255434215590)) (lf 3441003)) (node (node (lf 12013838499) (lf 9150620983040286703660) (lf 12013838499) (lf 12013838499)) (node (lf 129207314800843) (lf 138001461182484) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023635) (lf 8781650074967428808752) (lf 2023635) (lf 2023635)) (lf 1116987273641295879)))) (node (node (node (node (lf 548883) (lf 1116991672695062580) (lf 548883) (lf 548883)) (node (lf 11611185285) (lf 8633941016587685855284) (lf 11611185285) (lf 11611185285)) (node (lf 7449731143) (lf 137999044624410) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 14496235600) (lf 7986798679) (lf 7986798679))) (node (node (lf 1400971) (lf 963880280480464968) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488486540) (lf 8412697182392592056374) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 103971162662587912732344344) (lf 138004682096710) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3244303)) (node (node (lf 7748434236364146507923) (lf 9150359763266782461976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 8412724209487914467392) (lf 135802505322647) (lf 135802505322647)) (node (lf 141302345490649) (lf 87970862596116) (lf 141302345490649) (lf 141302345490649)) (lf 3440961)) (node (node (lf 10404368998033136959498) (lf 8264952087519248678956) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 56630687899719) (lf 8634103164865969160278) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411765419) (lf 8781415881189735350308) (lf 131407411765419) (lf 131407411765419)) (lf 3359103))) (node (node (node (lf 1597603) (lf 1008906381418037302) (lf 1597603) (lf 1597603)) (node (lf 12282355879) (lf 8043744285419708792884) (lf 12282355879) (lf 12282355879)) (node (lf 14698569875) (lf 16443015204) (lf 14698569875) (lf 14698569875)) (node (lf 140754200461528) (lf 1071975465952673862) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 385041) (lf 123154631229524) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 963880277192015930) (lf 16040452267) (lf 16040452267)) (node (lf 9150593986187843141784) (lf 91268592222216) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3162395)) (node (node (lf 30238247673875) (lf 864774695634288664) (lf 30238247673875) (lf 30238247673875)) (node (lf 1548461) (lf 8265105225299742343240) (lf 1548461) (lf 1548461)) (node (lf 15504023779) (lf 84672461881366) (lf 15504023779) (lf 15504023779)) (lf 3293515)) (node (node (lf 2214846491) (lf 8265006130714777223212) (lf 2214846491) (lf 2214846491)) (node (lf 4899528713) (lf 9150621011627589025888) (lf 4899528713) (lf 4899528713)) (node (lf 7449927727) (lf 130853024677926) (lf 7449927727) (lf 7449927727)) (lf 900803493189845003))) (node (node (node (lf 10000375941) (lf 117657073008698) (lf 10000375941) (lf 10000375941)) (node (lf 32438747504683) (lf 9150611980239078457396) (lf 32438747504683) (lf 32438747504683)) (node (lf 103367511432038389123694614) (lf 138000118448170) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 25636487262)) (node (node (lf 1187857) (lf 1008926172627337306) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 1026940568519524410) (lf 12953460881) (lf 12953460881)) (node (lf 1126020317460381850) (lf 1071961174046523400) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3260711)) (node (node (lf 963870385950048390) (lf 8043681219631762702360) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 141300197744801) (lf 8634112164368642523208) (lf 141300197744801) (lf 141300197744801)) (node (lf 1099004218327990436) (lf 130851950936086) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3211615)) (node (node (lf 15100813457) (lf 1116987273641623596) (lf 15100813457) (lf 15100813457)) (node (lf 118760746287240) (lf 1130494775330652172) (lf 118760746287240) (lf 118760746287240)) (node (lf 974947) (lf 1071961176328224810) (lf 974947) (lf 974947)) (lf 94567328596012))) (node (node (node (lf 9739988966106397196292) (lf 105562445086784) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1053937981793255562) (lf 8043681236124437119030) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 66526963769431) (lf 2007120) (lf 66526963769431) (lf 66526963769431)) (lf 3514795)) (node (node (lf 11879456905) (lf 1117018059967332359) (lf 11879456905) (lf 11879456905)) (node (lf 169328347742228) (lf 8486403099391829803072) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245099727) (lf 6272613637970259607564) (lf 122610245099727) (lf 122610245099727)) (lf 3424565)) (node (node (lf 88520954929289) (lf 8265123213309972791320) (lf 88520954929289) (lf 88520954929289)) (node (lf 14161584323) (lf 1117015860944044116) (lf 14161584323) (lf 14161584323)) (node (lf 8121016421) (lf 107762877497376) (lf 8121016421) (lf 8121016421)) (lf 3457393)) (node (node (lf 15235113123) (lf 8043600170231632674868) (lf 15235113123) (lf 15235113123)) (node (lf 15906463885) (lf 1130496975025029142) (lf 15906463885) (lf 15906463885)) (node (lf 2056371) (lf 1556560) (lf 2056371) (lf 2056371)) (lf 98959939239947)))) (node (node (node (node (lf 1138821) (lf 100064886734902) (lf 1138821) (lf 1138821)) (node (lf 15369281669) (lf 8043681235024925491252) (lf 15369281669) (lf 15369281669)) (node (lf 16040845519) (lf 1130534358689366042) (lf 16040845519) (lf 16040845519)) (node (lf 16712130775) (lf 130856782774366) (lf 16712130775) (lf 16712130775))) (node (node (lf 1206973497100812292) (lf 1008916276754251848) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3288719403) (lf 8486511180285328752694) (lf 3288719403) (lf 3288719403)) (node (lf 123709622509721) (lf 138004682096720) (lf 123709622509721) (lf 123709622509721)) (lf 3490065)) (node (node (lf 46732801122309) (lf 8412526029114077249560) (lf 46732801122309) (lf 46732801122309)) (node (lf 1107986125593821334) (lf 8634103152771341254720) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 140752589668568) (lf 93468420816916) (lf 140752589668568) (lf 140752589668568)) (lf 3547567)) (node (node (lf 10805797005) (lf 7379517379178834346028) (lf 10805797005) (lf 10805797005)) (node (lf 98531217821735768226848774) (lf 8486511200076538052698) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224435015574619766954) (lf 118758262374436) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3473791))) (node (node (node (lf 2483101701) (lf 1053942377691824182) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 9150548929844295155764) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973385237) (lf 16443031590) (lf 5973385237) (lf 5973385237)) (lf 2056429)) (node (node (lf 385055) (lf 126450682986507) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 1117002666804314170) (lf 1450033) (lf 1450033)) (node (lf 6376087579) (lf 855777396815904776) (lf 6376087579) (lf 6376087579)) (lf 3326235)) (node (node (lf 84022336846697872777953286) (lf 981868287690752024) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12886466734) (lf 9150548940839411433544) (lf 12886466734) (lf 12886466734)) (node (lf 15772475619) (lf 7453205264187376533526) (lf 15772475619) (lf 15772475619)) (lf 3244369)) (node (node (lf 6375596059) (lf 8043681230626878980140) (lf 6375596059) (lf 6375596059)) (node (lf 48933166948361) (lf 9150639028225121796196) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411994799) (lf 8781559997477323096102) (lf 131407411994799) (lf 131407411994799)) (lf 1008889888475185176))) (node (node (node (lf 13221666949) (lf 123154631229498) (lf 13221666949) (lf 13221666949)) (node (lf 58827831877675) (lf 900819985864540214) (lf 58827831877675) (lf 58827831877675)) (node (lf 135804250415255) (lf 138001461411888) (lf 135804250415255) (lf 135804250415255)) (lf 141303889002688)) (node (node (lf 5435957261) (lf 1117012563415990362) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 1053965465221333050) (lf 3959873587) (lf 3959873587)) (node (lf 1826911) (lf 74772159971336) (lf 1826911) (lf 1826911)) (lf 3195179)) (node (node (lf 48929945346069) (lf 8633977029991542095896) (lf 48929945346069) (lf 48929945346069)) (node (lf 1153027620231151792) (lf 1008923970718318676) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6913024039) (lf 91269800181786) (lf 6913024039) (lf 6913024039)) (lf 3514795)) (node (node (lf 1008911880453030032) (lf 8412697176895033917484) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 99740291233317385788735498) (lf 138001461116940) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1666396739890462770) (lf 12752126000) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 94563637493771))) (node (node (node (lf 10268778629) (lf 1008911878976176192) (lf 10268778629) (lf 10268778629)) (node (lf 24741897609229) (lf 8633977046484216512566) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426882073) (lf 16846143582) (lf 66526426882073) (lf 66526426882073)) (lf 3211529)) (node (node (lf 1812111379) (lf 1053968763756265483) (lf 1812111379) (lf 1812111379)) (node (lf 9002857884217955877012) (lf 981890277923520576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123160269340878) (lf 8781370831999322030092) (lf 123160269340878) (lf 123160269340878)) (lf 3359031)) (node (node (lf 119307817394325) (lf 9150566928849641881624) (lf 119307817394325) (lf 119307817394325)) (node (lf 1017928978064244931) (lf 1053968763756265556) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 827465) (lf 118757993938976) (lf 827465) (lf 827465)) (lf 3424627)) (node (node (lf 29140078338053) (lf 8633895980591412068404) (lf 29140078338053) (lf 29140078338053)) (node (lf 15839346828) (lf 138001461198870) (lf 15839346828) (lf 15839346828)) (node (lf 9224480056518695862450) (lf 13153910852) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 900818886352863243))))) (node (node (node (node (node (lf 90117) (lf 981883680853491723) (lf 90117) (lf 90117)) (node (lf 10773348927598900822020) (lf 1026919677798334516) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5436465223) (lf 1130494776270176282) (lf 5436465223) (lf 5436465223)) (node (lf 991351) (lf 655430) (lf 991351) (lf 991351))) (node (node (lf 1138699) (lf 1035933476740448320) (lf 1138699) (lf 1138699)) (node (lf 1351106279510409228) (lf 1026920777310175286) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48933972287513) (lf 16845881424) (lf 48933972287513) (lf 48933972287513)) (lf 3178765)) (node (node (lf 10403094675) (lf 1117021358502264843) (lf 10403094675) (lf 10403094675)) (node (lf 1396180759362289686) (lf 1116998268757901376) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 6510338081) (lf 855780695619272716) (lf 6510338081) (lf 6510338081)) (lf 3391803)) (node (node (lf 972865490711134356) (lf 8634103130781108699160) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 125907571876035) (lf 8486484176279750525014) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630363545429098570) (lf 104464342712352) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3424633))) (node (node (node (lf 1335431) (lf 100064618512438) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 9150485879449511854132) (lf 56628540203047) (lf 56628540203047)) (node (lf 5704933443) (lf 16845635616) (lf 5704933443) (lf 5704933443)) (node (lf 1117028512710705334) (lf 107757508804676) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1187981) (lf 1117002667811340360) (lf 1187981) (lf 1187981)) (node (lf 7449468967) (lf 9150620988537844842550) (lf 7449468967) (lf 7449468967)) (node (lf 123709622395033) (lf 8191029983444245594120) (lf 123709622395033) (lf 123709622395033)) (lf 3162391)) (node (node (lf 12147925139) (lf 7379517368183718068248) (lf 12147925139) (lf 12147925139)) (node (lf 1414162721943142426) (lf 981894675970031688) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859683) (lf 111060607123476) (lf 1859683) (lf 1859683)) (lf 3211591)) (node (node (lf 12684894357) (lf 900814488306401324) (lf 12684894357) (lf 12684894357)) (node (lf 4899528773) (lf 8634112174264247173210) (lf 4899528773) (lf 4899528773)) (node (lf 1941733) (lf 12752044070) (lf 1941733) (lf 1941733)) (lf 774702701744422923))) (node (node (node (lf 2483200005) (lf 105562444922938) (lf 2483200005) (lf 2483200005)) (node (lf 96768164659336) (lf 9150566944242804670516) (lf 96768164659336) (lf 96768164659336)) (node (lf 52232775721031) (lf 137999850012710) (lf 52232775721031) (lf 52232775721031)) (lf 2007277)) (node (node (lf 1695889) (lf 1008923973335646294) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 126450682986554) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610245066955) (lf 9127378952) (lf 122610245066955) (lf 122610245066955)) (lf 3326241)) (node (node (lf 118207768879251) (lf 7379562404179991855128) (lf 118207768879251) (lf 118207768879251)) (node (lf 21475368992) (lf 8412724213885960978504) (lf 21475368992) (lf 21475368992)) (node (lf 8634112179769926238370) (lf 12751912982) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490133)) (node (node (lf 10625756950164884619280) (lf 9150485875051465343020) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5973286921) (lf 138001461084168) (lf 5973286921) (lf 5973286921)) (node (lf 131407076245678) (lf 12752076842) (lf 131407076245678) (lf 131407076245678)) (lf 1116976279532273688))) (node (node (node (lf 188423) (lf 128652189450298) (lf 188423) (lf 188423)) (node (lf 129204361732267) (lf 7379562420672666271798) (lf 129204361732267) (lf 129204361732267)) (node (lf 1108007568553951382) (lf 1130525564072607792) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227907)) (node (node (lf 5436088337) (lf 1026943869671735392) (lf 5436088337) (lf 5436088337)) (node (lf 12282388643) (lf 1117019159478976570) (lf 12282388643) (lf 12282388643)) (node (lf 6376087631) (lf 8191327221019652587528) (lf 6376087631) (lf 6376087631)) (lf 3457325)) (node (node (lf 48930482233365) (lf 1035911484024717336) (lf 48930482233365) (lf 48930482233365)) (node (lf 1597507) (lf 1026940568519524436) (lf 1597507) (lf 1597507)) (node (lf 135255904018658) (lf 111061009776666) (lf 135255904018658) (lf 135255904018658)) (lf 3539301)) (node (node (lf 3422871587) (lf 9150593961442522431532) (lf 3422871587) (lf 3422871587)) (node (lf 15772246211) (lf 1130500273425743892) (lf 15772246211) (lf 15772246211)) (node (lf 2007219) (lf 909831590145245232) (lf 2007219) (lf 2007219)) (lf 1035922479140667403)))) (node (node (node (node (lf 155659) (lf 1026919677798285323) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 8265006135112823734324) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989323) (lf 16845586458) (lf 6375989323) (lf 6375989323)) (node (lf 974951) (lf 13556645962) (lf 974951) (lf 974951))) (node (node (lf 614411) (lf 1116998270033264704) (lf 614411) (lf 614411)) (node (lf 6936768500368374268044) (lf 8486466144289054965814) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526963769369) (lf 138002265882694) (lf 66526963769369) (lf 66526963769369)) (lf 3326221)) (node (node (lf 12013723795) (lf 774702704428941336) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 8412697187890150195264) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288929) (lf 82473304375316) (lf 6510288929) (lf 6510288929)) (lf 3350935)) (node (node (lf 1269787) (lf 9150638986443679940632) (lf 1269787) (lf 1269787)) (node (lf 125907571875973) (lf 8486511197877514797142) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407546245347) (lf 1071944679627030560) (lf 131407546245347) (lf 131407546245347)) (lf 3187075))) (node (node (node (lf 1597579) (lf 963870385144250422) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 1035926877187506228) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430134467) (lf 1130525562998865952) (lf 14430134467) (lf 14430134467)) (node (lf 1153058410315284696) (lf 118753162035270) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 11610988677) (lf 117657073008724) (lf 11610988677) (lf 11610988677)) (node (lf 16040468655) (lf 1026926274868150330) (lf 16040468655) (lf 16040468655)) (node (lf 1008925627905540248) (lf 855771899257683976) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3293463)) (node (node (lf 12147925125) (lf 8412535036313332006936) (lf 12147925125) (lf 12147925125)) (node (lf 1581245) (lf 1053952271081701448) (lf 1581245) (lf 1581245)) (node (lf 7181459523) (lf 130851816718356) (lf 7181459523) (lf 7181459523)) (lf 3342663)) (node (node (lf 103364831690892) (lf 1116987273641410604) (lf 103364831690892) (lf 103364831690892)) (node (lf 44535120453641) (lf 8634103170363527299168) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960551) (lf 11140726822) (lf 7449960551) (lf 7449960551)) (lf 864774695634010123))) (node (node (node (lf 10000343173) (lf 5637619723) (lf 10000343173) (lf 10000343173)) (node (lf 11812520072) (lf 9150593965840568942644) (lf 11812520072) (lf 11812520072)) (node (lf 103367511432038939215151174) (lf 138001461362730) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 210014640652382)) (node (node (lf 1695879) (lf 1035945568885194759) (lf 1695879) (lf 1695879)) (node (lf 12953460909) (lf 1008923970718318650) (lf 12953460909) (lf 12953460909)) (node (lf 1126021967331868874) (lf 130851011411976) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3162407)) (node (node (lf 963853893275631750) (lf 9150449835259330035736) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 106115691421857) (lf 8486529204579442917448) (lf 106115691421857) (lf 106115691421857)) (node (lf 130307497435301) (lf 10066984982) (lf 130307497435301) (lf 130307497435301)) (lf 3490135)) (node (node (lf 12953329817) (lf 1026915279752036396) (lf 12953329817) (lf 12953329817)) (node (lf 13490487432) (lf 1130484879725854732) (lf 13490487432) (lf 13490487432)) (node (lf 7449747505) (lf 130853293113386) (lf 7449747505) (lf 7449747505)) (lf 819749699241558060))) (node (node (node (lf 1237127) (lf 136348770959418) (lf 1237127) (lf 1237127)) (node (lf 8633859947400709554314) (lf 9150449851752004452406) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 66526426882133) (lf 2056262) (lf 66526426882133) (lf 66526426882133)) (lf 3350935)) (node (node (lf 10805715085) (lf 1117015861950873696) (lf 10805715085) (lf 10805715085)) (node (lf 169328347856932) (lf 8043681241621995257920) (lf 169328347856932) (lf 169328347856932)) (node (lf 123710025195735) (lf 675616914617319436) (lf 123710025195735) (lf 123710025195735)) (lf 3244337)) (node (node (lf 88520954929301) (lf 8412679151501408124952) (lf 88520954929301) (lf 88520954929301)) (node (lf 6644359235) (lf 1026943867054456916) (lf 6644359235) (lf 6644359235)) (node (lf 135255904018598) (lf 91270202834976) (lf 135255904018598) (lf 135255904018598)) (lf 3457387)) (node (node (lf 15235063971) (lf 9150638997438796218412) (lf 15235063971) (lf 15235063971)) (node (lf 8634058124478159274122) (lf 137998642053140) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023603) (lf 13154893892) (lf 2023603) (lf 2023603)) (lf 1116987273641295883)))) (node (node (node (node (lf 548899) (lf 1116991671687872523) (lf 548899) (lf 548899)) (node (lf 15369347237) (lf 9150449850652492824628) (lf 15369347237) (lf 15369347237)) (node (lf 7449862223) (lf 1130514567479771162) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 15972810832) (lf 7986798647) (lf 7986798647))) (node (node (lf 1663115) (lf 963880277192015883) (lf 1663115) (lf 1663115)) (node (lf 8707709974640019669132) (lf 8486484158687564480566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103972048137830297449857048) (lf 138002265931850) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3260687)) (node (node (lf 1220629) (lf 7379508360984463310872) (lf 1220629) (lf 1220629)) (node (lf 855784546461073558) (lf 8634085138372831739968) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123710025179297) (lf 90169885884436) (lf 123710025179297) (lf 123710025179297)) (lf 3473729)) (node (node (lf 14698111123) (lf 8486313016404165951532) (lf 14698111123) (lf 14698111123)) (node (lf 56630687948871) (lf 9150611998930776129622) (lf 56630687948871) (lf 56630687948871)) (node (lf 9224444023324234498250) (lf 855780697229885476) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 1026920777309929483) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 8265105214304626065460) (lf 15503581351) (lf 15503581351)) (node (lf 981902380672499858) (lf 138001461313572) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056427) (lf 8781650096957661364312) (lf 2056427) (lf 2056427))) (node (node (lf 647185) (lf 125351037141003) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 1008916274136809530) (lf 12819226791) (lf 12819226791)) (node (lf 1117015867454455960) (lf 855775197792616456) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3195163)) (node (node (lf 30238650343447) (lf 900803493190123544) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115691372719) (lf 8412679177889687191624) (lf 106115691372719) (lf 106115691372719)) (node (lf 15772459235) (lf 855768601662275606) (lf 15772459235) (lf 15772459235)) (lf 3342667)) (node (node (lf 2214846487) (lf 9150449846254446313516) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852101) (lf 9150639026026098540640) (lf 48933703852101) (lf 48933703852101)) (node (lf 909359) (lf 972881984257458214) (lf 909359) (lf 909359)) (lf 83571944095768))) (node (node (node (lf 11074117765) (lf 119852807700491) (lf 11074117765) (lf 11074117765)) (node (lf 58827026571307) (lf 8634112153373526245428) (lf 58827026571307) (lf 58827026571307)) (node (lf 119311441748119) (lf 1130525563669954602) (lf 119311441748119) (lf 119311441748119)) (lf 17249018081)) (node (node (lf 1140957193) (lf 1026940571136852058) (lf 1140957193) (lf 1140957193)) (node (lf 864788446912544912) (lf 1117012562409111610) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 794715) (lf 882780298453483528) (lf 794715) (lf 794715)) (lf 3309863)) (node (node (lf 1253401) (lf 8265042148516679974936) (lf 1253401) (lf 1253401)) (node (lf 106115557105825) (lf 9150620998433449492552) (lf 106115557105825) (lf 106115557105825)) (node (lf 9003074083391570215076) (lf 972881983183716374) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244383)) (node (node (lf 15101075617) (lf 8043744281021662281772) (lf 15101075617) (lf 15101075617)) (node (lf 1663051) (lf 1130496974353940492) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 8781532978078582079530) (lf 974899) (lf 974899)) (lf 864785695783780396))) (node (node (node (lf 79791760533807327459983364) (lf 963875882433953856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 8265042165009354391606) (lf 1417261) (lf 1417261)) (node (lf 53332287348761) (lf 2056272) (lf 53332287348761) (lf 53332287348761)) (lf 3547567)) (node (node (lf 11879587985) (lf 1117018060974129252) (lf 11879587985) (lf 11879587985)) (node (lf 99517816152213) (lf 8633977051981774651456) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008928926708973774) (lf 87970325725196) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3473717)) (node (node (lf 119307817394327) (lf 8412697165899917639704) (lf 119307817394327) (lf 119307817394327)) (node (lf 15235326147) (lf 1035953265466703956) (lf 15235326147) (lf 15235326147)) (node (lf 991335) (lf 10737991712) (lf 991335) (lf 991335)) (lf 3482023)) (node (node (lf 8338730055520019054755) (lf 8264961099116549947444) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15906414733) (lf 1130500273559961622) (lf 15906414733) (lf 15906414733)) (node (lf 1859795) (lf 14497071192) (lf 1859795) (lf 1859795)) (lf 98965375107124)))) (node (node (node (node (lf 1204357) (lf 864791193073483830) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 8265042163909842763828) (lf 125905692565637) (lf 125905692565637)) (node (lf 6510223433) (lf 1130494776672829472) (lf 6510223433) (lf 6510223433)) (node (lf 16712130743) (lf 118760007204934) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887652990688889487364) (lf 1026930675263766600) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288719399) (lf 9150593966940080570422) (lf 3288719399) (lf 3288719399)) (node (lf 136903762043081) (lf 855760904141242376) (lf 136903762043081) (lf 136903762043081)) (lf 3178773)) (node (node (lf 10182836929063844724740) (lf 8486313005409049673752) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1107989974220062870) (lf 9150611986836148224064) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709958062240) (lf 96766955749396) (lf 123709958062240) (lf 123709958062240)) (lf 3178821)) (node (node (lf 12684894363) (lf 819749695819005996) (lf 12684894363) (lf 12684894363)) (node (lf 98531217821735768159698950) (lf 8634085152666482901082) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444022773874507946) (lf 130852890460196) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3506559))) (node (node (node (lf 4630585349) (lf 1116992772206690358) (lf 4630585349) (lf 4630585349)) (node (lf 11879637157) (lf 8265123228703135580212) (lf 11879637157) (lf 11879637157)) (node (lf 48933972254741) (lf 16845684774) (lf 48933972254741) (lf 48933972254741)) (lf 2056381)) (node (node (lf 81605370723245044590002182) (lf 128649974677515) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477615) (lf 117653516222522) (lf 4362477615) (lf 4362477615)) (node (lf 6107586635) (lf 8781415865796572561416) (lf 6107586635) (lf 6107586635)) (lf 3178785)) (node (node (lf 84023517438318590189256710) (lf 1026904284635545624) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105565935550638) (lf 8265123239698251857992) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504007363) (lf 8191075027137100775446) (lf 15504007363) (lf 15504007363)) (lf 3342673)) (node (node (lf 6375596055) (lf 8265042159511796252716) (lf 6375596055) (lf 6375596055)) (node (lf 4899512329) (lf 9150639029324633423974) (lf 4899512329) (lf 4899512329)) (node (lf 131407344877774) (lf 999890383050244134) (lf 131407344877774) (lf 131407344877774)) (lf 1026904286984699928))) (node (node (node (lf 13221798021) (lf 125351036928011) (lf 13221798021) (lf 13221798021)) (node (lf 58827831894059) (lf 100061195747382) (lf 58827831894059) (lf 58827831894059)) (node (lf 1108007568621101266) (lf 138000521019440) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3162371)) (node (node (lf 2214731785) (lf 1117012562409111563) (lf 2214731785) (lf 2214731785)) (node (lf 3959840787) (lf 1117015860944044090) (lf 3959840787) (lf 3959840787)) (node (lf 53332690034775) (lf 972852292208869384) (lf 53332690034775) (lf 53332690034775)) (lf 3260715)) (node (node (lf 18143619768329) (lf 9150485864056349065240) (lf 18143619768329) (lf 18143619768329)) (node (lf 1153027620231151776) (lf 1026938369496236116) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7449927751) (lf 855777398023864346) (lf 7449927751) (lf 7449927751)) (lf 3195235)) (node (node (lf 1335331) (lf 9150566939844758159404) (lf 1335331) (lf 1335331)) (node (lf 13893198019) (lf 137998105100300) (lf 13893198019) (lf 13893198019)) (node (lf 2023669) (lf 111062486171696) (lf 2023669) (lf 2023669)) (lf 981879282806915079))) (node (node (node (lf 13490004101) (lf 1026926274868150283) (lf 13490004101) (lf 13490004101)) (node (lf 26941055082509) (lf 9150485880549023481910) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287332425) (lf 16846274670) (lf 53332287332425) (lf 53332287332425)) (lf 3227913)) (node (node (lf 5570207763) (lf 1053968765970890854) (lf 5570207763) (lf 5570207763)) (node (lf 1098981675319459988) (lf 1008911876090396736) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 122610177982670) (lf 855774098549407756) (lf 122610177982670) (lf 122610177982670)) (lf 3408183)) (node (node (lf 119307280490633) (lf 8412724187497681911832) (lf 119307280490633) (lf 119307280490633)) (node (lf 1613893) (lf 1117019159478976596) (lf 1613893) (lf 1613893)) (node (lf 991305) (lf 122056528871456) (lf 991305) (lf 991305)) (lf 3539315)) (node (node (lf 55528894341157) (lf 9150404814656219037748) (lf 55528894341157) (lf 55528894341157)) (node (lf 129755929673868) (lf 1130514567211335702) (lf 129755929673868) (lf 129755929673868)) (node (lf 2040053) (lf 13153992772) (lf 2040053) (lf 2040053)) (lf 98965106884660))))) (node (node (node (node (node (lf 155653) (lf 981883684142137396) (lf 155653) (lf 155653)) (node (lf 11611185315) (lf 1116991671687921716) (lf 11611185315) (lf 11611185315)) (node (lf 6376005711) (lf 1130496975293464602) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 14496235590) (lf 8121147495) (lf 8121147495))) (node (node (lf 106507) (lf 1053947875249963072) (lf 106507) (lf 106507)) (node (lf 97318390292645) (lf 1035927976699134006) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526426865689) (lf 138003609010270) (lf 66526426865689) (lf 66526426865689)) (lf 3195149)) (node (node (lf 12013707411) (lf 1117021359777448042) (lf 12013707411) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 8412679173491640680512) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690018385) (lf 12751831052) (lf 53332690018385) (lf 53332690018385)) (lf 3440955)) (node (node (lf 972861642219094152) (lf 9150611964845915668504) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15369543875) (lf 8634058128869695373398) (lf 15369543875) (lf 15369543875)) (node (lf 1630363545429098538) (lf 1071961175657136160) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3449251))) (node (node (node (lf 1597575) (lf 100061195714571) (lf 1597575) (lf 1597575)) (node (lf 10846928735012479320070) (lf 981883680853753908) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5839151123) (lf 138001461280800) (lf 5839151123) (lf 5839151123)) (node (lf 2039929) (lf 972885277557702724) (lf 2039929) (lf 2039929))) (node (node (lf 11611021453) (lf 1117002668079775816) (lf 11611021453) (lf 11611021453)) (node (lf 11879702699) (lf 9150639002936354357302) (lf 11879702699) (lf 11879702699)) (node (lf 136904298930329) (lf 855768600722751496) (lf 136904298930329) (lf 136904298930329)) (lf 3211543)) (node (node (lf 10268876933) (lf 819738700702728216) (lf 10268876933) (lf 10268876933)) (node (lf 1414162721943142426) (lf 1008916274136907848) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913040483) (lf 9932767252) (lf 6913040483) (lf 6913040483)) (lf 3227975)) (node (node (lf 12684894349) (lf 94563637608492) (lf 12684894349) (lf 12684894349)) (node (lf 40136939708425) (lf 9150621008329054142554) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 107763280150566) (lf 15906676909) (lf 15906676909)) (lf 819738704393715736))) (node (node (node (lf 4630683653) (lf 109960223064122) (lf 4630683653) (lf 4630683653)) (node (lf 11812520100) (lf 8412724202890844700724) (lf 11812520100) (lf 11812520100)) (node (lf 52232775720983) (lf 1130525563401519142) (lf 52232775720983) (lf 52232775720983)) (lf 2007229)) (node (node (lf 1433739) (lf 1008923973604081750) (lf 1433739) (lf 1433739)) (node (lf 11879702701) (lf 128649974677562) (lf 11879702701) (lf 11879702701)) (node (lf 122610245066907) (lf 9127460872) (lf 122610245066907) (lf 122610245066907)) (lf 3178789)) (node (node (lf 118209782161559) (lf 864774696976515096) (lf 118209782161559) (lf 118209782161559)) (node (lf 175926222913568) (lf 8486511190180933402696) (lf 175926222913568) (lf 175926222913568)) (node (lf 1876069) (lf 107762206408726) (lf 1876069) (lf 1876069)) (lf 3359063)) (node (node (lf 10625756967207516225560) (lf 963864884029325356) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 119310502109321) (lf 1130514566271811592) (lf 119310502109321) (lf 119310502109321)) (node (lf 1076488969238724782) (lf 11409080362) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1116976279800709144))) (node (node (node (lf 319495) (lf 136347495383047) (lf 319495) (lf 319495)) (node (lf 129204227498147) (lf 864791189650931766) (lf 129204227498147) (lf 129204227498147)) (node (lf 1777753) (lf 2007230) (lf 1777753) (lf 1777753)) (lf 3252619)) (node (node (lf 5436219409) (lf 1035951068658057312) (lf 5436219409) (lf 5436219409)) (node (lf 12282388627) (lf 1117021358502264890) (lf 12282388627) (lf 12282388627)) (node (lf 6376054863) (lf 5903633720499123699724) (lf 6376054863) (lf 6376054863)) (lf 3522861)) (node (node (lf 48929945329673) (lf 1116976278525345816) (lf 48929945329673) (lf 48929945329673)) (node (lf 4765294659) (lf 1035947767908483156) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846502) (lf 118757591285786) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359083)) (node (node (lf 6644097059) (lf 9150611975841031946284) (lf 6644097059) (lf 6644097059)) (node (lf 15772377291) (lf 16442884116) (lf 15772377291) (lf 15772377291)) (node (lf 2056439) (lf 999903582692818992) (lf 2056439) (lf 2056439)) (lf 1035922481624170540)))) (node (node (node (node (lf 548875) (lf 1035926877187244043) (lf 548875) (lf 548875)) (node (lf 125906229436579) (lf 8412580087702768582708) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449731147) (lf 138001461231642) (lf 7449731147) (lf 7449731147)) (node (lf 974935) (lf 118760812511306) (lf 974935) (lf 974935))) (node (node (lf 1155211) (lf 109960223162440) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486564) (lf 9150548930943806783542) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 66526426767385) (lf 16844980294) (lf 66526426767385) (lf 66526426767385)) (lf 3162383)) (node (node (lf 14161207443) (lf 7895981166252251250712) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 8486484164185122619456) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510223393) (lf 675621312663830548) (lf 6510223393) (lf 6510223393)) (lf 3375425)) (node (node (lf 50031738740763) (lf 7379508371979579588652) (lf 50031738740763) (lf 50031738740763)) (node (lf 15369543813) (lf 9150593984532266614870) (lf 15369543813) (lf 15369543813)) (node (lf 131407546245291) (lf 91270471270436) (lf 131407546245291) (lf 131407546245291)) (lf 3219847))) (node (node (node (lf 1335443) (lf 981884783653765174) (lf 1335443) (lf 1335443)) (node (lf 12282290339) (lf 1053941275965423668) (lf 12282290339) (lf 12282290339)) (node (lf 14430134419) (lf 1130494776941264932) (lf 14430134419) (lf 14430134419)) (node (lf 140754200477940) (lf 122052099571782) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1417357) (lf 119856096297044) (lf 1417357) (lf 1417357)) (node (lf 11745452199) (lf 1116998268757737530) (lf 11745452199) (lf 11745452199)) (node (lf 1117015867454570648) (lf 720650711867850760) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3326231)) (node (node (lf 810731505810817156) (lf 8486322012608304431128) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12685058221) (lf 1117002666804412488) (lf 12685058221) (lf 12685058221)) (node (lf 7181459491) (lf 104463537324052) (lf 7181459491) (lf 7181459491)) (lf 3162443)) (node (node (lf 103364428988556) (lf 7379562415175108132908) (lf 103364428988556) (lf 103364428988556)) (node (lf 5973286983) (lf 9150612004428334268512) (lf 5973286983) (lf 5973286983)) (node (lf 909419) (lf 118758396592166) (lf 909419) (lf 909419)) (lf 900803493189844999))) (node (node (node (lf 11074084997) (lf 9328820282) (lf 11074084997) (lf 11074084997)) (node (lf 11812503688) (lf 8486529193584326639668) (lf 11812503688) (lf 11812503688)) (node (lf 103367511432038939215151126) (lf 138000118366250) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 25636552814)) (node (node (lf 1695919) (lf 1035945571099918422) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 1026938369496236090) (lf 11879686289) (lf 11879686289)) (node (lf 1126021967331868826) (lf 104462732017672) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3211559)) (node (node (lf 7896026202252887867526) (lf 900803493995544600) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115691323553) (lf 8634103157169387765832) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099008066820260036) (lf 118757322850326) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3227993)) (node (node (lf 15100813465) (lf 1035922479140995116) (lf 15100813465) (lf 15100813465)) (node (lf 118760746287240) (lf 1130491476795719692) (lf 118760746287240) (lf 118760746287240)) (node (lf 663601) (lf 104465013719082) (lf 663601) (lf 663601)) (lf 819749693805658123))) (node (node (node (lf 1368199) (lf 900825487650652224) (lf 1368199) (lf 1368199)) (node (lf 1053937981860438154) (lf 900819986669961270) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 48934106603545) (lf 16443326538) (lf 48934106603545) (lf 48934106603545)) (lf 3449251)) (node (node (lf 11879456909) (lf 1035953267681312868) (lf 11879456909) (lf 11879456909)) (node (lf 169328347856916) (lf 8265042170506912530496) (lf 169328347856916) (lf 169328347856916)) (node (lf 123710025195727) (lf 8781325796003048243212) (lf 123710025195727) (lf 123710025195727)) (lf 3375413)) (node (node (lf 84122774184073) (lf 8486466127796380549144) (lf 84122774184073) (lf 84122774184073)) (node (lf 5570650179) (lf 1035951066443415636) (lf 5570650179) (lf 5570650179)) (node (lf 1108016365720846502) (lf 765699902952259616) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3539307)) (node (node (lf 11476983971) (lf 7379517383576880857140) (lf 11476983971) (lf 11476983971)) (node (lf 15906463941) (lf 1130488178931875862) (lf 15906463941) (lf 15906463941)) (node (lf 2056419) (lf 1556550) (lf 2056419) (lf 2056419)) (lf 1116987274916986924)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116991672963498036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056197) (lf 900818887158333492) (lf 12148056197) (lf 12148056197)) (node (lf 14966972619) (lf 137999044706330) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 122060286967896) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155085) (lf 963880280748900424) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 9150566945342316298294) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709622509769) (lf 134704670638160) (lf 123709622509769) (lf 123709622509769)) (lf 3293455)) (node (node (lf 46732801122323) (lf 810731501447970840) (lf 46732801122323) (lf 46732801122323)) (node (lf 1107989974220161190) (lf 9150593972437638709312) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 141302345490593) (lf 91269397528596) (lf 141302345490593) (lf 141302345490593)) (lf 3506497)) (node (node (lf 119857170497674) (lf 8633886968994110799916) (lf 119857170497674) (lf 119857170497674)) (node (lf 98530627489893313900199942) (lf 9150621006130030886998) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023324234498218) (lf 12752027684) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3408255))) (node (node (node (lf 872488965) (lf 1035927978913873974) (lf 872488965) (lf 872488965)) (node (lf 15503646887) (lf 8412679166894570913844) (lf 15503646887) (lf 15503646887)) (node (lf 5973385299) (lf 1130496976098770982) (lf 5973385299) (lf 5973385299)) (lf 2056411)) (node (node (lf 385035) (lf 125353654517844) (lf 385035) (lf 385035)) (node (lf 16040452263) (lf 1026930672914726970) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 747672309632122888) (lf 1794139) (lf 1794139)) (lf 3244315)) (node (node (lf 47832447000599) (lf 83568521330712) (lf 47832447000599) (lf 47832447000599)) (node (lf 105565935550638) (lf 8486466154184659615816) (lf 105565935550638) (lf 105565935550638)) (node (lf 15369789635) (lf 87970996813846) (lf 15369789635) (lf 15369789635)) (lf 3178833)) (node (node (lf 6375612447) (lf 900814489111822380) (lf 6375612447) (lf 6375612447)) (node (lf 5436416069) (lf 8634112179761805312100) (lf 5436416069) (lf 5436416069)) (node (lf 7449960551) (lf 999903582021730342) (lf 7449960551) (lf 7449960551)) (lf 83568521052171))) (node (node (node (lf 13221601413) (lf 119856096297018) (lf 13221601413) (lf 13221601413)) (node (lf 32438613270563) (lf 9150620987438333214772) (lf 32438613270563) (lf 32438613270563)) (node (lf 135804653084887) (lf 16443113520) (lf 135804653084887) (lf 135804653084887)) (lf 17249018049)) (node (node (lf 2214731789) (lf 1035947767908483083) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 1026943867054456890) (lf 3691421747) (lf 3691421747)) (node (lf 745557) (lf 882780299124572168) (lf 745557) (lf 745557)) (lf 3326247)) (node (node (lf 18143619768341) (lf 8412616101106624823320) (lf 18143619768341) (lf 18143619768341)) (node (lf 141300197630113) (lf 9150639012831959007304) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099008066820014244) (lf 855771900465643546) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3277151)) (node (node (lf 123708011454617) (lf 9150548925446248644652) (lf 123708011454617) (lf 123708011454617)) (node (lf 12175256455500754599946) (lf 1130500272888872972) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 811059) (lf 1071950177185087530) (lf 811059) (lf 811059)) (lf 900814488306286599))) (node (node (node (lf 9740205138888510980100) (lf 963875882702389312) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 8412616117599299239990) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526426882121) (lf 16443441240) (lf 66526426882121) (lf 66526426882121)) (lf 3383707)) (node (node (lf 1204243) (lf 1117018059967332363) (lf 1204243) (lf 1204243)) (node (lf 1098981675319574692) (lf 9150485886046581620800) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 123160269373654) (lf 720652910891106316) (lf 123160269373654) (lf 123160269373654)) (lf 3506485)) (node (node (lf 119307280507017) (lf 8486484142194890063896) (lf 119307280507017) (lf 119307280507017)) (node (lf 14161633475) (lf 1053967664244621396) (lf 14161633475) (lf 14161633475)) (node (lf 843849) (lf 111061412429856) (lf 843849) (lf 843849)) (lf 3359091)) (node (node (lf 1351717) (lf 8412535051706494795828) (lf 1351717) (lf 1351717)) (node (lf 15839346884) (lf 16442900502) (lf 15839346884) (lf 15839346884)) (node (lf 1859763) (lf 14899724382) (lf 1859763) (lf 1859763)) (lf 864790088797028363)))) (node (node (node (node (lf 1597573) (lf 864791188308672523) (lf 1597573) (lf 1597573)) (node (lf 125906229436549) (lf 8412616116499787612212) (lf 125906229436549) (lf 125906229436549)) (node (lf 12396644407632502259728) (lf 1130496975696117792) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577781975) (lf 122058542137414) (lf 16577781975) (lf 16577781975))) (node (node (lf 1206988890464952330) (lf 1035937872303685639) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 7449485359) (lf 8486529194683838267446) (lf 7449485359) (lf 7449485359)) (node (lf 119311441666201) (lf 81372987424776) (lf 119311441666201) (lf 119311441666201)) (lf 3195157)) (node (node (lf 10182981044251920580612) (lf 8633886957998994522136) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 172627285393450) (lf 9150620994035402981440) (lf 172627285393450) (lf 172627285393450)) (node (lf 1153045214564909216) (lf 12751896596) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3195205)) (node (node (lf 10403094669) (lf 8043600165833586163756) (lf 10403094669) (lf 10403094669)) (node (lf 1646665) (lf 9150593986731289870426) (lf 1646665) (lf 1646665)) (node (lf 15906726117) (lf 93469628776486) (lf 15906726117) (lf 15906726117)) (lf 3539327))) (node (node (node (lf 1409392645) (lf 1116992771199516683) (lf 1409392645) (lf 1409392645)) (node (lf 11208532105) (lf 8412697181293080428596) (lf 11208532105) (lf 11208532105)) (node (lf 5704818709) (lf 138001461329958) (lf 5704818709) (lf 5704818709)) (lf 2105589)) (node (node (lf 1187979) (lf 136348502523988) (lf 1187979) (lf 1187979)) (node (lf 35737416605713) (lf 119852807913530) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107586587) (lf 855780695350837256) (lf 6107586587) (lf 6107586587)) (lf 3211553)) (node (node (lf 84023517546404981246148614) (lf 1035911484024504344) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819284142) (lf 8412697192288196706376) (lf 12819284142) (lf 12819284142)) (node (lf 15504007331) (lf 91269531746326) (lf 15504007331) (lf 15504007331)) (lf 3227987)) (node (node (lf 1318945) (lf 8412616112101741101100) (lf 1318945) (lf 1318945)) (node (lf 5973352521) (lf 1130496974085505032) (lf 5973352521) (lf 5973352521)) (node (lf 131407344877742) (lf 8781623047872106397734) (lf 131407344877742) (lf 131407344877742)) (lf 1026904284635267083))) (node (node (node (lf 7231862348606289805445) (lf 126450682773515) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884478223274941366282) (lf 1008906378532044854) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 999917878962176150) (lf 1130514568956166192) (lf 999917878962176150) (lf 999917878962176150)) (lf 3187075)) (node (node (lf 3288473609) (lf 1026943867054456839) (lf 3288473609) (lf 3288473609)) (node (lf 12282405043) (lf 1035953265466703930) (lf 12282405043) (lf 12282405043)) (node (lf 6510338139) (lf 999873890375745544) (lf 6510338139) (lf 6510338139)) (lf 3375405)) (node (node (lf 48930482233367) (lf 963853888913047576) (lf 48930482233367) (lf 48930482233367)) (node (lf 9445602264933595480224) (lf 1035945568885194836) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7449927719) (lf 855780696558796826) (lf 7449927719) (lf 7449927719)) (lf 3342691)) (node (node (lf 2617548835) (lf 8412724198492798189612) (lf 2617548835) (lf 2617548835)) (node (lf 14698537163) (lf 1130514566540247052) (lf 14698537163) (lf 14698537163)) (node (lf 2056437) (lf 118759067680816) (lf 2056437) (lf 2056437)) (lf 981879286095626284))) (node (node (node (lf 13490069641) (lf 1026926277485690944) (lf 13490069641) (lf 13490069641)) (node (lf 1351106279510458404) (lf 963870381587464246) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 66526963769429) (lf 138001864179780) (lf 66526963769429) (lf 66526963769429)) (lf 3260681)) (node (node (lf 1812127763) (lf 1117019160485757030) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 1026926274868314176) (lf 1499191) (lf 1499191)) (node (lf 1843297) (lf 91268860657676) (lf 1843297) (lf 1843297)) (lf 3424567)) (node (node (lf 119307817394313) (lf 8486511163792654336024) (lf 119307817394313) (lf 119307817394313)) (node (lf 11953868501719538221060) (lf 1117021358502264916) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1925227) (lf 130852622024736) (lf 1925227) (lf 1925227)) (lf 3252619)) (node (node (lf 55528894275589) (lf 900818886352912436) (lf 55528894275589) (lf 55528894275589)) (node (lf 15839297676) (lf 137998776270870) (lf 15839297676) (lf 15839297676)) (node (lf 2007269) (lf 118760409858116) (lf 2007269) (lf 2007269)) (lf 98961684070411))))) (node (node (node (node (node (lf 286725) (lf 1008905281637974068) (lf 286725) (lf 286725)) (node (lf 12148056227) (lf 7379562419573154644020) (lf 12148056227) (lf 12148056227)) (node (lf 7449747535) (lf 1130500273828397082) (lf 7449747535) (lf 7449747535)) (node (lf 8121147479) (lf 14898937926) (lf 8121147479) (lf 8121147479))) (node (node (lf 221195) (lf 1116998269764829248) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 1116992771199762486) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769417) (lf 134706147868782) (lf 66526963769417) (lf 66526963769417)) (lf 3244301)) (node (node (lf 14161191059) (lf 774702702684110872) (lf 14161191059) (lf 14161191059)) (node (lf 1396180759362191382) (lf 9150548936441364922432) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 53332690018337) (lf 118756651761676) (lf 53332690018337) (lf 53332690018337)) (lf 3473723)) (node (node (lf 972865490711134344) (lf 8634112137980363456536) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 15369576645) (lf 9150566962934502342742) (lf 15369576645) (lf 15369576645)) (node (lf 1630363545428901930) (lf 87966299504672) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3506553))) (node (node (node (lf 1204363) (lf 100064886947894) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 1008905279020630068) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 102157552558725185994768402) (lf 1130514567882424352) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147481) (lf 972885277557784644) (lf 8121147481) (lf 8121147481))) (node (node (lf 11610988677) (lf 117656804573268) (lf 11610988677) (lf 11610988677)) (node (lf 11879702695) (lf 105558753935418) (lf 11879702695) (lf 11879702695)) (node (lf 136903761928345) (lf 6125039683181291503624) (lf 136903761928345) (lf 136903761928345)) (lf 3227927)) (node (node (lf 12147957909) (lf 7896026202248525037592) (lf 12147957909) (lf 12147957909)) (node (lf 12953559221) (lf 1026930672914825288) (lf 12953559221) (lf 12953559221)) (node (lf 7181475939) (lf 118757188632596) (lf 7181475939) (lf 7181475939)) (lf 3260743)) (node (node (lf 87971266199692) (lf 1008900880973905964) (lf 87971266199692) (lf 87971266199692)) (node (lf 48933703852103) (lf 9150639022727563657306) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941677) (lf 11140644902) (lf 1941677) (lf 1941677)) (lf 83571943882776))) (node (node (node (lf 4630814725) (lf 109955995090955) (lf 4630814725) (lf 4630814725)) (node (lf 96768164659336) (lf 8486511179185817124916) (lf 96768164659336) (lf 96768164659336)) (node (lf 48934106488855) (lf 1130500274902138922) (lf 48934106488855) (lf 48934106488855)) (lf 1941693)) (node (node (lf 1695883) (lf 1026938371845161046) (lf 1695883) (lf 1695883)) (node (lf 106114751783085) (lf 136347495596090) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610245001371) (lf 118756383326216) (lf 122610245001371) (lf 122610245001371)) (lf 3195173)) (node (node (lf 118209782145171) (lf 7896071238244798824472) (lf 118209782145171) (lf 118209782145171)) (node (lf 175926222913568) (lf 8634085142770878251080) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778560549) (lf 10066903062) (lf 6778560549) (lf 6778560549)) (lf 3408215)) (node (node (lf 87046201075363972919787536) (lf 981879282807242796) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14497161412) (lf 1130522262853320712) (lf 14497161412) (lf 14497161412)) (node (lf 909393) (lf 111062083518506) (lf 909393) (lf 909393)) (lf 810742494416699403))) (node (node (node (lf 581639) (lf 136348502523962) (lf 581639) (lf 581639)) (node (lf 129204361715875) (lf 8265006136212335362102) (lf 129204361715875) (lf 129204361715875)) (node (lf 53332287348821) (lf 2056382) (lf 53332287348821) (lf 53332287348821)) (lf 3260675)) (node (node (lf 82209907429036952849055752) (lf 1035951066443415563) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 819754100241744018) (lf 900825484228100160) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6376054815) (lf 82472767504396) (lf 6376054815) (lf 6376054815)) (lf 3178801)) (node (node (lf 48930482233353) (lf 8043744270026546003992) (lf 48930482233353) (lf 48930482233353)) (node (lf 5033730115) (lf 1053962166686400596) (lf 5033730115) (lf 5033730115)) (node (lf 130857387704486) (lf 1071961175254482970) (lf 130857387704486) (lf 130857387704486)) (lf 3391851)) (node (node (lf 11476967587) (lf 8634112148975479734316) (lf 11476967587) (lf 11476967587)) (node (lf 129206509461699) (lf 16845537300) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023651) (lf 8191327243009885143088) (lf 2023651) (lf 2023651)) (lf 1053936880133685292)))) (node (node (node (node (lf 286739) (lf 1053941278180196404) (lf 286739) (lf 286739)) (node (lf 12148121765) (lf 8486367063997741006900) (lf 12148121765) (lf 12148121765)) (node (lf 6375989319) (lf 1130511268944838682) (lf 6375989319) (lf 6375989319)) (node (lf 974903) (lf 130855440597066) (lf 974903) (lf 974903))) (node (node (lf 1269899) (lf 963880277192015879) (lf 1269899) (lf 1269899)) (node (lf 8707655931444491223180) (lf 8265123229802647207990) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 103972048137830297584173128) (lf 138003608223814) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3211535)) (node (node (lf 14161240211) (lf 8043555118842196099096) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322663) (lf 9150566950839874437184) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332287299617) (lf 84672327663636) (lf 53332287299617) (lf 53332287299617)) (lf 3408193)) (node (node (lf 50031738707987) (lf 810742496564248620) (lf 50031738707987) (lf 50031738707987)) (node (lf 1026930679425286276) (lf 8486529212276024311894) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407411962027) (lf 855777398694952996) (lf 131407411962027) (lf 131407411962027)) (lf 3416479))) (node (node (node (lf 1597587) (lf 1008906381149601846) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 1116991671688134708) (lf 15503515811) (lf 15503515811)) (node (lf 14698569923) (lf 1130500274499485732) (lf 14698569923) (lf 14698569923)) (node (lf 136905708437720) (lf 999917870841004102) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 253969) (lf 123154362794068) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 109956800512058) (lf 12819226795) (lf 12819226795)) (node (lf 1117012018962432152) (lf 8191075019440519381000) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3490073)) (node (node (lf 1237015) (lf 9150404799263056248856) (lf 1237015) (lf 1237015)) (node (lf 1548469) (lf 8043744296414825070664) (lf 1548469) (lf 1548469)) (node (lf 106993846205060452603936802) (lf 8191327227616722354196) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3195211)) (node (node (lf 103364831641740) (lf 864785692092792876) (lf 103364831641740) (lf 103364831641740)) (node (lf 48933166964745) (lf 8634112177562782056544) (lf 48933166964745) (lf 48933166964745)) (node (lf 909415) (lf 122056931524646) (lf 909415) (lf 909415)) (lf 900803497418096664))) (node (node (node (lf 13221568645) (lf 117656804573242) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 8634103146174271488052) (lf 1400875) (lf 1400875)) (node (lf 103367511405016791359471638) (lf 1130514568553513002) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 25636552798)) (node (node (lf 927837190414745734) (lf 1117010364392734806) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 106114751766673) (lf 1008926169741606970) (lf 106114751766673) (lf 106114751766673)) (node (lf 1126021967331803290) (lf 909831587460890632) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3227943)) (node (node (lf 963870386017198214) (lf 7896107267041817853976) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 141300197744817) (lf 9150611991234194735176) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099008066820260004) (lf 122055857782806) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3277145)) (node (node (lf 12953329809) (lf 1053936877918912556) (lf 12953329809) (lf 12953329809)) (node (lf 14497161352) (lf 1130493675819008012) (lf 14497161352) (lf 14497161352)) (node (lf 202317522141232) (lf 909831589742592042) (lf 202317522141232) (lf 202317522141232)) (lf 94561892663307))) (node (node (node (lf 1122313) (lf 105562176651328) (lf 1122313) (lf 1122313)) (node (lf 1053936882281627786) (lf 7896107283534492270646) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 53332287348809) (lf 16845979722) (lf 53332287348809) (lf 53332287348809)) (lf 3482023)) (node (node (lf 10805715081) (lf 1035953265466703883) (lf 10805715081) (lf 10805715081)) (node (lf 1387137825643986964) (lf 8412616123096857378880) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123710025162959) (lf 5903651734897633214476) (lf 123710025162959) (lf 123710025162959)) (lf 3391797)) (node (node (lf 119307280507029) (lf 9150548914451132366872) (lf 119307280507029) (lf 119307280507029)) (node (lf 13624713411) (lf 1053965465221333076) (lf 13624713411) (lf 13624713411)) (node (lf 843877) (lf 12751994912) (lf 843877) (lf 843877)) (lf 3285391)) (node (node (lf 12013887651) (lf 819754093865517108) (lf 12013887651) (lf 12013887651)) (node (lf 13624713357) (lf 1130491477466808342) (lf 13624713357) (lf 13624713357)) (node (lf 2056403) (lf 13557547082) (lf 2056403) (lf 2056403)) (lf 819754091852234763)))) (node (node (node (node (lf 1106053) (lf 100059450884107) (lf 1106053) (lf 1106053)) (node (lf 15369412773) (lf 7896107282434980642868) (lf 15369412773) (lf 15369412773)) (node (lf 16040714443) (lf 1130525562596212762) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 130856380121176) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887652990688889487364) (lf 981894678989979720) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1433647) (lf 8412724203990356328502) (lf 1433647) (lf 1433647)) (node (lf 136904298930391) (lf 138003608223824) (lf 136904298930391) (lf 136904298930391)) (lf 3326223)) (node (node (lf 46732801155093) (lf 8264952076524132401176) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974220161174) (lf 8486529200181396406336) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 141302345441441) (lf 855775198597922836) (lf 141302345441441) (lf 141302345441441)) (lf 3522881)) (node (node (lf 10805797013) (lf 9150395803058917769260) (lf 10805797013) (lf 10805797013)) (node (lf 98531217785703672605851654) (lf 8412724223781565628506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023324234301610) (lf 11006509092) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441023))) (node (node (node (lf 1409359877) (lf 1035927979182309430) (lf 1409359877) (lf 1409359877)) (node (lf 127005875298467) (lf 8634040095779488186420) (lf 127005875298467) (lf 127005875298467)) (node (lf 5704933397) (lf 1130500274633703462) (lf 5704933397) (lf 5704933397)) (lf 2105595)) (node (node (lf 253959) (lf 126452897726548) (lf 253959) (lf 253959)) (node (lf 16040583343) (lf 1035937872303685690) (lf 16040583343) (lf 16040583343)) (node (lf 6376087635) (lf 93467615510536) (lf 6376087635) (lf 6376087635)) (lf 3277083)) (node (node (lf 47832447049751) (lf 963853888912834584) (lf 47832447049751) (lf 47832447049751)) (node (lf 12886466742) (lf 8634040106774604464200) (lf 12886466742) (lf 12886466742)) (node (lf 15369789603) (lf 855771900197208086) (lf 15369789603) (lf 15369789603)) (lf 3211601)) (node (node (lf 2080595991) (lf 7896107278036934131756) (lf 2080595991) (lf 2080595991)) (node (lf 44535120437257) (lf 9150621013826612281444) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411994831) (lf 909818389160575014) (lf 131407411994831) (lf 131407411994831)) (lf 963853892201398296))) (node (node (node (lf 11074183301) (lf 123154362794042) (lf 11074183301) (lf 11074183301)) (node (lf 58826892337187) (lf 9150639001836842729524) (lf 58826892337187) (lf 58826892337187)) (node (lf 122610110881943) (lf 16845766704) (lf 122610110881943) (lf 122610110881943)) (lf 17248821441)) (node (node (lf 3288473613) (lf 1053962168901124186) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 1035951066443415610) (lf 3959857203) (lf 3959857203)) (node (lf 794709) (lf 7969876220142187741192) (lf 794709) (lf 794709)) (lf 3162411)) (node (node (lf 13745439023113) (lf 8486403077401597247512) (lf 13745439023113) (lf 13745439023113)) (node (lf 869299194305052832) (lf 981902372551442516) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892455) (lf 7453205266386399789082) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 123708011454609) (lf 8265123224305089069100) (lf 123708011454609) (lf 123708011454609)) (node (lf 12175328513094792527882) (lf 16442818572) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 679987) (lf 8781559999676346351658) (lf 679987) (lf 679987)) (lf 900814492534374444))) (node (node (node (lf 9740205143287027277830) (lf 981890281211904064) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26941055131661) (lf 8486403093894271664182) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106505241) (lf 16443490398) (lf 48934106505241) (lf 48934106505241)) (lf 3178761)) (node (node (lf 1543675923) (lf 1117018061242564708) (lf 1543675923) (lf 1543675923)) (node (lf 1098981675319574676) (lf 963875879145603136) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 123160269373646) (lf 720652911562194956) (lf 123160269373646) (lf 123160269373646)) (lf 3522869)) (node (node (lf 88520954912905) (lf 8634058094784834912280) (lf 88520954912905) (lf 88520954912905)) (node (lf 15235375299) (lf 1117018059967332436) (lf 15235375299) (lf 15235375299)) (node (lf 991333) (lf 10738073632) (lf 991333) (lf 991333)) (lf 3391859)) (node (node (lf 55528894275619) (lf 8486322028001467220020) (lf 55528894275619) (lf 55528894275619)) (node (lf 13557596300) (lf 16845553686) (lf 13557596300) (lf 13557596300)) (node (lf 1728691) (lf 15973466222) (lf 1728691) (lf 1728691)) (lf 900818890580885556)))) (node (node (node (node (lf 1138823) (lf 900819990092513334) (lf 1138823) (lf 1138823)) (node (lf 8412526040113556504708) (lf 8486403092794760036404) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728595) (lf 1130500274231050272) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 118760007204944) (lf 16577781943) (lf 16577781943))) (node (node (lf 1206988890263601156) (lf 1035937874518523976) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3154468903) (lf 8634103147273783115830) (lf 3154468903) (lf 3154468903)) (node (lf 136903762043033) (lf 82472499068936) (lf 136903762043033) (lf 136903762043033)) (lf 3227925)) (node (node (lf 10268876947) (lf 9150395792063801491480) (lf 10268876947) (lf 10268876947)) (node (lf 172627285393434) (lf 9150639008433912496192) (lf 172627285393434) (lf 172627285393434)) (node (lf 140752589668512) (lf 107762072190996) (lf 140752589668512) (lf 140752589668512)) (lf 3227973)) (node (node (lf 12684845197) (lf 8264961094718503436332) (lf 12684845197) (lf 12684845197)) (node (lf 44535120453701) (lf 8486529214475047567450) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941739) (lf 8781415882289246978086) (lf 1941739) (lf 1941739)) (lf 83571943604235))) (node (node (node (lf 2483134469) (lf 1116992772475125814) (lf 2483134469) (lf 2483134469)) (node (lf 11879637129) (lf 8486484157588052852788) (lf 11879637129) (lf 11879637129)) (node (lf 12544182333624451366932) (lf 137999849930790) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 2105581)) (node (node (lf 1187975) (lf 136347495596043) (lf 1187975) (lf 1187975)) (node (lf 4362477613) (lf 123151745450042) (lf 4362477613) (lf 4362477613)) (node (lf 6107521051) (lf 12751798280) (lf 6107521051) (lf 6107521051)) (lf 3244321)) (node (node (lf 84023517546408279781031942) (lf 1053925882802421784) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581121) (lf 8486484168583169130568) (lf 1581121) (lf 1581121)) (node (lf 15772442819) (lf 93468555034646) (lf 15772442819) (lf 15772442819)) (lf 3375445)) (node (node (lf 53330676293657) (lf 8486403088396713525292) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933703852041) (lf 16442785800) (lf 48933703852041) (lf 48933703852041)) (node (lf 1076488969238724782) (lf 855780697632538666) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1035911486239457304))) (node (node (node (lf 1105927) (lf 126453166161978) (lf 1105927) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 1026920777309962294) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1108004270019068054) (lf 138000521101360) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3195139)) (node (node (lf 5435957257) (lf 1026943869403299936) (lf 5435957257) (lf 5435957257)) (node (lf 12148170915) (lf 1117018059967332410) (lf 12148170915) (lf 12148170915)) (node (lf 6510338135) (lf 1071931485487415304) (lf 6510338135) (lf 6510338135)) (lf 3391789)) (node (node (lf 48929945346057) (lf 1008889885857841176) (lf 48929945346057) (lf 48929945346057)) (node (lf 1153027620231053472) (lf 1117010363385823316) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 6912794663) (lf 12751945754) (lf 6912794663) (lf 6912794663)) (lf 3391845)) (node (node (lf 2885984291) (lf 8486511174787770613804) (lf 2885984291) (lf 2885984291)) (node (lf 15772278987) (lf 1130485979774369812) (lf 15772278987) (lf 15772278987)) (node (lf 2007267) (lf 130853695766576) (lf 2007267) (lf 2007267)) (lf 1008900883859898412))) (node (node (node (lf 13490135177) (lf 1035933476472012864) (lf 13490135177) (lf 13490135177)) (node (lf 1351106279510458380) (lf 981884780365381686) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 53332287332377) (lf 16845881414) (lf 53332287332377) (lf 53332287332377)) (lf 3293449)) (node (node (lf 5570224147) (lf 1117019159478976523) (lf 5570224147) (lf 5570224147)) (node (lf 1396146124410372118) (lf 1035933474257272896) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 6510338137) (lf 855777397084340236) (lf 6510338137) (lf 6510338137)) (lf 3522871)) (node (node (lf 720660063086346376) (lf 9150593950447406153752) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11953940559313576148996) (lf 8265123247394833252438) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61030076801067) (lf 104464342630432) (lf 61030076801067) (lf 61030076801067)) (lf 3375481)) (node (node (lf 10773132750418740527108) (lf 98961684119604) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1695823) (lf 1130525562327777302) (lf 1695823) (lf 1695823)) (node (lf 2007221) (lf 130855037943876) (lf 2007221) (lf 2007221)) (lf 963869285364187188))))))
set_option maxRecDepth 524288 in
private def p27096 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23c319869a8d3b3d6419e469b84de0b6e0168eac82370c7c19082db05b20b5c128869d1eb630345e18ebb17f23d7c5ec819d03322fa461281551d762fe40cc8c25036606745f4806302721a8c354878b0ede1a6c368811b1d7a010c61e823d18653d7e13c82771866090462c469d8c6a3d6c606808f1d762fe47af8c25032a06640818bd917d2034c0ab869c9ebf3aec5fc80db02b61a767ae806100e219dc33c878b0f1a1b2c34e8ebd187a046c5ec827904ee30cc11d8c588237067408d8be89ebb00d401b8bd9033a2fa27adcc0b1eaf3d6477f8f5706713d6615b82a91e293d5e75d8f4b0c7617742f885e50c66315c164833d05ee0c6411a85bd14a63c4e2d78c7a9dff3aec2f885e50c660ae478a82b7067a3c4c18c4c4d85b20c7a5e5c15b02ae2f840cc8bca8f231e4c3c88ea6987f30142c08c128dcf03f4373473185723c5415b833d1d963d3415c8f15056e17c42f282fd06320ce419f8ebb1dfe3d4461f8c4d016603946288f55082e10646218c15192e324c6468ebd06d2130436987570e620f527aac5ed0bca18cc7a9c5690b893d4614c829b1869313661f82c30dd61df43678c4d1d7a30ea626cc3f186a31342af82289e9f106427b4f4d85723c5415b8633067a3c4e11a85bc9df3018c6298c4d1e2606ec77c4f4b82063ab27a4cc2703662fea36bc2d70dad3cfe79f8bed03622fba7a3cc1d036206cc6028ebb17e11b6612e80bb1dca1b62332c091055e18cc136827104e6076c3324f459e0e3af27a1c77d0d9d3d0635f867b8efa19ea79ec0651e793bc60ad81c08dcf018c05d8f09027d1b5e1758e85063d19863c987008cbb0784032825d0dae1b6432e86610dce1b3477882c29e7f06cc0db8c0082ef012c0bb4f3d806e01c279dc5f10bca0c6419e4f39988215846454f378f1a1a1279ac2fd1d793cce044806503c23c7412e86cd1e631e3436c4f079e0e1b3a797c1d306c13cb60328f1c9e5718cc2d68ae09e4f01ac31d8f27010205c4794c16d03513c9e31d8f018092012c0d6466b8e5602ec33586968cd31b2c369865d0cd219dc3948f009e4b1a4405d4f019e0201d2791c77d0e493c8636987570e5130fe0328067187d3c7e20a84fa9e3b07841134f1b86d211241cd4f19805a09c278bc0650c66089475e81db188e0abc1384c1f8332307a75dc08f1d753c5663d85c918ad3c4e07a80fd1d5a3012788c071000a04e2787c58118dd1ba604b82c30d0a1e343744f0d8efa1a9a785c44917ed3c263538f078efa1a42782cf03182e06ec5f64f03836e06e45ff4f0180120e5a77fc0870112301277ec78b0d45136e03184da9df701c405d8eb79d6e19da77cc449027d3bde3b786b69d6718ec31b80eb1d653bd617e833f1cd53bce22d814a8ccb0a6c03280bb1d721a4419f8665066e1b3c17e82249de33af419f82fd066d39ae1618e6b04493bbe3c586ca8d671e343594eed8c7618e43198eeb85220a5404882af1dd3079c1384ee78f161c82772c78d0d1d3b8e154834d06713b8635d81c29dbf1b2c3c586ba9dbb0ce4067833f07fe070405d8eb70d753b6e19e82a906c13ad62f885e500d601b418c8eb49db3197433b807089b703f405d868d0d1e1a4432e86610cca1aec35986a70386064426d813a9daf04040a44ed58d521dbc3684ed3827201c4768c6a30f1619da767c6bd1d9b1e3434e4ecb8c663b060488ec09ccb024c7324ec98cd21b4a763c1d30a3d3b163ca87678f1e1d9a761c0e303811a5636980bb0cd21a5275dc6351d753b06157826c9d7f023c75d40b7817202dc75ec1e104493aee08481949d730b0c05d86e71d6f1e2c3464eb581920cf23b8c0c1067919be33787709d670d8419c49b9937213544da4eb18bda179411a85649d5f085c7374ead8c6a3a3604781948dff0adc19c46738ce61bfa742ce8d0e01277674289dc8ce319c43c34eab9d2a19d633a87909d53051418c4ea78c06193a741ce830e013a9616b8ea38c520bb4750c7810ddf1e3c3774e9b8bfe3a6a74fc711068119d633a877f0c513a7619786489d370b7417b4e998c0618a274bc6750e193a56307864e9d2706fc1a14e9186860c0c37cc70d0de31e4c37c466d8de20d0c33687109d1f1e44746c7930dd93a2e16a82ec9d1301fc1e74e87826a0c0a742c4d713951de63bc85d88d5f19c43574e838f261dfa740c5fb0c5539fe33686fd06051d163c987449cfb1e143784e7b805a00bc2a14e79814607440d54e778bda177c7234e75855e09a2739c59f07ca0fd2738c60f060139be2ff832705e939b67368ce10752336a318c6530c6139b61de83ad19b139ae365878b0dcd39a6194864882ef01a407781770101000600480050002100c1d38447072a04ec3938e678ede1aa20f5c0c7019600ca0f4c1e903d617e2732c41507d539561d38e549cc710640674433820e10ca730c6550c61397e30b862e9cbb03bc034817d078a020272dc4a10c6139662fd86309caf03cc1694e558806002400084430a0a394e1ca8e51883a1c84727c78b0e69118615585c288bb11842f4845c9c9b087410680329c970cc43244e498bde1784723c32b0c9139160f682688ebf1e3c3af4e438c9a39063bf8e3f8f261e4271ec60708f218a271dc6090c5138e63148e218ba60baa70ec2d9063936d67108e1d0ac236d271bc1ed055a08e271ac2bf04f9) (q (ReplayFast.packedGroup 6 0x1e3439783d48137026c614c0db01ba037c6418c2918bd026e04d8c6a97a318d427b84fb0be2179431b82a91dc60cf4290845706312f3605d8f090275063e15b85c0831b02341fc409b8136063c5e6818f1e2a063404d8f55056e320a0c6c18f013606345e6cf150cd70ad4570418d8756100c0c786351f5e026c27b84fd09f61104043806106c631ec143866b031a2f3405d466b8bca17b42b6866a86c70eac201806115c20a5c15b82b1189630f40f08bd1072a0d8c1b48c5119012f4631987290eae1b4c11385570b75063e0c78c728dcf062c0d88f3f184a08ae186833c831f063c15386351f5e026c7bc8eb709f61104043840315c231ec1158c81189e3b8c19e82a1184e0bf418681b10dce2fea115c06101363ebc31a84fb088213dc27e83ab080608aa570c6330b81063e04d8faf010e01847a98c7b0822063c5e88ae10e4a1df434880bb0362393c6148c249c9f3b8c6414ae1882218d427d844100c22b841b1836918a23ce478e839898a318d43198c4381260faa5e8c2a318852b86208863509f61104030839b0ac2310a0c7c09b1ea631ec20886351f5e13dc27e808700c20eac5708bcd031e15845e88c3d05423b8c05d81b11835063e030809b1f5e18d427b84fd1ea631ec1d58bcd082217942f6856d010e063c7954bd18c6a18cc79c856101260fac61a80311ed12f362088e4e95c30eac04d8f5318f6104431a8faf09ee13f427d844100c208ae1b48e52831f063405d82a31875026e6358c731f5e106478a8faf082a31bc0c78faf083231ec04d86330b0208ac2d78ae0845717b42f28562831f08ac7d78415019a063c25f8c81067a0ce477182fd061a0cfc6138f6317f508ae7d7809b082a08ac6378faf083217942f6856d18f618cc2c08ae10ac230ea115cfaf083231ec04d82a1082a0ffc066808700c2063405d86910efa1c943678c3b03c215847d2822b1f56320204dcfaf0832026c78a466b9e5615842e58c36850f0a741518c3681373e4c7d7841918f610541ff808700c217b42f2856d17a23eb47d8809b050e312c61a8ee3054631447a3866a81372f6404d8ee303622f327d8c639012a0fe27d6cf391e552f467d783ff010e06347d6868301360a1c624409b9f5e106463d83ff17a6026c5e84fad9f5e106463d841507fe313c620809b8546026a341c03506d2026434386850efa1e3439287370d053ea603682a7019d2f6e319840717b632427c2c3b708393de604986350c660fac1b780250c720a9c7d480ce9e3b0eac6494bdb856a17025e7c55f1e391a0e030863507560e547c2841c813702440438061017618cc1528f79050e09b4138827303b62f3c346878b0d06021c04d8bda979f021c03080bb0d1a1e2c3418bcf00723eb404b8bd09f5b01847d64bcf8d1a1e2c341808701362f3a628c5611f4a31427a9c5ed0bca18cc1558f529f5f12e463c4fad8ac21a52143c2a5050d30a67718c289f570bf419e4fa981da0ff204dc03501353e9e0308ebc9f4b1004030836907560e5a7d1cebd0cd23e862ab85bc9f3f03740698bd49f3b024431982b104e200c431a841707d53e6605d80391f313e4e75b8c488d2f1a5c05d4c8998960a846444c7d87d63e4c1b78c7c9f3702ec7ccc68d0f1619dc03a4f9782ae04ea7cac44917f530fe08d8c3f18310f662c083d89f271a343c5867700c200ec1d280749f2319ec39c4f6382b63d8a7c7c68d01753e367698c4a8d2b1a5411347778f1e1ddc2ec4f1180c23c427c5c67b0dd53e2606d8f8780c201da7c2c44109fa13d2788c03900e108960ad80db0536089277dc5570b893b660308efa9da70a6462c46ab8a121124565467f80c23b62112c0610cfe1d5c3698225001e001c769467f80c219fc3558f109e0f3c1c1144ed99db21a327c1c2a906793ba678686b49dcb005405d8ee50cbd30be3198c2f188e02447744f7983ce3de27c0c06b08ae052a38fc77d0e3d3dfe0f382908e571c2c3954287811a18cc143826c9efb1a3c05d4e4f883a393c3464eb781223ada7bdceed068d3de63198091050a09ba7bbcf4103813dd62f685e50ad13dc603080d31ee13dce0ab8be69ee3025c0398f6f8cf61a1a7b6c0fd02713dae15483389ed30a941384eb78c663ada7b3cebb1e9605fa7b2c7950e071e3c3814f6380c2036c0d981c102723d8678686be97bf1dbc36d4bcb8c763ab408181af012a3aec5e58bdf02c22fba7afc73b0e161a2a7adcee3180d3d360e581a89e2707542904eed8f061c4275bc1ed055a09c2759c0bb1d6e01ca338c6710e851e0e3c2878298af303475d8bf893cf2fdc3cdcebb18151d2e3a587590f351d063c787408e630554176465d85ae0bb208dcc671eb20ce44f3811b18ae301c7a68c03053601943988eed011a3c547ac8633067e3ad4759833d019e0bf420b8c13182a022c072865d0586301437582710efa076c367822493cf046c2f885e50c66319c7ac8c0b1d761a7419c8319059608d42de8f1313cd3d5e7ac83389d2f0d04380ce970e01046e2f885e50c66046c6338f5918163aec34e8319046a2b842de8f129d433a841754c579dfe315a08dc5f10bca18cc08d87010f261bb46338f5918163aec34e8319046a3d5c2de8f149eaf1a7411a8f590bba17b431c86330476153c2de8c7b1eae1aa40fd85af17692f0e30684df0c9d1aa616b82ea8d37) (ReplayFast.packedGroup 6 0x22c03b8c57181a18d4047819502062fa40ab82870d1e3d7479e86790f1a1a1434681b3184a066404c8bd88d1b0a1c62c807718ae303431a808f032a040c5f481570d1e3cf433b878b0d461a3414d808b01ea018405d813b07fe102c22084fb19090f6603086910efa1a9c2e58bfd07b2325a390c4170cd51b2e03b8061082e3e74628802f06de3ab46078c071822300c602803b074a037403a86770f161b2c5e746e78a26117a347c0db01ba307c7cf428780ee046c03086350c660a1c6068c5718f6023c0ca8f5d005e040c5f481570d1e0224150858119020fac63f83ff082a30a46418c85075606ec759468f81360a9462544078c7618d4203468380ee30fa1b1cbf11ec63072143c0770c7618d41558c29181a320c04781950042040c1b1807718ae303431a808f032a040c5f481571eba01841ff8417083232046428c7f06d20a1a203c08f032a0084081836386c6033a1ecc4491f2e2faa1b1c0ed01e606ba143c3ab089201cc1ca81c79dce19da04dc0770c6a18cc6068c4b011e026a09fc0770c6a18cc6098c4f01373c640ca4077985231cc03b83ff08062f6c2018407192218cc1ff8f750b7501de63581c71e2a026c319818f013619ac31a807718de13ec220836280ef026c1d581c7010e0184319813f1da602ec34686910f161df433b87250d9e30f47298ebd00ea01dc2ab82fd0012054c2e283950192110409a814f17f104fe09f8287053630f2143c09b010e018431980bb18963e741588efb17a104fe0e38c588137071c78a8287019a106404d8c6f04563c0a04dc41708320a1c75b80cd0756071c04d80610c6a179431985ef07b20cf417e830d08c61a0c09f82990d1e2e1412d8ac8827f0eac043806101761a443be87250d4e04fc63c87211f291a3e631844917e51a0e6298c4f17e20da477c84490d5a1cac1ca43d9882e03340e3808700c218cc1ec82871d6e312a143c3ab038e1a0c1438c7b0b9631640308c370dce15843344287850e31ea341c0cd0756071c030863308321a0c05c81b918de31146318339067a0cfc17e868f1f46314a347c0cd018e18cc138826d03b609cc7354683883203340e3808700c21a0c19e82fd0d1e3114631829b01763d14397468f838e1a3c1278ae11ea20a7c61b4ae18d1e0334341833d05fa105c043806101761a443be86cf0e423e9c6204721810e018405d86910efa1c943198b7e8d1f03343418417018e0eac0e3808700c218cc3478271005a076c0f3872f15c20a6c6208c2d007201d433b878b0e422dfe7d08fa495c3033406581c7010e018462e8c2f06d200e403a86770f161c8432d8395002a1104224844301f22fcc6308be302de052a397c633019a031c1d58339067e1a3c136827300c202ec348877d0d9e3ae4373c0cd067a0bf40638f17186d1a3e3198c47186a0a6c7d08e528d07033406383ab038e021c03086330d06312c13881e7187a3164619829b1f311a0e20b80cd038e021c030863307b33b4c05d8fa117a1071e5d181c707b232341ec83ff08123de464943d987fe100c2008f791915071e6398ba3054e01b404381c707b21b9c77180f318de033c046809318fe2f643418c8087b30f645d182a7067a0c3417e8ee3038e3adc3198b7f1ea90f6663f81c717463adc04d808700c218d43198ae1191202ec347878d0e5e312c63d83d91902024c63e4ae1838e2e8c1538ae097f7023404983f897ef0e041e541c7838e31aa5bfc08700c2312415080bb0d221df43538bf71eda056c61141c798ce2e8c153833d061a0bf419c833f1dc61b9c75b809b010e018431a83ab193231ec5bf8c79082a306c15080bb0d1a1a3c348878b0f1a1df435d872f0e4a1a9c09f844109ea13f41ec8c2717f6056c0e343d986d20f6209fc39500220da409f8bfa96ff0eac04d808700c217942f784d916fe118c15080bb0d221df43928f0b0c6a18cc6474c99883231e42f78c6717460a9c19e830d0bca10642318ee30c6e147c3738eb70136021c03086350c662dfc64c80bb1e0e096c5cd84df17093c1e31a8acf09be2b2264cc41718ce2e8c153833d061a3b8c37380610d221df43538c99184e2fec0ad80fd089204ea64cc68f0f1a1cbc04d808719312dfe2f785e508c618dc28f8635183a2fc4284844916fd32661b483d4991f2e142da839898df06e46424c1b9f262e8a5e8c6910efa1c947d28c8097472e8c60d83ff19320ffc2018bd1191d306e6398c6f17460aa4771809b0c6a18dc3198bd10a3e3c1c60d8c450a122e6c2e085ad18f53c1e7718f53055218cc7838f558b8231ea637cc6f18d53c1e7aa82a9067a0bf477186370a3e3c1c63c4f559dc6308a783c08700c20a8c04d86350c6614245cd85b51e0d31be5d18ee318de06c46114c6f98de31ec61d8ba305520cf417e808700c20a8c2b08f0698df31bc6394f079e0e02ea637cc6f18d53d4e0dc81b1185531be6378c3a9c9f0a7c75e4c6f882e157c63783691f4a026c0438e4e97472e8c6414c999ea632342088c989e731c8c795c78d0e5d3c7604882a5019d2e8e5d18c7e991f10146474f0981e6033a729c06101761a343c5867700ea001c34a4ba3813618d42f685e50c66394c7a9856d187a2e8c63d4e53813618d42f685e50c6630f47298c7b0ada2e8e2b085ad1745394e201809b010e105c64083691c9e157c7d24e4f8e46))) (q (q (ReplayFast.packedGroup 6 0x3cdc04c431b8296188418a4313862617ac18d475584523c841cb44db8372136a374c0850dd11a5603286948cd3019c334474f81be3e123a6c40b1e350a1e0d98286844b06cc1124749853e3cca3a1c5fb1cb501d6030807480e30184038407380c201ca04fc085013d0976044825c8323021c0c8439780ce0e5a04bc085012d0f5e04583d6872b019c1ca439b80ce0e6a1ccc067073108a603282288277018c09d413d80c604f209cc06302710f5604583d48133021404c409d810a027212fc08904bd0fae2fd83ea8e7b1e143bc473b8f0a1d2237ec7850df91b7e3c786de884f1df421346638efa198a399c77d0e991b263be86c88d3f1df434f472d8f163e3a32dc78b0cb51c663c5872c8e2f1c6438b47098e321c2237bc7190ded1b9638c86e481cf1d64073472f8eb21d0a392c7730ed51c863b987608d331e4c34c470b8f261d92297c70b0a5d1c76385873a8dc71dbc3aa46d38ede1d3a360c76f0d81199e3c686668cbf1e3432f46cf8f1a1c72363c78d0d8d17663bd85d88d331dd42ec452f8eba14ba333c75b0a5d109e39e842681cf1a6407340158cce0052331c6630029197e32f80148cb7196c00a467f81b6018433f46cb80ca393a35bc0911ce918c62fd86308d6317ec72f46ab8bf639822a7c5fd0a9d0be62ff82f88b2b18cc2ca423980da08e2138c09104e109a6048826884d70244135426d812209b2353c0911c8909be048826e899b18d426645998c661662267c635099d134631a84d0899718d4265414f80d6053a0a8c06b02a102060348080829b01ac0a6414b80d6052a2a6c5fd0a9915562fe85548aa317f42a845538bfa154a2cbc6330b2d166e319859a8b2718cc2c942f78bfe0bda17dc5ff05f50bd62ff82f48c5b17ec316462f8bf618ba351c04f1cb91a860368e368d2701dc5e4469180ee2f1a347c07717891a3603b8bbc8d0b168c3244683820204b233fcf7700e119ae035816b1dad18ae29f8032829301ac0a445dd85021bcc203c7730dc50fae24d86190c550d7e27b84f9085213421abcbdf0d6d04fe1af864106ad02de63385f10bca02dc75d86a2816f319c154833d04a6319c771863b0356319c2f285f106323ad4771863b0bba012409f824105ea02da1ecc70b0e650d8e3c586b0850f03dc0aa813884a701dc5e040b781d218ec31a85e50c6e18e42f783f5035202dc03f83c5025a14840808252816f18ec0d486350bca18dc2f780811e4e05ec22f80b684a7117c27a422780ca089a0cac069032902ee34980ba832b126424a8080827f03a4034863b0bca18e42f781a91e4e0fd4080816d078a3bca05bc52109e902d6251852081370b240674077813602d405b82b306720cf419f82fd061a01dc09f8ee31e7e094c20a8406827f01dc1ec80b680ef026c09f8eff016e026c03b8f15027e023c159806d067218dc31d833d06c2073c0678419061a02d45f981bb18c501de09f809b016e0acc19e830d05fa0ce419f8eb71dc6101c03b8253083231ea09fc09b016e0acc19e830d1d6e02d4782866b0d0502de04d86350c6602dc049813f1d76065401783eb019a3cea09fc13f016f02dc14383631e2919963b786a080ef02d403b811b1e8e16047a4436381363aec15b8f3a84a718d4047819501ea3aec05a82531ec606ec615425397de06d45ff40b7850e02d405780b9013601dc03086331806301c05b80911d960abc138827306720cf40ed8ef4816f01dc60980b5013618cc3418c05056e0cf417e80b70da616f43ab85570e5230547d28c10816b02d4129836307b31c8478a4363813602d4614825305660cf418682fd06720cfc75b80930c6a3b8c34281950cfe101c07a841706c60a8463d4253816a024c31a863304a6065401783eb019a1992129c0b5027f0a1c03b8c03180e0a6c3658f14816b30a404d83d905660cf418683391d6e18ec31b813f0d1a3d2c347836103321a4477f80b500ee046c5f18c4717aa316c62f803702ae094c1d58f708d232fcc14c8bf08d1f18d4346808f032a03d404d8f4b067a0bf419c833f00ee046c037863b1dc62f2c7b38363035e096c12980ad120d1a3604d8077023618cc3418c050532096c6038ee30b8230546008bed0bca18dc2f78419182e118c28f86ab182104fe04d83d905660ce403680610c7618d431b8685011e06547a580f50cfe0d840e780cf07fe1a3405d8089011604fa346c09b05660cf417e80610d221df4353868d1ee604e2346c07713cd19fe31a808f032a03d404d8f4b05660cf418682fd06720cfc75b806d00c23b8c2038bcb06c6030c1ff80891dba02ec5f080370cfd0f6604d85f10bca0f643468ebb0d1e1a8e18c8f828d1b037406d809b00ee3d6c60043d9813617c42f283d9052e0cf43428ebb06311a1603b8c0a87b3026c1ec8f590ccb3aec79d809a87b30a1c03b8c071826300c1ec840118290f6603b8c130116026c03080bb0cca1a443418c050efa0adc3678f3506790a1e04d80770be21794154833d0f360c6204dc07700c218d43198287181a316462b808f1d760654347802d005e03d4081868519020fac63f80cd07fe105c20a809b04e2322463d8c85011206ec1ec80ba8d0b01dc62b8c0d0c6a023c0ca810317d2055c143868f1eba046c0458685187a3adc6258f8d0b0231ec3468ed903763214335c4190cd51a362048c7e8d0b) (ReplayFast.packedGroup 6 0x22c2456c8ab0fe6135c26988ac9157234446284d7115523467a984d911a23d56049808f099d3d4e22080c7018a0cf47a8c4f91be93d2630b862c91a3138426f88d09e8f04d46a74f458caa18b279fc1d506c13cf6049808d0b3e0fe279ac4d511a121e6046808f10f13cce2e1859a9e4f16a43264f21842e153a78dc485022e3a8a78cc7210de53c5e109828a9e17023404781ac9d0f0cac046808f1d0d3c1e0638093011e1fcc27c84ce9e0b39f43544ed184f209d46814d938f021bbc3544cfb99f609dc6c94e9d818a0cf46334e8783a606aa73fc6151d0d325e3928706986f102461b4c659cfe1e5a438c5ff192d21362d68d668fe7024c04787c988521342097c7f3004e0524097808d011e3b44782887118ca1f24320884c98cb009c0a480c5011a023c19a88798656072c0d547c98f920cac0e5835a90e302340478647109b21340d547c998ce1f24418c5ff1d391f2663387c9066231943244827811a023c0e681aa8f9337cc41387c910e211f478588788f93182416c808d0122023c7838dc31a0a0c0c0de86fb0dfa069c377871102260d0417682770f91209e413847d10623c2e0e685209e0f182416c8e909e0b009c0a48ed10fe605440628f070c8e1904198832b065e0cd4049808d0032024478287ed1b86341412c8279120a279c6ca4f07811a023c40c884d8cd606b240cc08d011e06aa3f9c02702920544046808f1da2213433587f310d63c1432081aa8fe7009c0a4884d024e1fcc40c860905aa044c09782ed0dda1bc4181484d804e0524426808d011e069c0e684d710b13c1630c8e809da30234047816f02e6069a450c3291141215626e885482733b4409c4f0383de07c42fc4eff8a2613e277dc06503ba196a77cc12905f53bd6305864c9de70a941428eed83ce09a2774c2a9069a0cd271cc70f0e221bbc3c18e38809b01340404ee1974a3b7626a8b7a8f231e443bf4b3d89aa2cf276cc06b08b9152629385489daf317c71d4ebd8c323af2183c4030756071c1cc42ff85fe174c1834ed38d12026275ec4971cc53aee7b780969d73168c2a64ac9808a2b2275ac59f0b293ace06e80709ceb030419a4bcd80c62f32735c05b0065398e3298e809cc314ec30f85f89ba3030c06085c098d710442ad839698a704240a84c4b85ba0cbc17b4c479cfa1c4247fc2590b5a374247cc0ad035d23be20c846091cf129431848d5894a1472450c2cb06c1220609382f690bb083c17a480d8caa19223f1c42909991b962d6864c8b13235445088ff0bf618d42c486e518d61922372c5a70fc6312c31f8589010a02243b686e504fe394c62382b911023cbc4734589810e022c04280890c8e0cc419787e3101a217416b83230e0e101c392828103ea07ec4778c530a9e23e4291858898d7194c6354e5f8baa152272ec6f705d5396e2fa855299130f945ed48a1914215dc47748a191421e043818c889ca702140448c5a9b8f180c29983e50996371c2c94e4f8c42118a722c327042e0bea71bc6570a31376e03f81889b8f16a426c864a91730b5418148a19d32371c45084811171371e74c846519330e1c1e34c97864e1922649c32705ed3226644885c99230f942684c8f839a146a646c7051cfa1972645c5ad0b0d32260438089064132160e9835a99070f942654c818a6e00ca63fc07f07a131f6157833898f31e043144c738bfa1a12637c5370a6a00ca635cc4711cd318e3038c618c52317e776834298bb07440674c5b857e09fa62cc27f080e1c1a46ac8d509aa22e262bc6e50501314e299854e98a30b5c1914c4f83ce09aa625c59f0b4623e44778c41811602246204c4789ae22e2622c7830c5131062938588864b0b641924c3f855e0cf2206c08b081a1cb261ecf370e4530de1b483b1186b0e5c0e3c1c700e930ce29c859289e313c4617c429099530b62d383fa9857030c060878d185314e42e04c158946146a5edc42909d6132a3c5c59d17b51dce6e38773182a1e2a613c34d03b1309605681aa97b3170c5ec85c08c5715043154c238b3e2fca60fc05704911e2e3b98d631b520a7c6ba81b10f15307615482d29837191c1fc47738ee63b8c6f74c17865e0bd21a9c35506a6192260acd7501c6382a607c5e70c59303616e82f4981700d404c4c07806a0edc3ab807298030aac1694bff8b3e166237cc6f906812ff6299854c97f301ac06745258a4a15225f9c5c30b822fc629c859897df0d941ca47738ee6376a5f6c10102a12fae0e1809917d33cdc35e4be38eca0e3a5f0c4190f192f7e15b8e6297b714cc2cc4bd98a7215a25eacf4103851e2e0f0878a97a31d5c0384bcf85ae0c725e5c6a91d0a0c725e4c38f0b460fe25e3c2eb178b1bbc5e0c70f06812ef628781c29747030419c479b81fa1e6a5c2c507088a070c7b0813a96ff1cb47704ae18246081c0194ac9887604723c5c08915921e2c34a4ac99c16100c700466582763ba40c84015823a199400a49e78b3214cc2a0821e8f37134c0c8479383d2087a3c7c67b00e91e3615b85c28f17157c700478586ca0e5a147c5a105190a2e147864705151df62cf86488ef7157c1cc4779870e168c73b854c8eeb0adc06747738b9a382a3b7c67b1f0d1dae38b83428ecb0dcc1b885f88ec30adc19d475d8de21bb23adc5a3070e0fd2374c29b01ae00fc13d86e88eb3015c09647578cf2)) (q (ReplayFast.packedGroup 6 0x23560e688d49823036404c4c0785523c22602c0d9180d1d36033874c91030cbc4404c03807a3faa143c063050d1d0e32987428adb021c0458c13182202246028eb718063e7460c85ed0bca15b279dc0c900d601b479d8c66a033049c62546a7855a1a9a80bc053043d4056808885aa02715840035011810e0224628500f88320ac4067456d8ac215b42c44c5783f60a02404cc4103f6315c3b647f990121fe42d185791015202631f88091026168c2bb880a90131d0c40484d70ff9403624e845ca017006c017838ea01317d42b450078a6616742a746698bee0c62003c0070cd12b762bb857315b92ed62bb8573176940162358421089d400e2bc85750af62eda800c5af0b5a2d42736c95b0ae6255a6b8cd711cd93ffe2b785790aee2d4a262cb4f0ae62d2a038c03500e1043e08784c49d7701a40748bde8a8f14f4019407181a63aec03843b5808e0ed42a3837e9ffb105426384f69d67167c29f83e30b2516f601b8eb28b7716ec06685bc9ff7346c64e82411a253b9604380fd036e3b927fcc46d08e611e45b84ff79fee22bc23888a69fef11f423588c28ceb19d43254beb807a2faa7fac6cd044d3fce0dd844902753f8615f834687770eec7f04ff1834a192233fc1b30cfd3fbe26383f897ab06cc06d8bd49fdb02240f0865e9fd7035404c4fe980d23f9e7d38cc29fcb01b47f1c61d0ad12f560ad8bd500e13f861e08e229fbf096470e4fdd80d617cc2f384629fb716bc77a4fcf8c0e18a27e5c0c90cae0cea1e1c3bb078638927e0c1e10d293cb614f8f2c9f433e8466d4fad86520a52656cfad1f8232b27e4c021002e17fc0964fc180d20ea46624fad878233727d5c025002e168c1c74fa7874633027d0c3a319ad32b6701806919593d463c086ef1d15078e0f281e30d31002e3938f231cce3c94005813a9e7314c42a74e2d80da01a41244df98be6179c22f456b8dde0bc22b3c56b0bce159a6b8c3c31bf135166a2815b1ae137e61d88e049a770eec1d88df899bb0ec47014caf875232b61e08cc29957131c1f781a6994f180c3254ca387ca164a61ac5a7015a0ff241acf3907a9206e1b483d48ec302fc0a981d91f311cfe7e488350e7e126c7d083c100d20ea4661473f8e7e3d447de81351c5a02fc0a981d90042005c3b084d71f9e208a3b0c1530042005c7e7882e8e7f1d8466e8e2d017e3d440a981d91f921194034881b186a3eb40b083cb1f4e0dec7d5861508421cfc21f4c35819601ac65140078026001c61a481b9c5a02fc7a8815303b2032c035881b194713e469d481b817e206a3b0c0cb00d601a43b084f919451d8671680bf1ea2054c0ec806d00d232bc17e813510e6230c7d58fcb194e32b47e6855f1f821d846554caf9c5a02fc7a8815303b2032c0348fdb09f232ba7edce2d017e3d4440dc15303b2008400b881b1f9f3f3c0968f9899bb20d406584f919b93d4641a8f5119ba3f2406584f9093e106a7a8ce2d1f92032c0648fbb06763f6c3d7849f1ea13f6e71680c906763f24065849b1ea13f661bf86cf0cf13e6603580691f313f5e26b888c9fab19dc7738394987b30f404c4e2d8caa18b430b8fcd1c0e38b42af8fc09fa7186c7a24cdd80d20ea41e08cdc9fa31694324441b88361ee27e7c61b1f452f1e16a8bc69f8f032c03584f91f8e13da3b0c7610ad53f36065861909f13f2e05f806902a606fc0ec8cae906b20d47e4cfc900d611740368e151c0e353c6d784470c5e185c2af88cc9f93032c03584f909ee18647e3c42908bd3f16663815d193d3e667a38f99193a01ac0348fbf82aa327a7ccc06b1e8e01a46544f479e8e056c0b08d0a9e8f34440ab8d349af7056c6bd4dbb817e0cac0ec4835906a3e640a984ab0c32054c05f8f4503b23e7a41acf990196126c27c8fbb1f8636ec06584f900d620d47a388cc9c5b01b46d74dbb80da38b42af8dba9f333e647dd80cb093e13e40648fbf067637d27e1c0cb019201b430b8c298ad230a42b54fbf8196127c27c8e071e8a185c7de8fbf07223f0647284d7116d3efe2538fa09f7b230c26b88a69f770324036806b0626186c7a283389f733a547dbc3411f6b1c5c3ce4fb3802e008c2d185a7043d23e619888f8903720bc0df881a9f631bbc1764faf83ea0ae41234fad91321ebc0df886c9f57230c0df88729f4f1ecc45781bf10dd3e9603580691a8e330c0ad8d729cb7396c17a4fa380da01ac16e83189f43223426b88989f3f01ac0348d4b198a056c6bb4f998f723e5e26b87b29f2b135c4114f9380da3e3e29885688cd319a41134e91836e3a427c6c1dd0546089a3c7c41d0f1e1ce27c2c04901d202027bcc5b70a72158a115c2b3045513162628e8c9eef10ac7bac3770bf105ae0b5814a9ee70f742784665836e03f40aa86649ee3125428c4f6f8852174c2e884cd0996062c1e9831f192e160a7b6c18b07a6133a7b4c0a307f13d9e31085f89cd3195c7344f618c6631ec15b85bc9ebb0f941fd4f5b8a6215327acc62108b53d4e2d585290b050e2e19885a7015a0a421c1c383071600ca5f8c09301222fc279acdff19960e947044e5d996236941d28da6979336746d485811b61234630b8f448ec739743b148c5841e0bea39fc73f0e8a1132455ce87115522c6049808d005600645e483f6915b031c06280930122179c30b8f32915722ac3f988ad1e6a) (ReplayFast.packedGroup 6 0x187c2b2516fa28a0bd28b6c4950a4145ae00c812d1e1545a63079164a2cf01fc1e8c4a307a145962d69163857e3eda8b0c60d0c1e2a328afcfb50c9945763b59058a2b7185c8acc65309423a028abc653094214828aac0c309f5454e32984a51d0145462458960a29f11c45ad514d8c3a17e42a3c53b0a8d08be29e822ea29742f401951498c1a04d474a874b08991e463018790a28f135c5b24c45978631143cb47638ec615222eec2d50bb9451610382150065450e30f8235228314ec2b4513f85aa44f6307873ca277188475451398856398289bcbad09ae2dda7afcf5f083931e63048c78a26b12142358968a2672e5c26a8b6aa26316b484c474785da1d1c226512f91a22eba4ebc0bb0dc613a24e4c9d709aa2722896c0a9035d44ae26b8b74a2530b5408b82eca24f062c0d45125893618ba891c4d309ae271a890ce951d1e3dd22eec1fb0bb9259e26e84df12cd37a62d682bf1bd1154e2a9911f8a4e1612820c1fb20820a02591c4d716452d8e26b8b629d273a4c623cc4705d9447626b8a2c96c7134c5b1511b835206ac239c051025911be2378b2108e6253288ad115166211b44a95119818613e2721ce430c512d9e5b38b6e891312245965117885617e288ac469090625a2237c46f09122572889c62d1cb218642555111878a0922887c4a70d55015602a81aca21b16b482c510b8c162cd2884c5e909a1441e2d6860f0c95433626c90cc845f08bc2b451058ad2440e11e83cca203187c2b450ff822e256a87ec04f048d43ee10c8554a1ef43dc879509f88fa120424289528bbb17741754a8f89aa135c5474b69a13e2da287cc3870a992c8e2698b22a1ef11fc2418b48a1eb2a6c23d8a7a9f3b0b54304830095f743d457d4a27944e288c525847b145d289e5138f9d090e2852513ca1b0902289a87ac48715cd2a06540848114e52c2626b84d5161143ce4bf895b08f62592878c41509f143be879909d09a6289281fccad0f5d40be81787faa03f43c480f903f21dd4366878901f21b225947fc8b5ea1e343dc87a90f0a1ef2d645b88475164943d62358481166143ce84e8a26a1e32d242348b8ca1df2d7c2378b2ca1db25e426a8964a1d7052c18950e9a0e6439e26b888ca1cb14a42d58584a1c715a42b182330b81438626f84dd1461437e2bd8a1ea1bb15ec51050db8af6286a86cc48b08e2121c4a74819817a076440c40eb835206b407581d8a1af0afc1a050d5854a09aa869c2190aa1434608e8ecf0385433e3018ea2a19b16b465350cb8c3e08d429885649f6f3edc326504b8b46412a820d0410dc143262d685830ba21932863c49f0d6143162f9856496cf135c2698b668e8f1bbc3a34b4d8aee15ec5a650c3857e4242860c14908c541be26e906ea17f08fc2b350bd8c3e14f42fc50bb89c213745c650b989c22e2285bc5370412153a85ac1a107f942ce178854883e708bc29e81f2a15f42bc28584ff21630d0c7da8e94a15f38ec76b877f0a0642b671f8e949d8b16d47a98ec51de942ae53f84d3150142a672784aea14f160c7628ca6a12307ec5e350638572424257cd06315f12da65b484d316e142965b184d316d542867a98ec52141428e26a8b0e9737135426b8b9aa14316d4305864a98f30b543bb8c789c4339f4710509f89ae13545ce509d89aa135c51d509b88ca0f3a78cc5db0bbe158a640c5550a9e0e3464042f19e320bc284ccfb720b1425e30f8318a12b14c4849c61f20fd397e26b8b149767135c5d9475f8ebe1bbc17882eb087a397a750cea11c7542460de8346a11f120471d508d8c3618b2845c567047e0f2a844c1fb1eeb0b54175437586ea3dd2843c1f51e714216235847d1711420e0fd82f0a0f70b5483d508185720a3283fc2350ad141f61bb8542a0f707d417550798c3a158a83bc3c7009e0f3a3b5c76b0f3941d6109828ca0e732b444c4ea185aa3a82838c65d05da0b5452f4f5186523d422b5c56b0c5141be26f8b80a0db15dc2bc8b54988b180c622506b86522032451ccad114521b6656886c988700b40178271019a310a834c18b18a1419e017801d025941960168e8ca0c7134c57d5061870e30d282fc5fb0ca6192282ec5f30ac5416e21580329ef73dec31450598c1e193282bc113031606b282ace85179d414e2168032a0a3126422d4b4788fa12045a3504f8be6179c22d504d9d1e1932825c3871eb5412620b85c0a08f14c482250238596408a822c6170ac5410e2d78b78a08339f41784b5789ba137c5ab501d88fe407281fc471090e2c822b5c56b0f0140f621685f8971713845c5503b885a051c7275039988e0d1a81bc4dd1b6940d62708df4a06713545cb50318bb61922406c5fb101940be26b8806a05b314474286a88f231e443144f5185960a523cccf511c75154e39287990c99086e1c6821b0aa540ae1c383caa0531c0c70e47f7995a1fda813c47b08fa2d3a812c2130a9d408e1098294a043349468885091a512236656888c855b07b41568270a03f11ec23e84671671407623d8467129d406e238895ca00b0b3414a4fed989a3fae7b2864c9f4f0ac42e04f9d88f611f4511478f81be1e3a755c60f1d55371e2cf8dc695c308545704b85836a2e125f5c0d517d533ee7688cfa860f037c1834ebb8c0e401275bc08d1d75309e0798c26983301947f64c1387623e9a1e1c3b10785)))) (q (q (q (ReplayFast.packedGroup 6 0x176c2b880691f2e3bd47d58fe918260eea460c57109be1374460502b995a3e5a7eec4df0f6d3e5e26f88909f2b137c4674ef59e76391a696c4df1051345e381831c900f201c2b88d1700d601a469681871f2d34b60e58f969a2f15c468b880700d601a4010801702a6122c09691f29a2f1864475c57111cb135c45e48078c3a188430c8807118723f440888bd0042005c451849d0f8604b408b80c900da219c19e865d0dda345c6968e3f0ac23bd2403d02f0ae218847ca86010c3a15cc23286290f021bbc65688b7113e127489487be8f73135c2b8c7b911d6201c2b888e4915f18847d14807900e230c3dc88eb00d63f947ee8df909b211948ff480780da22bc47285670b52201c22087b911d6032c27c8e43088a111c7034ebb80da369c2248dae91bf14cc2ce90f8915f1ee42b888ea913301b4035882f8bea179c18c4571995a226403485712056237a403c807105e11943dc88eb0c0e18a43bf8745115e3aec2af88e500da159c2d48e429aa700e43c7434581ba036c1a24d0d88061e3a417c7b911d611040358ff71a99201e036806b1a791ee63dc806d00d6201c69e47b9a0e63eec417873f09b21ee2403c8071f7620ba403c8070e7e136465688990f7334344618449088a04d43dc84a71c09343624d8ed8900f1cfc26c80c900d6201c3dc8fbb1a1a41cc253900d221e230c19d84431aa534360358d46900f01b40348d0d100e0924107806d00d2092c06480bf00d6351c2af88e511a20b4a686c2e9100e054c0108017115e04b408b806b1a1a157c47288d10ec1481616c8300a407187c7d151918a6201b48c8520180da159a8ffc06d0ace16a433a51fd88823fdc45e846711d547ee7818270a0470ca481151bd82aa46f2616c0ad18592c561978b149d8f195c763421b8b4e086a7aec59f1eb9235632988d48a6f169429b416b820205aa8fcc61b22a53a460d88e9089b7021c26d400b80c6002a8dec1b3237947de1db803b00e540e681c865ca3eb12741e742cf859e0b1c06750d38096020242ec32d10b915362a690b707053e4e19686489e130aac7844c47988e0d0a790c5311e412dbe17282e30c3e3e4c29891430706434c8794b47968e2cac2438b6ea3e7349c66381571a991ba66ee8d991a0e1ba46d64fa1811a024c1fd43c387863e828f8c1471bf138be0a3831899c738bc1d88ce2885b10b422f51ef8816130440d519da1e646728f6c141063147ae25c8ea6a3d3067c1fc51e784b22f3a8f2c5f50bce0c5a8f1c6b30cf145e63019178a3c30cac0e981ae9503136428e44f189e2033a4b8ca8112e114de29b820b0a9d477e0d781ab02061d6285dc05902592d5e85d8b571739445e21583789c9b188488b421d843a39328eac32f035e06ac09191d4a3bb0b7473051dba09a1aa213ec25904f946168c2846b09022ba28ecc4eb0fc53efe26c864e9e8f3d1c6548fbf1939475e13a8bcea07b187481e51d5811e00ca8e9c6a70acd278e26b89e2a0cb19040d7405d824a01726c7d06504d109de6e48ddd04ee341a67dccfb1b7e33fc13d8d8ea347024c8d149b18c6a43cc7b349af935e135c4d851d1824e07628e7c5e90ad146060c99180a39b0a941364f6788523d9a8e5c2a5055616528e4c2a504d1471e12c831ca38b016c2a651c3808230428e0c1ab1e9606ba8d1c36f00652ace8d18ab309022afa8d1c47d234546fe15b833ca37b03dc09d42af855e09c28d6c14b06312a065408487235919b633682eaa2f318348bc51bb824e0612726c32f1c9946e619785f51bf2220417b8123029143c687884d0a36f06640ce8188a36b183c45c51b39d1a06a28d8c2dd1ecd46be1f083f486370c6c189475d9eea1d7445c42259a9a331c6ee8dad044a35e28d6ca6d14e611f453d51a984b24632726ce4d21ee46a28d5c61f21e617e28d4c12305ed397e72f8b02a34f00dc03951a58e1616128d1c487155d468618c919f821a17e28cec6212079466e2a785f50a6a14dc17c9187824600ca4ddc9bb08fa26d287bc2df05c200ca879c2e321e543d603680c9230d116687a8e8c88a7116422985f8a1eb050c0bf50f385ca00ca4a9c953129a122c5924953890a11f44a94e438c06390a33ac6030ce92d5e26f8b8692d32d5c4b44489a1ee43cc2448b7090af193c7b28320909f212442b8467109d4076310842d05ca17e27f5ce8d03592d8605683f8962b049c17d4afb8bee0c52576cfeb064125c687a8a8688f725c457a8b0308f62c524b8cafb090211f4576496996b213845b0496792ce25c4270896888df407423751999bde13046af5197863a3d9432851958dfa1e5a8c9c61b231d041608281070bf145863019160a323185c2b4518f85ca0c520bcc1ab02f206b28c6d0550d51409629985a12049462e42b84df109d462608181aaa30f01ac19c8312814302840d5518188621332525ca2f09ae292a57bc2130525251e2d086331cd1120e241846b090612144a34945839a3052241caf708f22512234d18108d2120c2368b38938b24542468a1492bb1204246895c921b009c8b5490b921611ac242890c9217271423c890aa30b2b9c23a8af6a30718742b2518196be259423b8b2c88d3256c234896ea2ff27444ea846d122145f60a4845ea2f7314c0d447d7995a1f5a8bcc60b172945de4f481fb14a945d62938582a2e7092c0268244a2e3) (ReplayFast.packedGroup 6 0x32e40d880d5053e3f02659c0c5005208e419e8cb2a4ff167c2cb4f33818e031404980911e6549ee06280c7012215f42e2927b24fb32e42c08cd0a4f7024c6675275818a32fc93a92798c3e0cf293ad27524ef031c0628c28a4eb32fc0628235067920d61b48409074620d41cb5273818e13dc75e84fa8e9b0da420484c1106a1d32938c0c5017a0234048824d05260b4a937c61f1feb08d42b485f5062900fe14f81e1007e3fd266fc56f11ed32d666f855d196932062d18c80a4db00c401782e6a4d7083c58a526987ba13b426552678122024c3c5515fa2be0d0a932c63d09321482931c4170f1903be077804ca4c30f7c2c9525f8bbe176c83f525d8aee15cc52644f3898e13ca7d4cfa90ac904f607b813ca4b3105420c859283a349640e88f718c7a3dc406752578536089a921c40308391c6e773871a987b036461e88c2a3ef037c8fb44918872124291ccb43204e2c9a22dc45b248610e42fe85fb2471490e21c857b2485492e242857712a9490e2fe923f8aee2c9a91ccb770af22cb222dc465247e17f42fd85ff2486116c92b925b249648e292dc5fd0bf6493a7b8c4ef1ee1496631e8520a4af17f492384850aee15cc4c0525596da122c4b1524ba49615bc5285253923e07ec4c2525188fa12144be524f96ee49362b78b7aa49717f42fd9239022e49062b7898488b749042ef85db0bc2158c2b4845f08b608d415a8419025e033c03e83cea493072c0c452478bfa49162b9857716e5490e2328e88a483176c2f0806b08bd48fe2fd923f08722d7a91fc4390bfa15dc5ad523d9472045c4b7523b890a25aa91cc5fb0bfe48de4c4811714a948d60e6851c86fb01141be523385ae48c612c8322a45f1684916c5390b29420670e8341049e4202915c10500653eb610985a51f5948a610985a50a9d46768ce80329e131064784522787e63fc2912c6470355488e31a8648a1a303dc0d990d0a44310640c7521f8b46155290ecded0abe368a90dcb95131211b45bd521987c20de257dc5e915f5404e30e822f228200ca7ecc41120253a5e01d83671fb238a606980749b730ac41384db79d2e3872601cc031b6e156c6dc4c038abe15747144be981aa300c5f481c8a42f0c9c1b04fc59f8a059c0ad8d4ca42b1acc0c8521381fa04ea908c0fd0321483e19581aa9e073c0c134520d9e061ada003c55f000d482e1b48409072d482601a8072a40f18243038a6ea3ff0a7c7fa51fd806200bc1738764a3eb013c04083c50a41478e30d862ea3bb0cc42d0905e977b038c5de518b8212052a8bfc04b0259449607781d8a21f2ea45b9847d176d21ce2ce8872860b018c03283049feb30647fa50f9820205327d8c1171f6119c621f86711f9d41ce8a090f3227540ae30c9124981f085c81582f50c8e1904607854ea05717ac2fa862d0c7e153a7e6c4711889048687b803302420bda7dec07f23e93ebe10b853105ea191c2a7490b921645fa7d3c5ff23b91d4627481910d661d427cdc6330b3e20327cbc2350c3e14e42b24f95864e30327bec3271e83085c60646a191a23f4c350824483f307e43544e93839604fa70dce6508b536ce02d91a29a5b183c3ae4b119622135c57e4c658c1e319474a409d8812019c04581b71efa3cdc04e48eb80c23e6a472c19123c601ca461c40906d20e521a8c0f9036206420f8c26d04d207c42c9434b86a20d2c324437d86ca0e8421d837c918316447d348738a661652437d0730e1d213e10f824687db037403a43bb8c0e3a920dfcfbd037e0fb41dd45078b5248021f6c465188a15c20dfc3ed119e1cfc2b883bb037e213c3db41bf87da1ffc7a083ed119e1cfc46087ff019613e40c08571037e3d1441482d51d2621ca0dfc73f00da01ac18c81bf0bee462c266818b191a0c7a1f6c57107da219c40843ed8ae2219c283815307d9219e26f873e8a0f141c2b888e5077615c439f884f894e40aa283c5710f863f7439f43bb819613e42b88fbd09be1cfc8fe8e14837f0b5c8c541818302186439f88c10bd23f34266818b0ae2186c69688eb0a0e0eec312910f109e3134381870f068506062b888eb030211f41dd8ff710de15c4475818108fa11943108ed909b2208c3fd806d00d23ee47d79120830323ac23283bb0ae201ac034910f1022230c0de8507037e1f0c8fe8181119e044c310883b10ce3a54747865c91870eec88788eb23fa230c46784d90c4242c441d48eba1f236cc39f88ea9b670eec87c8571019201b426c8f951186186c30b8619067623346568f9723fe386c2af8db2a3ff18641dd8571017e008400b84a7025a07647cc8fdc9187233c310861d11863b626bdcd7b1c09443e2b888870e7e186426f8872a1f30eec87c8ea39d4615c287cc5710f22140c3008c609d47135c4374d7b8abe36b2664cd4f1af63322403ccad11210eee1dd88071fee3a8a839c7031fd13a8e7518791077540be2af87be9fd30b5c18f4ea3a05e15c41dd88070c023e548c582d71fd23f742458f411d453fa616b860100d601a47fb8ea30226072c0bf4f9589be15c27a0c117114d3bd6210844a9b77036c0e08d2f9e8201ca1ddc3bb11d50fb62b88f95019613e446791fd117a008400b87c3025a12b408b8d2e8777201c2f485711e76008400b873f1f9a195435588c10776129c0968fdd1f3236ec265880d07da304e03483ca8777)) (q (ReplayFast.packedGroup 6 0x23c2ab81790eba185c390862d046a0cec31f86410ca604bc5f8835f24e2170487184cf041e08ec2f98463013a218c44288350fcd027604e884310a221643e884df1bd10276062833b04fa096404e427d811a024467f803501a6024c0488dcf186e373212ac5eb0bea158a0bcc03f00de01c40bc808d01220954196820f101d0956097886b00c2031405e8093011a024404788ab0fda49d444582d3057e35746df8de11a06378c6a0825504a210241b480d3006a3b920bcc86b05ba08d442e85672202092c12487ed0b52148c29c82b903ea241406ac27d04b2469436e4071818e031403880d50c3e08d461440d5807e05e448080d50fda024443580c7018a024c046856f0aea23dc4529267120a16fc2d582591bae340474b83871ba50356038803f02f20354445806f011a0b2c7d6824b11ee08d42b7890081ab0cfc038803f02f201bc06380c5017a024406a87ed05a60afc2a889010ade23dc93389050b7e16ac3a68dc08aa30064014861f046a3e3c42740d5807e05e419f80711106169410980d51e721542038c03f02f22004445883f018a0cd42e28153102a02444168071057e0e2c3f64071811a02446df8bc71a063b44038482d9116205406280bd011a024415c82d3178e0cc40fa880f8b4e0a4a402c2591b6d200643c85c48fa72fcc2cb45c5807e05e43e28027029203142e287d3066a1f966b7815b1a851f4e4458815107e1f14013814925021f4c0d18d430fbf055c68e47d39e1621ac08987de8b8b0cac48641798b8a05e43ae80c5011e0cec6af45c582f21d7406380c501260244047861b211a1dcc7fa863f17e6165c2e2884d11f5171604785af1acd05e63ae87d30b8a031419c80c702f2186488484fb10ea40d443b45c5818a1f4c3ae8339018e17140bc8619221213ec4009035100917163e9806f24f603143ae8339018e024c01481790c2e186445691090472171427d824b04920ae40fa87e518062f1c6da84c110591f965e3883682f30234047862f0c5a19040bc47d3811a009c00c808f0fa604b40d347df8c1e19743ee86ed02b61bc445c47d38eba02f40ec87d30c611f7616b8c468fa702f40ec84a111611d767e988aa8e43185c93b40838b462fea01fc08324f600fa04ec7df09a61f7201fc03f0e4203543f69267120a02444358259196e00fc39080d50fda499c482886b04b2027448080c7018a0234048875d047a16fc2d58dc11a0209ec6c8475d807e1c8406a87ed24ce24144358259013a240401f9267120a031c06280910b7e16ac3ae8dd48e430274041803f24ce031c06280910e423f4c1658905120221ac2df87ed04b216ac65d8dd5047e1d762af8d9e8e9b09644354721807e020c04e85518aa2240406280bd05a6169410985750aaa0e1c4524551818a02f40468091211a18fc3208af705a502760419095007d020e01f9267018e031404e8551010608fc2e085668aa300fc04e808d01221c842d290232452084c2f382930c8218b42a84721818a02f445582d28aa3031419a80290472487448044bf8bea154204ed2750139096e2d1854e813b00fc9338093011a024404784bf0e422414097886b199a329465c8c9b199e32f4650825b04b2035c04e4721807e12fc933874d0eba031401f9267018e171401482390e4232d23aec0c5018e171447d85ad19a11d3693380c7018a170482347218abe32ca2a4c5a31e7112fe2a487210fa61f9493380930122023c42a885f181e1d743a6862d1bde203c8848259100a12fc6ad474d83ea1d3436b475d811a024467d474d8c1e024c0fa823d22421d746f68def243a1d3242fd267012220e412c8dc290ab1c843e987e501aa2154884862c90ab024c04792730fba46646fa47e59d3a499c06380c5012602340488029011e18fc320865305220d7c2e084cf208e08e441a87df0fca40dc3ee483581220afc47f8de511d2137446b47d38e423a7493380c7018a024c0468091011e218c3e9863f0c82194c148835f10b217043e884cf10aa37a23e9c0c5005218b430b8239243a217a390c8ab108622ac06a85a30fa6499c44280c7018a024c0488bf311fd15269338905012222ac44580d50fda0afc43582591b7d035604680911e2d00fe062802901aa49f472c803f120208e493a921c807f49fc01381491cb21f1441f8093011a155c93a85490572090411f8def1156222c4358db71bda350c6828da31b2a0da4098803e8a93396447b92750aae20fc049808d0122023c9418273051621ac0fa823d041e0b646f7881505d61bcc6f68d5f1b86368c39084bf106a15243a452838fda22ac44582bf1bb14a060628334a4ff396447b807f0af2229293ac0c5067940262f59008a213024c04791089cb349d493f8093011a396431f83f8a4ff03140148617047217ac05e8019115649fc2528743010149fe06280bd003200a45fd86470b4e0b4c122821f05ee05ec40c5275a4ea18b293ec88324f7423493ac63f17f5220e47b856f1202187c11a92768ee7031419c40d5810649d406380c50126024406a89011fa60ce466785c324fa23ec846863f0b2d035604192751986156c2b780c7018a23dc7e983390b863342041d275198632cc2af808301aa23ec062833d24f50356049809124fd020e41b860f018a00a411c8093011a020c048808f0b521dcc204833d1156220c8af8c9b194a) (ReplayFast.packedGroup 6 0x15a42dd4a53865e466a527c2e52341292631d91c0948317fc8d844758c6a3d9a234c47508d128de17190bc945b2cbc26f8b3a944306dc90949f98662472248ec349069e1922334c4c71cc912361588591189d10460ae8b84877f0a8c20843b78bd219a21d0c3b7091a0ebc1d383a119a90ede1db83bf07720ecc66c43bf9c460efc66943b7876e389246bc6fd0601154619582d1039e0d82228c1e71b710bfe0c584d08337066c88e8a488337235c52b819b1d7a28da0cdc2ff08a2235c52b8653033613648468e8113f211942528a2d0aa22472228ca2111ae295c30b857514a50bfe17f88d722ae295a17fc8d714ae066c26c81cd123a2904300861b0c32185c4fc8a3714a63a5409a879718ca1bf439d85d705fe157c2284a418336144c46b8e6314ad284616c8e7e932b195c29046938832170228cc113224d066e28c819b0ca61a4a28cc19b0ca6146452b48d7a1ba146646b85772096293a0cdc19b039a147a0cdca2d0a3224740cd8a37092e1254349d0dd14ad066e28f81bd03a628446688a570bf612845108693132a066c2d18579149d066e28f81d3142218340de8fe109aa1c345208e3f0c6a3f6c326905f14a616a40cd861720ba1332349c5a7186a392c35186350d2613845204cd198be38f2667c5fd1fa1333690287491c390ede1db8e2a96b3169419482cb20e92c962d685af17751f963f28cbe92bf35f46a8815b19951d5618d8148882310442b0875487d313c41f480ce92bb14e429e8270929f16642c982b10b8521c632b887088eb253c23a895c929f253c23c84851641253e4a6846b129d11be2379115164a257c23b8b588db3022436c4cc181e6076265ec45f020245f265dc2211ce132e616b82ee996f35ac69e815b196132d61598238996707848ff4ca9826a350a653c2d90eed329629185d11e4e1652650c88b0be6324264dcd931d3130ae782876897c311c47e742b797c2190c6528ca1056e326c37f832b035e30ac6538ffd07f1329e2fe863d0c8617fc8b69265190a0ff2615cfef22a92f8615b833d194a328437f832b08322f8427c8657183f0b441b04be1856e326c37f832b035e040c7468ca519423d2c047862117c230ac7b38309228226c40258c1e95b72b1c26b8ada994b01b415b841917c249e45ec4ca38366070a650c2b717be023c64dd20f067119fe0ad867e992f0e1c90f4c8580b2419c1c74c6b80b22f8a5dec5ad223d2b260b18bbd1d9e2b221d2c3a518d5218e43184031fa931fe0d58051035131ae0e388c2988f09648724c29820e416a2c2c585192e0c7260dc2dd1f4e452a601c5ff21ee319c2fc4bfb8c3a08d475481450bee117a5f9c49d08bd131680184c4979b167c651426f806209a413782b11d65153624e8c7e8707153485b8c6f070643ea5c6c4a723c52e0e7ba8e8f20b112fe25f8eae96c30c9c7ca80571d352bde19881a892ff08d42b3496f8a76158a4a9c2dd2275234e2d388d289170cb41078c0c88ff3fe423f848509162d62486d25124a924160498415019d240631f864706b111fe7fc8b8d1ff211fc5af48ff9706137c5cc48fb91f625fc4b2846712dd05968f988ff1a16059464f48ff82be056464e48fb91f644d44af48fb88fa406a47bc5e90bee0c5a474c657065632121dbc48d076e336a471c633244231ea46bc57314a5200614f88008f4b3f143d248d38bfe3e4a45cc303088a3a521abce1d189a09741ab8190916b43c426648b1823e23e2452d17b02fd222e1f28bfe8d73169c5b046898bea179c18a40d58b5614a406a43d98b4a084c79c435d86560d721eac40501b213040c886b91dee0f6434483d500120262442c3271d3513167ff84c4910716ec2e184170b3121f61ef885490ef00ec1db882690eb05cc0a548638756209a42fc4170556120a3c2c403073e1e1242cc3b118d513ce20a84f289f70da41eb44c389f6130c2638c9090ab167c61948518b52159a005c00b0729213e1cf8bee8d5b1ab43958398909b03cc5fc48438216467a41cc011002604ec76a8226906f04ec0078226890701a424148358eca39aa416c457231520ae2af8396904f037c03a480f8abe089a400c0891f811fb613a87488fcf32347f446e78dce118a246c48d19ae0eac713448d873e0e9467044898912121e4a9909f091a121c4af47d1890a122c5b547a59af232a40af8d348ebb036c778474d9a8a3302390cbcd00161a0e00883948b8b1cc41a145bf89ee3c1c06745518842452224fc60d2215120e07880ce84fb129424f84f482f30164341412f83f646a201fc2350495007e0938f0a803300645fd86470b46007c26b8827007e15dc47140298b463c8200fc03f0aee22d200cc01f011a023c00c81a6803f007c01f80830aee234c26a88b4803f024c0468027003e306c8b5401f807e3c1c0e98f550a2a023c04984d10be6178426c87f30c6a06f41978649003e024c04880290b52166c2d1812f216216b441c412f8aee21f2014cca70f2e1e0c01487a51c7a20aa014c67522ba120a00fc0c51e0e074c19c808f012613442fb85e9004e1fcc0a583168033007c046802b004e006401491d5025901de320881880e3169c725403f807e01dc93d890119be01c401f809d85ba085c60b403f80e222ac03b803f00de03140148239017a0924125820f05a501de038803f00ee01bc06380c50126))) (q (q (ReplayFast.packedGroup 6 0x941dbc4950f710cd644388bd0f7202fc44388bd0f4201ac03487a508ca00941ce84fd092a233c21084d51f3e0cd48a490f510750cd67d2840300d601b40348cb700be11242738c9f1a6a036c20e87370e6a3cac396881b0b660a7c6a4895f118234fa05fc153110e02fc0ec8335032e0edc45e846d119e476426a88d888db221c1db8335034206f4283846d026a20ec901876b11f911b60a980bf03b213f4012839d00d601a46a38c9f19ce00d46868d4a876f06f428383b70ac211b476b4561817e054c0ec802500d212541e743b7817e054c0ec802501920edc24a833921ea37cc2428822876f054c19a81a1022606f44438507076e3e8c3008c6108db121423c88a6876f238c414882308da18a421087810f121d0438b843f06f610147f087ca866b02fc0a981d9037a00944438507019201ac03481651896119424a833518be01ac4678ca9107500964438025076e22343dc888d114632b403580690ac240fc3d28485095e3a643c0870309aa225c8ec84eb0852062c4228e4f189a207a2b0c12714750ede0128a3b0226221c4518cad00d601a401080170fee2234096818708ca135c2b8849911220eec42241a38ac2390a012c025110e228c2838b99207e06f4656888d090a068c40f8e3b0f121c5c1db8fe10fad0ede1bd8c3483472264656806d06861c443c191010c52181444f40258e9a068c4438a330ce201ac03683b7114602fc0128017207e0764446838f090a29046fe41a3910e28cc33880bf0e9a076481f806b00da0edc03481a302ca290628990a88347221c51986710e9a008400b81a31e8204b23a6c88714662e64338c8a300d601a451d874d030e22342328113195a135c2b8849911221084338474d94762264035806d076e3cec0348021207e1e943a690bb148212ba3a6c06b00d21d32519ccad00d601a4519889b151a2c1c0c387a5207d2c1e44388a3195a207c28381bd173201ac034903f02ca18240108017111a04b42428b071ef52e664468b4d839a1ee2583c06d00d20ae410b8242951b2a340de8887114632b440f86090a0e11946304a8d911a28ec0898887114632b440f860908ca18a43c08741019201ac034843f09ae10842b88891093240fc53ec33b0fc928ee035806902fe3d1c81f4a338a8a03240128017071e0cec6f548fb893612840df48879f76032405f806b00d20cec47d8743205615c439f88871fba07643f24887910e01ac03484a7237523ee064833b195a23ec036889b2322487444f48fb9f8632b42b7889e910f1d0c81581be90ff01a484d486d979a17cc64145079d4623ec43688870c0618a43bf8e3f0ae621fc283864c90db21b406580c900da456c250887f0b8616bc718855f1b7923ee23280691a0102860e780a080ab016402a48e38c0e1824414418580d201ac0c248c58b2616641588f02909b0e1c75c482b805e00846258ae11819203e0d7864707f91f7e5d5825915a91e3e2bc8ab88e432d348368bb88d5b43845198a3a801b2e6426a8b6c80171c84006800a8bdf1ab409d445f8c42117c6fc85ef0bee1caa3bdcb0709c22c3a395ce4d233911fe23f88fa8d2f18d42fc84fb886213ea2e5cbf30856414a27dc42f0065123670b85cb1bb910162d383fc865b14cc142cd03129d09ae4718c6684bb078414f825c84cb16842a082650b2907760ee81b7036635520eecd33036234da088c7df197d039619688c481631a9c760831480eb10c408840078122403a001c48d1a523494202839d1a4202c464e80df01ca000c68d829b000d000e06f840500ca0e740798285083a13f43bd81dd0e461cac795868109f6342c0dd80030d2e0a5c14f82a31a3a3464695834d04d6076468981531e21000e00180748ef713f42248d0b09f705cc6138d1c850b019439c87370e6a3c8c79581dd088211246858875004e0424687808703721cb414b82a3109a34ac20b91ef1a4507761ce877a81cb327406f84051a4e141472a878e816334846928405073a0a1439187291e461b3c764873909f6349c282841d0162039468d8d210482344c0ee880e89f701bc1e28d1f06ca0ed42e68ffa850b1014142448d9a523494202839d1a224084071841d0e721cdc7918f2b10560a5c14f829b0546346468d8d2b1a4209ac6898d53193a0a161428d1f0abe1e12142c39d078a349c221877a84d7079c142826b091a15f427d8d22905734948108d29080a0e7468880e3083a1cd439c8f23036a0194396800d1a523494202839d10563482519c4e1146524be71d8e4120b1249e034804b245524962b789e888db2494236892f08d6249a236c46d090a2a32492c92514fa11e45434d9393d215bc4f24d91866e37c26b7c381235d359e70b85c71c211dae3b58fda9abf17ac2fa85649abb07d43544d5b87ca2152437c18b10de0d0a6a2c221057207d41224d41837a42c2682c24f245d340e2dc8c329a030f3c4364cff840a08440194a81837a2a0262fcc5f1d3133ee0a18df899c307d436b4cdf83023f1a66dc5eb0bc617c42fb91fa99b3313418e8a211daa3cb2085c10b02a12fce30e8bf2897f085c25f475d83661d7266bc5f3239d206e204881a909f100c427496f8c3a25ba42fc09310bd335631991dc99a7491c92d4c6581a64822627c0351c512ff60b89124970b18748a048c1882e230259dc59d17f9295e31985e50bda) (ReplayFast.packedGroup 6 0x202075d18b01d5046608c8ab885ff0914241824881370b4404d4007883e0f4c17f40038006001a22fc00308bd1a5e001869689f7000c27d472b80061caa2e5c0030b951e860018cfe87d3000c1f4479f800624123c8c0031851151e00185468f0f000c8a64775800641ca3b0c00318051d360018c1a8e8f000c41a4745800636ca39fc0030ee91cde0018f708e6b000c8d5472d800631ba2dfc0030b7d074600181d08137000c04d46af8006404a167c003059d048600181208ce3000c784438380060e0a278c00309e118ae0018a528c0b000c8d14601800626c210ec003043916ce00190f68ae3000c879456180064512283c0031901121e0018f1c88db000c603446180063172225c00315c1106e0018bde819f000c0674033800600ca1f5c2590b090e861a0824f05720e2a19ac6fb1cfd0a1e5598ab8837f409c5a141a386563e6a0c0c5a720d504ce16580be823315dc55a40cb8b4e02b414940c9815a06b2036c0030c5501ae001916e80d316843244025800604ac8c34023846e45c2010c1010295005e421814a8007000c010801700d6201c75e86190ae21cfc26c8463085232b459140038042005c01288fb0006005c32a83eb11a22334607856f118d00860118021002e219c2b84025802e1aac0014021802e128401040238006005c0118cad11a2227c607856f1135008e0118cad088206fc3d740238006005c32a844b0ae204640c08e8111f6439a010c631002f005c0998023066a00949008e2d0042068c096402587420a1c28380170046008419a812d01960324036806b00d200943d2846117b2187425643a1802e000c0118021066a04b4474846d24423b1a143c5071c5a008c19a8fc90266005c0018f3b06a6167c010812d019603242e09201034504ce143838702650cd6001832b00da0cd472282fb192640240d14335850e04cc1c38560850f304c09941a3850e068a012c023004a1f0a099c5070006008c79d806b00d204cc2b884b3066a1e940b283551f92391c7d583a11fad0cd601181330966228c243850700063cec03487af08360e8464a8fab123a387a099c023207e228c00181d3004601ac0348021002e3e643d28113025a119425788af088232b47d2888d103e38ec26a87810f0e225c3a086af09d604cc19a41a3834623ca012c02300da01a42bb8249042e1eea011c025000601b403482490046085c2fe8f3b117a135c2b886571f66391a011c50700060b2c03680690492005c0118119043d1586283800300da01a400b80230596061e10f8248804b0094001806b00d2072c0c3402582320092143c2170aee0a1a012c4650006009432b81d50b66147a012d0e909460092283c06d00d2092a236c0031e7611362cf8870839307d405f41c58cae0cac7974169822e3a92057c1c9015e0712099c1331a9e06d40b4433589fa000c0358069066a074c6644335881e0cd208cc00300d601a40e58118889712942b04423826a0b543a341bf82a6000c0108017025a06fc0e98a3a86d707d4803434588060e5219ac4d509d21d4c7918bef072a108c21f428d86620a32143c57311d9068e2b788fc830b0ae405fc331015a169c14a405f8662169482f4025830201ac0df849d1f8e4032001c00300be1ecc02f8507017e0cd401288a70c0e3fdc0358069030a05fc08981270ff63a9442441858ae2229c5f087890e2e06f41a14025866a0094035849d201a06140938cde817f068c02fc003004a221c05f805f10221f0c3dc84a3024e061202fc003004a141c26b844b0ae211343db846b1f9e1e2438b877f1c7e0a1c3cf806d00d6017c2d98ea71c860dac27384e5068a2dfc151846c8b6713643c8444d892a3b6426c887f0f21112e26b8571066b0094251802500d20f3a143c46b18c50466093817e817f000c01288870a0e02fc3dc81150232044c1ce84fd066a119425184950f861edc3038fcf08421e2438b828706d61134225446d9d7634f2226c0db01ba3dea225c0730cfa1b041a181b503850dae0358069193e1124661428788ca3f3c3c487170efe1d14303879f09fa01b4034844b089a0d0c1a081b301c2070c35f86bb0cf63c34039828719623a8463c836b1df50cd627e839d00d606143e183350f6e37e47f287bf10fe01b46bd433580d601a42358fcf1a9a331c3c48717068606cc06d8d2f038502fe1748003004a221c0108017017e0cd423684d70ae215843db812d08d6349a2b0c06b00d20eda236c887004a000c05f806b00d211b219ac887004a000c05f833488db1f0c5a68186866b01ac6fc82e900d2135c2b88335076f07340c3433580da008400b812d1a4234547f2902e817f0edc23280bf09ae15c425187b707761e9a05fc7c309461ee2001c025110e141c03580690042005c0a980bf08da04b40b28f470ec2144c24a80031022233c08b8d0b1a421124694400380d601a400b8153004204b40b284951e8e144c0368335022e000c68a433580d201ac00b8153004204b47a381bd066911b605f8153004a141c03580690042005c0d1812d02ca3d1c3b081bd092a3344453433599a21ffa0d1c887117902fe064806d00d601a405f87a5196e3e94232833508da29f490181a3116d11b605f806900d611b419a87a508ca1e42236c06b00d202fc3d2846d02a6221c25684d921ea147c7e587e488db02fc03580690f4a)) (q (ReplayFast.packedGroup 6 0x25d42d1875b1d720e0c1e9852323021364853414192c201d403c8219070e050210cc57312f905064b0807500fe0f2a03ac5730af601e400c895709aa2cfc2d18141216e0e341c2857100ea00ca0a0c0790032487c75c82190bea13543968b3f00eb050408f807491db045c242856a8e83195c72345d789f6132a104c20900f2265447685730af61d02104c62500f226544b6820911da175c2bd8a4f090a2934529c57b0ae601e450f8f7d116e2bc251dc2cb0389175e03c89950ae615ec52985d708ca121464c8b288baf294c2bd857311da01e44ca85d70e83293459445d780f2045c3018e99219e15ac3c085d703ea1d0451d4a5380f226544b6857b11da08243128a4f9cda293624a8c98948316947344a3b887e0dec90f4a33892a201a476c079132a23b410b8a330ae623ca519c07911da07d44b68209132a15cc486860312fa15ac72181170b5a2de24bec96309ae25f2476c8ed192e01e24b6c6210bfa006431985330b3a401c59d896d245242dc516874506e22312104c14500f217f400c8a330432082451d849d08bd28ee03c8a33041208640a285fd003223b424c845e91db01e44ca85730af623b45a24a339f7a01e42d1814500f2153c4ca8df908ca15ec8008e42932b18844ca4a2d8432082401949b19e7242dc10c8032932b14c483f497b804a312a4b6c5fd0c6614cc80e496b998e349c0b08d788aab00642aa83850a0d258684a807892bf3a643c487170f021c0c64d91d706811a26344923b16b524164828b5d08f2258a482c48508d625b247ec4d3228d23ee4bd847d12c123ce52384d7145523b626b8b2891c742e45cb48d983e2165a467c8bd063123360b98318918f453c5b548bd85ba052c08082f6914f135426b8ace9147121424089128f27016c87e43b7846a187c092d18f21d501e62bb812500f218943c984c5092a201c3c9857300f2049431283b713022c5c2b988b7090a2dca3c9c62500f204942bd83b70f2625543018119143a48fc0b48ab48f27049403c84950c42006411a9143212625fc117853923e2413c019869300f60aac1e6805b048d0ede24c81450eea131403f83b68eeb12645fd468988f211ac4b046758be644021ddc2e523d906265e286a8824b049431284c500f200642b98b8f03120cac32b81d306b60d8419982d1019e2dcc76384ed09aa2e7a0c4c573162e06243448980831315cc80c81cd094601fc526818916e6044c23583bb15b911c62518806824b01e400c867508e22bf403c84710af604944b08b5b0d1311e445b4125964e128c403812488e301e400c84710cea121408c8689141a2c1408b83bb15551a2624288b688e301e400c84710ceb23a40e282d11d8e106c4bf44718af601e42388aef024a2522238c67508e225aa33ac57b00f20494599847188d622da092c1cd046a187c00c9143094601fc0c481250ae222f418a407980f215cc5d486750d1201e45b580790ae62ea408c8a451712181c33a90851f9e1e04377847112f605a456a4471846a01fc1248d5d15a908de11b910080eb064c03a41198c3e406419782dd0032312c4158c0d046a0464225407980f2406419785730032312c4158c0d0896233416e861f046a04665c291ac80f301e42b9811915ba29344c0860302d22dca08cc0790af618942388689023228744aa860302d22c9a344c235170a187c00c925f212625fc2f685f50a7214f43449221031e40ec0f5807b04921d1c1e5447180f211c44b58a35159a180c0b48b5a88e3229c6224079914615cc2bd86250eea11c488781cb00f21e4c59947758ae623340e580790ee91e4e11a861f0656072c03f803f04920b2c84985f30bda177c29e8793202e04940d747758af6233c4634079846a187c00c81450eea049403c817e919f08d446781f5049201fc7e68b32919f3f3464d8acc9147228c2b988cd89ae2dca463c4d71451230671c83409147230445388a29183187c7fa857b0c4a22f45779239116d22f603f8f6b007d22de74c87890e2e390c457c5c90681229e23e91509147390c2d4897e913f151c34b489b949e46b233ac57b1685137e26f84710ce922662b08f94885710ac3c34897942a135450c41d783ae307a246c48d1c2105560aa90d091232bac26a8ae6911b07d45c1418583ea0612443cb4909ae2cb243fc1c51f0623a2438ca6d09ae29ca433ca2d09ba138459848498dde4222422c331184905a62428168907734145e747ff84b22ef21aec65703a60d720dfc1bf157229ec3078b4f165a1ffc41d8b408fff135459647218cae3cfa0dfd23f0aee15cc5a58b3d0e4211943ff846b037e2ccc421c1cd09d6146a390ce430b5216b46ad87209077210c384883a90871e743268fdb0dca16a45a98d5b16a920ee3078c4d1c3a062c12784d7169247646508b3916aa10843728527194e1e5241ac2d90c0624bc71d8ed70f021dfc3c48eab036a1c0c378871708263874180834101c22002414c465100d208e3ca86e4903f29b42428922902311944b8880783a626523ffd24b247d1fee0e681a91d7e060a3fbca6d0fcb135453847d78b6e16e406747cb80722f523e1c2c5059a033a3dfc0df186d1eee746920e8f731e8406547b79eea3a2c0fa81130f65108e30a84228f6723e483180be8f5f2d142698b3e81970cc406544838492120c12247a784920914027848381e2) (ReplayFast.packedGroup 6 0x7244fa87d10c0605a217cca9709ae2a0a0e4c075013a15dc0908573153a072400c824712fa22dc534424780ea15dc0908a9709ae1f420e4c92b090a2a0a090c3cb0ae615dc04e86250a5a0724090910e839314b423282f9079618242bb809d048e28a45ba81c900fe201c2e541c9879615dc1238b7505f228a42968609013a1a245198afd08f616b415c82bf170607244e542478a5a119417c83cb0c1215cc2bb809d08d614d4497807f100e050c5c88a35048e2c1229ac0750d1214d44b889948a5b0be41e586090ae615dc04e8075118e181c03f852d14522dcc75087990c5207d408981430f021e2438187170cb62c443d986268cb70cac0e588a48a5b182426b8a4511ba23845d58ea10f3218a40218437022a1e0463c87030a5a14ac32d86c504022b543ef8bce918f231c303492f813a128c1e586090ae615dc92e8bb500fe201c1238b168c0f0be41e585770c0e24bc5ba46078aee0f2c303892f1305181e4ba892f033514d692e8b7312ea2602090c1210c0d0be617c8535079615dc04e801913262dac4b18b62932715dc04e801909aa135c5cb8963850e23fe29d8381085e486217cc535013a264c23288ff08ca0f2c3048577013a01d400c86890c3a258c4ca8b75045e25f417c8afd041e11ec15f89ca932b13542428972932714d41e58577013a00644be892f116e2c624bec65703a60a1c47481c50a3e0e04910908a925f16b44974535879615cc2bb8b7307962ed42b985770a6a12144c085bb0b5a10e40938d2a8a6b0f2c29a48ff839a049c6ed4535976a16b472143cb813a412c04e83cb00fe15cc29a88ff12fa0e1c23283cc879723fc04e85730a6a0f2c4becc9703ea3a844794535813a412c29a462b85b248c229ac09d0282027400c838720c21d6c2d18eb9070617cc2f385350c5612544868e1a8c5723fc2fe85a3013a0e1c75c85ed0e82325c0fa86090ae62414750819b132645945074121828618aa035c121005a01aa4b8c61d12c713ac291490d8326476247fc09d11f7085c64b48c7813a128c74448c1a0960272390c6571e25172e57e824785aa16b423d905917060ae43cb81f5048e1bf465d454d86520b2c39041438c3a00642a6822f07020e2401981430b9521c6541846b1511210e2f485f321c51f4603a8577150518ae2bb862a8c4f189c560462ba10a231a313ca8316ea3f7c4e544dd91fe13745c546078fa223ea143c38d042a081c14345238852460486042f9865e2c5428582f902561e4465e450b8bee0b848be438d865e305c17d812b0b650a1e19785b3004a0bda04ec287013a189426282170032168c90f838d0c5511f630386091515027603a8625013a15ec0df8213017e0ae41658573050e148c3048b5108f62bc20fcc213017d0276143847d0af6142c04e862708ca0a1c291884310e21214403857316a226fc0fc8af08a1715ec14385230ae6142a421c573156d148e03a857314ed142e5a889bf12c62ada23ec2870af6148c438847d0ae62d120fcc25905aa38746db87050e060af473e86fd0e1e19740fc8303068610e428590d08a4715ec2918a1509ae286a291c57b108601d431281bf050e1e6475081f50b46153c2918c79086e21c62b98b28908701d4438481f950a135c54c4805842e2c523fbcd3b1fcd15566578cdd1989152e68b87948903180c3264287921a0f6448680290af60a1c4da8a1500ea29b44ca81f51eea25f45954287850e243410b8994850f12042bd854b0c4e0a1c0cd898d22ca281a23dc3411f6a1b92143c54b08d6189c48684810af601d426a8439050e11ec16a82ed0dda1bbc71f870f0aaa435c37289c08aab14c400c918515d6168c2aa84eb139111ee232881f0fee210c53742878c4a25c45a3847b13760afc40282868a9712042bd80750a96263450389ed057e38ec3c487170681152e48684810af6152c03a899914c60afc2d18f3903ea23024e4cf39230228b22a5c54b1d4120460c58095241d152e0fa85488903152c232890d0c4a204424089c9100e289a4e4d07b0a91120624084650dda19844038625168e26ec7ef8286902301d431288108a97265448685310bfa15ec4e48eb90a96135450c86350e82135c86d49c983ea17f403a8ea11d72152c26a8a710c6a1d0443849958a9224324c3c6ed0de239c24bec6ed0cc23f7c55749758c120b5478d416982d2297a4b1ce3b1d063f7a4b0c625037d243603a86250af606fa476c5350aa9161e89189c88aab0e1475c44df80a6015c0d743cb8ae62432104c5a30aa902762b990de80f30f4c7a94075841201e42b98075013a4254515407580ea01e4104848507960b7410b8faf192e294a1e5c2090ae6258403a8485079622dc50743cb8ae608244b08075090a135c523807914a6086632b8778841301e42b9857b00ea08248038b3b03ea258430188ed0795082603a81530af615cc104807912c2180c48286290efe38fc10c86e516f10f4612c92331eda161a10cc153120a180c08b81690ad607d464b8ab680eb01d42bd857300f2086459d909507970e1c594421980ea15cc4b0857b16522de42d6820900f20e1c2b989630af62ca403f8b5d09be0f445b6407580ea258403c8b3b0a6648a41c390070a6615ec2b984d5167e222c5e682b11dd905061c3916680eb258403c807502820e1c2b980790032459c4c385ad09aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46612285ff064e0bec73785f10bd617d416f8f951156249c029807d0bee08cc12a89cf2092046202dc0531cde3e5445581d7064e0bec16f80bd00fa0b8428583c5048a016c65a838480b717ac2fb823300b60952106c09d16d1075e73780bd0bd6283c7a281d7041a12b423f809d0fe5054623f84ad0b7613d40a8420d80a639bc05e85ff064e0bec2f885eb0bea0b7c7ca88ab124e0b2411f85f70a160f141bc83db05fd075e73780bd0bea0b7c50782c9059609a42594151813a2c945ab8e32817b09340298e6f1f2a22ac17082c9071a02f4106411987020de205ec2d1059217ac7a285f704aa016c256824680b71f5c090405380a6016a026c04d0102012c17d40538be218dc02983271cde0bdc1208177242d016e029805b064e04647ca888516c2090411e8177136a254c0408f41017a14b4262411980a6016c45582870232265458a8805047a1b9a08cc8ab050e007402983270232020406082d1067a04fa029c05b00a60544474833303ad0546029901908b23f4c0a8445980a63df4029805b0c420b745b085ff17c6138422c44b38b3e220a22cc05300b63e542968fd309890e968008ddf1c12332c6ff8e0f01ba0e92029c053038a23a4154805b03af3a1c19381d7019e08762778ec680a7016c02985f11102189c0a8c4b302a1014e4558053043a0c9c10b8992885700bc30e887080a7014c440805b0c4e12cc4434053885622ac02d83270e9a072c0938b15145205fc1b0906508ae014c0d485b308b20f84617474d85c217ac2fb805b0c4e21c2231c5f50bd617dc88b846307c213da2cdc6a714320ad42cd442b91561d3419382f70256048c02d85ff050e10ac31384c48e9b22ac3a687a4822304446a1474d85e60b842f5805b064e0b241688f450e9a072c0678f7323651e9660b85eb064e016c58a82fb02463d143a6c5eb0bee21c2373cb8509891a4633586e68c4f18647a244e1811a024c1fb42b385660cf21c2c13f120242d2106ce6f04920b7c11c415189121a42085c6330a7240f4215803280b70c9c02d810b132a266a08cc0ef133d042e02d810b100e07141208b15095d042e02d8327095204640938123025605dc7c2808101820b441b0813f0c7e0ff41fc820d0215046602d8327110a0bec17b824105c204641b0906502a2060c7c24119839603ba085cf950679016e08c8fd300b6046432a810b10fe12aa08cc05b0952195c08584ae80b71aac08c805b070a020c10e405b823228a440390d90d22233c02d838f005600bc1b884e10e9a1312270ca290c4e1e9427081648f4b28a46b889f689c3233c08c8a29100e189c02d838f06de0dc43d2819709a206fc27a857b09c1233e19382fb024608247ca88879ae206fa25fca9509aa2a1a08cc4bf119e195c80f83c3110e0464262488792c2221a514c1272491289e54384d71535233e0858469078606fc46784c48217072c093810a943746fc2cd44e189c2338c1d68e0694333bb42cc833d12010eae1d58cb0919f08d44674a0f847e4022462c59f1189282604983e300d528062f4837893ff167c759853f056216624fbc96112b527864f0855d0abe38224f0cda70ab636c24e7c23307ce033c4b8890087cf1f5c1198c3307ce033a1d5cda7075636aa441c8830b2927261f3859285630ac413449bb8b2a165c049806c936b0c9c32a8360933f05dc17d410b864e042c1ad42799b1a33f413c8d9c933719547a291130bd6075c02682f4932b0c9c3558f4502f617ac17b49938b460e1472d499187b6033a467c32705ba187c467420d8e8a0dbc106838e82170bdc085817e89c315e45c984e11741075e32b81d6931f17d41bc498394ee15bc53a497d883213e24bac4f912e3033419e47f3964a1fca4b1c635199d1cd673085470e6924de05f80cb054a47ea497c0bf071630d435c81e70e8a4604621492d83ea0a02495c99b09ae267a486c9e109ae273a482c37b080923ee5848af891c342945b1903291bb263c26b8990918f27fc26b8a00826f04dc18148c1898e3c7a45cc4d7141122961278e1c90e312cc8be4863986a181435c482b94ce135c532481f958a135c56c47f38b76385a285c5eb0a151f7e15382388fa3038c0aa40a186520282283c32f105511364768506861718cc22640238a7a008a085c30b02151e6630688b88e9b17fc3a6475183721d423c4c3ab10c50e9601d83a487ab06e41ea41d1892a07423c3c90524351d86765920c8d8b0a8c7ec421d843a0e32313d0f9029a0b8464944799626135c580446b88f211ac242893688f324d423c8aba8c0f17a486242938b4e02948024271852a09c414945cb819602fc138c2c504e115ae6dc85668ac30e041c487608a6b18d43f984290f0d14b616e861f046a0c642ff81472272158202cc21500b20bea23ec07f024e196a23dc58708f62e6c12c88a688f72d9c12c83cb957a134c55f4383951e42aa123c381079901ae2d9806a83930f6c871416983a64784081920e8287465437241418466048634990c0813b02740a1812102820722090c09d0ae6050c0908075003207241238169150a27dc4968117090a13545498c970b4607d41c1856b121a11f2123c09d11f6050a0e4c573024201d440f81699182050e09085730aee027403a8a9f153a05a412384a302862a244388fcf0efe38fc8668c8e82d301d409085771256) (ReplayFast.packedGroup 6 0xac2fa8f33050e0b7c00e80e50099042e10782b2809b0bd42418239009903961c0859f07c60fd2015c37300b600ac42e8c1701ca042c19b844a821708ec2b38dd11801039629d802b10ba305c10380e5047a159c2dc838c81cb00ac29d885d182e0bfc29d8151049500ae014810b0056049c58a81cd0352314c0bf823d201100ae1b9812905f603942fb80290242042c12a9009056a08f401586932092132c088412984aa402415a8371209207246e882df05e604a41c0804c8253016c6e8824d02523002090c6531e91044602d809d05c2053419b811121d900ae00e802b0565042e01485ff0242305c44082f7040e0854091853502160a1c0f58e8d011a06ac30e86911e7a210a085c02b0215048630e80290bee0cec193812106e7006414341218c3a17dc170896f170a0ad40908371803a00ac15983e30d710cee27590510a450c9e09384990ff501661b88577249900c6066833a8053016c02c803100b63acc0148326817b02f427a8e18864f0cdc6fb82b18562135c2d68326856316b48214129841e172a014c0310a7600a41c082b1208a04a2014c03100523acc04e8373037e15e489b43738a7641121b8c5af16e50ac629d8a010ac507262fb898e82530dbc1bb856704aa41e460b8881095a440a03bc4410f110166143801f803e2062018c1c900b60de460780310b763d2430b863f07ea01641588287071e04a403b42b183920de401885bb0c2e3d2431f83f50d62303c02d8337005e0dc41b9838121c6033420c84cb0562431c6fa88670af22382158c121095500c6607805b0bfe0f3422e805900620a1c1c78077115a04a2018c031005e0dcc43182b088bb167c7d08c2d08570a1c137c53f048f09bc123437980b60cdc0e48c670bfe19641e688310b7637441bc83f30856220409385f70bd617d41708feb09961064871442b8392016c40c81d9050e06ac017837107023a34215845c86f3118c44081270bee17d47858379050d118e02d8819050e14ec88b83fb895a0fea0e4c05b01260a1c1f183e1005e105c2e085bb1ba20ad4231847d0c2e072223ec05b0cb2295c41844639d1a0fc491291d11fd511764be84ca88b300e43df40c38182030c2e1433d8b7601b42c7858b018a0cf222ac60f0c9a235c3cb4129894e18ba035c45514123cf4094806b040e27fa22ac2151df1072629d81c885eb09343ef8248825318cc17d82f5025217dc2f585f508a90ac62cf8bff0562164a22ac5ff14122312229d2411311112e6ec85cd1be10dd62dd837487fb167c1fe43fb88fe37ca1f3c09d079b18cc3be4375964a37da11cc0c104710ace2d9826f05650d566f683a91be10ace2fa82470b65016e02d901900b6014c03f82b314510c9e2d78bae8567016c029849d08fa014a134c7d70acd075e29f824682a33bcc123414184d2220a02dc05b0282221443f414180b6014c0a08207038a3a1c0a880248283016c1938c0d10fd016e0eb88850282014c19382f70bd63d1402d88ab042a16cc256837482830c9c0eb82f705c2016c44288ab042a16cc029850b028225c41598f8302920d54231414180a60c9c02d8207041e08540eb888505ee22ac2d982e10a1617ac2fa85f7028203340a4856108c505060a0823902a204fc1aa81cf1322445a1c6c269048d05062b4838d028241e21c6c56905ff1a9c12341d78246014c0eb8fd305fe12b400c8375113108ce27a823286eb0e041e343179e661caa17fc05300b6081c10a81d702460bfc19983170c423f4c17985ff003201d444c83751eee2da4278807d17ed0dd63198b251ec10c5e84982350ace14ec29c81eb0b810bfe0eb86210246016c1798327062a08ec11e83590c6e0c5c00c82fe862f0c9c02d81d70c420bcc18a823b06b218dc480820f046a08c435383170246085410b82070bfe114c19e85430eca0e3219ec53f137607ac2e142ff840e014c2ff87470799091e1f18bfe83af0bfc02d88ab040e009412381d705e608542ff833d0c6a13ec45a8197027e26d44ba862306ea132a1c6c359071a18dc1ba438d920204fc0d083fa867b016c1238217067a23842b788fc867b44cc2b7800c85ff0bfc02d88ab040e009402981d7071a46e41f0833c871b18d410a88ab040e1e4401282f3064e17fc1f087c9099606740cb845506c21d9431f83fa85ff0e3435582ff16d10e3602982ff07190f6e26b8bb0871b126c5b44385974213545bb42ff85fe02721aac3c504950cf61c0911685ff016c10a88ab040e1e44091806d0896014c12381d7041e0bfc4b886b70f1a3ad217fc13f120219ac17f845d09ee3d3c4e442ff867a0f143a2859b0495091e02d88ab0896014c47f805311a217fc02d8215040e0bcc45581230896042c23f84ad0a8e075c10784f5048e02745ab8de70b9238cc8df8df2848f18cc12382ff0d6e0d543a28a1a86ab17a419ec3e306f10bfe09f8901039e1f5c1f38566848f1d94882410b8f221abc30e810b028225ba119cb571c29075e02d80531156112c0a8c24117ed04661aa920e817b02f426e856f20dd02f626e856f11c5016e02d81d7017d016e0eb85ff064e0bec73785f10bd617d416f8f95115602f449380530bee016c122811911fe08e465a80cd027e13e40cb84cc8233075c12286a700a639bc2f58f4500b63e5405e807b05be0b8408c8239196a054415a89011375)) (q (ReplayFast.packedGroup 6 0x59419981cf048611fc2568ddd198e04e40108759044a353401680dc8273331c6ee8333067e04e46938311006e122c1f68f8b04ed0a662f48522839f059419980ef1fa60cfc17e822d045611fc2568ddd198e353409c80dd000a35e206ec0dd18ea0e740cb81a1039e359468380cf0696021c0db803507fe23ac14e82991c2e37242c68db8827337746a681390376385427c8419091905967e983fa8273353466382fd02ca349c2de80f702710ede4b386ad022e25a2077c0ef0cae0edc2e18520876f074c07742c39b4e103c6d740ef9fa612c486c832b076e13142ab861f046a122c07782c31f0a162c84b82e522fe06ba161cd790b2636b466382c301b60b2c8e4809b1b920ffc4004593836606c46a6918b1ac90b0e19582fd0b260892077cdad06660cfc17e834d1bba0a6c1148f430dd609dc7c280ef0dd109de6d68ddd0536331c12180dd058609cc776901704ed0ede1db84c4853f31f47b5829083c3078414f86d88b27462c2c940059ec6001433f413f9d0a32e2052c329027e3bac19980a48a8f18842a345cb839a22c210ec1c5043a026a2e1cfd3095d152e2a5864c8b8317f430f8b6f046a14c48658a57113516e62998bcc8b6723ec15f85868b373afc2c9c0210351005e31d80170be614b22c7cbb316f9029605280ce8b1700840d7456b8de61bb42038661050620447f44563a1fe288a2b0c235003a13743ac917f0491151e1728e2e8a830cac1898901027e0ab40cc82908a7f17cc417852da31622d2276c59f0cae071473b809b07be118c76343a5838a13b404d41eb803a2da41d2853f07120bcc0f585e90852122c27d41eb8b3e07ac296800287130e240548f5c8a7f09bc29a838f1ce514d62cf83e501520fe20f5c59f03d614b664881930215146e31a82350a36462c45a861b0bf6148e2f985f7113503ae28d918b003a03ac26e816b2235146e11a8519a12e0c4c37f8d5e89bb0b9408084dc8a1715bc52a45078c3e17d42a388cd09bd030e0618c00894f14e4253400399062f344459119000513de2cf8c8307ca0ad2276c4ed1d8d138626b891689bb08d484b405780ae087a253c61f093708d43eb856480d318cc03440ab81560e2420242af855e0ab418a418d8b4e08143a2818d0f41122e01682e3045a46b223ec06d17990cf63778703067911d6056833111f20f8c0d541e7843e079c4f344638b3e0fe42c98bff0146000a15ac2b50b2511761f286b8889702b432b88d303a629221d2c0ad0b3e3d4419583a523bd10b62cf83df07e910ae76d835a83d7167c0f543e3820642ea1d2c1cf05960e2c13180cf07be1ae21c6d0490d710e062f2903086f30f942cf8f6886ef167c27b8f4f24c10dd6080911a86e7269c26b89a486e3074c056920f0b4e3fba1aac0ad0b4e074c195854d23be3d4219ec65d0a323fa217fc20f179a1c242d482fe865f41640a88e94865b38fc378879885ff1e7482c42f58b5248ba179c53921250b7e127831c84ab01d412a42dd91462712123c59d048d0ace16c8cd8850f22f40a74247819a0cb211ece8724d2033a10ac4130429081e195922283930cc44b141698c0a175a0a3c621028e10b202ec0a700b904ae19581cb06c1048e2fe854f0bda192205ec1d302d21eea02dc2cb1e2900ae32b922280531cb434b401f9676027200ec01d003e187402d802905ba08d418a8773003a0b7402d861d046a0c547ab852d05e5007e0149019003a00a430f82dd046a46b40138506803b00ac01491e3005602f430c8ebd0052122c159805b181e0cbc6068c4b003e0a1c80c82dd003a00bc22085ff093608f4091908d05fe18dc11d8f770b760e942dd82b11e69048e63586370c590396320908c817b00ac607805b065e00a42458c4b181a04ac103833b003e0acc143908d0b7618fc0e482b10179035625591e280570cbc0148f4105be493c01584d7175a15bc5d8402b80b60b7c015832f005230340fa848b1e82493c10382dd01aa17fc123833c805700a4245802a81ab0cbc16f805b0052122c80c8c4b1e823034095812303ea081c07280d4839313ec1f084d1033a0fe206ac1c9164a035417a856f177645e42a942f581aa0bd46c9856f04b22eea06acadf176e279406a8bb8867b428c26a8ba515a6276c5d380d5857e035217acae30ade2b7a11ec23d05ea020219dc61b0ca618b2193cb5f16f60e4459642ff84963dac18d404d809a2ee217dc4950a350bde803809c85eb2e8c18a424788ea41f45ed40e5848e0392179c2dd182d039603680e4848f1dcc799814b23c900ae16e8c17040e312c09581230b3e3cf4015824712f50b863eb8eb485bf01d401442b58832253a159c32f00b6007c21542558ae62a72107cc4d041e3872126c4d715a908e655484d7154d003647e800c842f14e483c421581fa1d42107c24f031632820f5cf7307ca253a0e4cb1d0ade2c6a0a8c4d90b5221b20a6c2ad0ad504a605683810809049e2cf80a31cf20fe41f28d8e8223013c0404029865e00a2085c54100550396123803280d714e46818eed0b31013656f825913c900ae036833d012226ea014c05b009a0274014806b0e860cdc015837480d700ac026805b066e16ec6fb8355200101360148633009a167c82f404d809a3cf4143404d81ca013460b821700561312026c04d24d601aa026c02b0bea3ccc143801d0216) (ReplayFast.packedGroup 6 0x96e6058ce4849736046bf824786d22162118cc0b19f108b60a98f870cfa1b0419f81c105920b4447481cb0b7e10646c185c71b0908ae06d80df1aed051e0498415013505068129267003a18cc0a0896d000905060a0859d216d050684a859d0a66050419991cb1d2501ee165809b00f6051c115822d207623bc20a8230845b01b4259422b9de61a9c888842c828f0b441f4801b1d1a026c1958055085901ee16883e906563ef40a38e8d045601ec02a83c884570b441f481d5028e3a34195801d0c6604b403683771eb217842fb8317045a0c6c77181a883ab007431988e903aa00640028ebd038a0b44771809b09de08ac11982fb098908ce4748633038a0d24092422b8c4214e424d41d591d20ccc2a681d5012608ac118c59f11b108ae06380930122308a0eac657025623a404d823103aa153419986570b3e08ac46c423183aa195c290851f09321054261422b8832147a035c59d16760f644768a2d023e06bc1f7806a843f415432e41c99d7a017a03ec60f0602465474a405f846601f41158ae9166a16bc118805f136e068c59b852915620b5c1f5405f846201f459a85af043e2ccc0e4805f19aa090e2dd8c7a839308ac57482310caa087c59981c9165e134c5984231967201f42b98b3484572ac403e849f043e2ccc16b822b23b619340fa87950f3a1c0c38b831d0682093c15c8275136e1694146422b80fa16bc59a42258662420210fc07d0ade2cd203ec22b00fa2344574407d845601f41128a6e80fb087c599807d0b52155c449888f046208ce00e8a16846341643ce87170f2e1bf43ca86ef17060b5474591b506820d0c0fb81fd1ce21cc40d991bd01ee0aec35288390cbd08ae10f8b330aee2ce2112c33b1662135c590421fa12a0f644db821f167223445748a6f0a62096c15f801d142e07d45e3421f94de01f42d49207003a152450b81f5209a3dd203ec21f167201f42bb8b3280fb01f443991d307b2087c59c807d1f2e258210fc07d0a72411203ec07d013a2ce203ecb37003a285c2ab8895043e2ccc29385ad044a07d40fe807d14de0b54307910d0286154c3ca8f2d0dde1d9c3bb86cd1d1645d41b680fb183101f630b908d23c608d4758865300fa09242b28175105d089630b801d142e22545c18a6f211a478c11a8eb10c82194c6cd807d0aca0eec283421f8c2e2cdc00e8a170a62432c2b28a6f04420b540a1c60f02860c0210dc9f309ae27ba10ccfb10669082e0d781ab020645fa0fcc3f907ea02a41c740ef947603bc01484be81df03bc4d04029944e0f942cf8633005229ac3a08ec70bbe118a075c5d505be3292014ca61003a27ec07584d90052289a075c0eb003a27ec16b91970ca2093c3ca879d0e061c5c7f4818b194203bc4d080ad06620e2c83181aa81df2a945138a870b5a09cc26a8a95003a27ec077802883d71e2c1238eec839f07ec29240ef934203bc3ca8a610e06479a0b2c32b024b195c63940ef89b213ac8b0864a8053298407580290f2a03bc3268aa519124582014c2d7230220fc38187671fd20c740c5824f099a133c65085e10bd217cc2fb83d3154a45d41e88aa11342086c065820b005103be530864d0ca2458426c8f6e81d716a42d685af154a356c55140dd8c3a32f206ac4010e9d02f677e8ee70892103c3418ff280fb01d400b40478d9a06dc07e9214802f011c00284ab00fa1ac486c823318ea187c28c801701d501f6255807d098a12ac02380050c363a0432080bd1f0a45fc0bb9188817b186c2378e05190a37f41b28dad05fa0f0c1df8e170dfe049203ed1e321b2381469383270ac648dc1c8923c80af045c51c4051a24a4192023c23501aa1312002c005008e01d42e08050808f01d402380050bfa0a647e98057095e201a02bcfd3096243647e9909504661fcc2998002808f08d4002804700ea014610c8fd308fe12b446f87f2808f001403a8fd308d212bc11a8231045a1fcc299859d028200fe16581f8800b3f4c0028657007e015c195822514760e940e281d30aa2166c05e809b09da11cc0288ec71d8200b407a82e509ba106c20a821f06320e041f981cf1b62366c7078dff1b9627841b380471965015e01f80050cae03bc7e9805700fa037419980cf038a0b2c120834d06920e9476381a923ea13b420d84151d1a363c4bf80f502ca073e03a8b2482cb36c46958d9b1c1e37fc6e589e100860d9c65941078836278206ec8e90009015e0028fd311d2015c1a6834901360e94763859b08323d1c4bf807508a5015e125803f800a13f41168235007e419c1958a3b074a07140e988e900ae10cc11f859b06120c3c05e847309da39ec2fc8c31177e30843e58bf4807f00fc11f81c4807f23a411a8fd300ea08ac0e2834d1e8e114a002cfd3000a11fc256803f22fe041c0818075116a08ca01fc0ef1fa612b423f8d27000a01ec06e8fd308fe12b401f8c750c3e450c11a848b0ae214fc34b40dd9fa601d423f84ad03d61fca01fc4f5076e3852002c0ef1fa60e74002861f046a00fc24582cb0492015c0e7400581de3f4c1ce833f05fa03740b2847f095a331c0e78225069a00846bc80051a9908961958313231605ac1ba41cf88fe12b4663833f1a4e00dc6f9834d1af225ac2c98dba82cb03741658fd3047611fc2568d9900ea44dc49281fb0a1504e6929891081bb03bc7e9839d05fa))) (q (q (ReplayFast.packedGroup 6 0x2b414f8277055a08ec1c54277840a08448c9886284b7186c31a85fb017e032c49b82c5055a0ce457d424b8b5a02fc1c581f5049e2ef42a98e210ed1091e2c388fb045a03bc115423d8a4e154c2e98584846308c4155838c846302fc228838a845b229c1e5422b803a43ba003c58720b208743ca8797121a1c0c3b3852722ea3134003913e8453277c26b89cc843b183c326820d8f2a1c0c10741f19eea07d417b41c183ea061615f8bc6830723b4516844c82ff161c47088fb21de42441c1415187ba1f0a0a3d025015a0cc42d282130a6e09c2015c02b15c503be07781130cba1bb437786610e1e0e845e740ef815a0cc447c81ad037a21ba015c18300562c7407782b9028e4634127838b02a1051e077802b163a051c0a8c2bf13d1051e0c280ef80562c741a081890e1e1c0c5e78fe90316093c0fa80cb13d209645dd8ca11dc102d605680b50e1e1bbc381865d20ae3fa205ac343068206f415c8c25017e062c670402b95c62dec05a80ef0b4a17f419484d5174a00ac1ed40ef816a03bc5d2801d09a60d545d840ef96f6060c17480ef016a0ca40a38aa30c1e0544384817f189a044c91b818b1e9905463ce864d02a2193a0bfc0ef028e2a8c16c80b50dee1c2417781c11c3903be5db8bbb0a4e2dec07783d31776051c55182d9016a183c372879509aa135c3bb8ba51762107c1b884ca81df2dec5db83db1776051c26a8ba502fe03bc2bc842116a62e5427584951c6d05fe5dd8769164a45d2077c52715460b6489e40b5830607c40e98657065627a417480ef176e083437986ed080e198410e80b50b3e47840d48e77012a062c62b817f049e16649318eb4843b27a45dd91e715c508360778bb7028e42245514147828e195c0f84147828e07c60f88bb0828f051c0eec1cb06560d840178ec6828f060c5bd81470cae0f6a0a3cb7b07b60774571865d0dea1cbc37b82d716f60cac76e8ba50c6a051c5ca91790f0e10842ec843f06f631cc5db85271ce62eea0f8c4d716f507760898885246e2dea0e0c24f065207d4165828e8307007452a40ef865617f42d1802b1dc102d60898183016a075407741838656195c3198c7320062d4a05ac65716f60c2c52a81d3016a45b47638989172a1e1c26c8421084505fe52a835d0572074c32b832b035e23e404a89e902fe18cc6398bb722ee0a0c3708e7d0d522b8a0bfc9e917762b8c12c8c592465051e743821c82472fc43eb411f803a066a05cc50b14a102be45c8a0a805f21e40178419013500be017880701721aac057839d217e047c43c8241098a168c2a7844d032633ec27a402f815e072c1ce80b9217e21e4120832b005e1134091835b0caa1312091c0af073a21e40a390bf02fe047c017834f05a20b24746810f047a13c44b8908d095100be057839d217e047c0c9802f0b4609f4262402f85920b2c0a380af073a090485f811f0326236401788e904fa0832017c02f06560d3c09181f8823f21e412081cb06563ca408f817b0351047e1ce81cb0306047c355844d098902e62aa80ae8167027459240af815e051c0e582c91aee35d42e38d7d03ba35ca057c0b3015e330c05781cb017237b475b82b682ff21e404d40b99c06171c70440af838202cc0a982c9067e07740bf920b01721c9c39486c11d9202bc0f88ec3036608a465f417f82fe08fc4f0417f8ab6332a05cc2c9038207741b480b302a60cfc90587270e521b0476480af017207c4761850f036608a464f817f198d08a62878d670b8e05d46a841f1998a384c11f82411b563e346cb40b982a60bf405c8ec3198a384c11f83bf1b5502e617e80b9036608a40f8823f1b62171c6d541f1993e0c3465841dd91de155c90587231e5610241b486930afa0f5a0bfc45702fd07060a382d11c1600642e38e0f083637ba059c1470396054c168833f00de02cc1158f870cfa1b040ee81c1015e06c40f88d631c1637bc047850f0836383470784571c021b140bf830d1b5107c60a981cb04563e1c33e86c1067e077405784fd038206c433c8f370cee1c647778ee701660b2c0f888c3088213d425a881a83e301bc0f8817f05fa37b46b08c69061a0c4408787611b4e1b2c6e241f188ae380c0378c0b0a1e34248db8d6883bb072c0a38d7502a6072c1158f870cf23cdc60581dd03e2106404d808d19e507c60e58d7c83bb072c1158d7302a63e1c33b8ee7048d05fe5f6865a8167051c0e582cb02fe02cc06d80d301be362467b808d013610646c38d8b06d221643918f2b07ae15f42c091cd1ad905fe0e5806f02fe051c0a982d11f0e19dc33c8ee71e6e077411681f1011e067420d82311aea302c1238cf483e308b40ee81531f0e19e479b8677028e072c16582c90496489415b8277051a07c412d428d981633ba0f8c23100c206dc20682a103e2302c6784277839635d2125c22d03ba054c7c386810e3a19dc1b181cb028e0b44046809b08360ffc1258d891aae34e420e81b70f35092e0e581531f0e19dc38c8ee71ae635f41b4920b0b560f5a116c1531f0e19f4360833f03821d740d88d3102a63e1c33e86c1067e1d740ee86791e6e19dc77381cb00de05fc0a382d1011e067420d8d49181633b41238cea83bb054c7c3867d0d8219e479b86771dce01bc0e5817f028e0b44164833f11d216fc20c822d03ba0674125875d181633a2125c24b0461) (ReplayFast.packedGroup 6 0x9413985b3003a43bc47d81fb031208b2064c00308f102be00180ae807f184c2d78fb68007000c03a803f1e0e03240128273028218fc0c0826f00ba26c401f80c90302356c2d480030aee037417c4181813a000a0a0c0030aee032401f8635065631cc17c80dd0b52356c04e40c98006050403a80c882a3007410d4141807e00941398003013a03961f2805d03d60822064c0030aee0be445580dd019200fa06ec03f004a05bc0018481043a1e5405087031fbd03262d482b100ba14d423e4003800603947e980c90346000c00e819b04360b64064802504b20c7438387250006439446888f281930534001c03f0c6a0cac00185fd01ba032456d40dd807e000c06e81810b1e05440a080288303009409fc25905ae029206ec03f0c6a17f419580c98caa1a12001c003226e05bc16b802502de068c05080a984b202962d6831d0b0a1c242e880a8814344ac5d54003807e18d419580a1101a000c56d80a50049000e01f802504e60284174826f00ba0de429a801900da00cc445826707d203242f08002819300fc1958635101a0094139826f06f2017429a806d111600cc13383e9179a16a40f681ef07ca079c56d8003043a17a40148315123a0912050c0c9004a07ec2cf80dd05ae028412c8bca814315bc0504119975e135c5bc40dd8ade2344066cac309ae2b5a064c02515b6167c052c12f0b1d028605084d7225d02864688b7880d7296c26b8a5c807f00fc2cf85a311c202745b488d10ade003201fc03f00aa2da4035800d0a920322035c0550ae62da202dc57d013901561958054807f0cac01f8b6900ab19541c08f44807f032431281f5003a43bc1958019013a01d459d8383070e3a842bd857309121ebc0e5806a804b009402d803f00ea2da201fc0a1000e0154783803f0c7a02b42d3832b014a033416740a59dd60d6201fcf0701420094003863500aa02b42d3803f0656488c05285f30bea179c49b81e9055e0e2c08c83530d72064c26f873520f9029602a80a5019b0f7435c40a5800e015401286351e0e028406683e101ba02943108601042224da052cf070b4e04fc16780a4827f18d40e5834b06a614b42a088b481bb169c1958635015a10a42648c25035a0d2c0b588f6819b1ae402a40a188ba0152012c0550142117401240a1800e015401f805b01922da2012c05b030215dc513860f0b1e149c56d80a1004a062c626870901531e7437240a180b6289c16c860f0142062c62687050e121cf43ce84351d2a13fc5b840a188ca0154056805b000e0cac61281ad039611fc21487c901ba0f4c762802a804b016c5138f070c6a015405680070656309405081ad0396044c0548187019a0b1c1af838b04c202fc1f0824f03ea009456d8a4b027e38720c3c79f0d7106060038055007e016c04e913682df093456040a9800e18d402a85a700b613343f185e1095a0d2c6f9405580b6161c02a8373015224ac2bb89dd013a05462dc85a9043902a602d807500a9016e02d80070bf60cac32a80a90452161c31a86850ade2772054c8d1000d016e00381a3030223442dd805a814f06b41279068800f001c05480a6829b007446340a98152397c00e8331149602d456d410f8cba1bb433082d70662032c05f824f05720c8c81c818b037a3092072c01d149502a604e85a1015223ec05683e507f102a60548147019315dc47040a9813a01d40a3857705f242bc197820d15a9029e00380550b0e0dcc05384d9015201d449540a9813a320c2f982fe814f001c02a86030b0e0dcc32787950e0601d4495820f013901564f189d0802f183430189d4800f091c02a89af002e08a4053892b000e0dcc107870901071e747ed400780aa091c00b8229121a001c4ee80830306064c218918109a213641e990a0800f01544868373002e26bc053892b003a001c46e40a78452007446e83731fb61dac3ca81bd01ca0cf200bc01d00aa091c31a85fb0c4a029c846823523c6425428c8f070c8202a466b8a370192005c0b9816f02ea44b40c340c9846a3dcc22b8c830ace063c93740a9971a40ac28d40a780aa091c1b9801d11ba0b5c4d7892b014e277406480a907ca2434003c5ad000d032602a892b06e6062c62687090f3a043c02a892b048e39cc064410f848e00740c9808f0c2e18d42fd91fd029a01544d783731256007446e818b189a1c0c387834105721c1437e82d719761e4a054c24700aa26bc26784d91a821344218842f003a237430b810f0dda3a2c08981a7011a02a40a6c22f0065043e26784d921590326886890c814f185c31a85fb0b46020c79c81830a623d6c0fa819308624604082866d09a206f4655405d832610c46484055848e3c1c02a845d066218d42fd81470b4e02b402e8d6f0d720f743e180bf040a1e844978543032613e40d68619020901767838147066230d435c900b06de0f743d080cb017e0a4c24340558c2e117402a82ad0ad214f40a640559e0e117412d801d00aa460402e926d0f71017612d845d00aa460478386170bf601740658211113d0156064805500bb08140f940559e0e185c19885fb00aa14ec02e819300661e8405382710c7e18b202ec5f309a205441c54055866218d42fc8697021e029c10880551e0231fc145805d1981032630b801d066218d42fd85f504ee0b9c0c98105019109de30b822e84b7117412d83310b4e)) (q (ReplayFast.packedGroup 6 0x60208da50006009405080af1b5a042c6d5814d1ad6065c0bb8d59073a369c00c8403020234f422381b701fa002c00085ef052e30f44f0806f08c105366d580030082369408580a1015e36b427e80251b4e0e9c20181198232040469e41198366328c22381190d750106020810b81b236aa020c00309fa02840208dad02ce05346d58da7073a100c0854167804a32c46028daa8083059c69e8041020232c2020c041004a0ee4069416782ce111c6d3416780823b4c00184fd004a399c3608a21194635640cb8d6a81a73194069875682c70a5c06741199dce3bf41ca801102750406080804b02da04620abccb1004a1dba0a6c17b21a5030e16a89871d1502be0bd812280ef143c6b5405986ca1c8c36783b51b1a015e12080c8807715bc2b9898480630e7c6d3402d804a13d44b38dae804b36ac6d3802d004a35ac0a980a11876068468a80311962055c69e803b03b2015c6d2836500b101be20b8da880b300dc0d28077011a054c0a782870009015e61c8c3b07e60d2c6d1403b805a00946b581a11a2a00c465884fd006e0eac6868da6806300b40128d6b034234540cc8d5901f206946d38403187230ec01d80311a7a05646d6805709fa144c28b8daf0c9211243a884c107e236a202bc153014200946b581d9007700946b580c9069a368a018c0251ad600b40d280a1187230ec5fe80310a2e19240b380c905123002018c02d02a63e140128d6b17fa1d0c00e839d034234540cc8d59011a36b4018844123b20f1c02b87270da617346d082410076045c2428a4300b242fc4f0802a80b319c442f8daf098236a201dc4fd0076123a02bcda7118602ba01dc08d0142027417b826900b202b40618db08063054c0128d6b17fa053c0168153004a35ac7c281a1187636b43a1801d1a2a369c61c83c700ea489c28a8daf0886015c5af402d819200b401880251ad63ba46d14031804a35ac7718312805b00ec6d280c9006200b465883ab00de33f2016c153004a35ac0a5802d029e462c0b586a3048236b48f181ad066227e413c890a8063053406480251ad6054c6d18149004e0d34018846c829b1104064803b1b4a33f40128d6b02a618842a3814d1a2a00f400c807502f211b46138ebd1b4e058c1d4822f187a00ac6d4841713c105e667e803b1b4a03240a68d15007a151c22081530eaa0b8c0b1c0190142369c1d48c3d1b5218140278cb1060e2784155841717f1053601d8da502a600740bc406f806a209c33c8f37182100ee67e806f196221dc01d8678825b21d469e406f819233f41208d8d00de1c7c1da83651b4d01be34391c280773cdc8e140259b56032401d8d3d02a6009465880a102ba36b40918da51b56369c1b2839f01c6100c1208d8d076a1c7c39c850d083900ee0a9806f004a32c401d812d1b5500ee0a9806f021200946588dad02c600ec68a412d81c6462c22080a1024620b46d38da51b5e0b0c1d1884f0a123942037c0251962054c050806f1a2a058c6d6812d003605340a8416f8142059c20d8da282cf171c6d84151825a36ac00e8027037a30ec6d1814f000a03240508af7183904b605081231b4a3e046d7812d073a36ac16180e30a12042c67e8049029605360ca8002825b06f47c281a682470f140278483048245ca037c0251962054c080803b803a45fa012c06f037a059c6d680250586369c0b08d15196e040406d81530296110400e90bb1b4a397401d81c717dd046600e812c82173d7c8e140f19dce213c6d340d19962018c7c440cd880236a2064c5cd1b41028606480f1014103260648cfd1962018c06880cd189d03b6220884e819b00d43ab40c981da0282057c3ef1b5100966b58025196102866d085cd1b55018e6d583a91b4d00ce0ba8d3c804b054c65b816108ae008468a400d8896074c056847108ea1012001c063029a0094001806304720afc00682d50142168c01982eb03ea3ce401f80cc806700340198063103e1bb471f910c81430034012800300c608e4861816e80c700941398033001a018c15f8db7014211ea031c00d05b2009401980a9019100ce006806300d6018c019802504e603940b74063806608b4470822b001a183c00188fb004a018c12788730b522e0c13a8fb680c70dac8c640338006003417e802504e6151401988fb045a183c16c80af1c3a313404482511d220074877817f211207ec33682bd0dda44846968b830a061bc420984b900c6136c50889d6815f003401287051cfa42241154033801a00cc035c3e50b3e08742d4886d0b2e13641278e951eca3872019c00d004a0cbc00e87951092231a006c00d02a20094019800d057e09cc1c1806b031202840fd80e505f100ce00680031055003600680af0b3e0f940198f691ab6167c0914033801a02bc02e802504e609bc78380e50216186c08c8389171a40ac245803282330f94012827304de167c0fc410b80ba167c001865901ba042c1c484c481bb0f942cf84f7056a178426791e9079902be012801d0006037411c80c9027e02ba06ec00d0143009415f801d06821c3c389870d0ece19bc71f8fdb01ba02840cd82590dca174c05240dd903e16b486486e50b9e19441e9860d09b214046178aca81430d043878703004a06245e781f503f60964050854902310036001802504e616cc47d80dd11c2425400685af0283182c7db40dd8006) (ReplayFast.packedGroup 6 0x29c0654025a4ba02e200dc5a91f6d004629485b504b20b642c2400b81820aac7d4400180c600cc6b5800b1b5200046d388c3002233f43918f2b033235646d591ef006236ba000c441006635ac01a800b1b52000468a8025003632c401b802710ea05cc02c8045021a356401685131b5e36ac1d581b90982037c472402d916a00b2013cda71b5a006c65883af0002345401b8025004e034c67e4027800200cc6b58da71b5a006c65883af1a2a00dc0058da9081200940cc8d5901f236ac06f80730cf21a04766871d023a119c20e401b888200cc6b580351b4e002c00080a1187230ec0b8814f2316052c14c8c4b1ab2009c00d8081000a2ff43a184d1007a36b42218daf0a2a0f1c008922719f900f60198d6b001636a401285131b5e130403a8978806b369c0198d6b1a7a00d42248daf009e02346d580c90b8e19c46d840358002345469e80f7001636a46d383690812019c0198d6b011601043528f2b1e6e206c1eb857d006a36bc2608d59033233f401e809901ae027c32f8da104e6076c12b90d51b3900d66d3800b1b5201043528f2b103612d401a80331ad601240e98f4e80931bfc6d140359b4e002c6d48369081234f401a89e1073501060058da91b4e34f401a836908120e6c0008d1501ee00940508ff3144236bc6ac8da3011e041a01ac0011a2a03dc0058da906d2102401280a10e461c9c7958e6707ae04f47f98a2105fa36bc6ac8da3011e106c61f8bc88067012469e80350082004467e8dab1b4e00cc1d583a700ae3e12019c00b1b520da433d8f231b56038c0008d15004a0d1401991a7196100d601a8dab0a12038c0da802500c1012601a8dab0a12038c0da802500923c34030c6bf038501260008d1501ee00d401280488083369c1ce801119fa00d46d5850901c6002c6d4836900de36940308dad08860d14791804080df002c6d48369006a36ac28480e308160094037841d19621ce40198f23068901861ce801119fa00d46d5850901c60f140ab80418e720102019c441006a000422180af089200cc0308dac80af05d46d640499fe6369a01acdaf1b5600c600c816e8017013c6d380491ad6002c6ac81b1010e01dc6d58093004a02840b1840300ce038c2868b7e801700c403b8dab00ae36941cf8403009235ac07183f1006a024c01280a1187230ec0678297033e192428884f30882115c69e81b3001500c66d580491ad6038c012803080ef36ac0248d6b01c6009420a80319b5e00c40da8509038500c66d386bb00f600c401280571b4a1afc33d91f719623c8c6d780491ad600d4000884f015e00cc05e806182a234f2018c05700623692024cdab1b4e009402b8da5009232c48fb86771dce19ec06f806100ee00d43c280971a7a01146ac8087019a06e46d784151dfd0336201809301423c9414b80cf082e16c46d84097880600d403b8059004a015c6d28049196247dc33b8efd0cf6037c03080a11fe636bc28984f30f3e356414b8087036e3c9202cc0011a2a03d407b812c8093004467e80571b4a00d404980a1009205f4040839d1b4e0d942018059072e278420b873f1b4501de02b8da5004a01ec33b91f700ee32c203dc44100ae03c46d240778882015c6d28da700b2213a02bc3ef009f004467e4045821221d201ac01119fa00d46d78dad000234546d3844307de36ac6d2884f0e360df201ac01119fa0fbc6d283f1187230ec01a8d6b1fe214540014035800234546d680351ab203e40d88ac91b5500d66d58dad002233f41f78da50002345421d8045006a34f40cc8d6b0a1e1f4201ac035009e36ba01acdab002233f46d681991ad600d41f78da4806b038c2828025036a070c35f8733076600d2027c4c71d7d00d628280011a2a00946d384430921004601a801100ae36aa008c0011a2a034407b8d3d01f2356404780f5019a36ac04a80a11b1a00d4027801104e609e413d8da1054a0b4c19f807700fe462c0a486af00f609b203bc0011a2a00943d3817502e236b46b5850f17d1004601a8d8d0002345406880f91ab203dc69e800f002203346d580d9007a009404b86871e461b2439981ff0402045406a87a702ea36b41de857702e201dc24940d5873a01fc6d3918b08820d12068cdab1b4e100c0688dad01aa03b406c80011a2a00f401280a101321a1c3458f230d3e1c7408e841d0a0a119c6d783990f3e17344f082ab1b4103b61d38da681ab03446d68dab01b2000468a803d004a0264343869f023a0ef40008d15007a36ac6d68da901b20264345871d080210742338c3d1b4d03466d580d90002345401e802501a22f4465840d1819a36ac0008d15004a028435181231ad605d469e81b30a1a2faa066cdab0002345401e80251b4a30148e18cb10d0e3c8c34f80d1076636b4066843d023903466d58da50002345401e8da723861a1c38f8f2306ca1e142b7837e819b000468a80f701f234f46ac8175231603b46d340af88821124019918b1a7900ce2218449006636b2037d1f71f220352000c02500de36946d5800119fa06846b5819d1ab206c400184fd01c6070c361871d0062490c6d3406f800233f40d08d6b033a35640d8800309fa00946d580e303861afc33d80d11b56369c201800119fa06846b5800309fa009407180a1015e36b41d3811880830fbc066841c8003000401accb11b5600d401283c101a5)))) (q (q (q (ReplayFast.packedGroup 6 0x14c84386ef0dbe03b407b87cc81db0214044828081bb1e0406e801d0e0603b206ec08702361e0438180dd003a1f1c80887ce81ef3dd43e340dd81ba007407b40dd818e15dc3c087032022040442987810dbe0224042828103ea1c0c80880c70aee216c299854901b9040626a859f116617f43a0800281ef031c2bb87810dbe0214044880b125a14cc2a487fd09aa200c06ec0030cae0372078c075018d03b60cd901110c1022e319808a81d3405440540e5818e01d407482e9103a031c076887b00a21c1407240ed8aee031a072c7f520222102063c0c70dba1984072808701120c8443440c781ca031c3f580f11ca62222063c0e510d2031c383872501da236c0a388f51882117448140ed81da0396072800281eb0afc01f40e9803a1fd2072c5fb0ca6039466a80710117022c04280890c6a15b40568bd302022f72072c0f1003a03a447380e51d7a194c07b40e581ca03a63fa87c70fe2021c042808918b61b74330832081cb022c0428089020e045c26a80e910a61f3c42080f518b61b7438580e519162182083c08501121eac3d187a920221c1c2038c5a81ef1ed4454884b20221c1437e8a11211a209207ac0850112045c82080e910b503c6001865701e21aac25084a500a603d419581d3008203dc3ec87c70f46045c07487ce81ef022c0448cd501ee18d42b6868d0d1e04066218eac81ef17ec03840f58d56128402984a502021ff413986570656074c02080f720be167c63988bb01ea22ca080c2730d56128402984a50bf604043fc87410656074c02080f682031aac25284a100a609cc32b81010656074c02080f720be167c63987c101ea1ef2080c273010a022408b9041022e03a435584a100a6129419581d3008203dc0b2885a81ef02242b6869b0d1903c6078800301ee240c4a385e1117e135446d8371190503de00e881301ee23d4620876d0e12404443440f7828e03c63f580f11206000c0428089003a204c07b86dd04fe03ee15c81c481ef021c330923310d103d60428089101103c63f58003010a022411988f5003a075440985dd107903b626a88be818f404406340e9991a4042063c01d102503160488093018a031c3e9408182ee020407481aa81c73dfc14a40df97ca2f9c32440d98aee15cc12a8135171d035e01d801d004a045c922924e807700ec4c080778aee00aa034c33100d101ce03b893b00e624fc49a80610bf6000c26a86531272168c0a38207120e24c415f91310676248203ec743000501ce039893b00ef01842bc856f000e00cc49e4073926a409426a80e5127101864a0806100ea15dc490893b05ee00740fa804f08d63a82030c941013a000c49a8c8909aa24e2028ce7d03e100462d49058800f0184008895b000e15dc04b4007800e25642ce85fd0022256c319894d000613544a88c89028e1d0449984691212257c4a1401180221954028908d1245014600888d112ae014c027800712b215bc04b900703ea3dd43768e3f1fb500464a18011003a013c03b809700a2155c4a1801d009e004403b80972186242406b860f05aa001c3d689330b922e0c03991970fda01f206bc00712b21684307803f1f6e0d044ab85a90e1e14e42ca8703114a24ca03bc00712b2409448481c1200d00464a1801112120afc00e804f126624244a1818903f60282008c331000e25642d0863320be000a003c0070a8a007402780a10022250c16a85ad2262050c6a28b828023035c00388d100ee3f4c4ab80111211001e06b8097000e2344028c56f12ad001e04b8527003a013c06b87b10f5a001c0fa81fd03ee005449180d90c1a182c02f89571d7a423411a82490ac23e1402840d9803a013c04b89430b5a03647db82b9049500562d6910d05aa183c3ca86ef0ece1ddc745858306da03ec21b8014800f007402780d904e6035c2d68b8312460cec00340d9812e0074027890903f646a449940119246004449940d780b6256a06acfbf0a39034e17881ce81a314f411b40cd836e4842064c5b710f902f67aa81688173185409b40af894a201a050c0990142025a053caf5057e270a050c08f000601d45968ab905ae17f42d18147138613545a086350e822bd415f80a906822d54387853311161c0c16f4099812e20840c1814714da02644cc8a79027e296204cc05d0fc9025e04b8aef013229d40508fd3169d028604c807514e90266001809715de0cac55a809909b20bf44b08b4f00a628740e988d51c6e0cf44aa84970df6284402f409980622d0c04b8aef03a60cac0298a1d1d2a1e5419e8ab4812f026404b808f0133000c55a81bf14ea0b6459380990c2e2d2c7ed803f0f2a1e7415f801d0dde1c5c4de87b71439026675e805f0ca629d4740801d094a287410c8954812f01d45a7408f8676000a046c703107501ee0ea81be80ef0b2c5ac82130d4101ce82c87950e0631340dc8e1d0f2e1bf47db920522be0c0c070825d01fa078436d84e31dee0642037c18b0fcd019e4888997022e2742031c1f503f6325c5d04061803a013a02bcebd0005013e02780030e86244c02b85751235013e027891e80b312843554057922a0484270404f8af615cc2bb89131236412c48c4049803a288a022d1c50a9d00a60148a9480833e14105403d8c220e4c77a40378bfa290201ac259047900ce8ad8002806313f4001402d9912000a013c331015a) (ReplayFast.packedGroup 6 0xe42ab844118d20c1c638405780ae00ca041c03300bf177c2ed823f0ad1015e2ef85db0ad101162ef85fb0c860aa48e582ab164a321a019c045059200640194051977e056c6104045800600642fe85fb098a1254022805100ae0b34162873680af176c2f1805705520a9c18a40578c7a395c2904051892a11042ed85e1197a0222022c5fb0bfa131424a8e88806717f42fd84c503a2000a00ac55f18d1001e00e8045000600542fd80070d5612943a0832b03a6010412940078066001a024c11700f5001e0248af11652015c001804500a229dc8fc8007022e2adc3f3821f0316093c0248ab709aa2cfc0778ca1137e09645a8405180922bc402b860f00a20124594889d008a000c32984fd156e020c0038117225201ec3ee86ed00be06f471f849701a9020e0019153008901460248b29113a015c00184fd008a186430d805f14ee01ec08b8051000d01ee16a82ed0dde1c3c02a8342806700cc0224057800601140e48a15084201ec4f6860f0092287c00a89fd00ae001c50886fb0ce61c0c653879d1c3a03ac82c857f0335015e022861722a6000a002c01d0009009e089802680ab1bec38787951ce239fc05c83411d2a416415180e109ca041a024c049013200740414049812e026402a801500ae3f6c3ca879d003a1c0c38b898d0092084c11240998142025c16a80550c16155c2d78fdb010e1e543cb86ef0e061d9c37e8f750cba2f3c18283010606010c07c81df044606dc0018099096a03341ab86b50a523d4c07b836d194d026604c89b8812f01544d1856f028e025a04cc331002a01142fd865300d2090c82f405581320154050c56f0141026600e8055010727b403dc08f0089015e2b7809680ab182c2d7916300aa19cc0414055808a0124028800700aa015c02f405585aa39fa028c08b00890126022801d002a01545034015803a029c00a8051002a27b40248015140e44c415f85a7131901462cf819a802b0144024863f002a026403d8a628133012400a859f15e616b429385a7135a0b5430790890de61bb43928e3f0d32160c883841f09760f4c26c84cb15d500562d380990faa167c4e085270b5a029c4cc82d50029029e31f807a813318fc0fd82bf030a062452c807ba11a011200ad10d1706014c3ca879d03fa07dc37787170b8a0052029d10d232a46d2024c647008a234402485a3012e3e6c2b78b5080930124028c5a3012d0126024854500a201ec4c140518b4e014403d856f00a501ee468804480a70b6405489be80a3011446885a3012e15bc55b40499fa60116024809d008a025c2bb8048808b011403a8048808b011402982bf0092007402882f703ea01ec3ce8bc7065e225a03dc71721ad014e024801d008a014417b81f5042626345c185c9178d01462a28098808b007402287810efe1bbc71f80030a8a02642ce8233140e3dd40fa8f391fb62bc2022c533009216740228545003a02643048629216e000c02980510f2e01ec119889080f7499c27d8dc680a71194503872105b901260248ab905ae014c57a80ef1386029c054834103122d5438681f503f6167c71f80971fb60422029c00300a608cc03d405380a6288c55c81d30cae2d5409f88a11385024e307833d10450246048809317fd04364d482bf155500a60148aa482172b7c0fd8a04805f00bc09541099e7200aa04cc09913d900de4658e9506864164209834101c206d414e8100803f00dc57f801f0aea2b9a01bc0331606007c2bd8ae680670484001401f803e2c0c019800322b2179c426401f803e00ce0198b030aee2bf2019c03700662bfa01bc56f15f9005601b8014820f00dc5bf4101806e275a05dc037017503de01b866281e300dc34a4089811231d2076d22d0055009e01387010f6503a637c8f9c803f0e1c00f40c7a04a0272045c8e70005022622d8be4810f183c7f6406180060184044894b018e262c00e804f02662444043808b1309021e044894b0656195c2fe85a3244643b2030c0891296018400e832903a6021a030c01d00c224444c280c71316013c045c12f00e5018604586ed0cc201840a3801d009e0b5c063898b238e2442045c1f5003a022c02740c78112252c195859f0f8a259400184d50cae25e47248e7707ca320c934888b050a0dc409380ce81171aa4039408980c20224488801d009e0b5c05482bf131606240fa90070271022600e80ef009d021e05691de810b191c1f9922507c606ba01bc0c700ea022c0438089006e031c3018aed010a039638788ae81bb17246db408b810a1e5440b8e9509b202143c080c71c761894425908f090a211c001894500c1021600e808503ea022a042c0c700ea1c0c37780870109022e04580dc810b03946269011010903963f88f75102d037638180c7003a15dc074408b85ee031a042c01d0fdd00de06380f10aee007401b880b0fde1fc4042808901161c1c38484070f3a3f6c2c483d90a9224b43e34037803a03c40638577006e031c06e85730b11037606386031d32027429c80dd01d2216c41987050e120b6437e879d0c9a1e642d49079119103760638087010a02241ec854903ea40b440b87cf00a21b84140403781ca03c43c080c70aee1c0c01b883310b6022e0438089064900de06e808b006e000a06ec0c70aee1e04381808701ba03b441987e10c56216a076c767011243942c485a32096)) (q (ReplayFast.packedGroup 6 0x264304805d0dfa48143c182d91d3201b485780110dfa0c0c25c84bd1f7242c439e80e102ba07946518edf24ad0176382879700ba313475384b9001901b602e800d00da1c143cb91eb189901b602e800d05b2182437e92050ab2157439e84bd010d0176035809c80230b64902830300220d041a180e10536057465186bf0d7a3d0c35982271e5a0334007841110ad004616c870f0e1a1c0c71f832d00220aca00dc003013a15f42b9801b0132062c8ec806d1d4e136426685f30afa01742d480dd049e165431f88730ae601b475384d9000620d42328577246a1a22036c6090f2a1e5c3ce87030dfa1c5c86b8ccc80bb0b642b986090c9a458c22a87950e9240a200dc09d0c1215dc00c857b000e01741f283890eb601b435c810d00362f3204cc087189a1c0c0724031800e191c31c81d3015e00c402087f6809b18e4319827105b606aa016c385003a29440538b1b15be03bc4f2801d14a20b5c01680a9177100b60168b93226e2b7c30680a71636007452882d7009a193c3ca879d0e061c5c18f8343037a0262026c01d14a20b5c30684b511e21364273804d0dde1c0c17682eb063a0c7c07c804303be062c0c884cd099e1ad420f80f70eee14ac1f28bb8809b139c27280a7163613f4306801d14a223c4387879506860d0432680e1053a041c05d81531dee013405087e6809b06f426c918109ce007452882d70c1a12d40c5819106a2109410f82ed2236093c376864706621a64652804c814f44dc19f80a6816b28ec00140a7963628ec05340b18be218cc0588c48814f2c6c00e89e50cae0cac528808b177204fc56f40a1822e2dda04ccadf0dde1974089818b15ee069c04a89e50dbe316c1278ca10099025e8c080bc80d307ec0694001800201a2046c0012445022e00083cc810b00043a0407b8002117a039c001123901c6000810480c700042fc404f8af6001a01dc0010656018c001403180021d040e98084801b000c0388007001a00c401d857516190036001800d012e0cac0e98655085500de3fb80068063007401b800d0006194c7a4803100e628c4512842100e2001c0278477012e27c409a8615147e0e44227874b1fb501ce0068ebd00622894018909c80e301f4006406585b202a202fc5ad033501268fc8002806300c401bc08b001900c60188036808b15d40034037806e000c01dc121001900de0018097009200dc5b280f514fd00de04b8049006e2a4c30585af22c500de00686530076045c89480c30dda1bbc02280651c7e1c3c24b807b20b216bc01b40498006017c046899d0fb613f401d800d1d7a271c02489d280bf0234000800d0ca60cfc038833718cd00ee01d8099121e025c8b48928807702644878073007607ec02f403b8132243c04b803b038224a204cc331016a01ca04bc003011b0cec00640578e061bbc02b4077803a016e02d819a801b003403b809c8113104c0804077801a022400e807700ea15dc2b98b0b152228f45cf860905aa14e404689d9057e435c0748fb70e221c3411085a90f061bf471f91830c521e645c0408d801a01d404485771522007451e807705aa09cc0198ad081130034041c57b11be001a03bc0030002003419580638cae0f9a008c60f1d2a39fc626864d042a0c0a006c00d1742051c0088ba713b62b4c00e813f148500460068ba1200e00040068ba10b4618cc0a389db15a6000c3a081f5003a01dc521400d95a600342bc8006801b003438186ef0022276c00e8a4300af0b5c6ae82df0195004600686ef003a290c16b806305d500363ca80210af200740038a43001a276c0318ad300ae2e9c2cf801100ef2c3c02fc2bf0311015e61587fe8023000431985390e822e745e18b87212641e40088a94801b00745218331015a169c006829101960ae416581f5161e0624569400d8af2001c010879515a6003411882ad0acd00360648263001a16a482c8a950c3e08d45ec400d803a290c10b8f97170e2a545e18e9501de2e74006877a80a316a42d780ec804f009c08740458dda1bbc71f870f1d2a2a041a1403b92e6401c4bb40398c060b5c01c82ed0dda1bbc71f870f115e193201cc8b708722a0a019c5730c0615f40198b170a7200e411087491fc62f3c58287050e121e0c37e879d0f3218a201ccf9d08aa1bec2d4808c806715cc01987491f3a115437e85c91d3d00ce5e78db70e1217243ce84808003000462a85cd18e100862b78076802b16b45be400198e231a4000800b8752001a000c0190bf601440058033007200ec010823f0002011400a802a808b00cc0288039007617f403a814f01b22fd201dc0510bfa17ec01d4039801617ec0288c21073a00cc02f8bbf0042036c0308f8700ea19f40a786c117ea00c465140219842191431e8643177e00e40b0802101bd002e2ef85db01e6015c04e800b008a155c63485691e3208ec11f841718622efc638845918d9011602885fb00ae02741ce802b002a000411f8bbf006617f4322863d0bf6190c06b8cd301be06840cb816b17ae30245fa8c4f0cee0d8c26a80cc8017177c2ed80cf0016011202bc5df0c86472c2fd805101e600cc2fe85db0c8a18f40678f7900ae035c63b8c7101be06840cb816b17ae30245fa80fd07aa0f7c636407f8b5a2b9202bc5df0c864962028c07f0006128c1e7403980a22fd2019c0330106015c11d8c31177e) (ReplayFast.packedGroup 6 0x1040458055001a007c04f860f000613f4007833100ba006415c82c10062093c01480150012024c0de915e80630c748c687050e06010c37e870f236a05541a140298b420a3c028888c803344c46db803f2132005412782f50055003e04e818500ca0afc8618018801b0104045805500ae003402d80a909aa00a2006c08b001a183c26a806900620afc15d82c10686033401e802b00b200540198053014a050c0078086807b135c26a860f1fb616bc3ca8797010e1bbc37e873b1d2244a474591b5020e10e401e8664801b028404c860f015200542cf84d500b2025c01585af0ade021c016818b0a660ad4006405780aa0104045805f0142183c02b87951fb61b94015801509aa016202fc05501de010202ec60f066209cc32e87dd0dda06f471f86f10cc2024c7ed8ccc80ab010403a80c700ee017404584d509ae017c041806905720aec16080bf03ea0bac33691211a5a2e0c37781b300aa0222034d131007e426400a802b0b5202d202fd0c3030a0afc8b48019805a07d401f80150b3a0062020c01d008101662cf80970a7221542cc85a9049e152a018c60f0e1e1c343818e3f189a3a54372818b09b200c2020c0c3017202ec26a801b019e00ec30791628063003400a402f815e002c6624025817200ec01280c3057e00d426a80cf213202ec0a082f30055009601d80350b3e017c042800280333ce4015401380320734422894500f6230435c4005838a004c32b88e9069a3a1c04d851f004a3e0c20a8235016e0012012c657013613bc28f4013805e004c01586570ef20112009c02f05960ae400e802d0056004c06a802503f6420c03486f306f6101c3928283012a0ff41fb8079002900be02c801d03a60cac02081c511d2094c01880728027195c0e9851f0226074c19581a9031600bc00988e8805f195c0178a3b1d0e071404d841509de00142f2811b04d63c3c05840138d3a044c04280d90cae00bc030801d1476019c0e9832b0352062c0098125005a00d40fd81170dae01d206cc01d00b200c202fc03b0c6600d602f8034819f16a402f85af005602d604b8854801b025c0064007873e001a059c3c1000d02be1d8800681570eb400340a78746001a006c4cf0019025e1f2800c811b13ac006404d8852003201cc3310099006e00185a70035008e01180208037029c00383310072033c04680ad0156101435c801b08ea0f7428a87c301c6025a053c1470af200b201cc039001900d605e801500ca02ec05380c30172000c26a800d0c6a00d432b832b18e6009201ad095006a00b2053d1630ba602a2048c73d0f2e1b92045c2d705aa01da01cc4d50171005600a8039016a02bc04880d9014e022c15f860f007202d400683411f6e3ee438787110b52136438186fd189a48140c58221099a181c05940d9815e02440458039016a0afc1a0870d1c7e3f6c015801d033606240fd80d1a12a00b2057c11f007202d4077808a80f712740a2907701a201ea00ac4d5015d00260048014805b002401640518012014203fc00900fd00a6004802881af002408540d58012364a030c00900c1019e00480668057002401540d380121e3a067c0091029033600487e8818f002455640c38012284a05ec009140902ee00489fa8173002451740b580122c7a057c00916f9029e0048aa481430024535409f80122a1a04ec00913a1026600489b2812300244f5408b80122b92041c009135501de0048a6080eb0024563406b801221aa02ec00910c9016e00489a0809f00244ea403b8012265a01cc0b5001200e40e9858e8073000c004801d033627ac01c802d03f62b9435480fb0ad500e60048ae5003a066c00181d300722a94307832b05ae0cf437d879506023f6c82c822110a200aa01cc0090006074c1958ae5003a066c19e87951fb642540154033801216b44f54011899a0032004c009018e004401c803b0aee00cc4a4800901de24ea019c0110066121474c87810dde045c2bb807520e100ce01d800904e600442bb8ac105ae01d404e8033150500e6004804f000602ac00dc5cb00b9002604e8083002215dc00d89cb00722bf403a8a8305aa0afc86b85731f7200243884039800615dc00d8ac1002200e474c87810656074c19e40399052000a00dc075007600442bb801b14be00e4534401b8aee00ec04e84d5001a006c0358aaa8023007402d8083000615dc00e8a0300ee0044506407780ee195c0094011803a15dc008807513e900f6272803c80db14e404880c104c60b8202ec12900ba063461a405d839a032c05683310356169c60a812907f2218c334859104c9011e0eb87a080270cac045400f808e3cb2004c6090f063a6437e8e7d002242bc04e857d1ce20c0c0dd8445001e0d0c387870d0e2a1b7c71f848108260174242815902be04c474580090026078c25b84270ea613a2004c413054603c411386cd0da21b547988f370d8e1b8c12f84e90b9212dc2bb85c70e7a039c2978009013e080c71a405d88260a8c22281bb00b9003e3c18e990c121bf41818445037639c404e857d02ba01b47db80e1053620e400792570d9a1b44733813b0aee03fc333873c801f003c208406d8f063a6430486fd0606057422281bb1ce242bc04e857d0546104c2e483410e1a017602e84e90ea63c347a1883680bb0a8c22281bb096e1cf40f185771072089c29786d48023))) (q (q (ReplayFast.packedGroup 4 0x272000c0130b3e0314319801d001a002400d8147000200b432c800f03ea1aa42b786ed0056198430f8539019201b4230884511f2062c0388c51049e011a007c0ad0b3e009c007801e802700740068009002a004c00d83310b4e051c05682d7005a08c400c81f5004609c200cc9050ec5004e00a801d001a004c01a80190012003409780d0803300540158c470ade1da40168e7d0d5207d464b80448027005400e800d013a00ec16b8013005614a43058fdb0f2a1bbc3bb84370cb9004e006809d003a00ec26a82d70012004c008800280274254027802d0842183429380908023007401d800d00121dd4026808d00ce01bc008400d803a01d40638009017a003404182bf0026006484a802d01ae1d7c5e0401980fe031c15f81410055004e009802b0ade00b4299884d0089004e00980a300d6129a009c59f001f0fe426a8096801b051c0168021028e00b405680bd00ea01ac004800f001a000c00c801501a6004c202806106f6045c8594019840a084403680c908c2211447c810310c500360048075017a051c016800f0ebe1c3c035800d018d003e0a3802d015a169c0358075018e00240fa80cb049e00343878767177a135400a809707f1003605f82c50196257415c80ad068e06f401c800d19b603243e1400d846a187c33a80628013) (ReplayFast.packedGroup 3 0x3642004c0091c2202ac70140098022004c3518008802700147018015005e004c0884015802a00dc7c2880e802b380c0008005003a00bc053804b21a637ec85d8103010219048468e751be100260048cc48027030419c8df0802337ec0538e02801f023c000400d805e330c004c02f0166380a000c001000b000c32b81dd0009000600e8001004a0044009800d002a1aa437686ef0cc21c3c00484d5012e003c3c5401580260dac008c02d002a07ec00682d70042000404e84d50006004c0068011002e016200ac02d001a004c354856f0dda1bbc01586610e1e14e400484d5012e2ffc007c24f179d0026000801f21ae)) (q (ReplayFast.packedGroup 1 0x1400080131bd6001c6f6400d8002004c0064001800618c4000401389420002008c4a50001001600283368013000403e8001002201240044011800a) (ReplayFast.packedGroup 0 0xf0006003400280010026004408880090ee2002c6f640058012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27096 : (runProg 6 (evenMask 217) (s27096,get4 s27096 0) p27096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h56 h63 h64 h78 h79 h84 h92 h93 h99 h102 h104 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s27096 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4280,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z887 u20 20),(R Z5333 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1981 7),Z6236,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,(R (R (R Z7748 u28 28) u92 92) u99 99),Z3018,Z3018⟩⟩,⟨⟨Z189,Z4451,Z189,Z189⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5466 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2256,(R Z6580 u31 31),Z2256,Z2256⟩,Z3359⟩,⟨⟨(R u65 Z415 65),Z4704,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5613 u106 106),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u46 Z2456 46),Z6981,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3589⟩,⟨⟨Z594,Z4889,Z594,Z594⟩,⟨(R u102 Z1739 102),Z5790,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2735,(R Z7455 u31 31),Z2735,Z2735⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4324,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,Z5359,Z917,Z917⟩,⟨(R u57 Z2086 57),(R (R Z6310 u28 28) u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3060 121),(R Z7795 u31 31),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u78 Z287 78),Z4495,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1145 7),Z5497,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2285,(R Z6755 u31 31),Z2285,Z2285⟩,Z3417⟩,⟨⟨Z469,(R Z4799 u93 93),Z469,Z469⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5663 u106 106),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2506 u104 104) u110 110),(R (R (R Z7130 u28 28) u92 92) u99 99),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3642⟩,⟨⟨(R u78 Z689 78),Z5220,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1820,Z5826,Z1820,Z1820⟩,⟨(R u126 Z2807 126),(R (R Z7578 u28 28) u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3967⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4371 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1008 84),Z5393,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2189,Z6428,Z2189,Z2189⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z321 71),Z4590,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 Z1202 56),(R (R Z5545 u93 93) u106 106),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2310,(R (R Z6840 u28 28) u92 92),Z2310,Z2310⟩,Z3472⟩,⟨⟨Z522,(R Z4824 u93 93),Z522,Z522⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5685,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 Z2551 121),(R Z7239 u31 31),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3708⟩,⟨⟨(R Z779 u14 14),Z5254,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u52 Z1837 52),(R (R Z5992 u28 28) u92 92),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R Z2875 u120 120) u127 127),Z7642,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,Z4035⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4407 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1050,(R Z5429 u93 93),Z1050,Z1050⟩,⟨(R Z2240 u99 99),Z6520,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3320⟩,⟨⟨(R u7 Z342 7),Z4651,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1271 121),(R Z5577 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u63 Z2413 63),(R Z6874 u104 104),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3530⟩,⟨⟨Z557,(R Z4862 u106 106),Z557,Z557⟩,⟨(R Z1658 u92 92),(R Z5761 u106 106),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2632,(R (R (R Z7355 u28 28) u92 92) u99 99),Z2632,Z2632⟩,Z3780⟩,⟨⟨(R u1 Z823 1),Z5294,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1902 102),Z6112,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2952 121),(R (R Z7698 u31 31) u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4287,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z894 84),(R Z5342 u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1990 7),(R (R Z6254 u28 28) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),(R (R (R Z7753 u28 28) u92 92) u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4463,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,Z5475,Z1118,Z1118⟩,⟨Z2260,(R Z6600 u31 31),Z2260,Z2260⟩,Z3376⟩,⟨⟨(R u65 Z424 65),Z4772,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,Z5625,Z1378,Z1378⟩,⟨Z2463,(R Z7018 u99 99),Z2463,Z2463⟩,Z3596⟩,⟨⟨(R Z598 u92 92),Z4896,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u102 Z1751 102),Z5796,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7474 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4334,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z942 u20 20),(R Z5376 u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u121 Z2121 121),(R Z6332 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7822 u99 99),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z4555 u106 106),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u71 Z1163 71),(R Z5514 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2289 u106 106),(R (R Z6783 u28 28) u92 92),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3427⟩,⟨⟨Z480,Z4805,Z480,Z480⟩,⟨(R u126 Z1541 126),(R Z5667 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2518 57),(R (R Z7134 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3649⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5229 u93 93),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u52 Z1824 52),Z5838,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2825,(R (R Z7591 u28 28) u92 92),Z2825,Z2825⟩,(R Z3995 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4382 u93 93) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5399,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z2207,(R (R Z6456 u28 28) u92 92),Z2207,Z2207⟩,(R u126 (R Z3210 u110 110) 126)⟩,⟨⟨(R u71 Z328 71),Z4599,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1213 84),(R Z5551 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2339,(R (R Z6845 u28 28) u92 92),Z2339,Z2339⟩,Z3491⟩,⟨⟨(R Z540 u79 79),Z4832,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1634,Z5691,Z1634,Z1634⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7251 u28 28) u92 92),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3719⟩,⟨⟨(R Z784 u14 14),(R Z5270 u106 106),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R (R Z1866 u99 99) u104 104),Z6020,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u56 (R u52 Z2885 52) 56),(R (R Z7648 u28 28) u92 92),(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩,Z4192⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4415 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1070 u93 93),Z5437,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2244,(R (R (R Z6542 u28 28) u92 92) u99 99),Z2244,Z2244⟩,Z3326⟩,⟨⟨(R u71 Z361 71),Z4660,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,Z5589,Z1288,Z1288⟩,⟨Z2423,(R Z6908 u31 31),Z2423,Z2423⟩,Z3546⟩,⟨⟨(R Z569 u28 28),Z4869,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u1 Z1672 1),(R Z5766 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z7379 u99 99),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3805⟩,⟨⟨(R u65 Z845 65),Z5305,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1911,(R Z6136 u31 31),Z1911,Z1911⟩,⟨(R u121 Z2956 121),Z7731,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4306,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z902 84),Z5348,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1996 7),(R Z6268 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),(R (R (R Z7759 u28 28) u92 92) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4478,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1126,Z5482,Z1126,Z1126⟩,⟨Z2264,(R Z6652 u99 99),Z2264,Z2264⟩,Z3385⟩,⟨⟨Z436,Z4782,Z436,Z436⟩,⟨Z1386,Z5632,Z1386,Z1386⟩,⟨Z2486,(R (R Z7072 u28 28) u92 92),Z2486,Z2486⟩,Z3616⟩,⟨⟨(R Z621 u14 14),Z5201,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1773,Z5803,Z1773,Z1773⟩,⟨Z2761,Z7511,Z2761,Z2761⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4344,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z948 84),Z5382,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u121 Z2128 121),(R (R Z6362 u28 28) u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7829 u99 99),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4564 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),(R Z5523 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2293,(R (R Z6808 u28 28) u92 92),Z2293,Z2293⟩,Z3441⟩,⟨⟨Z496,(R Z4813 u93 93),Z496,Z496⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5673,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u121 Z2535 121),(R (R Z7178 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3668⟩,⟨⟨(R u7 Z707 7),Z5240,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u52 Z1828 52),Z5845,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u56 Z2832 56),(R (R Z7596 u28 28) u92 92),(R u56 Z2832 56),(R u56 Z2832 56)⟩,Z4003⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4388 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,Z5406,Z1025,Z1025⟩,⟨Z2215,(R Z6476 u104 104),Z2215,Z2215⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z334,Z4624,Z334,Z334⟩,⟨(R u84 Z1225 84),(R Z5560 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2346 u110 110),(R Z6855 u31 31),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3503⟩,⟨⟨(R Z545 u79 79),Z4841,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1642,Z5698,Z1642,Z1642⟩,⟨(R Z2610 u116 116),(R (R Z7256 u28 28) u92 92),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3752⟩,⟨⟨(R u78 Z799 78),(R Z5275 u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6052,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z2939 57),(R Z7659 u31 31),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4432 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1075 u93 93),Z5446,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2248,(R (R (R Z6550 u28 28) u92 92) u104 104),Z2248,Z2248⟩,Z3337⟩,⟨⟨(R u71 Z366 71),Z4685,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5593,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2438,Z6934,Z2438,Z2438⟩,Z3566⟩,⟨⟨Z577,Z4876,Z577,Z577⟩,⟨(R u65 Z1694 65),(R Z5772 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2668 52),(R (R Z7445 u28 28) u92 92),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3829⟩,⟨⟨(R u65 Z856 65),Z5319,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1960 102),Z6188,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u121 Z2960 121),(R (R (R (R Z7736 u28 28) u31 31) u92 92) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4259 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4316 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z906 84),Z5355,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2023 71),Z6292,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3047 121),(R (R Z7767 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4486,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1132 7),Z5489,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2275,(R Z6688 u104 104),Z2275,Z2275⟩,Z3397⟩,⟨⟨Z460,Z4793,Z460,Z460⟩,⟨(R Z1391 u92 92),Z5639,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2501 u104 104) u110 110),(R (R Z7108 u28 28) u92 92),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3620⟩,⟨⟨(R u78 Z680 78),Z5210,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1790,Z5818,Z1790,Z1790⟩,⟨Z2770,(R (R Z7527 u28 28) u92 92),Z2770,Z2770⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4356,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,Z5388,Z969,Z969⟩,⟨(R u46 Z2149 46),(R (R Z6410 u28 28) u92 92),(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z314 7),(R Z4571 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R Z5530 u93 93),Z1182,Z1182⟩,⟨(R u46 Z2299 46),(R Z6820 u31 31),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3449⟩,⟨⟨Z514,(R Z4818 u93 93),Z514,Z514⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5678,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u121 Z2544 121),Z7196,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3691⟩,⟨⟨(R u7 Z720 7),Z5250,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1833,Z5858,Z1833,Z1833⟩,⟨Z2864,Z7622,Z2864,Z2864⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4396 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1032,(R Z5419 u93 93),Z1032,Z1032⟩,⟨Z2225,(R Z6500 u31 31),Z2225,Z2225⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u7 Z338 7),Z4642,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R Z5568 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2401,(R (R Z6864 u99 99) u104 104),Z2401,Z2401⟩,Z3519⟩,⟨⟨Z550,Z4845,Z550,Z550⟩,⟨(R Z1654 u92 92),(R Z5754 u106 106),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u52 Z2617 52),(R (R Z7322 u28 28) u92 92),(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3763⟩,⟨⟨(R Z809 u79 79),Z5286,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1897,(R Z6068 u31 31),Z1897,Z1897⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7688 u28 28) u31 31) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4215 u106 106)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4444,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1082,Z5450,Z1082,Z1082⟩,⟨Z2252,(R (R Z6560 u28 28) u92 92),Z2252,Z2252⟩,Z3352⟩,⟨⟨(R u1 Z392 1),Z4695,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1339,(R Z5609 u106 106),Z1339,Z1339⟩,⟨(R (R Z2452 u79 79) u127 127),Z6945,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3572⟩,⟨⟨Z585,Z4881,Z585,Z585⟩,⟨(R Z1706 u99 99),(R Z5779 u106 106),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u56 (R u52 Z2678 52) 56),(R (R Z7449 u28 28) u92 92),(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩,Z3837⟩,⟨⟨Z881,Z5323,Z881,Z881⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R Z6200 u31 31),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u121 Z2964 121),(R (R (R Z7741 u28 28) u92 92) u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4267⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4283,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z888 u20 20),(R Z5334 u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u7 Z1984 7),Z6244,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R (R (R Z7749 u28 28) u92 92) u99 99) u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z194,Z4452,Z194,Z194⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5467 u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2257,(R (R Z6584 u31 31) u104 104),Z2257,Z2257⟩,Z3372⟩,⟨⟨(R u65 Z418 65),Z4715,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5615 u106 106),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u46 Z2458 46),(R Z6983 u31 31),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3591⟩,⟨⟨(R Z595 u92 92),Z4890,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1741,Z5791,Z1741,Z1741⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7456 u31 31) u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4330 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,Z5361,Z935,Z935⟩,⟨(R u57 Z2091 57),(R (R Z6312 u28 28) u92 92),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3069 u127 127),(R (R Z7798 u99 99) u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4506,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u7 Z1148 7),Z5501,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2286,Z6761,Z2286,Z2286⟩,Z3422⟩,⟨⟨(R u78 Z472 78),Z4801,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5664 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2507,(R (R Z7131 u28 28) u92 92),Z2507,Z2507⟩,Z3644⟩,⟨⟨(R u78 Z690 78),(R Z5223 u93 93),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u52 Z1821 52),Z5828,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R (R Z7588 u28 28) u31 31) u92 92),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3983⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4372 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5395,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2194,(R Z6432 u104 104),Z2194,Z2194⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z322 71),Z4594,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),(R (R Z5546 u93 93) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2332,(R (R (R Z6841 u28 28) u92 92) u99 99),Z2332,Z2332⟩,Z3475⟩,⟨⟨Z523,Z4826,Z523,Z523⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5687,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2556,(R (R (R Z7248 u28 28) u31 31) u92 92),Z2556,Z2556⟩,Z3713⟩,⟨⟨(R Z780 u14 14),Z5256,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u52 Z1838 52),(R Z5996 u31 31),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R (R Z7643 u28 28) u31 31) u92 92),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4042⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4408 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1053,Z5431,Z1053,Z1053⟩,⟨(R Z2241 u99 99),Z6524,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3321⟩,⟨⟨(R u7 Z343 7),Z4652,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1276 121),(R Z5579 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u63 Z2415 63),Z6878,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3531⟩,⟨⟨Z559,(R Z4863 u106 106),Z559,Z559⟩,⟨Z1659,(R Z5762 u106 106),Z1659,Z1659⟩,⟨(R (R Z2660 u99 99) u116 116),(R (R Z7356 u28 28) u92 92),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3783⟩,⟨⟨(R u1 Z825 1),Z5296,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u102 Z1903 102),Z6128,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2953 121),(R Z7699 u31 31),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4291,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,Z5345,Z897,Z897⟩,⟨(R u7 Z1992 7),(R (R Z6256 u28 28) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R (R Z7754 u28 28) u92 92) u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4464,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1123,Z5476,Z1123,Z1123⟩,⟨Z2261,(R Z6632 u99 99),Z2261,Z2261⟩,Z3380⟩,⟨⟨(R u65 Z427 65),(R Z4774 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,Z5626,Z1379,Z1379⟩,⟨(R u46 Z2467 46),(R (R Z7043 u28 28) u92 92),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3613⟩,⟨⟨Z599,Z4899,Z599,Z599⟩,⟨Z1754,Z5797,Z1754,Z1754⟩,⟨Z2746,(R Z7482 u104 104),Z2746,Z2746⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4336,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R Z5377 u106 106),Z943,Z943⟩,⟨(R u121 Z2123 121),Z6340,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3118 u116 116),(R (R Z7823 u99 99) u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4556 u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1165 71),(R Z5515 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2290 u106 106),(R Z6784 u31 31),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3428⟩,⟨⟨(R u78 Z483 78),Z4807,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5668 u106 106),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u57 Z2524 57),(R (R Z7136 u28 28) u92 92),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3651⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5233 u93 93),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1825,Z5839,Z1825,Z1825⟩,⟨(R u56 Z2826 56),(R (R (R Z7592 u28 28) u92 92) u104 104),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3999⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4383 u93 93) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5401,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨Z2210,(R Z6460 u31 31),Z2210,Z2210⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z329 71),Z4601,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1219 84),(R Z5552 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2342 u110 110),(R (R Z6847 u28 28) u92 92),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3498⟩,⟨⟨(R Z541 u79 79),Z4836,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1635,Z5693,Z1635,Z1635⟩,⟨Z2605,(R (R (R Z7252 u28 28) u92 92) u104 104),Z2605,Z2605⟩,Z3722⟩,⟨⟨(R u78 Z796 78),(R Z5271 u106 106),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6032,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R u56 Z2888 56),(R (R Z7651 u28 28) u92 92),(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z4194⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,Z5441,Z1072,Z1072⟩,⟨Z2245,(R (R (R Z6544 u28 28) u92 92) u99 99),Z2245,Z2245⟩,Z3328⟩,⟨⟨(R u71 Z362 71),Z4666,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5590,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2428,(R Z6910 u99 99),Z2428,Z2428⟩,Z3547⟩,⟨⟨Z573,Z4870,Z573,Z573⟩,⟨(R u1 Z1675 1),(R Z5768 u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R Z7413 u28 28) u92 92),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3806⟩,⟨⟨(R u65 Z847 65),Z5308,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1923,(R Z6152 u104 104),Z1923,Z1923⟩,⟨(R u121 Z2957 121),(R (R (R Z7733 u28 28) u31 31) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4307,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z903 84),Z5350,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1997 7),Z6272,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),(R (R (R Z7762 u28 28) u92 92) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4479,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1127,Z5483,Z1127,Z1127⟩,⟨Z2268,(R Z6656 u104 104),Z2268,Z2268⟩,Z3386⟩,⟨⟨Z440,Z4787,Z440,Z440⟩,⟨(R Z1388 u92 92),Z5634,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2487,(R (R Z7085 u28 28) u92 92),Z2487,Z2487⟩,Z3617⟩,⟨⟨(R u78 Z632 78),Z5203,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1782,Z5805,Z1782,Z1782⟩,⟨Z2766,(R Z7513 u31 31),Z2766,Z2766⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4347,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z950 84),Z5383,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2131 u106 106),(R Z6368 u31 31),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7850,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4567 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R Z5525 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2294 u106 106),(R Z6809 u31 31),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3443⟩,⟨⟨Z499,(R Z4814 u93 93),Z499,Z499⟩,⟨Z1584,Z5674,Z1584,Z1584⟩,⟨(R u121 Z2538 121),(R Z7179 u31 31),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3670⟩,⟨⟨(R u7 Z710 7),Z5245,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1829,Z5848,Z1829,Z1829⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7601 u31 31),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,(R Z4010 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4391 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1027,Z5408,Z1027,Z1027⟩,⟨Z2219,Z6484,Z2219,Z2219⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z335 7),Z4628,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1232 u120 120),(R Z5564 u93 93),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6856 u99 99),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3505⟩,⟨⟨Z546,Z4842,Z546,Z546⟩,⟨Z1646,Z5700,Z1646,Z1646⟩,⟨Z2611,(R Z7261 u31 31),Z2611,Z2611⟩,Z3753⟩,⟨⟨(R u78 Z800 78),Z5277,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1871,Z6056,Z1871,Z1871⟩,⟨(R u57 Z2941 57),Z7666,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4204⟩⟩,⟨⟨⟨Z163,Z4434,Z163,Z163⟩,⟨Z1076,Z5447,Z1076,Z1076⟩,⟨Z2249,(R (R (R Z6552 u28 28) u92 92) u104 104),Z2249,Z2249⟩,Z3339⟩,⟨⟨(R u71 Z368 71),Z4686,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1322,Z5594,Z1322,Z1322⟩,⟨(R Z2449 u79 79),(R (R Z6936 u28 28) u92 92),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3568⟩,⟨⟨Z579,Z4877,Z579,Z579⟩,⟨(R u65 Z1695 65),(R Z5774 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 (R u52 Z2671 52) 56),(R (R (R Z7446 u28 28) u92 92) u99 99),(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩,Z3830⟩,⟨⟨Z859,Z5320,Z859,Z859⟩,⟨(R u102 Z1969 102),Z6192,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u121 Z2961 121),(R (R (R Z7737 u28 28) u31 31) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4260 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4318,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z5356,Z909,Z909⟩,⟨(R u56 Z2047 56),Z6300,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z3048 121),(R (R Z7778 u31 31) u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z270 u38 38),Z4490,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1135 7),Z5492,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2276,(R Z6722 u31 31),Z2276,Z2276⟩,Z3412⟩,⟨⟨(R Z461 u14 14),Z4794,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1392 u92 92),Z5641,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2502 u104 104) u110 110),(R (R Z7118 u28 28) u92 92),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3632⟩,⟨⟨(R u78 Z681 78),(R Z5212 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1791,Z5819,Z1791,Z1791⟩,⟨Z2771,(R (R Z7530 u28 28) u92 92),Z2771,Z2771⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4362,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z997 84),Z5390,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2151,(R (R Z6412 u28 28) u92 92),Z2151,Z2151⟩,(R u126 Z3199 126)⟩,⟨⟨(R u7 Z317 7),(R Z4575 u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u56 Z1191 56),(R (R Z5542 u93 93) u106 106),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u46 Z2300 46),Z6828,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3469⟩,⟨⟨Z515,(R Z4820 u93 93),Z515,Z515⟩,⟨(R (R Z1604 u79 79) u127 127),Z5680,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u121 Z2547 121),Z7199,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3696⟩,⟨⟨(R u7 Z723 7),Z5251,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u52 Z1834 52),Z5864,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7624 u104 104),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4399 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1038,(R (R Z5421 u93 93) u106 106),Z1038,Z1038⟩,⟨(R Z2236 u99 99),(R Z6508 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3317⟩,⟨⟨(R u7 Z339 7),Z4643,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1254 57),(R Z5570 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2402,(R Z6865 u99 99),Z2402,Z2402⟩,Z3522⟩,⟨⟨Z551,Z4847,Z551,Z551⟩,⟨(R Z1655 u92 92),(R Z5755 u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u52 Z2619 52),(R Z7334 u31 31),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3767⟩,⟨⟨Z811,Z5290,Z811,Z811⟩,⟨(R u102 Z1898 102),(R Z6076 u99 99),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u121 Z2949 121),(R (R Z7691 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4221⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4447,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1088,Z5452,Z1088,Z1088⟩,⟨Z2253,(R (R Z6568 u28 28) u92 92),Z2253,Z2253⟩,Z3353⟩,⟨⟨(R u1 Z396 1),Z4696,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1340 u92 92),(R Z5610 u106 106),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6950 u31 31),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3574⟩,⟨⟨Z587,Z4883,Z587,Z587⟩,⟨Z1712,(R Z5781 u106 106),Z1712,Z1712⟩,⟨(R u56 (R u52 Z2683 52) 56),(R (R Z7450 u28 28) u92 92),(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩,Z3841⟩,⟨⟨Z882,Z5325,Z882,Z882⟩,⟨(R (R u102 Z1975 102) u110 110),Z6212,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z7743 u28 28) u92 92) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4274 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4284,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z891 84),(R Z5338 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1986 7),Z6248,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),(R (R (R Z7750 u28 28) u92 92) u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4456,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1103,(R Z5468 u106 106),Z1103,Z1103⟩,⟨Z2258,(R Z6592 u31 31),Z2258,Z2258⟩,Z3373⟩,⟨⟨(R u65 Z421 65),Z4716,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),Z5619,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2459,(R (R (R Z6992 u28 28) u31 31) u92 92),Z2459,Z2459⟩,Z3593⟩,⟨⟨(R Z596 u92 92),Z4892,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u102 Z1744 102),Z5792,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7460 u31 31),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4331 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z938 u20 20),(R Z5374 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u57 Z2099 57),(R Z6316 u31 31),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3071,(R Z7799 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u102 Z289 102),Z4508,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1158 71),Z5504,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2287,(R Z6770 u31 31),Z2287,Z2287⟩,Z3424⟩,⟨⟨(R u78 Z477 78),(R Z4803 u106 106),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5665 u106 106),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u57 Z2509 57),(R (R (R Z7132 u28 28) u92 92) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3645⟩,⟨⟨(R u78 Z692 78),(R (R Z5225 u93 93) u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1822,Z5830,Z1822,Z1822⟩,⟨(R u126 Z2816 126),(R (R Z7589 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3992⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4374 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5397,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z2196,Z6440,Z2196,Z2196⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z325 71),Z4596,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1209 84),(R (R Z5547 u93 93) u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2334,(R (R (R Z6843 u28 28) u92 92) u104 104),Z2334,Z2334⟩,Z3488⟩,⟨⟨Z529,(R Z4828 u106 106),Z529,Z529⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5688,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2560,(R (R Z7249 u28 28) u92 92),Z2560,Z2560⟩,Z3716⟩,⟨⟨(R Z781 u14 14),(R Z5268 u106 106),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1859,Z6008,Z1859,Z1859⟩,⟨(R Z2877 u127 127),(R (R (R Z7645 u28 28) u92 92) u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4044⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4413 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1056,(R Z5433 u106 106),Z1056,Z1056⟩,⟨Z2242,(R (R (R Z6534 u28 28) u31 31) u92 92),Z2242,Z2242⟩,Z3322⟩,⟨⟨(R u7 Z344 7),Z4654,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1277 121),(R Z5582 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u63 Z2418 63),Z6902,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3534⟩,⟨⟨Z561,(R Z4866 u106 106),Z561,Z561⟩,⟨(R u1 Z1663 1),(R Z5763 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2661 u116 116),(R (R Z7358 u28 28) u92 92),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3801⟩,⟨⟨(R u1 Z827 1),Z5301,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1905 102),(R (R Z6130 u28 28) u92 92),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2954 121),(R Z7702 u31 31),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4295,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z899,Z5346,Z899,Z899⟩,⟨(R u7 Z1993 7),(R Z6260 u31 31),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7755 u28 28) u92 92),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4474 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1124,Z5479,Z1124,Z1124⟩,⟨Z2262,(R (R Z6636 u99 99) u104 104),Z2262,Z2262⟩,Z3382⟩,⟨⟨(R u65 Z428 65),Z4775,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,Z5627,Z1384,Z1384⟩,⟨(R u46 Z2469 46),(R Z7046 u99 99),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3614⟩,⟨⟨Z615,Z5196,Z615,Z615⟩,⟨(R u102 Z1757 102),Z5800,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2749,(R (R Z7491 u28 28) u92 92),Z2749,Z2749⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4340,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z945 84),(R Z5378 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u121 Z2125 121),Z6352,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z7824 u99 99) u104 104),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R Z4560 u106 106),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u71 Z1167 71),(R Z5519 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2291 u106 106),(R Z6786 u99 99),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3430⟩,⟨⟨(R Z490 u106 106),Z4808,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u126 Z1544 126),(R Z5670 u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2525 57),(R (R Z7138 u31 31) u99 99),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3661⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5235,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u52 Z1826 52),Z5841,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R (R Z7593 u28 28) u92 92),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,Z4001⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4384 u93 93) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z5403,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z2212,(R Z6468 u99 99),Z2212,Z2212⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z332 71),Z4602,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1220 84),(R Z5553 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2344 u110 110),(R (R Z6849 u31 31) u99 99),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3500⟩,⟨⟨Z543,(R Z4839 u106 106),Z543,Z543⟩,⟨Z1640,Z5694,Z1640,Z1640⟩,⟨(R Z2607 u116 116),(R (R Z7253 u28 28) u92 92),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3727⟩,⟨⟨(R u78 Z797 78),(R Z5272 u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R Z1868 u99 99) u116 116),Z6044,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u56 (R u52 Z2897 52) 56),(R (R Z7653 u31 31) u99 99),(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩,Z4195⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4422,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1073 u93 93),(R Z5444 u106 106),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2246,(R (R Z6546 u28 28) u92 92),Z2246,Z2246⟩,Z3333⟩,⟨⟨(R u71 Z363 71),Z4674,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5591,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2429,Z6916,Z2429,Z2429⟩,Z3563⟩,⟨⟨Z574,Z4871,Z574,Z574⟩,⟨(R u1 Z1677 1),(R Z5769 u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2665 u99 99),(R Z7429 u104 104),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3809⟩,⟨⟨(R u65 Z849 65),Z5315,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1956 102),Z6172,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u121 Z2958 121),(R (R (R (R Z7734 u28 28) u31 31) u92 92) u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4308,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z904 84),(R Z5353 u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2018 71),(R Z6276 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),(R (R Z7763 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z247,Z4480,Z247,Z247⟩,⟨Z1128,Z5486,Z1128,Z1128⟩,⟨Z2273,(R Z6674 u104 104),Z2273,Z2273⟩,Z3388⟩,⟨⟨Z450,(R Z4789 u106 106),Z450,Z450⟩,⟨(R Z1389 u92 92),Z5636,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2490,(R (R Z7097 u28 28) u92 92),Z2490,Z2490⟩,Z3618⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z5204,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1787,Z5809,Z1787,Z1787⟩,⟨Z2767,(R (R (R Z7522 u28 28) u31 31) u92 92),Z2767,Z2767⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4350,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z952 84),Z5384,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u46 Z2137 46),Z6404,(R u46 Z2137 46),(R u46 Z2137 46)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u7 Z309 7),(R Z4568 u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),(R Z5526 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2295,(R Z6811 u99 99),Z2295,Z2295⟩,Z3445⟩,⟨⟨Z503,(R (R Z4816 u93 93) u106 106),Z503,Z503⟩,⟨(R (R Z1600 u79 79) u93 93),Z5675,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u121 Z2541 121),(R (R Z7192 u28 28) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3689⟩,⟨⟨(R u7 Z714 7),(R Z5248 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u52 Z1830 52),Z5853,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u63 Z2836 63),(R Z7602 u31 31),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4011 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4392 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1028,Z5410,Z1028,Z1028⟩,⟨Z2221,(R (R Z6494 u28 28) u92 92),Z2221,Z2221⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z336 7),Z4631,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),(R Z5566 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6858 u104 104),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3506⟩,⟨⟨Z547,Z4843,Z547,Z547⟩,⟨Z1652,Z5703,Z1652,Z1652⟩,⟨(R Z2612 u116 116),(R Z7298 u31 31),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3754⟩,⟨⟨Z803,Z5283,Z803,Z803⟩,⟨(R Z1893 u38 38),Z6060,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2946 57),(R Z7672 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4205⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4436,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1077,Z5448,Z1077,Z1077⟩,⟨Z2250,(R (R Z6554 u28 28) u92 92),Z2250,Z2250⟩,Z3341⟩,⟨⟨Z387,Z4687,Z387,Z387⟩,⟨(R Z1336 u92 92),Z5596,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6939 u99 99),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3569⟩,⟨⟨Z581,Z4878,Z581,Z581⟩,⟨(R u65 Z1703 65),(R Z5775 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 (R u52 Z2672 52) 56),(R (R Z7447 u28 28) u92 92),(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩,Z3833⟩,⟨⟨Z864,Z5321,Z864,Z864⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R Z6194 u28 28) u92 92),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u121 Z2962 121),(R (R (R Z7738 u28 28) u31 31) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4319,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z910,Z5357,Z910,Z910⟩,⟨(R Z2052 u38 38),Z6304,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z3058 121),(R (R Z7779 u31 31) u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4493,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u7 Z1139 7),Z5494,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2277,(R (R Z6738 u28 28) u92 92),Z2277,Z2277⟩,Z3413⟩,⟨⟨(R Z462 u14 14),Z4795,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5645,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R Z2503 u110 110),(R (R (R Z7128 u28 28) u31 31) u92 92),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3633⟩,⟨⟨(R u78 Z683 78),Z5214,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1818,Z5821,Z1818,Z1818⟩,⟨(R u126 Z2803 126),(R (R Z7568 u28 28) u92 92),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4363,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z999 84),Z5391,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u46 Z2154 46),(R Z6416 u31 31),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z318 71),(R Z4582 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1196,(R (R Z5543 u93 93) u106 106),Z1196,Z1196⟩,⟨(R u46 Z2302 46),(R Z6830 u31 31),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3470⟩,⟨⟨Z517,(R Z4821 u93 93),Z517,Z517⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5681,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u121 Z2548 121),(R (R Z7217 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3701⟩,⟨⟨Z758,Z5252,Z758,Z758⟩,⟨(R u52 Z1835 52),Z5984,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R (R Z2873 u120 120) u127 127),Z7629,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,Z4027⟩⟩,⟨⟨⟨Z87,(R Z4403 u93 93),Z87,Z87⟩,⟨Z1046,(R Z5424 u93 93),Z1046,Z1046⟩,⟨(R Z2237 u99 99),Z6512,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3318⟩,⟨⟨(R u7 Z340 7),Z4649,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1265 121),(R Z5572 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u63 Z2404 63),(R Z6866 u99 99),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3527⟩,⟨⟨Z553,(R Z4859 u106 106),Z553,Z553⟩,⟨Z1656,(R Z5756 u106 106),Z1656,Z1656⟩,⟨(R u52 Z2620 52),(R Z7344 u31 31),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3774⟩,⟨⟨(R u1 Z814 1),Z5292,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1899 102),Z6080,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2950 121),(R (R Z7693 u28 28) u92 92),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4224⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4448,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5464 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2254,(R Z6572 u31 31),Z2254,Z2254⟩,Z3355⟩,⟨⟨(R u1 Z398 1),Z4702,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R Z5611 u106 106),Z1341,Z1341⟩,⟨Z2454,(R (R Z6961 u28 28) u92 92),Z2454,Z2454⟩,Z3575⟩,⟨⟨Z590,Z4884,Z590,Z590⟩,⟨(R Z1734 u38 38),(R Z5784 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2719,(R (R Z7452 u28 28) u92 92),Z2719,Z2719⟩,Z3854⟩,⟨⟨Z884,(R Z5328 u93 93),Z884,Z884⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R Z6216 u104 104),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7744 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4275 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4286,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z892 84),Z5340,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1987 7),Z6252,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3021 57),(R (R (R Z7751 u28 28) u92 92) u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4462,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R Z5471 u106 106),Z1105,Z1105⟩,⟨Z2259,(R Z6598 u31 31),Z2259,Z2259⟩,Z3375⟩,⟨⟨(R u65 Z422 65),(R Z4770 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5623,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2461,(R (R Z6997 u28 28) u92 92),Z2461,Z2461⟩,Z3594⟩,⟨⟨(R Z597 u92 92),Z4894,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u102 Z1750 102),Z5794,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7469 u99 99) u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4332 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R Z5375 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2105,Z6328,Z2105,Z2105⟩,⟨(R u52 Z3079 52),(R Z7808 u104 104),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4554 u106 106),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1161 71),(R (R Z5511 u93 93) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2288,Z6780,Z2288,Z2288⟩,Z3425⟩,⟨⟨(R u78 Z478 78),Z4804,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u126 Z1539 126),(R Z5666 u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2512 57),(R (R Z7133 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3647⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5228 u93 93),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1823,Z5833,Z1823,Z1823⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R (R Z7590 u28 28) u92 92) u99 99),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,(R Z3994 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4375 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5398,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2198,Z6452,Z2198,Z2198⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z326 71),Z4598,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1210,(R (R Z5549 u93 93) u106 106),Z1210,Z1210⟩,⟨Z2336,(R (R Z6844 u28 28) u92 92),Z2336,Z2336⟩,Z3489⟩,⟨⟨Z535,Z4829,Z535,Z535⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5689,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2576 52),(R (R (R Z7250 u28 28) u92 92) u99 99),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3718⟩,⟨⟨Z783,(R Z5269 u106 106),Z783,Z783⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z6016,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R u56 (R u52 Z2884 52) 56),(R (R Z7646 u28 28) u92 92),(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩,Z4191⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4414 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1062,Z5436,Z1062,Z1062⟩,⟨Z2243,(R (R (R Z6536 u28 28) u31 31) u92 92),Z2243,Z2243⟩,Z3323⟩,⟨⟨Z360,Z4655,Z360,Z360⟩,⟨(R Z1282 u93 93),(R Z5588 u106 106),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u63 Z2420 63),(R (R Z6907 u28 28) u92 92),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3545⟩,⟨⟨Z564,Z4868,Z564,Z564⟩,⟨(R u1 Z1666 1),(R Z5764 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z7369 u31 31),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3803⟩,⟨⟨(R u65 Z843 65),Z5303,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1909,(R (R Z6132 u28 28) u92 92),Z1909,Z1909⟩,⟨(R u121 Z2955 121),Z7727,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4300,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z901 84),Z5347,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1995 7),Z6264,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7758 u28 28) u92 92),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4477,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1125,Z5481,Z1125,Z1125⟩,⟨Z2263,(R Z6644 u99 99),Z2263,Z2263⟩,Z3384⟩,⟨⟨(R u65 Z431 65),Z4776,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1385,Z5630,Z1385,Z1385⟩,⟨Z2472,(R (R Z7058 u28 28) u92 92),Z2472,Z2472⟩,Z3615⟩,⟨⟨Z618,(R Z5198 u106 106),Z618,Z618⟩,⟨(R Z1762 u106 106),Z5802,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2758,(R Z7503 u31 31),Z2758,Z2758⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4342,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z947 84),(R Z5380 u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u121 Z2126 121),Z6360,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z7827 u99 99),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4562 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R (R Z5522 u93 93) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2292 u106 106),Z6790,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3437⟩,⟨⟨Z493,Z4811,Z493,Z493⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5672,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2530,Z7167,Z2530,Z2530⟩,Z3663⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5237 u106 106),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1827,Z5843,Z1827,Z1827⟩,⟨(R u63 (R u56 Z2830 56) 63),(R (R Z7594 u28 28) u92 92),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4386 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z5404,Z1023,Z1023⟩,⟨Z2213,Z6472,Z2213,Z2213⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4614,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1222,(R Z5559 u93 93),Z1222,Z1222⟩,⟨(R Z2345 u110 110),(R Z6850 u31 31),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3501⟩,⟨⟨(R Z544 u79 79),Z4840,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1641,Z5696,Z1641,Z1641⟩,⟨(R Z2608 u116 116),(R (R Z7254 u28 28) u92 92),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3729⟩,⟨⟨(R u78 Z798 78),(R Z5273 u106 106),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z6048,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7654 u31 31),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨Z141,(R Z4430 u106 106),Z141,Z141⟩,⟨(R Z1074 u93 93),Z5445,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2247,(R (R Z6548 u28 28) u92 92),Z2247,Z2247⟩,Z3335⟩,⟨⟨(R u71 Z365 71),Z4675,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5592,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2432,Z6917,Z2432,Z2432⟩,Z3564⟩,⟨⟨Z576,Z4874,Z576,Z576⟩,⟨(R u65 Z1692 65),(R Z5770 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 (R u52 Z2667 52) 56),(R (R (R Z7444 u28 28) u31 31) u92 92),(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩,Z3823⟩,⟨⟨(R u65 Z854 65),(R Z5317 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1957 102),Z6176,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2959 121),(R (R (R Z7735 u28 28) u31 31) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4315 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z905 84),Z5354,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2019 71),Z6284,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),(R (R Z7765 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z268 u14 14),Z4482,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1129,Z5488,Z1129,Z1129⟩,⟨Z2274,(R Z6680 u104 104),Z2274,Z2274⟩,Z3390⟩,⟨⟨Z456,Z4792,Z456,Z456⟩,⟨(R Z1390 u92 92),Z5638,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2499,(R Z7098 u31 31),Z2499,Z2499⟩,Z3619⟩,⟨⟨(R u78 Z679 78),Z5206,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1788,Z5817,Z1788,Z1788⟩,⟨Z2769,(R (R (R Z7526 u28 28) u92 92) u104 104),Z2769,Z2769⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4352,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z958,Z5386,Z958,Z958⟩,⟨(R u46 Z2143 46),Z6408,(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z311 7),(R Z4570 u106 106),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u71 Z1175 71),(R Z5527 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u46 Z2296 46),(R (R Z6819 u28 28) u92 92),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3446⟩,⟨⟨Z512,(R Z4817 u93 93),Z512,Z512⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5676,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u121 Z2542 121),(R Z7193 u31 31),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3690⟩,⟨⟨(R u7 Z716 7),Z5249,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1831,Z5855,Z1831,Z1831⟩,⟨Z2863,(R Z7612 u99 99),Z2863,Z2863⟩,Z4014⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4394 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1030,Z5413,Z1030,Z1030⟩,⟨Z2222,(R (R Z6496 u28 28) u92 92),Z2222,Z2222⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z337 7),Z4636,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),(R Z5567 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6859,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3517⟩,⟨⟨Z548,Z4844,Z548,Z548⟩,⟨(R Z1653 u92 92),(R Z5753 u106 106),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2613,Z7301,Z2613,Z2613⟩,Z3756⟩,⟨⟨Z804,Z5285,Z804,Z804⟩,⟨(R Z1894 u38 38),(R (R Z6062 u28 28) u92 92),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2947 57),Z7677,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4206⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4440,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1079,Z5449,Z1079,Z1079⟩,⟨Z2251,(R (R Z6558 u28 28) u92 92),Z2251,Z2251⟩,Z3351⟩,⟨⟨(R u1 Z389 1),Z4688,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1337 u92 92),(R Z5608 u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6941 u104 104),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3570⟩,⟨⟨Z583,Z4879,Z583,Z583⟩,⟨(R u65 Z1704 65),(R Z5777 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 (R u52 Z2677 52) 56),(R (R (R Z7448 u28 28) u92 92) u104 104),(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩,Z3835⟩,⟨⟨Z873,Z5322,Z873,Z873⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R Z6196 u28 28) u92 92),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u121 Z2963 121),(R (R (R Z7740 u28 28) u31 31) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4322,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z915,Z5358,Z915,Z915⟩,⟨Z2083,Z6308,Z2083,Z2083⟩,⟨(R u121 Z3059 121),(R (R Z7787 u31 31) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4494,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u7 Z1141 7),Z5495,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2278,(R (R Z6754 u28 28) u92 92),Z2278,Z2278⟩,Z3415⟩,⟨⟨(R u78 Z467 78),Z4797,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5648,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R Z7129 u28 28) u92 92),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3635⟩,⟨⟨(R u78 Z686 78),Z5215,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1819,Z5823,Z1819,Z1819⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7577,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3895⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4364,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1002 84),Z5392,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z2160 u58 58),(R Z6424 u99 99),(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z319 71),(R Z4583 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u56 Z1197 56),(R (R Z5544 u93 93) u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u46 Z2304 46),(R (R (R Z6839 u28 28) u31 31) u92 92),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3471⟩,⟨⟨Z519,(R Z4822 u93 93),Z519,Z519⟩,⟨Z1606,Z5682,Z1606,Z1606⟩,⟨(R u121 Z2550 121),(R (R Z7228 u28 28) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3707⟩,⟨⟨Z777,Z5253,Z777,Z777⟩,⟨Z1836,(R (R Z5990 u28 28) u92 92),Z1836,Z1836⟩,⟨(R Z2874 u120 120),(R Z7634 u31 31),(R Z2874 u120 120),(R Z2874 u120 120)⟩,Z4030⟩⟩,⟨⟨⟨Z88,(R Z4404 u93 93),Z88,Z88⟩,⟨Z1049,(R Z5425 u93 93),Z1049,Z1049⟩,⟨(R Z2239 u99 99),(R Z6516 u104 104),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3319⟩,⟨⟨(R u7 Z341 7),Z4650,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1270 121),(R Z5575 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u63 Z2407 63),(R Z6868 u99 99),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3528⟩,⟨⟨Z555,(R Z4861 u106 106),Z555,Z555⟩,⟨(R Z1657 u92 92),(R Z5759 u106 106),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u52 Z2623 52),(R (R (R Z7353 u28 28) u31 31) u92 92),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3776⟩,⟨⟨(R u1 Z817 1),Z5293,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1900 102),Z6104,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2951 121),(R (R Z7696 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4228⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4450,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5465 u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2255,(R (R Z6576 u31 31) u99 99),Z2255,Z2255⟩,Z3357⟩,⟨⟨(R u1 Z402 1),Z4703,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5612 u106 106),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u46 Z2455 46),(R Z6973 u31 31),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3579⟩,⟨⟨(R Z593 u92 92),Z4887,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1735 u38 38),Z5789,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2732,(R (R Z7454 u31 31) u99 99),Z2732,Z2732⟩,Z3858⟩,⟨⟨(R Z885 u20 20),(R (R Z5330 u93 93) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1977,Z6224,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7747 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4278⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27096 ok27096)
