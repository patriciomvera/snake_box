import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s39861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 7231844334202947633172) (lf 57349)) (node (lf 10805805200) (lf 1026930672914726936) (lf 10805805200) (lf 10805805200)) (node (lf 97926681079912863791333380) (lf 12483117114) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1621361843396968520) (lf 1130507971080994852) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 79790579942186610048679940) (lf 3408255) (lf 7305649331493499338784) (lf 79790579942186610048679940)) (node (lf 90068884532267569981440010) (lf 8043681221830785957916) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 125357748158536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1728691) (lf 6051162634893771505672) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 1144008871808172043) (lf 1071965575314260038) (lf 5436088337)) (node (lf 35737416605737) (lf 1026926274868150312) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510599237829) (lf 17046683734) (lf 121510599237829) (lf 121510599237829)) (node (lf 3187075) (lf 828753600028393480) (lf 3187075) (lf 3187075))) (node (node (lf 50031738707987) (lf 1117012563684425818) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224218816401005428890) (lf 1144008871808434220) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451415) (lf 1130512367516958732) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162411) (lf 6272586616372495335436) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204357) (lf 3277151) (lf 765693305882492948) (lf 1204357)) (node (lf 15235113123) (lf 136347495612440) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 954868679890862144) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693613) (lf 1130500274902138922) (lf 7315693613) (lf 7315693613))) (node (node (lf 614411) (lf 1138712) (lf 8191246169420499304480) (lf 614411)) (node (lf 11068532859376786292748) (lf 8486457122796149047324) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6376005711) (lf 116555346772044) (lf 6376005711) (lf 6376005711)) (node (lf 2089207) (lf 828743704423596040) (lf 2089207) (lf 2089207))) (node (node (lf 5570256915) (lf 1035930178205564986) (lf 999906875724660804) (lf 5570256915)) (node (lf 417811) (lf 14227767336) (lf 417811) (lf 417811)) (node (lf 1777753) (lf 9372063002007264231514) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 8191147077034557440008) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236557) (lf 17046683659) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575611) (lf 126455380754476) (lf 12953575611) (lf 12953575611)) (node (lf 15369789635) (lf 1130507970007253012) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 7453223273088327909388) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3391851) (lf 8781370837496880168982) (lf 1409359877)) (node (lf 125355399856260) (lf 139646433312792) (lf 125355399856260) (lf 125355399856260)) (node (lf 4899528773) (lf 139650862661696) (lf 4899528773) (lf 4899528773)) (node (lf 140203773452495) (lf 138002266783818) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 774698310208405636) (lf 10470121500) (lf 7305793448880598712356) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 8486529180390187106332) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12396576851988690042896) (lf 1117018059967332428) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2089211) (lf 675614716265152520) (lf 2089211) (lf 2089211))) (node (node (lf 83418980732527781374738436) (lf 13422878792) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16577405095) (lf 17046683688) (lf 16577405095) (lf 16577405095)) (node (lf 136354006204616) (lf 1144050653250650218) (lf 136354006204616) (lf 136354006204616)) (node (lf 3277077) (lf 7969885227341442498568) (lf 3277077) (lf 3277077))) (node (node (lf 88521223348365) (lf 94560953106456) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389105) (lf 9150449853951027707962) (lf 106115691389105) (lf 106115691389105)) (node (lf 9003074083391570215076) (lf 1130512368188047382) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 7453367388276404027404) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 3408249) (lf 6272613645666841002010) (lf 11074183301)) (node (lf 3288670247) (lf 94568469331996) (lf 3288670247) (lf 3288670247)) (node (lf 5436416009) (lf 954873077937373256) (lf 5436416009) (lf 5436416009)) (node (lf 679987) (lf 1103500669115629636) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 136348770959400) (lf 999900283486847014) (lf 1695889)) (node (lf 7449600047) (lf 1026915279751708712) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 14227947604) (lf 14698569923) (lf 14698569923)) (node (lf 2089087) (lf 7231844327605877866504) (lf 2089087) (lf 2089087))) (node (node (lf 13745439023113) (lf 14228217940) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 900814488574951468) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 1130514566271811592) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490077) (lf 7010429357724455305228) (lf 3490077) (lf 3490077))) (node (node (lf 2080595991) (lf 1026915279751708696) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 954865382698156090) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846534) (lf 1130525562596212762) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3162443) (lf 6051225691885624573972) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548869) (lf 3539285) (lf 7969714097152671875092) (lf 548869)) (node (lf 1335331) (lf 622616) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 9150620990736868098106) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 1130525563267301412) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 79791760605869320014209030) (lf 136348770959367) (lf 7305658338692754096160) (lf 79791760605869320014209030)) (node (lf 6862972516324592599178) (lf 9371846795140289593372) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 981897982089117834) (lf 139651399532616) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007253) (lf 7010393326728413020168) (lf 2007253) (lf 2007253))) (node (node (lf 11879456909) (lf 102259682131979) (lf 122058139484240) (lf 11879456909)) (node (lf 11215908654132681310224) (lf 981894675969933352) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 9003002018649834406036) (lf 136347495776342) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260675) (lf 7453232278088559411208) (lf 3260675) (lf 3260675))) (node (node (lf 85232590957989897410068490) (lf 15301640203) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107357) (lf 8486457131592242069548) (lf 12685107357) (lf 12685107357)) (node (lf 105785658223678075989245982) (lf 1130534357749841932) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309867) (lf 7453178237092054122508) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204359) (lf 3514795) (lf 891794095449096212) (lf 1204359)) (node (lf 6778298403) (lf 119853881704472) (lf 6778298403) (lf 6778298403)) (node (lf 98531217821735768159698950) (lf 9371900858127027437632) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676909) (lf 1130512369530224682) (lf 15906676909) (lf 15906676909))) (node (node (lf 1663115) (lf 7113736203) (lf 6494019616045590200356) (lf 1663115)) (node (lf 103915728511147) (lf 981870486714236956) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731147) (lf 136347495612492) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161176) (lf 666607517010395144) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161191059) (lf 1144016569262653498) (lf 999907975236288582) (lf 14161191059)) (node (lf 12550824099) (lf 1117009263874179112) (lf 12550824099) (lf 12550824099)) (node (lf 66526426882121) (lf 139653278580836) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260685) (lf 101164197216264) (lf 3260685) (lf 3260685))) (node (node (lf 10478164982626875818004) (lf 1117019160754192486) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 17114341567) (lf 8486529189186280128556) (lf 17114341567) (lf 17114341567)) (node (lf 1035953273856082082) (lf 137998642053140) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359035) (lf 828755799320117260) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3539307) (lf 8191093041535610290198) (lf 2483134469)) (node (lf 10846892702916925472774) (lf 85767007567900) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 44535120453641) (lf 9150620994035402981440) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973843120) (lf 118759604838488) (lf 15973843120) (lf 15973843120))) (node (node (lf 647185) (lf 1116978478823964700) (lf 8191246171619522560036) (lf 647185)) (node (lf 8707709974640019669132) (lf 1035913683316555804) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 139646433312844) (lf 1728595) (lf 1728595)) (node (lf 893021) (lf 6051225685288554807304) (lf 893021) (lf 893021))) (node (node (lf 954848892909928580) (lf 116557561364556) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819161239) (lf 136347495776296) (lf 12819161239) (lf 12819161239)) (node (lf 52232909840411) (lf 1130485978969063432) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 8191264170624869285896) (lf 3277079) (lf 3277079))) (node (node (lf 103914386137229) (lf 327704) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557105825) (lf 8043681238323460374586) (lf 106115557105825) (lf 106115557105825)) (node (lf 7449927751) (lf 1130534358420930582) (lf 7449927751) (lf 7449927751)) (node (lf 3547567) (lf 7969903243938975268876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3539321) (lf 6493992588950267789338) (lf 1105927)) (node (lf 2751766537) (lf 9150359765465805717532) (lf 2751766537) (lf 2751766537)) (node (lf 119310502125705) (lf 8486457146985404858440) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007267) (lf 1130525565549002822) (lf 2007267) (lf 2007267))) (node (node (lf 1695879) (lf 864785690750451723) (lf 828759099868315690) (lf 1695879)) (node (lf 16040468655) (lf 900822184887795752) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 1026937270387376212) (lf 46734814781461) (lf 46734814781461)) (node (lf 14093884496544902529086) (lf 8191075019440519381000) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 48929945346057) (lf 1144030862041055243) (lf 48929945346057) (lf 48929945346057)) (node (lf 11585104751532957909018) (lf 109962706092076) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810525) (lf 1130534357481406472) (lf 1810525) (lf 1810525)) (node (lf 3244321) (lf 666609716033650700) (lf 3244321) (lf 3244321))) (node (node (lf 6375596055) (lf 12482723864) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 12482953274) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720617126) (lf 1130500274231050272) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342667) (lf 7231817312605183361044) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286731) (lf 3490135) (lf 6272631656766815633428) (lf 286731)) (node (lf 11208532131) (lf 1026937269984591896) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 900825483691229248) (lf 125908377182341) (lf 125908377182341)) (node (lf 109412288176133265261412394) (lf 101166210834470) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 900799099506311300) (lf 105562444922904) (lf 7305703374689027883040) (lf 900799099506311300)) (node (lf 837765199679471754) (lf 1035913683047907356) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535388872717) (lf 9371972920119112007752) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147479) (lf 630578719991365640) (lf 8121147479) (lf 8121147479))) (node (node (lf 792721505079361672) (lf 102260353220619) (lf 7305793463174249873470) (lf 792721505079361672)) (node (lf 12953460911) (lf 1144024264971190312) (lf 12953460911) (lf 12953460911)) (node (lf 52232775721031) (lf 14630600794) (lf 52232775721031) (lf 52232775721031)) (node (lf 3449251) (lf 6494019600652427411464) (lf 3449251) (lf 3449251))) (node (node (lf 120409073868947) (lf 1106026) (lf 120409073868947) (lf 120409073868947)) (node (lf 864795044787617948) (lf 11543429164) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 139652943790286) (lf 1130491477332590612) (lf 139652943790286) (lf 139652943790286)) (node (lf 3522861) (lf 6272613637970259607564) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335435) (lf 3457381) (lf 6272586621870053474326) (lf 1335435)) (node (lf 6778363941) (lf 868376) (lf 6778363941) (lf 6778363941)) (node (lf 927851487757353094) (lf 8412697187890150195264) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13503516619794991923246) (lf 1130534359763107882) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 42334217805837) (lf 864776899690758172) (lf 7010555471708161441828) (lf 42334217805837)) (node (lf 95119232770189) (lf 119857237147676) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 1117012562409111628) (lf 13893198023) (lf 13893198023)) (node (lf 1121531563521802424) (lf 6051207670890045292552) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013756563) (lf 105558888153099) (lf 12013756563) (lf 12013756563)) (node (lf 169328146415636) (lf 139646433148968) (lf 169328146415636) (lf 169328146415636)) (node (lf 48933972287513) (lf 16643981418) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211535) (lf 7305766411889671651336) (lf 3211535) (lf 3211535))) (node (node (lf 88521223397525) (lf 85764591550488) (lf 88521223397525) (lf 88521223397525)) (node (lf 17114325167) (lf 9150620983040286703660) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 1130491477466808342) (lf 7315693605) (lf 7315693605)) (node (lf 3506491) (lf 8191120057635816423436) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3309935) (lf 972878684648833046) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 1026906483658653724) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852101) (lf 109956934762568) (lf 48933703852101) (lf 48933703852101)) (node (lf 1007735) (lf 1130511271360757822) (lf 1007735) (lf 1007735))) (node (node (lf 385031) (lf 105562444922920) (lf 828755801064947750) (lf 385031)) (node (lf 3288719399) (lf 9372062967922403770396) (lf 3288719399) (lf 3288719399)) (node (lf 5704933395) (lf 116555346788436) (lf 5704933395) (lf 5704933395)) (node (lf 2056381) (lf 7231817306008113594376) (lf 2056381) (lf 2056381))) (node (node (lf 116558702747780) (lf 622603) (lf 116558702747780) (lf 116558702747780)) (node (lf 855785096216887446) (lf 8412553061706957799468) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 104576584816600607743361050) (lf 1130494775062216712) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162395) (lf 5534689831825006821388) (lf 3162395) (lf 3162395))) (node (node (lf 8117414157133615939732) (lf 136347495235608) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 869299194305052832) (lf 900822187169611834) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 61029808136231) (lf 1130496975293464602) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260741) (lf 6124994653782087483412) (lf 3260741) (lf 3260741)))) (node (node (node (lf 581639) (lf 3391869) (lf 828755800259641370) (lf 581639)) (node (lf 58827026571307) (lf 837755299711893532) (lf 58827026571307) (lf 58827026571307)) (node (lf 118760746303624) (lf 13422477384) (lf 118760746303624) (lf 118760746303624)) (node (lf 2023651) (lf 1130534361910591562) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 981879286095626284) (lf 882802289357127728) (lf 1140957193)) (node (lf 12819226791) (lf 1026922976333217832) (lf 12819226791) (lf 12819226791)) (node (lf 51132995510293) (lf 1144030862041235540) (lf 51132995510293) (lf 51132995510293)) (node (lf 140204310257855) (lf 828752500516749320) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 48930482233353) (lf 1138774) (lf 48930482233353) (lf 48930482233353)) (node (lf 103916399648923) (lf 9371846803936382615596) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241820749) (lf 1130488178260787212) (lf 6241820749) (lf 6241820749)) (node (lf 3162407) (lf 6051207673089068548108) (lf 3162407) (lf 3162407))) (node (node (lf 35736342732825) (lf 981890277923356696) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 119859250413626) (lf 1613893) (lf 1613893)) (node (lf 6913040425) (lf 1130514567882424352) (lf 6913040425) (lf 6913040425)) (node (lf 3539277) (lf 7969687075554907602964) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 548899) (lf 3490139) (lf 6272640663966070390804) (lf 548899)) (node (lf 11476983971) (lf 704536) (lf 11476983971) (lf 11476983971)) (node (lf 8412670170696942895236) (lf 954868679756578880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742821) (lf 1130514568285077542) (lf 7315742821) (lf 7315742821))) (node (node (lf 1138699) (lf 9060401176) (lf 7305766425083811184672) (lf 1138699)) (node (lf 24741897609229) (lf 954848888681562140) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939107644646129676) (lf 1144024264971468872) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114800375) (lf 6051198663690790535176) (lf 17114800375) (lf 17114800375))) (node (node (lf 3422724115) (lf 12483354682) (lf 7969885260326791331908) (lf 3422724115)) (node (lf 864788446912544912) (lf 136347495530536) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151174) (lf 1035947768177016922) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211529) (lf 828759097586614280) (lf 3211529) (lf 3211529))) (node (node (lf 8043618171440365453450) (lf 16644104312) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 69823216705583) (lf 8486484153190006341676) (lf 69823216705583) (lf 69823216705583)) (node (lf 6913040483) (lf 1130496974890811412) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 7453205258689818394636) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3228009) (lf 7305631311597431685142) (lf 1597603)) (node (lf 125905692565637) (lf 125351439925272) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177349128326) (lf 125357211287616) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911055) (lf 1130525564072607792) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017453136398098442) (lf 954848892238331932) (lf 8781442902787499622436) (lf 81000834017453136398098442)) (node (lf 103915728511141) (lf 126454307012636) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714439) (lf 16643981388) (lf 16040714439) (lf 16040714439)) (node (lf 1040507) (lf 7010438362724686807048) (lf 1040507) (lf 1040507))) (node (node (lf 1946361877) (lf 1026926277485690944) (lf 1946361877) (lf 1946361877)) (node (lf 12819308711) (lf 15301640232) (lf 12819308711) (lf 12819308711)) (node (lf 136903762026697) (lf 1117018059967381604) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326223) (lf 882780299124572168) (lf 3326223) (lf 3326223))) (node (node (lf 86322065875085) (lf 10469212184) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028272) (lf 9372062976718496792620) (lf 175926223028272) (lf 175926223028272)) (node (lf 130307497435301) (lf 1130500273559961622) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277119) (lf 101164465651724) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221568645) (lf 3391859) (lf 8191246163922941165590) (lf 13221568645)) (node (lf 26940786663461) (lf 7379472334386467536924) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166948361) (lf 1035937872303718472) (lf 48933166948361) (lf 48933166948361)) (node (lf 1007699) (lf 1130525565012131902) (lf 1007699) (lf 1007699))) (node (node (lf 81605370723245044590002182) (lf 1138728) (lf 891813892429758502) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 94563100622888) (lf 4228243499) (lf 4228243499)) (node (lf 6107586579) (lf 981901274113589332) (lf 6107586579) (lf 6107586579)) (node (lf 1941725) (lf 6051252706886319079432) (lf 1941725) (lf 1941725))) (node (node (lf 84023517438318590189256710) (lf 136348770959436) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1107989974287171734) (lf 8412580083304722071596) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122610245066907) (lf 138001058430984) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293467) (lf 6124985642184786214924) (lf 3293467) (lf 3293467))) (node (node (lf 2214846491) (lf 954857684640038936) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 12482871354) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941383) (lf 1130511268944838682) (lf 135805726941383) (lf 135805726941383)) (node (lf 3227975) (lf 7010438369321756573716) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1630343) (lf 3506557) (lf 972878684917268506) (lf 1630343)) (node (lf 58827831861283) (lf 8043645193033766928412) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829979607107) (lf 8412697192288196706376) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056403) (lf 5460866824533992112136) (lf 2056403) (lf 2056403))) (node (node (lf 2214731785) (lf 1035922479140667399) (lf 999903583229689918) (lf 2214731785)) (node (lf 1450033) (lf 900825483422728232) (lf 1450033) (lf 1450033)) (node (lf 12544200349672429617172) (lf 15301640278) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1148555360443547838) (lf 8191093033839028895752) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 50029725442067) (lf 139646433148939) (lf 50029725442067) (lf 50029725442067)) (node (lf 102816351084699) (lf 1026915279751970860) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 1130500272888872972) (lf 14832853149) (lf 14832853149)) (node (lf 3309863) (lf 7453160222693544607756) (lf 3309863) (lf 3309863))) (node (node (lf 10625612834976808796176) (lf 1116998268757737496) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55530505183301) (lf 9150566947541339553850) (lf 55530505183301) (lf 55530505183301)) (node (lf 8121000009) (lf 1130496975964553252) (lf 8121000009) (lf 8121000009)) (node (lf 3260753) (lf 6272613642368306118676) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 90117) (lf 3424597) (lf 7305631310497920057364) (lf 90117)) (node (lf 12886220956) (lf 1035937872303685656) (lf 12886220956) (lf 12886220956)) (node (lf 97926681115943860034904068) (lf 136351925076026) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1621351947657871400) (lf 1130514568150859812) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 79791760533807327459983364) (lf 3441023) (lf 8191093047033168429088) (lf 79791760533807327459983364)) (node (lf 102816082665643) (lf 109961632350236) (lf 102816082665643) (lf 102816082665643)) (node (lf 113263322349706) (lf 126457259802696) (lf 113263322349706) (lf 113263322349706)) (node (lf 9224480056518695862450) (lf 6124949611188743929864) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436219409) (lf 864793387331960843) (lf 972888582535184458) (lf 5436219409)) (node (lf 91880723694654925561987088) (lf 1144019866924613672) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510599237781) (lf 125351439925334) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195139) (lf 7010510420318724866056) (lf 3195139) (lf 3195139))) (node (node (lf 85231410240267290920763402) (lf 1144034161180262490) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224227823600260169882) (lf 954857684774584364) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12913148743045081579550) (lf 1130514566540247052) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195179) (lf 7010456379322219577356) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335429) (lf 3293535) (lf 972878684514615316) (lf 1335429)) (node (lf 8338730055520019054755) (lf 139646433148952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 116561118134336) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315497005) (lf 138001058709546) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155211) (lf 125353654517784) (lf 972865486348484640) (lf 1155211)) (node (lf 11068532857727317475340) (lf 954848890023739420) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449747535) (lf 1117009263874179148) (lf 7449747535) (lf 7449747535)) (node (lf 2023655) (lf 7010429355525432049672) (lf 2023655) (lf 2023655))) (node (node (lf 10134659219) (lf 102263910383674) (lf 8191327254005001420868) (lf 10134659219)) (node (lf 1532083) (lf 1026937269984591912) (lf 1532083) (lf 1532083)) (node (lf 48934106603593) (lf 126459138850916) (lf 48934106603593) (lf 48934106603593)) (node (lf 3178765) (lf 8781442887394336833544) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 1035953267949748324) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405487) (lf 11543593004) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789603) (lf 1103490770289606676) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 8191093036038052151308) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483101701) (lf 3441003) (lf 6272631657866327261206) (lf 2483101701)) (node (lf 1026915284114751620) (lf 774704900767809564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 1026926275271098432) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144045712428351662) (lf 16443179088) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 774704907479523466) (lf 1026906486276390940) (lf 882795692287361060) (lf 774704907479523466)) (node (lf 8707709976289488486564) (lf 1026906484061798428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1513254010252525584) (lf 1144039658134208588) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2056411) (lf 7969669054559328321544) (lf 2056411) (lf 2056411))) (node (node (lf 117108525670547) (lf 1026930675263766600) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819259559) (lf 1117018059967332392) (lf 12819259559) (lf 12819259559)) (node (lf 16644776136) (lf 134700107522068) (lf 16644776136) (lf 16644776136)) (node (lf 3162391) (lf 8191246156226359771144) (lf 3162391) (lf 3162391))) (node (node (lf 121506840682645) (lf 109955994943512) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691389089) (lf 900822185156345914) (lf 106115691389089) (lf 106115691389089)) (node (lf 1099008066820014244) (lf 1130514567211335702) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3440961) (lf 882782498147827724) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 3424633) (lf 7231844337501482516506) (lf 13221666949)) (node (lf 2751782921) (lf 8412490002516081475612) (lf 2751782921) (lf 2751782921)) (node (lf 5973286921) (lf 8043735289215570313288) (lf 5973286921) (lf 5973286921)) (node (lf 13651140118577370775602) (lf 1130525565414785092) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1433739) (lf 139646432772107) (lf 1071957877524906022) (lf 1433739)) (node (lf 11879702699) (lf 94565113888808) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 136353669906516) (lf 14698569875) (lf 14698569875)) (node (lf 69826975096895) (lf 7305631303900850290696) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 48929945346069) (lf 1026937272601968724) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638576050203) (lf 7822320301741961707564) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029609626) (lf 137997836746760) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522845) (lf 7231790286609372577804) (lf 3522845) (lf 3522845))) (node (node (lf 4228112411) (lf 1035922479140667416) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 9150539925943575281722) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846502) (lf 1130534358689366042) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3195211) (lf 6125012668180596998164) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155655) (lf 3359063) (lf 8191075026037589147668) (lf 155655)) (node (lf 2617548835) (lf 125351037075480) (lf 2617548835) (lf 2617548835)) (node (lf 125908377215173) (lf 1116994970223198266) (lf 125908377215173) (lf 125908377215173)) (node (lf 58830516477995) (lf 1130534359360454692) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 110510650499205) (lf 85771235328024) (lf 747685504442744864) (lf 110510650499205)) (node (lf 783720904639398026) (lf 954848888547278876) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388921925) (lf 8486529204579442917448) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023543) (lf 7231754255613330292744) (lf 2023543) (lf 2023543))) (node (node (lf 10805715081) (lf 102263910137914) (lf 999917876880851032) (lf 10805715081)) (node (lf 11215908654132547092496) (lf 13422362664) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9002984002601856041108) (lf 1144050653250650198) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293443) (lf 747672310303211528) (lf 3293443) (lf 3293443))) (node (node (lf 102814874558611) (lf 15436144742) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953559213) (lf 954857686116761644) (lf 12953559213) (lf 12953559213)) (node (lf 140202699612367) (lf 1130485979774369812) (lf 140202699612367) (lf 140202699612367)) (node (lf 3391789) (lf 8191048000041778364428) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335431) (lf 3375461) (lf 8191246162823429537812) (lf 1335431)) (node (lf 3020234789) (lf 1144034160575987736) (lf 3020234789) (lf 3020234789)) (node (lf 127007083520195) (lf 12885606464) (lf 127007083520195) (lf 127007083520195)) (node (lf 1957999) (lf 1130514568553513002) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 9329000472) (lf 828755800930730020) (lf 1155085)) (node (lf 97318390292621) (lf 10469687324) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 14630469708) (lf 6375989319) (lf 6375989319)) (node (lf 136905775325369) (lf 7969660047360073564168) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403111059) (lf 900825487650652224) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 704552) (lf 12550824083) (lf 12550824083)) (node (lf 48934106505241) (lf 15435907174) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293453) (lf 972878683709308936) (lf 3293453) (lf 3293453))) (node (node (lf 10478164982626875817996) (lf 1144040758518464614) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 140200686117039) (lf 1026915280154820652) (lf 140200686117039) (lf 140200686117039)) (node (lf 1876069) (lf 972858891627593748) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 7010528436916257636364) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3162479) (lf 828753600967917590) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 954848888546983964) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286983) (lf 1116998268758081600) (lf 5973286983) (lf 5973286983)) (node (lf 15973843120) (lf 138003206307928) (lf 15973843120) (lf 15973843120))) (node (node (lf 253963) (lf 94567328481320) (lf 8191264186018032074788) (lf 253963)) (node (lf 8707709976289488437388) (lf 9150620974244193681436) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839167571) (lf 1144050653250650188) (lf 5839167571) (lf 5839167571)) (node (lf 208915397443676) (lf 6125012661583527231496) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 116558702747794) (lf 119852807847947) (lf 116558702747794) (lf 116558702747794)) (node (lf 16577454247) (lf 139646433312808) (lf 16577454247) (lf 16577454247)) (node (lf 104576584825608357357961290) (lf 1130488177992351752) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293463) (lf 972852292208951304) (lf 3293463) (lf 3293463))) (node (node (lf 121506572181645) (lf 125351036780568) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288670369) (lf 109963645616186) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449927719) (lf 1130491477735243802) (lf 7449927719) (lf 7449927719)) (node (lf 3178821) (lf 8191264172823892541452) (lf 3178821) (lf 3178821)))) (node (node (node (lf 73735) (lf 3187075) (lf 6272640667264605274138) (lf 73735)) (node (lf 3288670217) (lf 9371720694350722990108) (lf 3288670217) (lf 3288670217)) (node (lf 119310502109321) (lf 954873079279550536) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007251) (lf 1130534361642156102) (lf 2007251) (lf 2007251))) (node (node (lf 1695919) (lf 900814492534374444) (lf 972878685991010346) (lf 1695919)) (node (lf 11745452199) (lf 102260353220648) (lf 11745452199) (lf 11745452199)) (node (lf 51133264076869) (lf 9150611997831264501844) (lf 51133264076869) (lf 51133264076869)) (node (lf 14093884496544902398014) (lf 6125057697579801018376) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 18143619751945) (lf 119856096297046) (lf 18143619751945) (lf 18143619751945)) (node (lf 11585104751532957843482) (lf 8412616112101741101100) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869909) (lf 1103463281961631756) (lf 6241869909) (lf 6241869909)) (node (lf 3277089) (lf 7969660049559096819724) (lf 3277089) (lf 3277089))) (node (node (lf 6375858207) (lf 1035930175722176536) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 1026922976333447226) (lf 15235342531) (lf 15235342531)) (node (lf 9076870067985174806694) (lf 134702523744288) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440973) (lf 7305604288900155785236) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548875) (lf 3277145) (lf 6493992585651732906004) (lf 548875)) (node (lf 11476967587) (lf 1035944469373550616) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276696404162) (lf 109964048269376) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 109412288167125515646877738) (lf 138001058676774) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 109960357789828) (lf 109960223064088) (lf 891813892027105312) (lf 109960357789828)) (node (lf 1417261) (lf 85769021128732) (lf 1417261) (lf 1417261)) (node (lf 51132458639373) (lf 1035937872572366920) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523800679) (lf 5534689829625983565832) (lf 8523800679) (lf 8523800679))) (node (node (lf 1204243) (lf 981886979388424203) (lf 7969876249829001691198) (lf 1204243)) (node (lf 12953460909) (lf 116553870311464) (lf 12953460909) (lf 12953460909)) (node (lf 52232775720983) (lf 136354072559706) (lf 52232775720983) (lf 52232775720983)) (node (lf 3514795) (lf 828755799051681800) (lf 3514795) (lf 3514795))) (node (node (lf 837755303000948874) (lf 868363) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1564735) (lf 94565114232876) (lf 1564735) (lf 1564735)) (node (lf 17047478478) (lf 738671711003901972) (lf 17047478478) (lf 17047478478)) (node (lf 3178801) (lf 7010483400919983849484) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3506533) (lf 6125039690877872898070) (lf 1597579)) (node (lf 6778298373) (lf 16643981336) (lf 6778298373) (lf 6778298373)) (node (lf 8486430125394151096454) (lf 8486484164185122619456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503584176538449985582) (lf 1130507971886301232) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 80999653353768227677749252) (lf 900805696709787676) (lf 7305703376888051138596) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 9150566931048665137180) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966972619) (lf 15301640268) (lf 14966972619) (lf 14966972619)) (node (lf 1121531563521802424) (lf 6124994647185017716744) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161240211) (lf 105562445103168) (lf 14161240211) (lf 14161240211)) (node (lf 20669825044) (lf 14630469672) (lf 20669825044) (lf 20669825044)) (node (lf 66526426865689) (lf 17046683754) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244303) (lf 8191210127429340741640) (lf 3244303) (lf 3244303))) (node (node (lf 88521223397517) (lf 774704900767711256) (lf 88521223397517) (lf 88521223397517)) (node (lf 1144019871287689390) (lf 9371981911925203976236) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 6778560549) (lf 1130493676490096662) (lf 6778560549) (lf 6778560549)) (node (lf 3522875) (lf 8781415867995595816972) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 3342703) (lf 7453367393773962166294) (lf 9463472261)) (node (lf 15503515811) (lf 1035913683047612444) (lf 15503515811) (lf 15503515811)) (node (lf 5436416069) (lf 981894675969966152) (lf 5436416069) (lf 5436416069)) (node (lf 974931) (lf 1130512370872401982) (lf 974931) (lf 974931))) (node (node (lf 385055) (lf 109960223064104) (lf 828759099599880230) (lf 385055)) (node (lf 4228259887) (lf 837764092583575592) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 1117009263874195540) (lf 6107619411) (lf 6107619411)) (node (lf 2007277) (lf 7305604282303086018568) (lf 2007277) (lf 2007277))) (node (node (lf 1237015) (lf 1138764) (lf 1237015) (lf 1237015)) (node (lf 1107989974287270054) (lf 9150422824656682041388) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122610379350171) (lf 1130496974085505032) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195163) (lf 5682263784414951669772) (lf 3195163) (lf 3195163))) (node (node (lf 8117414157133615939724) (lf 139646432772120) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 869299194036617376) (lf 9150485882748046737466) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407143526599) (lf 1130500273828397082) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342661) (lf 6272568606372032331796) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122439) (lf 3416479) (lf 7010528444612839030810) (lf 1122439)) (node (lf 58826892337187) (lf 9150422815860589019164) (lf 58826892337187) (lf 58826892337187)) (node (lf 118760746287240) (lf 1026930672914841672) (lf 118760746287240) (lf 118760746287240)) (node (lf 2023635) (lf 138003608223824) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 11543085067) (lf 891809488611885104) (lf 2214731789)) (node (lf 16040452263) (lf 1035930175722176552) (lf 16040452263) (lf 16040452263)) (node (lf 12544200349672429731908) (lf 9372062998708729348180) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140203773386943) (lf 7010501413119470108680) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10330573015638421438472) (lf 125353654517846) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105015911276715) (lf 954857684640301100) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820701) (lf 1130493675819008012) (lf 6241820701) (lf 6241820701)) (node (lf 3211559) (lf 6272568601973985820684) (lf 3211559) (lf 3211559))) (node (node (lf 35736342732817) (lf 12885426200) (lf 35736342732817) (lf 35736342732817)) (node (lf 42336097181763) (lf 8412697184591615311930) (lf 42336097181763) (lf 42336097181763)) (node (lf 8121016393) (lf 137999447359520) (lf 8121016393) (lf 8121016393)) (node (lf 3178833) (lf 8781343814799604269076) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 828753600833699860) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 125351037157400) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276495052932) (lf 12885524544) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742797) (lf 137999850012710) (lf 7315742797) (lf 7315742797))) (node (node (lf 106507) (lf 9328836632) (lf 7305793446681575456800) (lf 106507)) (node (lf 26941055082509) (lf 8043735265026314502172) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 14227767372) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 6124985639985762959368) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 12483387450) (lf 8191246189211708604484) (lf 5570207763)) (node (lf 1466419) (lf 139646433067048) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 9371981937213971415130) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227913) (lf 7010555456314998652936) (lf 3227913) (lf 3227913))) (node (node (lf 981886983751221386) (lf 16643981323) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11732417495893935505438) (lf 981879283881033772) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7181475939) (lf 134702523645972) (lf 7181475939) (lf 7181475939)) (node (lf 3326257) (lf 6125057699778824273932) (lf 3326257) (lf 3326257)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 720658409120333846) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 1144039658134208536) (lf 94569074278532) (lf 94569074278532)) (node (lf 1646665) (lf 126456722931776) (lf 1646665) (lf 1646665)) (node (lf 16040911023) (lf 134703329247300) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293082253) (lf 85771235803164) (lf 909828290805055524) (lf 95118293082253)) (node (lf 97318390243469) (lf 10469851164) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 17046683724) (lf 16040845519) (lf 16040845519)) (node (lf 1007723) (lf 7231799291609604079624) (lf 1007723) (lf 1007723))) (node (node (lf 46731190542357) (lf 1035933476740448320) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819308695) (lf 15435874344) (lf 12819308695) (lf 12819308695)) (node (lf 136354006204616) (lf 1144039658134257764) (lf 136354006204616) (lf 136354006204616)) (node (lf 3178773) (lf 7969876220142187741192) (lf 3178773) (lf 3178773))) (node (node (lf 121506572230805) (lf 1026906483658555416) (lf 121506572230805) (lf 121506572230805)) (node (lf 175926223028256) (lf 7379562422871689527354) (lf 175926223028256) (lf 175926223028256)) (node (lf 1099008066820260036) (lf 134702523662358) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3309887) (lf 972878683977744396) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10000375941) (lf 3506547) (lf 909809593470238742) (lf 10000375941)) (node (lf 22542605918217) (lf 774704902915325980) (lf 22542605918217) (lf 22542605918217)) (node (lf 4899512329) (lf 109958276939848) (lf 4899512329) (lf 4899512329)) (node (lf 1007667) (lf 1130534361105285182) (lf 1007667) (lf 1007667))) (node (node (lf 1187979) (lf 125353654517800) (lf 909828290939273254) (lf 1187979)) (node (lf 7449468971) (lf 954857684640038952) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 9371927890719907987540) (lf 14698586323) (lf 14698586323)) (node (lf 1941693) (lf 6125039683181291503624) (lf 1941693) (lf 1941693))) (node (node (lf 10256777031044682629126) (lf 14227767303) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107989973884518550) (lf 8486367059599694495788) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122610245001371) (lf 1130507969201946632) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326235) (lf 6272559594774731063308) (lf 3326235) (lf 3326235))) (node (node (lf 2214846487) (lf 94563771711512) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 102261695545402) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941351) (lf 1130512368456482842) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260743) (lf 675621313334919188) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 3539325) (lf 882790194729222170) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 105563585773596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 8486484168583169130568) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056371) (lf 5534653800828964536328) (lf 2056371) (lf 2056371))) (node (node (lf 3288473609) (lf 1035922481624170540) (lf 972885284000301124) (lf 3288473609)) (node (lf 26941189365801) (lf 105558888153128) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510599237843) (lf 15435874390) (lf 121510599237843) (lf 121510599237843)) (node (lf 1148555359906676926) (lf 8781388844198808289288) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 50031738724379) (lf 14630469643) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150620029098) (lf 1035922479140929580) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832803997) (lf 134702523580428) (lf 14832803997) (lf 14832803997)) (node (lf 3326247) (lf 675616915288408076) (lf 3326247) (lf 3326247))) (node (node (lf 10625612834976808763408) (lf 109956263641112) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 55531042054213) (lf 9371927876426256826426) (lf 55531042054213) (lf 55531042054213)) (node (lf 8120999977) (lf 1130500274499485732) (lf 8120999977) (lf 8120999977)) (node (lf 3293521) (lf 6493974571253223391252) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 155653) (lf 3473749) (lf 7453205263087864905748) (lf 155653)) (node (lf 105563922071696) (lf 1117002666804314136) (lf 105563922071696) (lf 105563922071696)) (node (lf 117111478853827) (lf 139650460008506) (lf 117111478853827) (lf 117111478853827)) (node (lf 1621361843396739112) (lf 137999715794980) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 79791760605864921497911300) (lf 3539327) (lf 6494001599448057430048) (lf 79791760605864921497911300)) (node (lf 102815948431523) (lf 8412616103305648078876) (lf 102815948431523) (lf 102815948431523)) (node (lf 119860593516682) (lf 13422641224) (lf 119860593516682) (lf 119860593516682)) (node (lf 2040053) (lf 6272523563778688778248) (lf 2040053) (lf 2040053))) (node (node (lf 9731940489) (lf 864793392365174842) (lf 999910180299456586) (lf 9731940489)) (node (lf 11215841098488869093392) (lf 109956263641128) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311307415701) (lf 1144039658134208598) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227907) (lf 7231871349203642138632) (lf 3227907) (lf 3227907))) (node (node (lf 85232590831888008332066826) (lf 1144034160575987723) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559227) (lf 116559775957036) (lf 12953559227) (lf 12953559227)) (node (lf 12913288357382577569822) (lf 137998105182220) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244331) (lf 7231817308207136849932) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597573) (lf 3318163) (lf 7453367392674450538516) (lf 1597573)) (node (lf 1351717) (lf 14630469656) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 8412670166292385923136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941733) (lf 1130507971483648042) (lf 1941733) (lf 1941733))) (node (node (lf 1269899) (lf 126453166161944) (lf 6494001601647080685604) (lf 1269899)) (node (lf 11068532859376786243596) (lf 9150539909450900865052) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5302214727) (lf 1144030862041055308) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 7305577260705321746440) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 1116994971498381370) (lf 8781623064364780814404) (lf 10403094675)) (node (lf 1466531) (lf 1035944469373550632) (lf 1466531) (lf 1466531)) (node (lf 66526426882133) (lf 15301689444) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 891813890416492552) (lf 3195149) (lf 3195149))) (node (node (lf 51129237069837) (lf 1117018061242564708) (lf 51129237069837) (lf 51129237069837)) (node (lf 140200686117051) (lf 136350985551916) (lf 140200686117051) (lf 140200686117051)) (node (lf 15504007363) (lf 1130512368053829652) (lf 15504007363) (lf 15504007363)) (node (lf 3506485) (lf 828753600296828940) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630585349) (lf 3457387) (lf 6493992586751244533782) (lf 4630585349)) (node (lf 125355869642884) (lf 837755296490520604) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852103) (lf 9371972915721065496640) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040960177) (lf 16845832272) (lf 16040960177) (lf 16040960177))) (node (node (lf 774704907278172292) (lf 1035913685531148316) (lf 8191237164420267802660) (lf 774704907278172292)) (node (lf 8707655931444491223180) (lf 9150611967044938924060) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1513254010252492816) (lf 1144040757645852748) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2056379) (lf 8191029983444245594120) (lf 2056379) (lf 2056379))) (node (node (lf 117108525670533) (lf 1035937874518523976) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819259543) (lf 1144039658134208552) (lf 12819259543) (lf 12819259543)) (node (lf 136354006204616) (lf 1130480481410842632) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211543) (lf 8781541966586139164680) (lf 3211543) (lf 3211543))) (node (node (lf 103914654638221) (lf 116553870016536) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691323553) (lf 7822320309438543102010) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 137998776270870) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 7453376395475658784780) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221798021) (lf 3449251) (lf 7305631313796454940698) (lf 13221798021)) (node (lf 26940786647049) (lf 8486276978811053899804) (lf 26940786647049) (lf 26940786647049)) (node (lf 119310502125765) (lf 116561655005256) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023669) (lf 1130514570432561222) (lf 2023669) (lf 2023669))) (node (node (lf 1695883) (lf 139647305891880) (lf 8191210143922015158310) (lf 1695883)) (node (lf 11879702695) (lf 1116987273641295912) (lf 11879702695) (lf 11879702695)) (node (lf 981901281160872082) (lf 139652204838996) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 69826438225983) (lf 720650712538939400) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143619768329) (lf 1035944471588290644) (lf 18143619768329) (lf 18143619768329)) (node (lf 32439015923739) (lf 900814489246040108) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224362949183415074970) (lf 1130522262853320712) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178785) (lf 7305577262904345001996) (lf 3178785) (lf 3178785))) (node (node (lf 6375596059) (lf 94565113888792) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 9371900854828492554298) (lf 15235326147) (lf 15235326147)) (node (lf 1071983720075411622) (lf 1130493677161185312) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3244363) (lf 6272586620770541846548) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548871) (lf 3408215) (lf 8781370836397368541204) (lf 548871)) (node (lf 2885984291) (lf 136347495530520) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853765) (lf 1144016568390074426) (lf 117111478853765) (lf 117111478853765)) (node (lf 109412288176133265261609034) (lf 1130496976098770982) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 79174032212100) (lf 9060024344) (lf 8191102054232423186464) (lf 79174032212100)) (node (lf 837765199746654346) (lf 10469605404) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 44535388921869) (lf 1026930673317609544) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523817079) (lf 7305541231908302716936) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456905) (lf 954865381221548043) (lf 1071975470918910040) (lf 11879456905)) (node (lf 106114751783085) (lf 1026930672914726952) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002017000365523092) (lf 125358956118106) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3318163) (lf 8191102041038283653128) (lf 3318163) (lf 3318163))) (node (node (lf 120407060603027) (lf 15435874315) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559197) (lf 9150539918246993887276) (lf 12953559197) (lf 12953559197)) (node (lf 14967062734) (lf 1130488178797658132) (lf 14967062734) (lf 14967062734)) (node (lf 3440941) (lf 8781343810401557757964) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597575) (lf 3391845) (lf 909808493958610964) (lf 1597575)) (node (lf 55528357437477) (lf 15301640216) (lf 55528357437477) (lf 55528357437477)) (node (lf 127007486189767) (lf 1026926274868330560) (lf 127007486189767) (lf 127007486189767)) (node (lf 69826438324327) (lf 138000118448170) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 42333143965709) (lf 85771235426332) (lf 8191120070829955956772) (lf 42333143965709)) (node (lf 130304007577771) (lf 85769021210652) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731143) (lf 1035947767908483148) (lf 7449731143) (lf 7449731143)) (node (lf 136905708437720) (lf 8191020976244990836744) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12013723795) (lf 900825483422728203) (lf 12013723795) (lf 12013723795)) (node (lf 20669939748) (lf 7114244136) (lf 20669939748) (lf 20669939748)) (node (lf 66526426882073) (lf 136354877866086) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326221) (lf 1071957875511640072) (lf 3326221) (lf 3326221))) (node (node (lf 10478164980977407000588) (lf 136348770959466) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819325103) (lf 9150611975841031946284) (lf 12819325103) (lf 12819325103)) (node (lf 6778806309) (lf 1103503964429336596) (lf 6778806309) (lf 6778806309)) (node (lf 3440955) (lf 7305676342096147333132) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483200005) (lf 3260783) (lf 8191102048734865047574) (lf 2483200005)) (node (lf 10847144904496058220550) (lf 85767678656540) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 48933166964745) (lf 9372062987713613070400) (lf 48933166964745) (lf 48933166964745)) (node (lf 1949872) (lf 134705074077790) (lf 1949872) (lf 1949872))) (node (node (lf 385035) (lf 102263909990440) (lf 999889283538616356) (lf 385035)) (node (lf 1433647) (lf 1116978477548781596) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 14227783764) (lf 6107603027) (lf 6107603027)) (node (lf 2056429) (lf 6272586614173472079880) (lf 2056429) (lf 2056429))) (node (node (lf 116558232961156) (lf 119856096297036) (lf 116558232961156) (lf 116558232961156)) (node (lf 16577454231) (lf 1144050653250650152) (lf 16577454231) (lf 16577454231)) (node (lf 104576584825608357357961242) (lf 1130491476527284232) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326231) (lf 999873890375827464) (lf 3326231) (lf 3326231))) (node (node (lf 6936696433977169445004) (lf 126450682626072) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 869299194305118384) (lf 8412616119798322495546) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6912794663) (lf 1130493676758532122) (lf 6912794663) (lf 6912794663)) (node (lf 3195205) (lf 8781559983183671934988) (lf 3195205) (lf 3195205)))) (node (node (node (lf 188423) (lf 3219847) (lf 828753601236353050) (lf 188423)) (node (lf 10920688686960707141640) (lf 837755297698627612) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 118760746303684) (lf 9150539933640156676168) (lf 118760746303684) (lf 118760746303684)) (node (lf 2007219) (lf 138002265931850) (lf 2007219) (lf 2007219))) (node (node (lf 927837190414745734) (lf 94567328743468) (lf 999900283755282474) (lf 927837190414745734)) (node (lf 12819226795) (lf 981886979388424232) (lf 12819226795) (lf 12819226795)) (node (lf 51133264076821) (lf 9371972926716181774420) (lf 51133264076821) (lf 51133264076821)) (node (lf 14093884496544365527102) (lf 6272631650169745866760) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 48930482233365) (lf 1106006) (lf 48930482233365) (lf 48930482233365)) (node (lf 11585104749883086422042) (lf 8486403088396713525292) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869901) (lf 1130484879725854732) (lf 6241869901) (lf 6241869901)) (node (lf 3326241) (lf 8191020978444014092300) (lf 3326241) (lf 3326241))) (node (node (lf 1318945) (lf 102261695397912) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 102261695627322) (lf 14161633475) (lf 14161633475)) (node (lf 8121016421) (lf 138001058627616) (lf 8121016421) (lf 8121016421)) (node (lf 3457357) (lf 7453178241490100633620) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286739) (lf 3359067) (lf 7453223277486374420500) (lf 286739)) (node (lf 12013838499) (lf 116555346771992) (lf 12013838499) (lf 12013838499)) (node (lf 954873085387358340) (lf 8412616123096857378880) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 109412288176132714901618730) (lf 1130507971215212582) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 109960827576454) (lf 9328754712) (lf 972878685319921696) (lf 109960827576454)) (node (lf 26941055131685) (lf 1116978477548535836) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947140) (lf 9150620998433449492552) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523800663) (lf 5682263782215928414216) (lf 8523800663) (lf 8523800663))) (node (node (lf 1543675923) (lf 981886982677020730) (lf 891817185193279550) (lf 1543675923)) (node (lf 11879686289) (lf 622632) (lf 11879686289) (lf 11879686289)) (node (lf 48934106488855) (lf 139652607492186) (lf 48934106488855) (lf 48934106488855)) (node (lf 3383707) (lf 7010528434717234380808) (lf 3383707) (lf 3383707))) (node (node (lf 981870491076804746) (lf 1138794) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 69823350956091) (lf 1116987273641639980) (lf 69823350956091) (lf 69823350956091)) (node (lf 139652943790286) (lf 1130493676355878932) (lf 139652943790286) (lf 139652943790286)) (node (lf 3211569) (lf 7231844329804901122060) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3539301) (lf 828750302432985110) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 17046683672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035937878814244998) (lf 981890278997311552) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13503584176538181550126) (lf 1130514568956166192) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 81000833945388945089052676) (lf 85771235721244) (lf 7453277329477995986980) (lf 81000833945388945089052676)) (node (lf 103915460059277) (lf 9371927859933582409756) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714443) (lf 15435874380) (lf 16040714443) (lf 16040714443)) (node (lf 136905573990584) (lf 6493929528659879837704) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 7748434236364146507923) (lf 12885426183) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819308723) (lf 1117012562409111592) (lf 12819308723) (lf 12819308723)) (node (lf 66526426767385) (lf 139654620758136) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260687) (lf 7305793433487435923464) (lf 3260687) (lf 3260687))) (node (node (lf 103914654638235) (lf 864776894657298456) (lf 103914654638235) (lf 103914654638235)) (node (lf 1581121) (lf 1116987273641803820) (lf 1581121) (lf 1581121)) (node (lf 13134568224772871192612) (lf 1130494776001740822) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3211583) (lf 828759097855049740) (lf 3211583) (lf 3211583)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 882787995705966614) (lf 10000343173)) (node (lf 15503581351) (lf 1116978477548240924) (lf 15503581351) (lf 15503581351)) (node (lf 44535120437257) (lf 13422395464) (lf 44535120437257) (lf 44535120437257)) (node (lf 974899) (lf 1130514569895690302) (lf 974899) (lf 974899))) (node (node (lf 647199) (lf 1105960) (lf 855785095410728998) (lf 647199)) (node (lf 7449485359) (lf 864785690750451752) (lf 7449485359) (lf 7449485359)) (node (lf 5839151123) (lf 119860995244116) (lf 5839151123) (lf 5839151123)) (node (lf 2007261) (lf 693629114774667272) (lf 2007261) (lf 2007261))) (node (node (lf 47830836387863) (lf 125353654517836) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989974287270038) (lf 864785691555921964) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 121510733373595) (lf 1130500272620437512) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244315) (lf 5903624713299868942348) (lf 3244315) (lf 3244315))) (node (node (lf 8117414155484147122316) (lf 837764092583575576) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869298094524989600) (lf 9371846811632964010042) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 131407143526567) (lf 138001058578458) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162439) (lf 6493929535256949604372) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1237127) (lf 3441021) (lf 7453250302382673575962) (lf 1237127)) (node (lf 58827831877675) (lf 7379562406379015110684) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 109958277021768) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 138004682096720) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 11543863340) (lf 891817192172601406) (lf 3288473613)) (node (lf 16040583343) (lf 102261695397928) (lf 16040583343) (lf 16040583343)) (node (lf 12544200349672429731860) (lf 14630469718) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1148555360443678942) (lf 7305649318299359805448) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1269787) (lf 9329000534) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 981879282807177260) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241755165) (lf 1130494775330652172) (lf 6241755165) (lf 6241755165)) (node (lf 3227943) (lf 6493929530858903093260) (lf 3227943) (lf 3227943))) (node (node (lf 87045020344130017658339344) (lf 1026926274868150296) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 46734143692867) (lf 8486484160886587736122) (lf 46734143692867) (lf 46734143692867)) (node (lf 8121016361) (lf 1130525562998865952) (lf 8121016361) (lf 8121016361)) (node (lf 3211601) (lf 6051252713483388846100) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1106053) (lf 3211615) (lf 7010510426915794632724) (lf 1106053)) (node (lf 15235080355) (lf 126450683002904) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276696404100) (lf 105560230428736) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7315742765) (lf 1130525563401519142) (lf 7315742765) (lf 7315742765))) (node (node (lf 221195) (lf 1105944) (lf 882793493264105504) (lf 221195)) (node (lf 11068262641749675245580) (lf 116558702215196) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465227) (lf 1026937269984591948) (lf 5436465227) (lf 5436465227)) (node (lf 2040055) (lf 6272559592575707807752) (lf 2040055) (lf 2040055))) (node (node (lf 1812127763) (lf 1026922976333217803) (lf 909834882237677636) (lf 1812127763)) (node (lf 483379) (lf 116554004594728) (lf 483379) (lf 483379)) (node (lf 103367511405016791359471638) (lf 1117012562409242714) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260681) (lf 7305703361494888349704) (lf 3260681) (lf 3260681))) (node (node (lf 1286173) (lf 16644137080) (lf 1286173) (lf 1286173)) (node (lf 11732696719620923834398) (lf 9150566939844758159404) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 7181492323) (lf 138001058529300) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 6493992581253686394892) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3342697) (lf 7969714098252183502870) (lf 1089541)) (node (lf 125355869642914) (lf 126450951569432) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120453701) (lf 12885770304) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114718415) (lf 134703463465030) (lf 17114718415) (lf 17114718415))) (node (node (lf 6346382602072256233604) (lf 981870490002604060) (lf 972878685588357156) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 136349911810076) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978770998051014) (lf 1035953265466703948) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1007707) (lf 7305586267904576503816) (lf 1007707) (lf 1007707))) (node (node (lf 5704458261) (lf 1116998270033264704) (lf 5704458261) (lf 5704458261)) (node (lf 16577454265) (lf 868392) (lf 16577454265) (lf 16577454265)) (node (lf 14564360392) (lf 1117019159479009382) (lf 14564360392) (lf 14564360392)) (node (lf 3195157) (lf 8191237149027105013768) (lf 3195157) (lf 3195157))) (node (node (lf 103914386186381) (lf 1035913683047514136) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926222913568) (lf 8412580091001303466042) (lf 175926222913568) (lf 175926222913568)) (node (lf 1099008066820260004) (lf 138001058545686) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3350935) (lf 7453340366678639755276) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 6051252716781923729434) (lf 11074117765)) (node (lf 2751782949) (lf 7822194192156302082076) (lf 2751782949) (lf 2751782949)) (node (lf 5973352521) (lf 1117002666804346952) (lf 5973352521) (lf 5973352521)) (node (lf 811091) (lf 1130512371275055172) (lf 811091) (lf 811091))) (node (node (lf 1187975) (lf 126452897726504) (lf 101166210482214) (lf 1187975)) (node (lf 4228243495) (lf 94563771711528) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 125358553464916) (lf 14295916739) (lf 14295916739)) (node (lf 1810621) (lf 828750301493461000) (lf 1810621) (lf 1810621))) (node (node (lf 10134634630) (lf 14228185172) (lf 10134634630) (lf 10134634630)) (node (lf 16711688377) (lf 864785693569187884) (lf 16711688377) (lf 16711688377)) (node (lf 120410684874907) (lf 1103489669972656136) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375389) (lf 6493920523659648335884) (lf 3375389) (lf 3375389))) (node (node (lf 4228128799) (lf 981879282806915096) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 1116994970222952506) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 1130514567479771162) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293511) (lf 7969669061156398088212) (lf 3293511) (lf 3293511)))) (node (node (node (lf 22541666230281) (lf 3359103) (lf 6125057710773940551712) (lf 22541666230281)) (node (lf 90068884478223274941366282) (lf 9150449837458353291292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 981894677043822664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 5682227753418909384712) (lf 1859795) (lf 1859795))) (node (node (lf 5435957257) (lf 94567328989228) (lf 108863999836230) (lf 5435957257)) (node (lf 35737416622125) (lf 981890277923356712) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307530437) (lf 868438) (lf 119311307530437) (lf 119311307530437)) (node (lf 9408965512754617893054) (lf 6272640657369000624136) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 50029859659795) (lf 14630871130) (lf 50029859659795) (lf 50029859659795)) (node (lf 9224227824150620029082) (lf 94565114150956) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510666338460) (lf 138001058463756) (lf 121510666338460) (lf 121510666338460)) (node (lf 3408169) (lf 6051225687487578062860) (lf 3408169) (lf 3408169))) (node (node (lf 106113677893777) (lf 981894675969933336) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042086981) (lf 125356808634426) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778593321) (lf 134702523777060) (lf 6778593321) (lf 6778593321)) (node (lf 3342673) (lf 828750302298767380) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 720657309608706068) (lf 286725)) (node (lf 12886220944) (lf 5771984920) (lf 12886220944) (lf 12886220944)) (node (lf 125907571876035) (lf 9371972912422530613306) (lf 125907571876035) (lf 125907571876035)) (node (lf 59930564976683) (lf 1103500666968145956) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 79791760605869319544422404) (lf 9060319243) (lf 828753601639006240) (lf 79791760605869319544422404)) (node (lf 102816082649251) (lf 8486403079600620503068) (lf 102816082649251) (lf 102816082649251)) (node (lf 119860392116362) (lf 136352864600136) (lf 119860392116362) (lf 119860392116362)) (node (lf 2007269) (lf 6493884492663606050824) (lf 2007269) (lf 2007269))) (node (node (lf 10805715085) (lf 900822189115768890) (lf 118759604551760) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 954873077803057192) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002018649834406084) (lf 1117019159478976598) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3252619) (lf 7305658325498614562824) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897477251082) (lf 15301927012) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12685107373) (lf 8412670155297269645356) (lf 12685107373) (lf 12685107373)) (node (lf 12913288357382309134366) (lf 1130525561656688652) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3260715) (lf 7305604284502109274124) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1138823) (lf 3342687) (lf 882786896194338836) (lf 1138823)) (node (lf 2751766563) (lf 1035947767908483096) (lf 2751766563) (lf 2751766563)) (node (lf 98531217821735768226848774) (lf 9150539929242110165056) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941677) (lf 1130511270018580522) (lf 1941677) (lf 1941677))) (node (node (lf 1400971) (lf 7113736199) (lf 828753601907441700) (lf 1400971)) (node (lf 97318390292645) (lf 9371900838335818137628) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 704588) (lf 6375989323) (lf 6375989323)) (node (lf 8121147481) (lf 7453151213295266594824) (lf 8121147481) (lf 8121147481))) (node (node (lf 12013707411) (lf 1144016568389681163) (lf 972886377069412422) (lf 12013707411)) (node (lf 1466515) (lf 116555346772008) (lf 1466515) (lf 1466515)) (node (lf 48934106603545) (lf 136354743648356) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244301) (lf 909828288926007304) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 1144039659006836836) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575599) (lf 139649520484396) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 1130514567077117972) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 7453232280287582666764) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409392645) (lf 3506539) (lf 7453223278585886048278) (lf 1409392645)) (node (lf 1368103) (lf 900805692213231644) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 1035933474525855808) (lf 5436416071) (lf 5436416071)) (node (lf 1949932) (lf 134704671424600) (lf 1949932) (lf 1949932))) (node (node (lf 385041) (lf 85771235967004) (lf 891802891542118436) (lf 385041)) (node (lf 8707709976289488486540) (lf 9371972895929856196636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1513254010118275088) (lf 136347495776332) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1007709) (lf 5903651732698609958920) (lf 1007709) (lf 1007709))) (node (node (lf 85771907383428) (lf 116553870311435) (lf 85771907383428) (lf 85771907383428)) (node (lf 12013854871) (lf 1144040757645852712) (lf 12013854871) (lf 12013854871)) (node (lf 1794139) (lf 1130484879457419272) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 909801896888844296) (lf 3227927) (lf 3227927))) (node (node (lf 121506840682637) (lf 5771690008) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557171377) (lf 900822185827434554) (lf 106115557171377) (lf 106115557171377)) (node (lf 7986864231) (lf 1130525562327777302) (lf 7986864231) (lf 7986864231)) (node (lf 3522881) (lf 891789697402585100) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7231862348606289805445) (lf 3506553) (lf 7453205266386399789082) (lf 7231862348606289805445)) (node (lf 3288670245) (lf 774704904928591900) (lf 3288670245) (lf 3288670245)) (node (lf 110514274869385) (lf 8412670170690432434248) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056437) (lf 138001997496390) (lf 2056437) (lf 2056437))) (node (node (lf 1433735) (lf 837764098019508268) (lf 891803991053746214) (lf 1433735)) (node (lf 12819243183) (lf 1144008871808172072) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 8486529211176512684116) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902529118) (lf 7969714090555602108424) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 48930482233367) (lf 116557561544788) (lf 48930482233367) (lf 48930482233367)) (node (lf 11585104751532957909034) (lf 8043681230626878980140) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224371956382669815962) (lf 1130525561388253192) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211553) (lf 7453151215494289850380) (lf 3211553) (lf 3211553))) (node (node (lf 4228112407) (lf 981886979388424216) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 981886979388653626) (lf 13624729795) (lf 13624729795)) (node (lf 1108012517094375590) (lf 1130496975696117792) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3260747) (lf 7010456383720266088468) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 155659) (lf 3424599) (lf 6125057704176870785044) (lf 155659)) (node (lf 2886000675) (lf 14227767320) (lf 2886000675) (lf 2886000675)) (node (lf 125907571875973) (lf 9372062984415078187066) (lf 125907571875973) (lf 125907571875973)) (node (lf 109412288176133265261609002) (lf 134702523793446) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 900799099506311300) (lf 102263909990424) (lf 7305676353091263610912) (lf 900799099506311300)) (node (lf 837764100167843978) (lf 1026906483658948636) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 42336231399437) (lf 9150611991234194735176) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 7453115184498247565320) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 954865384912748602) (lf 1071978769453793374) (lf 11879587985)) (node (lf 11879702701) (lf 1035937872303685672) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834291348) (lf 126458467762266) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3350935) (lf 8781397851398063046664) (lf 3350935) (lf 3350935))) (node (node (lf 120409073885339) (lf 15436177510) (lf 120409073885339) (lf 120409073885339)) (node (lf 12684992669) (lf 9371900847131911159852) (lf 12684992669) (lf 12684992669)) (node (lf 17047478490) (lf 720657312494387220) (lf 17047478490) (lf 17047478490)) (node (lf 3457325) (lf 6051252709085342334988) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3424613) (lf 6125012669280108625942) (lf 1204363)) (node (lf 6778331173) (lf 15435874328) (lf 6778331173) (lf 6778331173)) (node (lf 127007486173379) (lf 119859653066816) (lf 127007486173379) (lf 127007486173379)) (node (lf 69826438324271) (lf 1130525563669954602) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 42333143932933) (lf 837755301926486044) (lf 828759099465662500) (lf 42333143932933)) (node (lf 103915460059301) (lf 1116978477548617756) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 119853881704524) (lf 7449862223) (lf 7449862223)) (node (lf 136905708437688) (lf 5682272789415183171592) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14161207443) (lf 105562445021248) (lf 14161207443) (lf 14161207443)) (node (lf 20669939732) (lf 136347495612456) (lf 20669939732) (lf 20669939732)) (node (lf 66526426865737) (lf 139653412798566) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162383) (lf 7231979435594699227144) (lf 3162383) (lf 3162383))) (node (node (lf 10478164982626875768844) (lf 1144050654123114616) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 17114325179) (lf 9371972904725949218860) (lf 17114325179) (lf 17114325179)) (node (lf 7315693637) (lf 1130488178931875862) (lf 7315693637) (lf 7315693637)) (node (lf 3473723) (lf 7453250294686092181516) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 6494019608349008805910) (lf 4630683653)) (node (lf 10847144907794660253702) (lf 10469310492) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 4899528713) (lf 954873077803089992) (lf 4899528713) (lf 4899528713)) (node (lf 1933488) (lf 138003608961118) (lf 1933488) (lf 1933488))) (node (node (lf 647179) (lf 105557411561483) (lf 8191327236412815376420) (lf 647179)) (node (lf 3288719403) (lf 1144000075715657756) (lf 3288719403) (lf 3288719403)) (node (lf 5704933443) (lf 1026937269984608340) (lf 5704933443) (lf 5704933443)) (node (lf 2056413) (lf 7010456377123196321800) (lf 2056413) (lf 2056413))) (node (node (lf 954848892909928580) (lf 1105996) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16577257623) (lf 102266124582956) (lf 16577257623) (lf 16577257623)) (node (lf 104576584825608357357895706) (lf 1130493675550572552) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490073) (lf 8191327221019652587528) (lf 3490073) (lf 3490073))) (node (node (lf 8117288054694580748428) (lf 7113867288) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 869299194305118368) (lf 8486403096093294919738) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61029808365639) (lf 1130494776270176282) (lf 61029808365639) (lf 61029808365639)) (node (lf 3227973) (lf 5682272796012252938260) (lf 3227973) (lf 3227973)))) (node (node (node (lf 319495) (lf 3375485) (lf 6494019610548032061466) (lf 319495)) (node (lf 1400875) (lf 8043618171436002656284) (lf 1400875) (lf 1400875)) (node (lf 110514207752328) (lf 981894675970048072) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056439) (lf 1130525565817438282) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 954857688331354156) (lf 7305793455477668479024) (lf 1187857)) (node (lf 16040452267) (lf 12482723880) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 1117009263874359380) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310388927) (lf 6493992579054663139336) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 48929945329673) (lf 704523) (lf 48929945329673) (lf 48929945329673)) (node (lf 105016045559979) (lf 9150485875051465343020) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241869853) (lf 1130485979237498892) (lf 6241869853) (lf 6241869853)) (node (lf 3227941) (lf 8781316788803793485836) (lf 3227941) (lf 3227941))) (node (node (lf 35736342749213) (lf 954868679756480536) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235375299) (lf 1116994970223034426) (lf 15235375299) (lf 15235375299)) (node (lf 6913040457) (lf 1130507970812559392) (lf 6913040457) (lf 6913040457)) (node (lf 3490125) (lf 693635711844433940) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548883) (lf 3473755) (lf 738671708118220820) (lf 548883)) (node (lf 15235063971) (lf 1117009263874179096) (lf 15235063971) (lf 15235063971)) (node (lf 1026930679425286276) (lf 9371846814931498893376) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941613) (lf 1130512369261789222) (lf 1941613) (lf 1941613))) (node (node (lf 109960827576452) (lf 116557561364504) (lf 999900283084193824) (lf 109960827576452)) (node (lf 26941055131661) (lf 1144000075715411996) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947084) (lf 1117002666804592712) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986798679) (lf 5903624711100845686792) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 12482723847) (lf 891820483728162884) (lf 1812111379)) (node (lf 12953460881) (lf 125351037075496) (lf 12953460881) (lf 12953460881)) (node (lf 52232641372183) (lf 9150612001129799385178) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 7305676339897124077576) (lf 3178761) (lf 3178761))) (node (node (lf 981886983818403978) (lf 16643981319) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 69823350956063) (lf 119858310889516) (lf 69823350956063) (lf 69823350956063)) (node (lf 1859683) (lf 1103473178103300116) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 7305631306099873546252) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3178857) (lf 7010483406417541988374) (lf 1597587)) (node (lf 125905692565667) (lf 1035953265466703896) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177416278150) (lf 9150566950839874437184) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 17114718439) (lf 138000521101360) (lf 17114718439) (lf 17114718439))) (node (node (lf 81000834017446539126980612) (lf 954848891969896476) (lf 8191147092427720228900) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 125354795368476) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972615) (lf 868428) (lf 14966972615) (lf 14966972615)) (node (lf 2056315) (lf 828744803935240200) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 12885426187) (lf 1220629) (lf 1220629)) (node (lf 12416606375) (lf 1144034160575987752) (lf 12416606375) (lf 12416606375)) (node (lf 12691900403601361141784) (lf 9150621013826612281444) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3293455) (lf 7453367386077380771848) (lf 3293455) (lf 3293455))) (node (node (lf 121506840682651) (lf 85767007469592) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738356162593) (lf 1144008871808679980) (lf 35738356162593) (lf 35738356162593)) (node (lf 125909316706469) (lf 1130496975025029142) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244351) (lf 7453277316283856453644) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074084997) (lf 3359091) (lf 891795194960723990) (lf 11074084997)) (node (lf 1035923583015338118) (lf 1144000075715117084) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286981) (lf 1026930672914759752) (lf 5973286981) (lf 5973286981)) (node (lf 1007715) (lf 138001460625470) (lf 1007715) (lf 1007715))) (node (node (lf 647215) (lf 327691) (lf 882806693175001126) (lf 647215)) (node (lf 3154468903) (lf 900814488306286632) (lf 3154468903) (lf 3154468903)) (node (lf 6107586627) (lf 8486484175180238897236) (lf 6107586627) (lf 6107586627)) (node (lf 2007229) (lf 8191047997842755108872) (lf 2007229) (lf 2007229))) (node (node (lf 10256524826167014998022) (lf 9329000524) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1107986675349635222) (lf 105564659515436) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610245066955) (lf 134702523547656) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277083) (lf 6051198665889813790732) (lf 3277083) (lf 3277083))) (node (node (lf 8117414157133615890572) (lf 94563100622872) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1597507) (lf 981886979388571706) (lf 1597507) (lf 1597507)) (node (lf 127008828350631) (lf 1130507970409906202) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211591) (lf 828744804740546580) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1368199) (lf 3473789) (lf 891813891624452122) (lf 1368199)) (node (lf 58827831894059) (lf 7822284264148849655836) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979623499) (lf 119860189937736) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056419) (lf 1130534363252768862) (lf 2056419) (lf 2056419))) (node (node (lf 5435957261) (lf 1026915282369413164) (lf 972881985465417790) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 1116994970222805032) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544200348022960848916) (lf 1144034160575987798) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1148555360443678910) (lf 7453223270889304653832) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 50029859676187) (lf 136348770959446) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015911211163) (lf 11543347244) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853205) (lf 1130496974353940492) (lf 14832853205) (lf 14832853205)) (node (lf 3260711) (lf 7231799293808627335180) (lf 3260711) (lf 3260711))) (node (node (lf 10625473221738958618640) (lf 105560230330392) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 46734412161093) (lf 981886980462428218) (lf 46734412161093) (lf 46734412161093)) (node (lf 6912811049) (lf 1130534359092019232) (lf 6912811049) (lf 6912811049)) (node (lf 3244369) (lf 6125039689778361270292) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138821) (lf 3244383) (lf 6494019607249497178132) (lf 1138821)) (node (lf 12013887651) (lf 7114244120) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 1116998268757835840) (lf 1630279) (lf 1630279)) (node (lf 7315693645) (lf 1130534359494672422) (lf 7315693645) (lf 7315693645))) (node (node (lf 352267) (lf 196619) (lf 891800692518862880) (lf 352267)) (node (lf 11068532859376786292772) (lf 8412670146501176623132) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465223) (lf 1035944469373550668) (lf 5436465223) (lf 5436465223)) (node (lf 17114783975) (lf 6493920521460625080328) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422773267) (lf 1026922978950807610) (lf 972885277557784644) (lf 3422773267)) (node (lf 417827) (lf 981901273039798312) (lf 417827) (lf 417827)) (node (lf 103367511432038389123694614) (lf 1144034160576118874) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293449) (lf 792708306576998408) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236565) (lf 17046757502) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732696719070832476190) (lf 125355869110316) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15504023779) (lf 1103486372243030036) (lf 15504023779) (lf 15504023779)) (node (lf 3391797) (lf 828752500785184780) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3359083) (lf 8191075027137100775446) (lf 872488965)) (node (lf 1026915284114751620) (lf 136347495776280) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 136352327729216) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114718383) (lf 138001998348358) (lf 17114718383) (lf 17114718383))) (node (node (lf 702640716170477700) (lf 10469212171) (lf 1071957877390688292) (lf 702640716170477700)) (node (lf 130303739076749) (lf 139648446742556) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396576851988690042896) (lf 125351439925324) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007675) (lf 7453160220494521352200) (lf 1007675) (lf 1007675))) (node (node (lf 5704491029) (lf 981894679258415176) (lf 5704491029) (lf 5704491029)) (node (lf 12416508055) (lf 16643981352) (lf 12416508055) (lf 12416508055)) (node (lf 16644776148) (lf 9372063008604333998182) (lf 16644776148) (lf 16644776148)) (node (lf 3227925) (lf 891787498379329544) (lf 3227925) (lf 3227925))) (node (node (lf 121506572230797) (lf 85769020735512) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691421857) (lf 8486367067296275890234) (lf 106115691421857) (lf 106115691421857)) (node (lf 1099004218327990436) (lf 1130507970141470742) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375425) (lf 7305793435686459179020) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 6125039693076896153626) (lf 13221601413)) (node (lf 26940786663433) (lf 774704903586414620) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933703852041) (lf 1144024264971223112) (lf 48933703852041) (lf 48933703852041)) (node (lf 811059) (lf 134703328395332) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 126453166161960) (lf 972878685722574886) (lf 1433745)) (node (lf 7449468967) (lf 11543085096) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 126458065109076) (lf 14295916691) (lf 14295916691)) (node (lf 1126034063100707004) (lf 7010483398720960593928) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 18143619768341) (lf 14227767307) (lf 18143619768341) (lf 18143619768341)) (node (lf 16644571321) (lf 9150449846254446313516) (lf 16644571321) (lf 16644571321)) (node (lf 9224371956933029675210) (lf 1130512367248523272) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440925) (lf 828743704692031500) (lf 3440925) (lf 3440925))) (node (node (lf 6375612447) (lf 11543085080) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 116560715481146) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 137999044706330) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342663) (lf 8191029990041315360788) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 6493992592248802672672) (lf 40134926082057)) (node (lf 90068884532267570048622602) (lf 900805692481929244) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385855918090) (lf 9150566955237920948296) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1859763) (lf 5903588682303826657288) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 1116987274916986924) (lf 972886383511928902) (lf 3288604689)) (node (lf 35737416622121) (lf 12885426216) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311307530389) (lf 16643981398) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162371) (lf 6494001586253917896712) (lf 3162371) (lf 3162371))) (node (node (lf 50031738740763) (lf 119856096428122) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150619963546) (lf 1116987273641558060) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 1130507969470382092) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 6125012663782550487052) (lf 3457321) (lf 3457321))) (node (node (lf 105563922071696) (lf 13422362648) (lf 105563922071696) (lf 105563922071696)) (node (lf 97926090784102505085681668) (lf 126456320278586) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8120770601) (lf 138001058660388) (lf 8120770601) (lf 8120770601)) (node (lf 3375445) (lf 7010483405318030360596) (lf 3375445) (lf 3375445)))))))
set_option maxRecDepth 524288 in
private def p39861 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b2e6e386e51b914b2615d80c0a58f1b2c430887310e11dfe42a877e8333008402981d703314b1631585eaa587029436186c50336065c36886cf006a0084092823b0576075a960cd8d0786372c0af833b1b5d28a636186c1148228a42c08a1ea57f18ac324486390ca218a95ec73701b136fe6eb91fb1b7d4aee912922a9b7b36f495cd1fb1ba920064398800a56f0c7419751c1878237523d4d1c10f514ad618e832c9bf70294362828f1af300d48ef4d7384de0f2c9188d731af20a646fd52b3814a1b0c362803f008235fc6d081250372066243ec87f10fa4742958cdd10c1237728a4d1491a954abe1ee801aa55b04948ef52ab85f24aa6366864ea51f0c749475283a50636bc0ec8db0a53b055c08e81151b191e0643587809ae74a746b98d76a54f1b0c715918f1c5148ee05382ed0d8a0a44104923aa54b083c2e88250a49f036492791fca54721743ba52a182c2055a94fc0fb01ea351294ec29b052e37e294dc7692533217438d528180de097c940529781be081a94ac06d02ad4a4e03680d924a2056a948c10301b14a3e196886706d14a3643f87a8a5171b0c944c0a909094a1e07f80fb1a994a1605180c0a507076c0f08dca8f2b1e0c3ca83049ae70a546b9408f80aa023a940c041010149fe4368724a3ef47dc182513f8cc61b2c89f8856a3c7478c37547158e2a21f43d0527d80ba02f2383c0d90e661c1c3ba824ea4f721b43c1524fa49e1dd293cc06f24cd49de25b9262a4eb036405a92738e5e21ac391524980be03023b8ca6504622b02387c6d10d9e014c02a81d48e1b1f7c06c870f0e711c063b887790e021c3438b87dd249149c639980d8a4934924042526f81b21094399926d90ba1f62935c06f00e2385a934c33b1c9d499e107824aa4cb0f7428b8428a4c71b0c3608594a4c300d414851fb814a47ea92fd18f1cd14976040800502ad496e366864a8f2b21b43ca525980aa023292bd24d01b1495642e8746a4a701dc04652518e8e493e42e8732a49b1cd48ba81568f331c343cc524b83c207946e3524980121092923c09d013e3742922c86b0e85490e036804301f20594920c08123eb03648fa8716a47f213c3ab523d8d8a0864148523b85a248e6037923781b21ccc3838775049148d605180bea41b48343b8523383c2055a918c1b3243d48be4358770a45b21b43a9522b8da21b3436282c70596029c176821305211f5643587d4a4531d4c913c86d0e61489636286c105ce0f141d952238d8a1b041d980ed076a126c0fa80d9244347d43b2521f8d8a1b0c90ec0a5032d486e33d866f00ea01dc1ab52198d8a1b041e183b2a42f036439787010eca07da90ac1050119484e3a4884f0eed48460ab8081241f1d0c906c86b0e2d482e3b3873d90da1cf2122c0a7048945a60549168a4131c343bc520780a60232902c881108321cc42052038ef203643868736a3f71b1436191fa848b0bb4146423d847a008c122520188d647c28ffc0a523f547f61078248a3f704ac0cd51f9860647de06c879323eb21ac39751f38d8612ac2538e719cd6463c73851f180e6024a8f7c6cd0cee199c02b80590b8147b63668646a3d701e41ef8434a3d300948f3c0390475479637491e390fa1c54437c86f0d954786085808ca3bf1b148eec6c323b702940cd51d9896e16528ebc6c50d82475617a83b2a37b18dc37b4867a37a1ea210dc21b043a1a0a356c6850a721ab2389c4f5100e1aa43898866a3a705ec0d451d18d1a1e828e7c8610f3f21cc3cf51cd85f20ee28e5c70123931fcc26051c78d3a1a141ae86aea38b0ecc0758592a387085c01d51c18e2a1efa3d0c6b90dd51c463d083bb0e221f0a8dfc87d237b21fc3ce516d865e2056365916d0f41200e43288028ebb205443f875ca3771b0434c86f68e9f1c4c3a747b1903220a43d851b98ffe46de43f8814a36b043c18c51b38d0a1ab2405c87f101546c6362837d06fe0ca414551afa3521a0a3afc75f235b21943d051ab862e0c4407651a9806a00dc2d451a784420bbc14551a585da0a228d1c2eb0515468634385bb0db2141a8cfc4cb09e5467601080370829466e031841ca33308541099184a32f0df48c280a704260bb414542af84260abc144519580e6464e086808ca323049c0a3518f815212c41f38488a31b2c4c65185fb1939462e8c58f4b088e3d028c5c45d08963cfa8c4c305230f1dc4435879287031b141c38380a30b1b141c0518381c216328c0c4b70b1945fe1c586dea2fb0384100517b80f210c2047c0730216023a8bcc009000a000424f84450a2a108c0ac91778fb645d64278748a2e7029c1c0890ea2e30394074803aa2df1b2c417916d90ca21d210bc215042e1a0a8b5c079096210c28b4c4b30911459e34c858ea2cb191c32782e922c712ec07646b38d361aca8b0c49d0985457e0858200a2bb042c8adc07301194566085915780e611ac04751558246052235ac6850d69454e34286990d614546039810d0121453e25f914d8faa452e43587f2a29335842a48d66a28f1b2c1dc887110e61f028a2c56d0d7a11dc30d91438a9645063658815227f21fc437513d85de0a32416c873105944ee35e856d0c4644e614f91378d961e3c42a8876a26b1af42b684770aa144ce42f913190fe21f2897c6910a5a1aa2896c1330329137626e84df007544ae35486550659) (ReplayFast.packedGroup 6 0x39dc2a48e70a5e74bcc16c82db1ca64bd472d52f39bfe389471492f525e54b9e97992e6a68f4bd473484a11ccd39c63618e70a68b4bd498d8e66a6871b0c7298e59231e152472a5341a54e152471752e79c4a0b6c72d52cba48e1b0c36086c525ce2fec0c4811d25954b9e97383631b6e38bc37285170b114cfe372839ea67b141429e533b9bce067c6cc533982c2056299bc06b02ca0562989d3131c5d4cd618c83b507354cce0118256a663031c958d2b11bc512063048480a65f4b347174ab58d861b04372854915694bce16c92f2a65b491c6e88ddf26570b6493e5329a5321fda97ac6c125e94c9e16c8363002e00640c4847905014c969458e64a647463c73753218a2e4a4a6e6c1651b9929060b28a40a63f1cbc06c531da5f20b4c712531b88c2131298cd2471ba2083c987531786c62fc298ad31505be0b8470a53159c3e0b7472d525fa4be39ba989c6e50a921612988c60917ed4c3e901824aa30f461c184485990e62164331530d841e0d8c149827aa61701840a353098e3621743b481faa60f01ac12d804301014c1618983d0a6070d8c1cd5301a5321e5a97fc6c30b1d4bf60b280f904be0b449084e0b9c62379470552d1a5a2374a97dc09f01424a9c28b896ea5f30b641678e32a5ef145c5f452f58bba190a979c2e11c614bc61db8308a4bb171412b521180d649744128779049200540039210a4bb01ac38f874b24b947ce25791f2a5df213c3dc522181b248840fd52ed890a3952975c2930631489e00d80d9244e1c0a3c4c8250f114ba61748642a5cf4b9c6f14de584263792973c3631c614b6e0f1809d25b54b9603a812302b91f3e42e87cea5c701d40ae47df8f7a1f7a970c0a30d8a0aac14652db8736060c3dd92d7904a1d628e7d1cf256949ce93980d8a59f017415892c9842608ea95dc73101b148a61b180d92452060a94ec3cb06bd49f606c914b898a452c397523d85d2191a6ffc0a7044d229e45383bc9bd3042418c4de58d8a029c153828e9b3b0ce41e84d9180d603c46c84d9582c236726c8c0b3010635ce94c8726948304740ab4a3f86c609ea51ec10f23be00a401a91fb014a19ec3379225147a0d6a375c09f04f5031e04986eb1af2031c8fd80a50da219ec33786cd23be48c401492bb06b6089c163810f147b0b94514c0ed04ae279631c91ec832f029436886cf0d861b1417283190212065c454d1df024a075a375c8a90dd637fc04991fb0dd622a46d980c7014a1b0c3628197036236540b080931bf637e44f28d73147922a604988a91af208ea455c301077922a605286c30d8a00840cd4743872a0ee2375c2691679089e36292ce818f1bac455835d076a01ac03d809323f6029459e86c30cf619bc35b86c10d8a065c8ef819d022604946c58a4113da22a451f831d145237346c8927d02ae1d243a1884f018e4a1c3c38de907824b0c1ad8de505ca089c115923d04fa379a93ec1e903ce47441b488810f5721cc3d54743808201ac3a1886b0e2e17fc0414dcd80d603e40ed81f502ae49543b44a298dd622ac0498d8b11521b144f686c1148247ec59e86d10d6e36c407c8a291b720f441328393251d28a604991fb1b62029436186c5032e06741da8b3d0cf619bc1e092c306b636fc6d982e503ba0e64113822b247a07d46db927d0ed527de427878691571bac04986d107aa4b0c59e82691bfd1bae0498b3d1b1622ac4fb86eb0772099451e46eb8d8a27b43608a410d6e1f043e388730f921eac44283690caa28a43754d8ba3f6029436186c5253a05ac0b28dcd1b154a768fd80a50d861b146d881611b223736092819a8127024c9544d8d80e601548f04093812636346e691c180e601548c94dcd9a964a748e0929d0126363459e867b0cde4b241ad82691b9a0184108831304754b2694e80931b1a048c59e86d10d9e19ec33792db06a6373c1e5825b1b9a01840a381d301460424964529d967a4b5c94e92db867e375296bd2db25ae36bc0b28dcb25bf043c10352dd8ffa1ef439652db8d821b1496cc2e707654b5e6eb88ab8d821b1445552d58f12209439552d3807e010c6b892d19b9a4b0608482bb063149f6427878704f928560518109057649f2453c8630f85024e4538dd506be28540498d4a942b28544538b3d147a05846d7833f253b098c6e74a3d8d6e1b043628a4113da27dc1ca928e942b229c59e86c10d8a37541af80931a96096c6e78339067e375c6d78161115729044f6839513ed024e09b86cf0cce19e403988ab137e1424286853900b2024a455c0730da21b3c0ea870f2429229e51e8d4b1baa04dc59e88a7027222ac6e6822f142a099c6e94a1580e61b4436783cb021a074404691ef158522ae51e8d4b1baa04dc9608a14914f28f46a586b70d8a27b44538dcf115637349478393142922ae0398b3d045e096451c8dd323de464a453c8a90d8a27b445588a70d82290451e8d4b1baa04dc59e833f067236bc6eb81e7253a0e643a4884f0f0e28546e68227045609f46e892cf84320bac1484a158da228548ae919507a128f66ea835d167a4b3c51f85f504d609a41318a3d1ba637346e782530626285411d52cf82c205ac6d78dcb067e0f2c6e7825f1ba5285609b86d10d9e199c33c806500ba14340ea89bf937e04e409e8aa2937f285409f89bea59b1b0c360858e8e171e2400d88250e15)) (q (ReplayFast.packedGroup 6 0x127c03586c3230d35d66ba80e10cf619bc10383cb06a535d625a81e3093e05dc04e806b0d864cec06c82d905ba4d5c70692671aea1234655533b896a03a4224849f02ee01ac398873310da21743a987d926aa108c522933b26cf173470e85171b694d8e074933b82ba078c07580e5013a1b1401a811302460a440c4818506c64cea9aac1e302ee027400b83dd03120d8c9ab45918d861642928c0d924a205620bbc1770d861b049aa8594a6bf0f5c1ee93591cd94a0e0ba81d925060d246f7535d82124d129add2251cad4d663618489815212228a6d14d09894d560bb9353897647b29a5c4b71ccd4d1603b82e501d94d066c292671c594a9633b866f0d824a92984c455097d4bd617992f4a5db19dc33786c105d2190c93b85e6a5c34c2404452af85ca4d12704c06b0d82190c2e28e08a54b0ba49ad51d9897639d253ac3b714e9387e03585d104b64c3a705c2e1013a078c03580d90e6621743ec86c30d8238ac7068e0b23b238a2705c5d1030238b2113c73310ba1dd471880a7044e387c1c9931500d6382c12d820b0491496e92d8e6524d31274733525b894a127c7364e63a4d202740f1836324b61b0c8c78e771cd212b416d806b01b21ccc42e87d90eea4a9403b8735109e1ee4398886d0f060b947398e63148a171412b8209050218b41cf4e6381521b0c73152a59cee0b6c734806b254a3872934c0fd1ce5499e17192e0a4bb0ce4722524f80d6492e06c92498e5e21ac3f9935ca4774d8c24451878846398e1eb84869c0700fc05b473781b21cdc41288510c6905f636086c5180905de8f686c326b205da0bcc4b5251505de7018e6f013a01ac73980fd093a05dc16682e905e60bd41778e391c3a3964717825f03c6493a0bbce031cde39cc24e80fd00d61b04362817902ee38bc0be80d303c6492c0ec8e591bea0ecc9128349076a38e470e8a4984be398a0bec6c10c8617147018e6f093a03f404e806b149239640be81811cd24bd470e82d7041e3826131930e8303127403583dd0301292636086430b8a127407e809d00d60b6406c87310e6621b442e87530f061f643ba9327148a39a497a92671c3929160358181889210920bbce031ce603f40c0809d00d61b4436686c5014e089c14682911c3a0a4c015821301da382418a825b1c720b2c16891f7017605dc52241799c0639bc73980e501c212e473483dd089248ec72c81791c5e2924934924a9cc7461c8fe4a498d8a1b041d984491c0639bc07e8181013a01ac52482cf1c720f047274a49893a398a0bece6f093a03f404e806b0fb21f6c42e884f0e661d2406c82cf05ae38e470e9225069237d4520934a82f31b1473980fd013a01ac11382911c3a08241098e0904b6010c042871710d61bfc00d817d02f2292291dce03097239a422480e101ca127407e8181013a01ac0f18e351c5e0b64731c0d90e5e1cc4435886d0fe61e0c26084770916123413f8e631b0e0a4c9244e3580d61b1411382911c3a084c16e93551c11380e70182f501d6038c2a486c325da380c17982e9059a03ac071854903ca0274361923b090a38d291bd35301b138d60358e6d1c6a386407e84a1041e097c91b523b9c060bbc2a481e52475380e361925d25121b0492e81811c0615243628e5507664aa448d921ba3560f0490d525d8302380c2a486c5097212d4732935f25ee4d2a701c6c326b2380c16c93410a9207940c0809d00d61b049a58e6d023a03f425080d90e5e1cc4399886b10da21743f987530f061f643ba818326ce39b425080fd01ca03a407084b91cca112492e92af04f54d060c086c31c060b649ac854903ca027403586c11cda03f425080d90e5e1ccc435885d0fe61dd49a093678c8617149b28e6525ea3864933c26324cd4d9625080fd26bb11242625341813a152473680fd03ca01ac25080d90e6621743ec873110da1e0c3a9872f10d61fcc03a80e501c212e4732844924ba09ec95781830226057292ec06b04120064107842524ba3862957c19d0526030c73684a11b0602c425f4e038a92079404e8e0326c248ee9ae92a69c071b147368e2b0942029c113829126ae08241098e02830305fc0bd818124764d049b282f5255e39629b2cdc70d821b149578e5907660ed46e68df52432393a9b1c02d01d94d0636193592682152491d818102f61b04362934b1caa0bd41d983b51b9a37c490c8e40a47706040bf9363255e49a472c4a499ce6027424e8a491c5e0b5c9274a499ce6127404e81750da21b3c91d8e3925c248946c381d3091a2922957c09d0d8a0d8c71780a7044e0bbc9b082911c3a39bc104821305ba382412d80431ce601ac36080fd093a4c3c06c85c50e62190c43684b90e064abc73453638a924d04361935926bf395419d8e40a68315240bf809d0d8a0d8c9af9341014e089c17782910412084c70193618d8a029c177829100721b0c25a84889c0701ac3608e651cda386470184b901fa128416e825b0c861714987535f86c605fc9aec4ab0a920274361935926af01ac3628e2b1cda029c11382ef01fa4d5a9adc5e70c854d6605484b509094d5e14884491c32084c16e8e0326ab036412d804326a71ccc94c8084a69f4bd47334dc99cee145c6e44e5b9b924d3c72d53519b8238a4729934f823a0d8c0c4534d9bfe388a2c2c6e50b091ce639c80d8a697371c2a48dc2a693) (q (ReplayFast.packedGroup 6 0x4d6c941411f91e210c41728dff023e089c91283490c1625fe9a791ec8c1702740358e2d0c160b6c06c873310ba1d1c0358df314823712113c11f11e210c41728dff02ee089c9a78e571cee38b43718e74844f4d2c1138e2d0c16395c73186e38d861b0436283630dca2fea305ce75044f12e4733411f91e210c492e88f108620b946ff809d00d6047c30592e701b2395c71f809d00d610c46ff82e511e2047c30592e7044e0362305c06b0d82190c71685c51cae4d7c16c844f24dd047e47884311bfe0274035811f0b0a4b9c06c8e570e6221b43f188f10b0a10c46ff8177013a386c70584b323b239ac7364585897639ca08fc8f1086237fc0bb806b023e4b9c72b809d00d60364478822782ee1b0c36086c5044e0d8c5fd86e51ce9089e39a884f104205dc2c28226823f027436186b70d821b1425a8e6d1cae38b41ee82d906c603645fb8bfb0e62181c30586e310da1d4c3f18189023e061a478c4310d861b046b788f103c64a0c91285951c1123c66198e6508621b0417286c5076635bc0bb86c31cb6486c189897f04ea23c273bcdff02ee1b0c36085951cc71b0c3628e691c5e39dc8c78363262239ba619c09d00d635bc21882e518664bcc06c872f10d61fcc8f68d6f255e10c271fc73110da1f8c2188dff0d861b042ca8e0b82ee027473b8e2f1cc639ac737494d891a25326b7c4311c160ce46b791ed097238fa6b7cd6f23d939ae1ee84809ccb10c419c934c9adf382c21883390976393c7058431069248941c992831bfe05dc04e806b0d8639046b780d91cb609dc6884e5b8d861b145f84d6f896a382c218834907264894941806b0e6621743a38d6f1be2370c0b2811d0a2e05626b7c73310ba1f64398886d0fc6112470584310d820b94362834907660384072807702ee027403583dd0302108c23d85c50a2e12349998d6f06260302720c6c31b6e145c67a4e0b9c1647b2711ce2f096e38a270dcdff265d382e2188dff02ee027403586c30d6e1b0436284bb096a12e47048c331ca638a47348e6506c60b645fb8bfb01b2181c30586e30e6221b43a987830fc6061c0c49327023f047c23d4e0983c6079472c4d7d8796081a619c4311bfe05dc04e806b249203644c1c6c30d821b145f88d151a2209dc1cc8e24886310c424d898323da4a9493b8c329307126c24f92631b6910c64c186c508620b9c36083b302ee1b0c4be921a9a371b0417386c507660f049128dec930747b4360843105ce1b141d983c11c8a10c491284bb1a3612e436282e70d820ecc1e089831c7d346e0f281d91be9260e21886c505ce1b041d983c11306384a5fac2d723f9260e21884b50d8a0b9c36083b30782027492782d70b9a39041ee81810d8a0b9c36083b3078205dc04e87d710da1f8c23d848d1c46499c6be44318862395c21881770d861b045fa849b0b2a126c3618c3323e639dc25684a92646260a619c49b0d864a948c78e73094e39b25face090862498c0bb86c30cee19bc36086c501ca03ac25b84bb096647649a58e1b1cda17ac2e88d1917ea346c30483951c1630cc189828c9c13078c04e806b0862396c704931501b21cd442788211cea39cc0f181770b092ad60d08ab49c134a9417480791c6a386c71682dd041e382272dc1e3086205dc04e806b0d861b0436280e501d6396c98a80d90e5e21ac39187171ce6386c73a86e517f60d8c71693411bca0a44146803f1c0a008c01a8293260e02cc09c819d028e36a272ecbfb030e062423d86070243182c371811f8aea048408f913e9cb7078c218809d00d612d425c8e6d1c36399c1ee82dd01b21ccc42e87d90b9a113c2124dc98fae360643687e29aeb029c17180ec922b0d8c48a4431a59a02746ba8d811b6a10c472c8e151ca6079403c91ed05d238d4712846105ae492a6dac6c30942127492f44319b0235d40bb8e5d262a260c361918f013a078c03580d90e6221b43f181770d821b148a584311b6a0d8c5fd8dc903c602740bb873110da1d4c1b18189022601e40ae8e5a886310ec03c83d7086137262408dc89b6b1cd442788210e6221b43f181e302ee02746da822693071b0c36086c51cd239ac3728bfb13060d8c71482e31c6939760f1809d00d64a9417480791c6a39740f1809d05ba4b2e230924b80d649f28c3c06b01b21cbc4358717010a001c9874e5d88c24cac7064e358d8a029c1468e1f862a03b270bc10f040136066ba8d811ca612e48f64dc98dca39ba6dac5851cde38bc23d9267091a361a6c0cd7500d605dc8f681e3093603ac072809d0d8a12d425c8e651c2e0b7406c872f0e6221ac43687230ea61e0c3f18db508f600249938e2924ce0a346c08293016d36d616e80e101ca0274245848d1cba3604933805f1c524c340604d75813a01ac20f849f089235d495293151b6a39640f2927c9b6b107c6ba92a5262a127c04e806b03c6492a6d9c49f098935d6224849f013a01ac6ba8e591c2a07946d9931524f936ce24f8177013a01ac25a8e5507ba36cc2e681809b671f5c3ec886d10ba1f8c399847b01b2123416b8d7f24ce38926bac449093e107c04e806b03c635d498a84bd01b2461c6d980e901ca1b0c0ae8037090d36ce04e81e300d6036439a884f10421cc4436875301d603940bb81750d8a4b2c6e48e351bca0a4428b8db30412387c6da51878e6621743ec80e50892) (ReplayFast.packedGroup 6 0x12ec07082e906320a4c4a683630e81253613d8015041e062470c85491c391d1e1da84b924d61d1c98187499b9e12146ed4747897249ac3a0ce151ca6121610785cd04a105e6398886d0ea638947158dd11c5e031e2a4936281834aac6b880c102f247b46d280a505e201dc90f86c50d820ecc368833907aa07f407684bb0692031c6dc81e91c7105e66d280c11ae21b0436282f107660ed4912894d26a605e2138c84f0e8105e636186c5014a066c089921f033a47ec06381791b9a07a46fa41799b62077c6e3411f89764a92063c0c702f247b2063cd85018235c417883491bfe1d1c95486c30d8a1d24052819b0226487c0ce80c10d820ecc1da811f018e48946c5848504ee09c418989d48e931b1406086c10766047c06387491ba20b3c13b82711ba630cc90d831311cd30ce6d786c5097612e46f092f71bb51d1e0608d710d821b141788339076601dc03586d10d863694052921f03364ab40898d1b07aa07f4076849b0e8e036404f80a118651d1e060833900d61ccc42e87471b4e36540ab4da781820ce408f8dbc9a371b0c36280a50336044c90f819d01821b04178834907660ed46ff807700d648944a68d8b090a038424d809f2446036468d8db09b4b03046b88339023e37526b8d2a90182047c33d866f0d821b1417383b307824ae41ab4d6f80d6036468dc06b249933de149830497cf0edc0fa40c181824aa2520d2f9263a38824bfc3b5040d253636886cf0d861b145204749823e4cc2242cdb71b9a379a060c0c123d90e668fd867b0cde0d6a113ce310ba23832060c11f0da21b3c36186c505d236140608dd71cae029490f819b00520494242811f1b7e375c36186c5014a066c0928da102c24acc035849b096a12ec25c8e551cb2394c1ee8e3681830ba408f86d10d9e1b0c36280c11b520304113811f08f20e644a692a50e9249dc6da494d823e01dc97a93452356376c0878315032d1d2636082e90182190c2e28d85023e01ac33d866f254a01e493b8e3513ce0d6c8fd8dcf05ba098c98c4399883e127c22492a524c60e6223cc6c3014a028c0548d71129a37721ccc11f13ce37fc03b8d8500d64d148d5810f062a065c99640c1844e361408f86c30d821b14072849b096a12ec4f384790182377c2c28e6d23f6066c0508dc50226145c67b8be707324a4a23cc11f0976279c25c849b01ca3614174806b0d861b146b78ddb013e0b648fd819b01b2370408981250e66369442e81610e8e055a060c11f0976279c25a849b01ca361417486c30d8a03046198ddd1cde027c16c8d1a818311e46ff811f0976279c24d80e901ca3614174806b0d861b1406091fb033600d4089812504ae17140c081770fb60b644278e2f1b6e36643a485172671030605084791bfe112408f84bb13ce126c07080e51b0a0ba417c806b1ba20b644bf80d9091612343978dd91ae221ac02f80c10e2e0c4c96992d104d2021223cc11f0976279c25a849b01ca361417486c30d8a11e470c8c331bba39bc16e809f1a3511e608f84bb13ce126c07282e90d861b1423c91fb033600d41488da705b2370e16e8e0c9b4f0f7405084491b0a01ac0bb80d90e6621743ec9367084511e608f84bb13ce126c6c28dcf05ba17340bb42279b0a0ba408f86d10d9e1b0c36282271bae395c052921f033600a40928485023e36fc6eb86c30d8a02940cd81251b42058495980c700d6126c25a84bb0972395472c84791ca5089e6c282e9023e1b4436786c30d8a369c1138da99bbe2906052921f033600a409284859cca03b2113cd851b4e047c36886cf0d861b14242822725ea376c052921f03364d140928e64844f36146d38485044e0b6404f811f25da279c6da92ca890b36146d3822705b2027c08f806b0d86127c93189e701b22904397886b0fe64d946f08e6f014a12126c2c11f01f203c407e8df31b0a48c46ef4da7823e12ec4f384b9096a126c072822705b2027c03586c30d8a0364399885d0e8e370c6d38ddf0b0a47ec0cd8dc50226049428b93391b51370e08f806b0d861b146ed91fb033637040898125254236926d3c11f00d61b0c3628a411bba39bc8fd819b1b86044c09285172672369a68dd1fb0336370c0899320844f0ba408f86d10d9e1b0c3628e1b1a3637fc7168dd1044e029490f819b024a38fc9a28e658212043c0eb4e3f823e37448fd8db70d861b14052819b024a36640b08041018e01ac25a84bb097230cc7178d6f08f311e471bc4490a2e020c2118e0b8faa1c5a524c0a51491346e70d82e9023e346c9528079083e38d49538e2d1c1a028424e82dd08c249dc4f3924a9a37386c174811f01ca12d425d84b91a3635bc61989e705ba382a70dc0f101fa4d02705c0a10936047c03580d90e6621743ec8a411bbe16142e691fb24ca37126b7c11f0d861b146ed8a491c51346e08f86c30d8a373c5248e0c9867047c36186c51bba38ac524d2610335290608f80c708ee25fa4f3c1e703d6371c8fd8de092ff0284224806b11e303648e5872e82ef01ac050870d0301047e08f80fb01fa38dc0bb811f01f2346a305d22d0fad05de08f80fd01e203ec0bb86c30d8a38dc72b934106c62bb408f81770d861b1403e89e6886301ac524411fa55210c4172811f0936089c4bf8227093612949458e6c844f126c24f84a3093a39c497a9324823f10c4478811f03c6)))) (q (q (ReplayFast.packedGroup 6 0x66a0ccc0c11ab105f61cc80928243015405286d10d9e1b0c3628198818f075c90f4093a55204846ee80c71bfe024c5388ddb094a375c6e882d90182352c9238ddf088e05f43338dca82fb01c40ee810124f904860be80c702421ccc71980c11ab6042c6ff8e251caa01dc36886cd0b0a023470082c300aa014c3878059052a36846bf872f1ca11cce06086671ab505f60be92a88e5f068c2478a5a82fb47b409080c7018205f43338d6082fb031c090873302fa199e08782e500ee1cbc011801f145105f61b18a7102fa03046af874707ba29c40608d5f1ac6111c038836305b2043c1728dff248e199c36186770d821b34362874906324b041498d4f0b7a083451f878510ba1f6421285c50c8612ec8a48aed0be22fca3a4c0c1079635623a3c0c11ac6043c36186c51a8a12344858bd7229212ec9a24733818e04846ff80c11aa638b4399805500ae014c38791ef00b236646fc8d771c4e12340d185b3151d1cce0608dff1aa61cbe087925284ff0844120427b842208fa0c3c0e10b29048695486c125fe04820bec4a524d105e60608d53044e358c6af82d9093a01c41ee815d888e49ba090c0c71bfe491c70481211caa39642a491ed1cb2129c0608d5b021a37fc03b8a711cae1ccc729898300e20f7406c873110da1f8c23d848b1ca201640464121818e37fc0908e2b06c639bc36186c502fa2fc42c08be88243031c0908179021a0b946ff80770da21b3c33b866f04f6074c0ae841f0bc2061c12b427b821a01dc90341219c12031c1728dff248e04840868a71122e2ad45fb827b06320a4c13f8e450e5e04046f6472f81b21cc443687830ea61cbc43587f31c9e152461987491c5109fe172810d06320a4c6ff8bf7122e38243a380d90e5e1cc4435886d0fe61d4c3c1827f1ce638b42a48c3386c628fc00a818884ff38246ff8c331c5e39a41b18a3f088e09fc00a84c108ee0622619ce091bfe152419f93511cb60d8c720427b9bfe2fdc55a8a71122e1d1c13d4bf785b238bc2a48982956b0b9424d84a5268d1d1e6ff8ab51ce61d1c7164ab59bfe04046f387471be9245e36280711c520d8c48b4a7189724bd213dc485021a38246ff92470cce1b0c33b86cd0d8a0364398886d0f060c4c2de8a711ce638b4702854906c608345f98aed045a09ea538c6770cce1b342de80d90e6a213c3dc872f10d61fcc3618ab50a9229c45994ab585ca37fc7178363266929c62a486c3098a17f46864a6f814e44f24f3c2ef0c8525360398057012124560838206818f031c95447418e6a0362371c49d25211ade02980732429161602b915c890b015c8ca415d8d861b1424283630b0a398c3718a6f02ba37da2c2c6c50a924d246fa8d870c12068453844859c6235dc6f38ab51c5d05e606086d10d9e35a48a48d671a9a1b8c6a9926703a62ad46a24121818245240908d52818f031c8f6411f89a64512063c6c5018e029c1718291018205e4070811f08f2352a08fc0c702f212e407086c5014e0b8c14880c1023e11e46ad41798d8a029c1718291005638d208fc09d023e031c05382e30d8a0a34149829124ce379493592a524b6038423c80c102f2358223cc02b030f008c0464179818235446b18d4f1a8a0b74024848d01ee49cc05b40c7818e47b408fc1791bae047c4f341799c12047e93b811e818f19ec33780c706b505760d08d8881274ac404940c7818e47b2090c6c30d8a4c5a063c0c700ea03041748179021e048495280ed24ee05746a580c10d861b148a489151ab504860bc80c1024205746a54121897605e40608187024205746b34187818205746b0412182f2031c3a09247024221b43b9818702bb01d40ae802123c1061e25c926b018235442428d5e8243152425c849b00ea1f8c23c81211cae394c1ee847b091a30cc6bf4121893612ec3f187830ea6152436186b70d821b141b19327129a2fec5fb8189030e11ec30e812088f31f8c3c187530a92030436186b70d821b146a88d5b041e0d8c9938e5d050105e617480750e8203042c280931bba352c6ef8dcb021a04040bc80ed08f235c623b89528b0b031c2c292a524ee107c174807501821b146b89149268604341b1891b01d935c6174807501821b0c72d83631ab604344be80ec8b0b031c3a084bb02f21ccc6b887471bea04042c24d719cda04046f8474786c6152472d47339cae04046f74227818235340808d62818f031c0608d5300ea4784387915e818f38ac3a38e310952383403780c11aa604346e880750e82491c6f380c7044e036407992071aed089e36186c10b2a1cd442788211c6212a49898e24818f379c7158e31095238340378741018e03640808e2c818f38c42548e0d00de03046a9810d0e6621743ec80c71c460f741138e2d084a10ec21e8e27012f016404b40c78e6221b43a980c71c491d1e0608d53021a01d417487471a3703b4017815c8e8f38ac716849d1c1a01bc0608d530e82491c25d84b90e8e036407b8d771867014c90a47479c5638a41ee8dd11c5e152424e80c11aa6491c398886d0fc611ec245848d1c4e35dc02c92148e831d0416c82d71c291d066e18e2482f312e493584bb0936491c06c87330e6a217442787750f7205e43a387408e93111c2624741893612e493580d90e6621743ba8749093612e493580d90e6621743ba873110da1e0c3a984b924d6) (q (ReplayFast.packedGroup 6 0x17141ce4d998de616526cac3610305364602e92349b17085c1214d89a53202126c3c4b907be10ca6c2c5cd1aff0f642124d6980a648d26b3c7c70d95359617a82c5897203b2160c2c50db60b026b1c6f30b2535868b785b49abf041c94248119022198a55ad245156935660598d590e51356e02d80c49ab31dac0fb4d558d96354e3e383ba838b07140e386de9aa30f941f186829a9f079441442bf80ba0afc9424d4d894613023cac2cf052a08343ca827c9a9701548ad4d498ada351e42b8d45a35a4ad23dac43b0a8502fe02d81c1017d0d6693d87b486a30d4433a835898670674101473580d61cd25fbc06f261d1c1e037870697eb1ae48f14177894a05da218c2d108611c06038870097e7076c921419b85b2066a0abc06f02ad28fe04f8a3e948b03f4984487f8942131243dc2d325e11206050848090f302847354877894e4992439c09b1b2121c6052917290db1b148cb408d83b60232435c1db266d21960ed92fc90bb127c52248558136380a429c6bf251d2146030823a810b01ac042408180d60202043c06b010d020e0358082811301ac04446158d761852308c6bb0c21184e35d86128c1f1aec307460d8d7618322a7c6bd0a9d152e35e854a830702740c1424980de092205bc09b016d09f604f827c830b02740c24189813a0622212c071084902ce04d80b288fb028423e442380e2108a214c0710851109e0388426849b01bc126425180de0942125c06f0495093e037824e82b701b40ad415980da056223dc0a108f511fe050847e816b026c05a40b9813602e2140c09f05011b9e35c86e686cf1afc1b345518d7a15422a6c6bd0a990db635f836c86d71afc1b543698d7e0da2374c6b90dd11bb635c86ec909f01d492c480f90ca203a417c865105d212e43988708f1721cc3c5470590ba1c1241cc85d10711dbe42e876e8e7f217439f482990d64c7a37fc86b0dfd1f86435884a8f9321ac3f047c78f921f1a3d9c7c90f651e9e3e487a68f231f243c847638f921d8a40cc829103120464148810900f20a440347ef90521fba3b0c8290ec1211642a88448fdb21543f6483190aa20c2384c87f0e1120fe43f883e8f7b1ef4429483d8f7a20f2413c7bd104d1ff63de87fc8fa71ef43e94825904a214241dc8251075208642788209027213c409476b909e1daa381c86d0e051f3643687cc8d9721ec365487590f21b2a438c8710d95216e43b86ca90af21d4365466390b6198a384c8570cc5006e384801a8e0b1c1400d47038e06006a37fc6ff00352f5e1b181e305b20e6a576c06f17e92ad608e806d246529c634d86ac94831b048de4a3d814e469a514c0a7234527de05391a48d671a14359498380c24642157c0a7055d031605180c48b7b1a1c2de44838152120a243c0a9090d095e03b82568523029c1484289814e0a22145c0a705150a36053828c851f029c14746fd8d821bf237dc6c10df51bde36086f686fb1b141be46f58d821bd237cc6c10df1142634485088ac31b0c2b045638d86158a2b2c6c30ac9157e361855e886701e4219409580e6025205ec0a30179030e05180c28b771a1c2dd45c38d0e170a2dfc6870b7d170634385c08a1f1a24287450b8d12142a283c6890a0d1436344850c812301cc04846af8d0a1aba358c6850d610e0e362838286ff1b141bf437b8d8a0dea48bc0a5225906560528194832702940c945678d86159a21ac079086910de03c84368fd31a6c8d947e387ce45aa3ecc05722a11eee02c91588f7303046b347b7818235923c7c0c11ac11e0e0608d5e8ef303046aa47758182354a3abc0c11a9d1d4e0608d4c8ea303046a44749818235123a3c17103ed1cd622f92e08e670a8c398c7a30e5f21543c741cf81f64a020e6c1cf0dba0732392c7250342067c7b347259f32068c802430385a603fc1db83028337027c0f183630336060a38dc25906091c3e1db8306817f028c08380be8dc71c6c42e876903ed199e3f984c288730b4c183439d80f210e21ccd2550f6d066e0cd8280844f45f42c9419b93ee1d5a0cbc8250f75048616e806f03c64c0c09091fc82fb4b5c3bc415785ba078c1b191fd073e04863ba885d0f6d03663de87e8818f21ac3a84093813603d414d8049016501360268093014a030436186c5018e066c014802123c235846ad80a1243e06c40ce923123f603046aa8d49253e35146a382d300da079c02380d901661c9443687310dc6358a06cc0c105260a5c6fd8d52818f024c060815701260304090804d02fa37fc5208093018e47ec0608d55250e35246a681e7076e4ab46a3815f018247ec6a4806d01421b0c360921f033a07d43b5884f0e6a036424d84a70b2a359a0abc0c71ab504866b080c7a55a048403986d10d9e4854063408d822a057c0ab404d812628f40be8093009a03046ad812100ee464a026c17d00ee024c026810d024202320bcc037083501360be8093018235840bc8d69018237fc6a9860909520b648fd8d4900da35340ee80a105ca358c11380d90e6221b43c187e3009a065c149827d0032083423e8d4f091a4b046a2404d8e6a213c3dc873110da1c0c16c80c123f635240368d4d03ba028405286c30d8a0ed41ce86e51ace49dc0cd92c31abe044c0928d4f07ba351c106804d003505e60608d4d03ba02841728dff00ee029436186c514e205e42e28257006a) (ReplayFast.packedGroup 6 0x13a42da4e318db61b640e98e3103a14e5e2cf85ba90671fbc41952a58b7a16ec03292a4a72b101c207803a82f300840bc53938c4208b418082a4a723017c062538fa1a2436c30490e2a71b215c8d6832c9ccb3994042538b8d76248a9b4c6370c8d290634f8a40a0ab0a6c7d44f7b8c364da27bbd0551ef6122c7bb5055891a123c82a53898d321aba9c3c69b0d5d198e331880709e54e160a681d4a70708c495a49578c46255a47ec62b07261bda476c8fd11d94e06197937f8f4e21a435448fd8c3623f29bec0a3003e029c018824105914dee05180a7058e0b04314934aa6f320c43d1535b8716028c053831326b54dde7fa81a11ead4abe95786caa6eb1e7c95a4fe5845608c446d4f91814e3f947c881a103463fe27c8cfe50146029c7ad819f1f21255e30e8956a6e711dc306537188ee152a9b7c4cd09e94d8e05480a50aee4d8a44bd36f027204fc44b536f911604f445c536d81b608029b5c4cb0a4e13d29b4c59b04ea11dc309536789ea4d9619788098f4e202272ec0a3005e007c0528e5d03994d8e26d8564a6bf007c018823a9eff028c052905f1fc6069c7bf5189a3120b229adc627058d4d5e42287ae9fcb028c05380a51f0241840d38fe4a34f12948d3535585924d2e00f80310481490e921860ea66f1afc99b4f93a6963ffc0d18f92a6a70c748b65351807e020c6b98854a69f498c42b534da53e13ca9a5c19f03423d829a4d02320f2068c7dd534785d6086412b534388b609a42d98b0ca683483c94a533b85ca4cba99ccb2316260fe458353378c3a09d4437928d06cd4cd610f82210d054cce341822123094cc604f82cf25794cbe1088256a65b01bc10586fea657043c1e58318a64f0474928532585ba07ac938532382120aac942532186ee064a98fc6930dd14c7608780eca63343ec22a9106a62f12e421b531585c60a9c989c21305114c461dd930f8f821f0c3cf8863225521f643e885ea61b166c2da5309891a122c7b15151a2a2108a981cf6b02d23d4297fc1071ed1382e24f84491c16109a3cac6090f294bf601f848d01694b562a4847a82ff0a5c0bf447f80c205320bfc0b325aa1baa006c4a90c120b6c07b848d016a1c8c3c087c908fa11fc006801923de05fc14052f9a65213026dcc04f1b714bde3048632a5eb029c17680eca5e704c48ed525180da4942978c297041e1baa976c06500754b9e10682990dd54b862d292d78d461a0a969c4ad0b921092968c0eb01c2095c0118090a59b0ddc4fb52cb8c1e0e4c137837a857b0af4963c10925094b0e8d687c2879f0f3c0e186dea5730e84191837aa5671a743574151824a064a0a5c1510042052a958c4db0a0d4abe3b181aca55b189432752a78c4a1b7a20ec685071e189c36f44138826009420e52a587c21052950c6b9253f201c43a52918aee136c284528f8c32486a945c4db0a190dae1ca836aa50f1874308c86f107e1842941c85b108a184a940c67d0b7a16ec03283e3082949de93587ad8f5a46b495b526f8cc20cba389c5250e2549ae04e809f246149a62bc9267831e15828d0c40b2341499618d832ea4c7200c27a52618d1a1aa292fc2ed076549763e687f4a4b7051428652598b46168401d525389b6157a70fc30f1c3d493e1c386dea3fb15ac8fe524d8c7e03b2925c13f035949263c882a2a48f149490a5243908a216a91cc6cb0ca21aa21b6c6bf10de0c74946836ca4670c4c3255231863a0db2914c2ef2447084c145521b8142027c9035215a58e1aa2903c59b0c2547f62668550a3e701bc3ee926d241249c4008824aa3df02842548828a3c7028c08380eca3c3008411d51d987be11948bd51cb80be48d28dec363073d469e1ee844f234b1094705ce0b0109468e25b85590b19465e036851710ee45dc0ad5193808e01b40799193011a49143915193834e02ca8c8c2d3076e0e6a8c4c687048145ce02280fb04d6116c042516b85a60edc8b1d2bd032e0e6a8acc045088610948a8ce0b0105452e7e685d11f8945260109234a27b04ac0c9512d8ab2245a802c1e7252939de09281b1032539d607b804b092202da739c05f250939c62e985d90d0539be37085929cdb1b6c3234e6b8af61b7a734c3eb07d21a0a733c09f05b248a2732d20d0495398e6a8841487930f2436f4e5d829a15ec0e94e5b8c7a1bd272cc2e7021e0f1418c4e5784164c1c72ad20d0491394e23480909ca31cc414f4e4f894220a2722c035028d390601f84550922020c71fcd73016938e622f80831c6f1c8471ac7fd098938ce0d081f69c63016c9424e2d89221302714c02122b5389e1d983891c19389616b820f013e48e2711c2e90631388603a80ec9c3b043c1e282069c370b6c9384e1980b648d2704c10900ba382270ac36303c6060a706c3232309382615d92849c0b0f642114e0380ca1052700c5c5086537e6971803722f537de1258019084937d61a683450d0537ce25b839c9be30b442e586309bdf0bd48b14ded896e10da6f3c73f0e4d37961ef8de1896e45ea6efc10b040d376618e83669baf124405a4dd58f3e374e3e083b89b9b05648ba801a9b970f7c8bd4dc78072105a6e2c0090845370e34286de9b831b6c3274dbf85a2172c8c4824a9b7b145c0ad4db989de05026dac19d029d36c61ef839c9b5f4b540594da9805608ea6d3c5751aa936961b2913e9b43))) (q (ReplayFast.packedGroup 6 0x7420a8505116e3aa27a7c07900e63d3c81484611d49130e3fe84c2a87b06cc91a4f4f9e9e17a2a1dc389032950e63d38332a8671a4435445e98bd250e4a1a807900e601d47a094331d7950e62278079284550de07d825f05a220a49288717000a020290cc0e901ce00b49ac9219009950d603c8073089e462aa13d42708c64462a13c459284d50ce289896c9afb03746be5431841e2fda93cc2d724f150be15c88509caf096c72b542d83ce48429f2c25927c950a621d8e9a8ccf20a4333537f9e8e123c748536f831e0c8c1be504d8ad64dba815d37f256d3d3e282904c9d3700b400e84148bd33a6c815844f0e0226642f485f3131517a6074896d0bd23d3a815ce9b00f201cc81594291e8140ae815807928524464a13c455224d40ae3808999284e40aaa15c655065d50a638094291331509ea1394298a5225b2a13c43b005a007420a850500f201cc7a0942388c2118c893502ba84601e481580e90e0226642f985e91315508e227807308761c04a0985431d5550762ad93caa81b1f6c936917524e2003c0ac540988823ce29f7c59f0b790f1e36f83c706bd4c9e16e9210a5831e7c19945e99dd2164a2f2c5e90ce217928d2c0dd040d44260ed905e9bcf069c6f35065805a007481f84169f0f3e1c83281a31f2d3e1e0d3819f1f0d41069229294a07f1a1c953503780f201d481c816120053ba634f93ee9b93372423d4ec781d200b42414eb187ba11ea756c1e1264d39fe11792b49cfb39f473f81a31d8d39f60d3819f1cf93a6e21d87010a85379e05a8de70281251638892b6928701e403984471e4922de03c8073088e3a92380d1c701ba2274103940f283a22dc380816502c2251429c892b22121414469894306661e7c3e0826b07792516380889d116e05840b291c701ba081c014801d029a4fe446a49198032001c8d24701923222dc07e941d238e037444e8207281e03a403c807700ea251481f90392066164c131849f0b9a1c0412782df05ba41043799036928b01dc03a8029003a25040b58539029a3f4413188d4916f50748e380dd113a081ca0780e901ce01dc03a8073005200744a28ec51d6616344a08539029a2354749826104ba22dc75a8eb10af20c6415c92c103ad2516a0e91c701ba2274103940f01d201cc74d8ee9281a164c03980791dc601dc76d85cd27de00a400e894511ba14e44b2814d027a4fe274dd41d238e037444e8207281e01e403b8073005200744a0815f0a721a740a694091d363a9475685cd27de262aa0ec91901d201e403b8075283a50342c994230bce17a433f86f306b5509603c807500e6111c75e542391aa17dc4c553f180f201cc2238ee292870894117822b12864fc447554218c4a16eaa0fc045010610043e68718a81301d40399408a83b01e4039844708c23d0aa0dc6290dbd506609e84f8a2b30f648ac5417a6f20cb2a0ac39306b5504e44e896d0a562502a06c0e9281950463e683fe9e9f01e403a80731e9e3b1428a8f4292332464a07c69d2365503634c8592a0173cac0b38eb6923303a448c85932015502690994091d4201d4039940b82be3adaa04c075242601cc76e5213a42605940b58fd6a4273ff40b09034a21301e480193f928114286128921302b54166760815f1d514136014801d0299402e06e91091fbe227480580731e9a01dc03a90a120b24132850c07921414fd606e8207071a0802850c16527ea4284a04c44f11a5416603c807520b2113c13188d2a017227448c80e901ba14e42c992b31d5a50247efc35d040d3ab60748593005200740a6807500e63f7c762815f1d593f7e03a900b02d63f7aa04c07500e63ba481f900b81ba00a400e816102ca0d74103814d2015501e1dc94058f8e2212a01c79f065d3f6e0b2816b1fb54fee2e68e9a9233246434c88d527f62272a00c6df0af610529ffc07900ee113c13190e6a7f701e403b8073128201fc79f93fb1e154ff61308eeea7f717342fe898b27da261a48cc53912314fd603b8073211b42341318ee892331a649fa8918a7f301dc0398ff704c63a5a48cc95d123225b444e813d256e1e94403936b0ae2253a9fbc809256d4fd603b8075075e0c8c1ad53f384be096c85753f18c52170a9f7c07900ee18dc2f453ed80f201dc9f5c59f0bcd4fa68dd869907821aba8c4c6d723114f9e38e87db0892108c0048082a32307748c853e585a22fda9f1c70104954f8633e868104454f7e148828b06464f761c3837ca7b715e40eb53d987b210fc21153d784164f5616f824aa7a712fc6c4cd890fed4ece02993b2a403016490053d1897210ca9e7c0e1040d4f3607080df0de6190a9e5c3e109114f2608b81a303094f1e35086f6a78b15648ed417f86c60a5c9e28183000a00540bf53c58eb248fc3c48729147e001c05953c38a92062299fc1eb05c24cfa0bfc2cf02fd4f0603681e925794efe1f78682a77b008c0a353bb8ab6463a9dcc2d704a14ede03184170836141423853b583ce056a9d9c10501214ec625a93af87de120a9d6c85b108a18329d5c845102d4ea641f879ca5734b8c1ad4d1b870a4ae2508ca11137604f454f4a11827204fc50848b7827204f445b475d80ea346a0d5c75d03554e9e34c91b2a74b1b141c286dea74718dc9d0c69f0de94e7e3118494a73b01548f8539b8ca619549b353998d420ea437c44e98cba) (q (ReplayFast.packedGroup 6 0x11baa30c4cb28c14c6698c8f2aa8cb12d43255463a462219c95a487d90fa1aa230ac59d0c5a1852a30c13f0e25517e2b0866b0d86493a389c6910e25517636592830f4e197c197545ba35a0cbaa2cc6bb284e215c9418cdd156e46b432f813f065d515e09e813f13714a0e35d9282a8ab0e544295453827e514627c944f90120ccaa26c2ef0c91512e10c82eb0521512634c86f8a88704940a74c0597fe18b460254278d761864a13543fa4de13d2a13c59b25054abe09f92aea7ff1ae43469214a7cf1a4490a46118d7618429e9c0fd27a505fe169817e9ab303cc6ac4e6783c6399a39ac0fd0e69419607e9064a3131b4c8c453c381fa4f9a9b0c10306114c9603793248e8f03e43a345878942161a705c0fd1c15465e0f49196a37b0b648de4dbf84c236fa0bbc0fd02ed10c607d8430923319fc48c50ed8c3243b2840c0a321014c36024943ea493113ca134f9783ca4f0a6ebc0f71bad3906173931c9bff03dc7204a3f85b228fa43fc10110fd21ee07f887a90f3129443c487780e221da439c03f10e5378e2bc93fe9bbb15dc9244ddb893a3e5a3dac1090f69374602394429b9f1864986485582564b8a046c06d011919be07888548bd7027436180a11bba463c6ed809f1ba237fc6e793611bc619dc33785ea855f0bb4157538b8d7e4e2aa23c627288a511c07080c3250a4fd40128486a88f189ca22928909064fd401280c4a88b4f8ca169284a8834a2424184db07c21432a1ac2311311499e944848300720fb4933828ea85b008c0129429851603ac24154258ba2443a90dc9930c4e185c04d809f0c4a23cc90d8988a84719742a853ff831e158a9fac6db0db24fc60c793ed8ac21a048c253e5a7ca4a1406280e124924a229f2c02500b64a2c24353e381be0384145803909054f5625d93c585de03b22f5c5d10bd626329dcc4b723b14dae33a837aa66308c4151532d826e0cca924c18f206d486e90d823124922122978c32306a54bae09e936aa4330ea49e351d3806a0084120491986fa0e0c1c38a3c849b246412651a58d460d5c8c5c67f0bcd45fe3408356a2ab483c041511587964b7a887c91927c5441610793b8a1db0ff49864d3f8d2e1a4434a8d3ea1cf1a8c21a50998d46167c2f05091a122462a849d185054e21b2542cc67027e2a12848c44f2845423e1fe83fb1609422609993c4a10301cc0828deea0cb117c2624d69820a35a282bc05522a940e65cf83fd170940de26d8560a05315bc8e950058d0635447efc5a700753e5e1ed848b08f528a610c8a2880a3014422985b308013c2e785822b045e298a785ca43046229426d4c627063135f66118525187d2596172825691330b4c081927c8f6b0aac02f80bc8edf149c2968ce28ea745fc0ff4703812a47c4070802522f517a6292896c87e717449ea406980ea01cc1f98069089e3b041f99424846b1c9c3b7823487e717a41f981610f690fce1f994408d5715ac26684f287e735f421d870307e601a42f480731f2e1ed40b087530d563b94280843b1b511aae016801d083222649f686ab0a811d4e03992190ea5226603b8073113217347854899827a25923dac06911321ed43814f978e0610ec2a185e902be01a444cc8990e013d3e37391330d5135f62f490291af93a6e10593e49afb01a438183f32852140421d8d7d243236a69fa90649afb11249f84cf783ee130c3b649438ab60652157c36f055d221e11d85c08dd71bac3c493308f0b139434147818ce61a041ad4703a86a01a21fac1990dbd0fce1f9807312863ca21f9c44f00d10f0e88791050c1243b212dc1e90a2e0562034cfdf00f201a423090fc80d317a47ef80691afa096c0b083f3078646921f9c25b00f201dc23093ff21ce43cc88a82d101f650b212dc07900ea415a0e7c45b1e9d01a67ef85e900f201dca2390932112073c848806907e60aec840825b11a90fce06e801d250901a603c80752072045403b9089026e40dc020843b00d200b400e8f97013603c43c083f50e4e02cc05a82931b524204983820b0e321c0c39e83f30282426c273841487eb01e47cb80f100ee422409b903700820fd23c0c0791f2e03c403a9039022a01dc8448137206e010407380dd005206747c3819306c21e1484c81e705ba4014908874b04b6065c840839b076a0c6414982a70f02423a3c2c02903260d8407380dd00f20f04990908f25d61e0603b80792112083c16b80f10dd61e141fad29904c602020e7c5e900f201d4a239039022a01dc84481371fbe40dc01481cf05a21c5c3c09245200a42641fa819d110e3e5c7c393210326423c1b092f0910f17a47ef944700f20fd40ce8137206e01dc84481cf0e3e1e64168825f01f6037400e8cf701790fd603c80752072045409b903700ee42240e787170e321cf493f80fb008210ec034814109ce3a6c84d83f707ea02d4a228f97211e4b3c84088872659415e2309056a88f3f7c2f4816b113936a600e8da8a887069ca215445813e083c381544381e602d2a09d2910829379e02380f31bcd3f7e03980790bd23c94039807900ea3af421d80dd28263d042a190291fbe3b8a814c15f113917a62f49029288301e40399409a8123cd42298f3ea813111ca04502988b640a2a1fc29b016d40a622785e900f23d3e2309116916f18949cb48998a2e22622f4c5e91e9e113c039843b005a) (ReplayFast.packedGroup 6 0x1b142b885731b5a367c3358a929c1b1a149d2945e9b5b1b1454a866b8712063c2b0866b0dbd367e23a826f03de5114a168c29184218442b485710ae6367c9038843288a50b46148569270a218c8d685730ae2296c118912b09da0cca6cfd385151d18460f78c29184218446d68ce104de11d47068d9f284e2a7a706c26f08ea509c35d944501522a7ca648c250af2499c1c4818f03a61b2c07581ed0f8e0eec1c991b09b5b18440f78c29184209bc7068a2904de530c23a8dac9c1b2e2c6788ca119d253841188e0c9b5b1aeca138c9d170e2ab49438ce70c5617926a1cf0b21d91846a5d8d9f1a8607bc6148c21145209bca61861129c22b3c5338ac30d7208c43658791053e368e17c864e9b3f15e40c793a50cd61582308c26f08ea18442bc9427156d18469d2866b0cca19a42b0818f284e53345478aad0c224b145604d43a97607bc6148c21285a09bc0ce814f1a86368c1c286c52852367c6e14da384de11d435d813f284e5324a2e4d4388ea5374a70813f288a28a4a618d431b3f15546cbc38506460e841be4d43876a0d849d2866b1a86368c6cb8dad1ad6158436580710956026c0ba83770ec606a46cf81df01e60b748b154e1a9c2188430f8b7ca9c32eac3118cbea9bb04fc13794dca9bf08c487654dd8d76509ca6488752506201c32e94d9a92213d2a64c61d0c362de29c2c389031e4e12a5dc1ef28bf4f8ca2f84830072519614582e3289950a65da8d41198e50a469c545f81d6516618c9464a85308c43118e0d8d7202c46bed137054530a601a803728513086a168c210072221e1f783e1110d3086241822122e107bea2f81ef12bf195c54e895b8aea326a32bc5710ae62a320f7c3870d8a195c0f78dc30e27155470641efa4c61c4c670945f0e262a74389865729b6338c35d81ef1832186c425886118521a343548d7d184107ce31582f90c9107bea2f847503de0e1c35d832307020dec0c883931936186c8a382f916420b0c2fa82372976337a0f7c3230d760e1c149837b0726326c30d86cb10de451c3e39131077633944ad895f28b233748e881ef03e60b3ca5884af0bf647da389d26328be1c4c55d8d31027e520ca3f4713a8be1c4c35d8abd157e2a34346861b296a4852389c71329b630fc09f947f1afa30aaa3fd39b28fd1c4e35d865708ea532409f8713197234d430d86cb10b61e9c422832f0666197c112860d27de18b46964713827e1c4c346947f0a4a1aec1c3832307020dec65381750726186c95794d9228d1c4e09f86bb1976186c36587a7065e19843898d00a9b70c4c32754d981560be416354c98cae517c23a94c91a4a34cc55d8cb70c3e1ae41fe813f29af21d4937832f100e535633084f6a9930e1c35d94d329aa349ca648cb8a9ab534c35d94d5296a533aa6ad4d30d760e1c365813f0f4e0ccc197822506360b241c080ab02ea4abaa69c61b0c3232caa68c61b0c323302a64c87510b60ff43f78831093253246e754cf8d9621d442592150f4e201c43086530d1a44ac27985b3158d533630d8619151d532611280ab0591531631694b0a87f1fa4290943ea97f0fbc2d44657a97e195aa60c483096a191aa5fc64f054e16f49d88646a01b52242414ff39fe640340d08f6ea977167c2de85bb04720f848b88482a8df138c0c885608caf498c32b526f8f4a1e9c40386cb0cb213da931c3af1a131a8437c465784de11d432b94c119b9195ea2f84751a12195c5a5c521281d2ab630d946e8caf09bc93194270cae2ab45678a9309961ae4a634657a84e04fc65b83fd0c3e13e44028807106221d435c8657169616d2931cd2504de2adc35d813f1966186c9314d0984de517c23a94c9284e49bca5f8d41159a331c68486b9027e0ff430f84cb28e949bea1394c5027e49bc6a08cc70d720ff430f929fa53e13e2937d39b0d5221843cf926f297553165668aad159e2a4c34886b929895326a2f84752991532e265934ea993518413794c9297e349aa30cd391a06518456154c9956e349c35d813f2736485430d8cb2a98f0ff430f934ca98b187c90a52e18d8a0c8c97054c387ce12c424154c1a84e3382a5fc52519fa509c67c54bda84e349aa5dc80109ea13cc09f94bb15860ff454954bb90821aec903884b0c362a3aa5cc46d00b211c2a2fc579031e517aa5bc1951c194dae9b586f8a96b149455554b38d0e493aa58c6bb0b3618649d654af83e228b2a56d46d0d5152ae32f8612a95302a426e85070a120f840a1803aa94f1a24927c6c5249d52962c0854a97eb1a542c08bf4a94714d451654a1804a0f84a4fc50d293b04940a3492b80d224aaa4dc035006e0a440758488a93300dc012814ca92f11fca4ad1db03a9524e09b832e81d300b407454918a4a33e2903c619240d523e1af8dfca91b198419640e981d21222433c8671bb1522e35f93528f631ec48fe5487896a0bbca43542390de4a0c8db9422a9130fbc1f085ba8443088410985bca90f0a4401c8488a90b14bc64254838a4a33f28dfd1bf0dd152060958194a8ff1aa4430879f100250faa3ec66109e951ee40484f4a4c74a0c9318856a8f3149455652638cba498aa3bc58119f951d694f84f6a8e71a6c2f05471a35a0cca5a5cb4b045e34eaa37c59d250551b69608860a8d71a6472d51b9899a47f48dc84f2a8d3160467d49b5827e04f44da5467a2b6))))) (q (q (q (ReplayFast.packedGroup 6 0xa8641d87dc835f02c409f85710d7651bc23a885b10ea4abc39787ed0ec205d424b81af0ac24fb40ec810107da09bc514942d09062ab415082a3029e126c74d8f58846708a40f78627151608cc3128a8f04621aec30b849506661e9c32b86ca892b04f44db4233845207bc31286170ae61aec706422983de189c54584cf0452134453581ef0c2e0d8423a83fd0ae21aeca58885b284e18bc41887ed21da126424a823325ce03dc6d744d1899e08a40f78617027e0ff42b886bb29ad08a626781ef0c4e2a2c1148ec70db61b64369861714b604fc2b986bb28de11d4a13887504de1d849f68175035215745aa81f113ad133e0f78627151608a435d86250c2e298c5bc857110ae46b443a8807027e2a8ca1f8bac8453189490d86270c2e11d49fa8b7b045229946a18a6a84530ff42b886270db2185c1b08475027e1c4c0578ae707fa15c435d94b110b6509c43a862f0c5a20c440388f921da13dc11492e7099e13443854ae78c4e185c57354458646346c1d0869d06ba28a41a94ae78ae21aec42d883121da08bc5734b7b8c4e2dec5c08a5b0c5a15cca5853f58d761894313861716f22ebc9fa8ba89a873084421882f1a854fd62b887ea8abb1a8c36280a91b2e346c2ae942d266a4b8401d4a8b8db22a2c9fa5439a986189c2f294391452346aa1cc6a32986189c2f085e507de0954241942981c20c6432653f18a424e9a9d7c79f108252ac19753858f8e1e443d383bd270a0a929d6c6cb0f8e1e9c196865f06364a0c306826f0c560dec326839323994e160d3833297132e1ca628b88a6f34de4199523da47a193a974d2e90c9d4a1e19186a306ad499e11285bca31b1a74785c53d2365368e292852f18e1339e673887499e33c2c11e8a1119e113c63548861105a1e7c6e784f1066533c619987a70d96052c6c94ce994524bc2673c80725d532fe9b292ea954f0ccc19786610b6613da551c13f0ae65244a3f48338a4248520f7d26303dd1fc634c86f48cd718ac9d64555910e499a249c499106616d21b8c0b1250d07be2498cbf0aaa19ac54e81ef0aaa15a43f8855503de124c33585750ad21b148c68ca30d0a370c9d28c2909060fb41f7856106e22a7e34e86828fe31a1c44393a524cd19ae65f86568aab124c65f81ef0aaa1fc455386b91546297430e94c308ea216c4228c21154219ac54f8887090612d484c466b88ea19ac55147f183de1fc40f7855519ce2e2c65080b119e233a411886230d721b2c3c88da30549339e0f787f10aaa124c0f78ce6a4cb01740624ce788ea530c9f893851a3611d46cf86bb10b6211461094290d961e446738231296218ac93280b114be0a92932d4c3193e328ca398c29275d339e6758ce70d0a30a4932542988ea19ac5c353f19b3e4e1434693f1258b1aec43a87ef0d961e448c680b109324b141f892150a42115c2368c66a31b1a948c653f1970e4efe2fd8adaa70b1aec6cf86cb0f2232945c78ced01624b1611894b11a770a94564c62b14bf0be43264555892632fc0f7855514be2a4c5678a6715921fc45614ac98d72188c1188a9787fa2a5c566887510ae201c41785b50cba16642798ac90a421fa254bc6b910ea215c403882f0b6a1974a3c84f294bf07bc3f881ef092632fc2aa847514be34ec68d86bb299a216c4228475152e340c5638ac518421a146148ac124cb120c1f692e0952f1aeca66885b108a530c23a8a95151e2a5c61494b11842120c3158a9107de51ca69dc4750cd6298a52fccbf14be1aec69d8d03156d34ee35d94cd10ae20bc36587a7151e08c481c94cf09de373a52fccbf14b6298c535868d1a762184354852514bd34ee4168d429a070ff430d887510ae509c3f7882f09320a648764cbf8af20e249f8455583de1fc40f784930aaa11d465f94e1027e530c23a8b7d24ca02c49438d3b0d7221d43f7880709320fc41fb8c8d08da340c29084cb09e94a1e11883fd24de126419887ed0cb6216a932c6c5198e1a1468d83230d3a30a46d6c48317270fb49df4b7da9c22df45d58bb707fa1ae443a880709ee132c5c94cbf8d4a538409f819d1b5a32fc05892650d7221d43f7849907fa5182932c13f1a7608c41fe926f066532fea708cbf199208c4925c6b922c750e43654dada9c204fc5be8bab176e0ff435c8875100e13e42928b928aab07bc2aa87f1910e53023f5c85b108a30822aac49303de1552389c13f09321fac3f888030ec613dc92584c902ea15822aacd9f027e1aec36587a70e2636b436e855524ca46126d6cdad0d76367c09f916301624abc0ba93ed0ac20e141f692679852120a8b1c6bb1b3e216c4228875100e1b2c3d3847522c6308481c8cc1287e32f28b1c6bb1b3e1b2c3d391629b5b04fc35d8d9f10b6211443a88070d961e9c23a866b175e2eb4610943f17511c4e6d686dd0e2536b66cf8dad027e1aec36587a710ea201c81c8e0d01624abc0ba856109925362706c6cb0f4e38328b1ccc3207308c41994e0d827e0ccc1188cb29b5b367c5bb86bb10ea201c36587a7027e0cbc81c94d49b3f1864a644887807200944434c2981d60384a2c4c218b3a18b4306466ba96218463158646892707bc23a826f1852308430885690cd6256c545849315452a2e614942d288a4e12249c6c914ba2a2c54f8231240e210c424882f0f22373c24982a28cd707bc30885691c1a) (q (ReplayFast.packedGroup 6 0x2b9e2c08cfe9583344c2b78abc94871704153864a909328a41bd4847a30a0df4176828a8ee3124c57392630926121c1f083ed004a00e43b880e9035e11d452188470af652a4290857b0a1a04dc30c86bb0d121fb4560862710921a345474ac1951e1a342f694ad04624b845d04a8f997615b468a48478b3618642d580370d762a3c3f686dd108d2a3e2b48a8f19da09bc1c394b69487124c0d78a4315812b1e60d856d185d290e24383e107da15ec2868137007203a401294a90a420fbc35d8a430fda186c30b8cbb29a61a3467585c094870f841f6857b0a1a04dc1f786890d8a11d4563862710921a2c1918682909315ec28681370712290ca56826f044a21241644ac787c211d43649005158b32cc2b68d0c95834a2425a8a8b0ab92a3e2b48c190d1a290a52bc5f915f120ce419837e94871b24283850d0a4204dc35493af10c121261c485070a1a148409b81b90d524614430831b2805211ea5b883384de4a0a3f6c857235a141c2868521026e50ac90a477189264a24547819d0abb121c01c928901d60a2c01b80e1296e1b6ca2c449988ba115c2259116892b15d424c4493892a06bc2bb84930d124e943128ddd08ea15745628ca5175d157624a81af0aee124c34493a5054611d469a8771175e1dc426d85770ac21a249d286251d8e189c30b817528de11d45d68cc10fda30842ae8d368fdb212442387630fde33c23b8cddd194912562498771035e1a242bb93a50c4a3b1c313861728de377424a87ed14ae20cc2fd8a4290671a242bb93a50c4e3b1ca3784db1bba185c3f6862514ae166c34686bb0462215c41785b507e220cc2834a578d761a2423a885b108a30842ae8ac08fdb15dc34493a5054618946ee8ac70bf6295a24ac4930ee206bc24a86890aee4e94763862709b615840ba946f08ea157435d8689274a185c42d884518421b2c3b187ed0c4a189c5d48bafa84e09bc68d4ba9997a33c45d4449589b615dc2b08689274a0a8c3128ec70c4e185c0ba946f0d7611d45d7855d0d124e943138617198612542f68bb2892b1aec42d859b016208c424a4cc38bda33125d7ccc309322eba919c57709b6141c94883e100c6105a3b8c771035e15dc34493a50c4a3b1c313946f1bba327c2ae85ed15711dc60d785770d124e943128ec70c4e51bc6ee877085470e941514771993e15d434485ed0aba32d2249c1af0aee1dc42495205a49e15563128554a00b22dc80288610d5244ae3468a6aa00b22dc3cf8841066640146108ba104562cea802cba704562d02706d21510ae1954a2d4ceb8d520894a364cd78c4a15543128cd694d71a3c69747718c4a155431294a6892706bc6ee8771194a06bc6ee8771157a1dc461f81af09b615dc6ee946f14d6166c30c8ceb0ee211d45d28cb9046202c424983f127ca14341018a33028e07c45c78f8e94d7349c3b8cceb035e377453587709b5f08ac59c4a6b94d615dc26d8cec9a774de46e74ced993e29844dc8aab046244bc430882d0f3e373c676833294d7327c2ba8b7704622824653813928da44ba3b8c1af1bba33ac69d8d9f0d76215c4178863235a2adc3b885211c191dc62f693ff225608c43b893a314d534ee6758d3a893321d405887610fde126269dcd9f035e1aec42b8875235a218c41787610fde34ec706852124c636ba706c57709b6141c1f88dcf0bf608c456f4dafa7fe44ac6a1c231174d34ee26d85770ac205d423a8cb319e22e7a681c0eb285133c60588499893206b4676c3f1026e1432675c627035e335e2bb94a6994b2af42ba8cb8994715d45274c9f996615d455b4c258d46401260cccbb0aea2afa5c7c57709b62e2603280610a19221e3128886970f0c048a34b7d890e0fb41f78a9e96f7335c2b68c9e96ab18b46109205263d2c4e3128646953f1a143628323153d2a8e115829e835f2a8c0d78ae7a512121c07584b500722b3c56ac28b1a352b3e31392329587186c37d4aa3835e4a2407580e1096a2a5e3238da90c992a4e19183828df7308490286fa951f12d4545c6270c8d299e118822f15a9298e0df82c894b704f427a49b7827a52b247cc82f0f851c4e0ba826f23091c2e34792148df718b434986e68c5f13349a644d18b0233e2267c5fb1665125e2b5857119550dc62b58d1483df04f4a3f41afa4c606bc67081ef0c4e2a2c0d78371153912563978845054a2b24306437186e21aec0f78627035e189436d861708ea125424b8231099e189c65184d1288a3062268c6bb162608c430b8301270a256c36544978c4a189c23a8b8f16e615d4a588b890c5650e224acb8719d61254a228c24892b1aec64e857510de20fc9d6822b16450dc60d781ef0d761894313861708ea0dc424a8231092e133e2ba80b110b652c43978d3a892f530c23a8ca50d1a256c96244958c2e189c31293bf06e3530c23a8ced193a2e1c346857525890a8e76386270db602a437d936b096a18fc9f180ec84671b1434c944928d61bd424193b107da15841ba8682845309bc90341afa4c607bc31286270c2e11d454581af04522b3c5618a6715261ae41188571152d08a631286270c2e15cc692813f045208c4119924b199108ce09f857306e108a609f857316f906be23a86bb045208cc2b88d0303de18943138a8b035e08cc2b8861719e106be119822903de189c545944724361b6c36c8617035d) (ReplayFast.packedGroup 6 0x491a9b5cd5f00be07528f3c06523ce1052953ca29249f0ce41bd4cbfa7ea1592272c03500721392436c13d197d1fbe4368ca10fdd491e34084e3108e008ca2e4ca1875e1572436c38919421fbca3592471a661aec4365247a8d632843f783890d7221b6a2f86c50c4a481443685bd0ad20c6c112938c9943063c96b81750fde4a9ca3584970d96215c43a87a71006206465092470d3a46cc290924f172e2ccc512822b027a0cca927c4cd226a13d409e8a08a48f335464d913509a63332650d2d7092e51ac43a881919c2344469984cd194132be07085928fdf32bc3f751b1874a46c28ccc6b90d763502657c579249d3086259848296f718f432347ef8fde4daa5baccb91a6a2b9c8a247ef8fde4a9c24b8b7525ae4a9c66a8caf19e907be29981ee8fdf1fbc5bd9239184132be348924698430c8c95384970d7a51ac43a8819184213341c48caf08ee44d40ba918504de4a0c32f9198a75b18949f751998712211c011916d026e51644364caf99764ffc2928ca6984330846994ca1a8ee1532610d2a7092e51aca4193fe96f74a9c5b986bd092e0e2464d887510de215c40c883f235a2dec67289910fda05d41378cae96f74a9c670847712c225741c48c2119be189445b93ef081e101c11293ad233205d4a469134892f125c5bd4b8b8c4a170a5b9cb730c46186c5c54b73994218745b954598db2357a3f7c7ef26d70c8c9b54d5f83a2357c0ea536b94864b049b5887510324a9c1c48cb928b2344c698913502ea1894436546f804600e420a47efa4721fba96bc6bd0d76344291cc3af24c64f1c66cc63d0b1932be5bd8cd919363354670946708ee508a3f7c6250fdd2dee64d856d19a91fbe65787ee90db517c43685bc964b1a1c91c47efa54e2c941f88bb316f6339464d8b8518ca3354670946727fe11dc43a845d0fdd2dee19192a70d0e1b149408c650be62dec91cc59f25ad2ece35d8bb2964b2c94657d2a7195e51b232ad2390f4e1954196546d968217fc6444caf892e51aca1f93fe96eb32bc30d861d16e951aea35861b0c3a2ddaa35ccb70c462e8a592d2a7116e2c1e5838b24a8cf326c30d8ce0960f17cc2fa8b06964b31a42ff8b2499b31af435d8cd8a8c3168c11d545f8cfe168c423545d829a4fb2a2dc3010771516668984cd19c5009e052802727c946e62b591b8a88f0ca41bd543fa87e368ca1c543f999a338c2948c64a873321c2918cfea85b4b8c1a8542ba73e46eaa14d289280f12cc25a87f0a807150c28353f58966164a9f6c38912294f961be837f014e0ca29dfc0a5014e0dfa9cfc4bb0b191fbe3f7939ea75f036c1038e5ca75b0e24194803b0316211a424c3891322062c4244535a75a14b429a8c70a75b27fc2948a1890930e24971884886530ca4195803aa70b029405181d4a6f3081c0e951b186fe0df40538675236124560e8891503a94dae35e86bb1a3948e643492388cab196c32a9214a5cf15b45bb51b1874a46c41bf82ef0ded212619183af0d4221241ad52cb81d6163251ec37b147a1a0a664c86f236e44d25dbc3e109052e065db861b0c3a2e025dbcbb70c463322962c59d0c5a4b2c98f52c1a582186c30e8b7ea5832ed43118cc6a54f15ec927c3890d0e1b14953524b83fa0f42657cb9b0c4632ba66bc4c90cc2335a37dc4770df548163128dc2a38305d41be50058ce613f48d94ec7a80e1ba2706c3a106464ae269bc22b0659347e1298cf18bce178c676c4b922f533ae1c9855c99d304dc9c04cd7a9261432662c2170475330e26994a48abb1a7419183890ab932f6a38878c97671ae435e8d1e951704dc0f681d093230c8c1d7837c8fdb0c8c1d7837a8c5f1af431746518b3e16fa2aec37d06f6062c51492b8892b346c1d08ce8892704e419942a387c2121a119ce0d0ca2196c9c041af8c3e21d2074c233251212d45458233092603a424383ef07da2a7c69840e98466121c01c928901d60a2c68d84930466121c44381af0aba538424383e107da009401c80e90af652a42868521026e344465b86bd0ada3832119c1af0aee1a241518cc1288a06bc3448577054633041198ddd092611d44c8857709b615840ba8bb2854706bc24987ed0aee136c2b08689274a0a8c313861702ea377423a84948fdb06bc24985770d121fb44c88cbc9983189c9274cbd9a624e8c69285ed1a55264631292048fdb124c0d78cd71a6215dca378ddd015215dc26d86890d8a34cc65b8d251576264435c868d0c3e15d43f692150a4217b419192911a56018c6124bb3a9c212566998cb715762e8c35c849496fb4b04440449397662df42494bb3835e15dc6ee84db0ac252843448483096a2ecca1c81af0926530c2bb8ddd09b61584a508483096a32f429c929108e247043264cbd835e124c6ee84db0aee158466094a1090612d45898cbd082d33062bb84db2942120c25a8b13293e32f601194bf153d2ece9d2924f18512ebe118822f15bd1dc617286488927124c24383e1004a00e494480e101d2463c0d787710af62ecca544a439a2615b465c477189262ebc1c38487006e1dc423a8ac1296e09bca5e8493251212d45d78487006e0e1ca5b862707c20fbc5214baf892606bc5d7848707c215ec01c80e9004a52a494480e1231e2ecea338542975f124c2439289007203ac1458d1b0ab92ea635185a70d052be6118822f15c9))) (q (ReplayFast.packedGroup 6 0x4ad4a674d21a802332c6268b4d29563482a74c4db25ad539e11592b4a9cb0d5ca71c12f0d05538606f83b2a9bb3c6432554019a8209d460752c780be500496392ac9e4b111c2308f2497632dbc5d885f715c9491e19294dc81cf01dc07392469e33037c07086428a5314a450b425984b23c62a6ec32700755006a0082bb25595366321864c91a701a446951d785e6095a899d1d70099312634691329813164c25d864c8ddb1b9c376869318120e546244f4f8d1a3d3aa1bc06f286d500602f9400a9af06342b24c05872a301460054cf981618b4604425984ca09647805401871e189434385bd0cee1684a0054c9a3b611fc0e654c58af6137401d81430a112f9695a8be4a9771a041a95491999a160466a5485944a520e2c08a189e33434c9f98f18a873018c0a64907872a241aa0ac69d27094f9e09381290d054e161938352a36346c486982631e314b6e8ed81cca5af15e42af4867a56a0e5443352c5840e07324c5c8d50bea262a923c07507660d4291cc4e30ac147061af942ca36309841358f00a17f02ec16343a3874603b285dc4b708e12e0ea418ce0942f50e450b45298a5214bc2928b648a532e0c2948b6299a35214635852919a1285e6698a170a5631b27efc4712972456a475c06911d5341e3498d0699d70a2c17782e30c9933261af8356974742ac85f860921752dd62cd860c958b12d48d84a8b8d2a505247cc6a30bc5212600f814d27091fbe40486aa8de31e9ca4645318a6221ba2aecd810fe908a619187ef04520dc42ae86f115891c562bf87148abb08a43f78371248e33721b8c8490a4208a43f78d250d762e7c30e855d1a4e0dc4340831b22da04dca488cdd0af614221b8c2290fde349435d8b9f0c3a0e2447c86f11a1a2a2c6948cf90b020dc2545c8f90de248e247cc84904521fbc2ae8d2729223372424c2290fde349435d8b9f0c3a157469393e719f121062ce860e84530c8c11444eb822e4b6a114c4eb1746188411486f11a224b5c1c48cfd109234cc2c083710ada32da389c6bb0ada3322275c4eb0e2617ec11486f1099e2cac2fd84d30b02451458a471384521bc41c488490e2515362d28fde89d7157411486f11a2633fc269884916e90dc6269887517ea20641c991c10a9908a611492c50bf62cf2114c37104524b142fd8841099e15ac56f86190d7608c442b91ad105e23e2114c371258a08a434685fb1642186435d92150ad613aa420c5fb164108a61b892c519d608a4672437186e2063c6cb4371a58a2a2c9628ceb0c322104a5d837089d733545cb823109d552ee30c868d0bf62ebc59084eb27fd0dc65d383711a75210667592c50712063c1be9185072609bc4208a8b8bf652ec59048418af22a2c346884095172e9c6208d0104621a445455415901644c426985810a361e840a99414a97714cc4e454a78a5a28d2a22c5fb16812cde3108b36a6231ff43b6487d8d1a21f2420c6a910c2217c4209131240e474423a857f0ac52a2e9888a8b2959505e54792149bbb505c6e74b378462215c58dc82f235a0ccc19681370cbe529c28646f1831e0e241be868909b6377493486f1266508a62fd8389166e08a458d52c58aba1fbc693855d258a5114a54c571197151162ae8ba5046234c45da92c522de32e23c5c78b0f812ed6310861917694b162ae8ce2a48f15c465950eda5ba12fa6afc103098134ee11886548dd70b3c37544f182060b548fb44ed8bda17ec59d44eb89e213ac2768d3a99d70e244c8818f247132861d78a4091f3373c2778332910714cc2928a18905720ac6e7480f8c7e46ac92580ec87f70ff41fd8c548abb51143f7855d1a4a2e7c30e86bb187232cc65092471a1a15b459c830119d6451a2aed445101e2e8ca5d86211a2232dc2b68ca11a6633f42ae839317e9203ea22880e86e30dc4672480f9abe18641c48ca106461a742ae839329921c4c87688f90ada2ddc65382310d2a134c2c087a11102220c442879f101e1f1ca548a0891f3357c1c48ca106461a742ae839321da125c30c94c9172e08c43568b33298a0c046e788f9077143b638986190d7621bc42d9131107e20c496294cf17ea2e44653823121da373c66683f90d5a31c2a67cb971956343c11890ed0fd2373c66a853929891c4e30c86bb1a2a34045478cbb09a621bc23b91b70e25532656394c8a99b11dc66154a987760ccca54815f0a351c4e2a88713284d53266208c2f17ea30aaa62ccab07f231daa5fcb150ada2ccaa5ec4b70bc950aea159448a47714f49d351b1815248ea6afc18f071252ec8d88d5ea97732849234d5f8712063c2bc92690d02136c6af8846a96f05d40e854ab84560c0489d54a982da0ccaa3ec85722da200ca3e54a787e216d2a52c59b0c1d491e9239268a6671b149998846a4d315e40c78cbf24d152863c88834a48f136c923549f8216075aa49d2c3065d4eae5c98488a71b4eac30642c580f20b128dcc231271908a623b83fd0d5646e44028175108a08a48c24d9f9b3e5382415d1b7105551e6327848508dd51de734839ca2df1aec8b790ec9abf008c01a8d5ea6cb04f49b2547380b6053251ec5bb00ca08ea293c6c51479148e2918c710a4e27fa899c6a922661ba2a38c62b0afe1fc2a2fc7c1115551762599288a8b31cf43eb4531a36e1532291c5230a6228626afc14d1abd491e0c785790712) (q (ReplayFast.packedGroup 6 0x113c2e68b0e98534674a1c835f071e0b241659347233a30a496f81cc98530ddca164c098c4a3022606c3710c4a52ca604c6ed1763168c3ba4ba7865200ec0c59092968f190c3234af3858e51341484aa38c4a0b2416585c1061e168c14846ed85920b2c187829086e32a8c45b8c090c4a4fbc112837103862bcc5d88229176614d49608c3f168e1bb45d34c099b462a8a602c395237e4ad25fdc275053d2a8e551946d1a692a8e11481c3154614d41b84bdba4263b74a058ea0974f2dfc5a98d4917392d1e6268bb9169a303ca00830104563944a734a8f84ea539c535d3a90c1d234e18e8a6a8aab08ac9ba4371838615541b888b711a62bcc114862527de08945d88a8f1a422ee2547cb81151e19521b8c8d30aaa0dc43128bdb1a6a2e045d38b4709b614342dd85c3028a51825edc8d3038615545d38d3517022d1c5798bb0979f1afc35d8c0c968f2ecc54792150d1e2d1c115865497771afc6a34ae98d7a1afc5fd48d38aaa070c31288d3116e4fbc1128af315d22ec6a748c090a52164a574c22915d230fc3768ba495d308a435c92610d1a21843cf8ae9256a2d3c90a8b9997e215b45ec4b4f8c4618745ed4ae9a4c221843cf92b5169d234e11481c31546234c114862524c221843cf8ae90b86089495a48d38452070c4698aa397622a8c61f4af3976e12d46814aa3aa0a1bb2469c5550822102411481c306e21894930885f10d244c43e388d315462bcc9b184db29d215942bf818d1e9e474401d85a3180a4984430879f04522eec93392b495e7498443487c710c21eac3cf822918522e64574839507724ad414a8dd895d32f3c57985f315d12e665a7839518922e64973950298532b1c5ab93ff183b188c30e8c1c9547070c3128c29176d1fbe1378dd88f8753841034791814a029c8c246ed9806219c69845558f86466411481c32582415436587910aaa31345dc8b4d28020c0455145558f8646640e192c120aa215c8d6884b1102368c11486250aaa4a0467785c3044a1fbc96b857f29561bb2677c1c30f8646641f892c120aa08a4a828ceea1570e54a2d4cef90ae46b4677948d26994156a548ce28aab070c2aa485190a2444a495d0e920aa42aa483cf190c99234e4958069120e234a7eec0db26f13b9e05495108f871f0c9564a6b872a0da2453c05723e1221e06d80e30631214689186e522491f0e0e1852905f20dc496386251b46221c4288ee7250239b47ee81ed114e0ef43e1886314d61aa2453c8a724c13f7611481d303ae04948ed92d70afe3f7464485ff0be62d1a7eed2610d1a3d3c42f9131180a1e82773c1c31b4608a4620926110c21e7c5dd94ff2569388e0c69238910f221c241452981d614a26ebc27506cd368e3128da286e30dc49564da3916e479c9f7437186e2070c312923d23692b1602c91f09127151403a8069287e224a454cc830bea2c2a1b8c8a906e24b1c2bd857923c25322454c57b06e24b1c7ee48519e32388a3bac6250b7914a6070831883874b1c0e186870c4a0e342bd86df0a5207f404a87750ef34aac3bc47758d8618941889225009a2b1432347498096375a294c687071a22a436f41c3871a4b1c31286871dce070c9d286df0d8614a4189922b058e0134a4d94968a5321442a28da30b0a1edc3bc87490a520a5c3ba8eab84260a3a6d1c7d929f121461c681d303ae477442841c3838613ae31294da8387189432795091d563b9c0db81c30af215a40ce83cb078a2ecc6d183b509d5368e2948a171b4654645ef44eba62a15142754a3d8cfe085451e44eba0f243ac81184eb21ed542631294db06e13aae773838d258e18947559517062608dca8482c6aa33089417c8cd116e609d489c55179dce478423f8ee723c23aac2bc92c725b5545613a9462a3c300d48f04eab871a0dc418983a107a1224e755889286e315a41b8551380ca16ea773c38d258e1894343903d1dce4e9436f88a903fa151404a87b70e921d5c294829b05321de43ba8311051922a645481d2aa230f8401d4ee7aa223b9a583cda3160d5446312950f27de54442de85c30c9e168c8ce83c523ae50b2a88c62527de16f42e186490b46467418883c504ae50b2a87c6250796193a773d2c71dce3f762bc86250b7a170c2d0919d082a018c96d4ee78ad21894963838d207a0dc2755cee720123aac0b28fdcaa1b04540ac503d86260b2a773cee71d8605ac81e4ee782be0584773550b882a16842de550987a2541e1768290aa0b2e941158b3eaa0751ac9ff427d8c1209f2a7cd43f0f6d1fbe6718cb9190e344c60183f70fde4ad28eec03523b9500e9ac804c9a7f4b8c1ab4b9b89ba500a475cae71a25234e47588d328b624aa388c71106592e665cd862d1731341e69f8d0689d70b6427554f185e2095a963d4f1258e1894a7c805d0476168c2dd44eb86c613aaa80c2f50c852eee5df85f317755006a008bb899df33bc5c654dd82125372a7fcaff04562d5aa7ec39507754dd69ba945aa9e34b1c31294f10b8553ee2208f40a9f34b1c5c554f38af253caa7bd0f722161b9488654f389c60634a7994f598421592a79c57925ae1584241818d22e14dd69ba87c0a7db050c0c593eca9e30aec3274cef984e2f8c677886784ea219aa77cb7d0dd153b635192470d052f3e2ff85f5179d53ae0208082a7e708aca31425984b23bc49f990a6a957) (ReplayFast.packedGroup 6 0x453c6de553d81fa4542669c21325c1333e55e813f19c5271e667953d138d333e3428689199e334aa9ec6870d0a2c7409e8a20963b17ec67c49c78d0a1a244e38b1d0a662cbaa9dc63b0c91333e3438689199e17ec58e4999809e2662a42d485146954e6351835aaa6f501c806553586f244b429355338d7e451aa98c689071e39aaa97c3ed0aae1222a96d3e7007554ae344952986ae53949715527874a0f326e3c0231b8d54960bd8852aa474e2419c85e29ca329044e48c4713be0e4c1d483af13e615544f44c478c4e4da25dfc4bb1ca12d6e5ad8c4704ea2efa0e2c687038a18a4739552180d601b40388ebca89b03ec135944caa3f1b6436d81d2aa3b1a2436185770dbd2e9e36c86dd058d2d460298ba695a72d441178ad2aa37500c1f0804c8a0f018c283537189a64dc2094c12502521582a8cc57b0a1943d687a85cd21a9545e16e824ea97719cca5d5425895a5092a88c299091e2dda831c0f10109402617782909f2b3e54133825d21a53e568578261214d3e167c281a3033e3e527c2cf85034e418a801d0031ec94006a888f589fe33dac7f881a120113fa67f481a12001400e80181a11fd554467f181a11fed542e02b8cc491df23bc1188962aa13230c47b82991f2108d6024829b046a4892a4bc043292d54161358088a9ff010c041500ba01605c40b29050a9f7095c1a0821aa9f300fc05954e9a7ce051aa64c11d030952ce99a8288a83b12cca0e54ab8a8e52a625993caa94b151c0ca522185a64882a4bc2650101524e9198564a91b00fc041546180425182551c98715463a7aa36c79910f53e0604f809d1f01518601b8416a3f3027c167829523f1513616783088fa71f4c396540d80ae090411d940b8c5216ea9fcc10103ed4fb602a814ca7b312c41f3839c907b172c9eb877b107a180a9e1d1f3084a4de6009801917ed31066208abf03e228d29bac445097d4d961f08c20a6c318dc2f0530d893a1302982c59f275a22dc8f4806519e2094c11d52e98cfa15842b283ef18412576361895c903b160c0c2922d10394b9e1c59304a5c3019477352c78a4a4b1c93052db80ea4f94095803aa5af34e4958c61f198d48de0dc8194a2ab01ac91b5037814e028c16088ca9127010408b819f01f20614449808280a3122c0284fd589564f62774c49f0a2a4f626dec4a507ba108a1dfc3bf0dbd267e0f48dbc93330f6421f898b89de0ffa4c3c16b02ca3f524b6c577206d25762bc8dc2929f03ec04249418c524e5a46ac0f9011a01048aa451b8f9e100226ac11509aa146a44ec38906f91c26660822886d30c741b441f581f207d494d80828e03102ca1045e98ae613e2034c6bf063a1c2200ec8d501ba01dc03a8029003a17a44cc870100d225044b691c70d3a1ab444e820712ba053409e93f9130e253c7e8498780f201cc28b81651d49253e03a807304c63a4a2f4c98b00d225042fd92b11dd2261c4ae899f0b3e50842f4896d07e2253c9308571258f2184400919ea58b1a8c073867f06b54ac62fd898725571894933c40b272d495e177933527bd49362ee91d6a4930b549b051bd83c646f28e8c15f23a12dd630c8b74a4731864a52522b8d8240fa4adc57312b5489607a930c9c4715e47114a178c52285a574c6b915d12f3e35c8bcea42715dc95851e780da495a1e7c38d079d45ae0ee916aa3bb01b4a0651d183b654328a8c455008a020a435c165278611248ba886b002e00148a84ead813a3ab28dfc05723854496975831d26c9448e2d2917aa2271a6437a82f5289143a602a8090a05318949b4475fa0521d7c95b4fdd863a04e49c04eb58c7a4932728c2e92639368ea4994fc9a934ba43234d21a0463cac0b09050861b0b2c164830d0521341e05280a31fb9340e92494fb1e7533be19e86829853029405180db2589303631d864c981319cc33a8134804f0e2405280a701c6389c0134ba7820a4a125cdc5a1081216ea5a3d50b0b8518be2b5862e954705ac0af8eb4912748b438c43f58d1a341a1b8c5db0d05070e632857118a9039e35185e6805b224c1b8862515464fbc11b802d116e1044204857b071e070c96393af06be0fd428280e729890fd61c781d7040e0c5432683f5058d2c3e26d84df23b52a8e96381c306e20e3c0168b0f06be224c5518237047215ec9d780e717352c3e44981c3161e0d7c0734b0f83860dc41c7802d275e1894963857b0812285c20888930076050c0ea812b06be2c3c075830f058e279c3264b0f8766095c1a84af38af64fb401d4a178b4608dc2de4893805a15ec6064545a8960fd42f1422184420a421fac63b052100b61b8862507ea4fbc11b8239116e0e3c0e192c70d0e4a041af91f103321b7c1c7919d2872105401680330af24b845798b0f1c3d0fd60e1835f06e20e3c96386250d0e15144498c09047247c41fa4893981a15160e1835f06e20e3c96386250af215144498ba7047208dc8f88b4715e64cec6148cef160e285a677d10321be3eec79590fb091e098c22d8b049853121c944803708fe2c3a5a3cba7046e0e3c312919d28722c3c579830f168d2e9e1c78c08961f4f3c96d48938c4a193c1b88c29047247c411b8b0f071e070c9d786250b7619fc2d09093174e06ec0db889298532e2c587c3710a8a070c1af92c70c4a30a411c91f1082a193c1ef933b287e437c79590ff04c6)))) (q (q (ReplayFast.packedGroup 6 0x51c0ff88af03e204e47fd82b91fe909ce134826b00d6038c06d80a90146026400f80a70062029418c823b0efe41a48598f9d215242d419f8339094a0f74078803f208a2a4c858892303c2047447382d904e6489a3bfc0e301b6007c018831904761d4e131826b04d24292368d35b0451069630e8bfb1a8a1e320bfc1a502fe4ab22c4c3230f21091e2e68f4482ff05fc07180db005e007c12391c70d3a162418c92df0efa051c36888c51276229409c89328da3007c01781470062038c12b86d10ea622ca3bec38f1cb91d4e051802f003e0294356814d039a1b4446047118c36339a136c0a7014a1c42123c0e301b6029c0528247063209b4492871186460e02136c24706be26b447082f902fe091c49e80e304da09dc4d485f7111200c412b80a50e22436483b825d06c6375495a471181ca038c05480a3013202942e485cd1f4a436c83690e3094a0d8c32190f521ba1bcc07b848d21c2079447846d18146029473e93fb11c909b60bf89a90062038c12b80db0146007c05380a5127245746a58f91039a2322123c17f135226b401880e304ae036c00f80a7014a365c9ad892511fe09d48ad893882ff069400f8031275a08ec0d293ad044a42642cf80e702fe0be42c48247014e02949ad86d111c224f4136877d0efe1e7c3e292b5077224941c98a928da34eb415c935b116e167c07386a30b8a039405480a3013200cc017801f014e02943578339066e500c59292df200a39740a688971d4639e474e8ea51d4e3a5475481e305b212941ee815c82ff1624351868701c6036c051802f014e029431288b7275a18dc112935f174e23449ad82c707661b441c787110d5e4c2c19b8e910ea62c94802817e8e23038c1d980a3124a26bc49e88c9063a0e54a2a8e8903421c420bfc8971d463a7c73c8e9d1d2e05fc74a49399e2e173477e493383e23a5a472cf872005234605180a70c52234246fce8511be3a0414a8e8691bf0a5c14c8eee916722b446285f7116523461c382c6913719d48c54887814602940e680a9202a40942d995091ecd1f9e05193090fcd21de7ab85b31ec51f9e05180a7202e40847b49511204d06960d2858981b6007c8ad4359814e02941ac41a5814e02943f381a506b30ebc54941a58fce069444388772a9a17242e686e101c6028c00f80a7006202949c4825704823bac77e8ecb1d063c3c10682990b123c0c8de8359147d1626370833b0de63acc2c48f0c90ef038c00f80a7006202944d189a91242471c49d825711be090411792b51d923bb4775879f06c609846e947e7834a038c3f38877135226ac49091c7076624ec1ca80e3003e00c412b88df04823c0c12e8ef290ef1f9c0d288870b9a21dc2f888e101c600c48e383b304ae239446688d11e0521de0718031134a269c48f91c7076624e41ca82571e051f9e0d2888701c6007c0538031014a0c8c1c082430fce173443b88f71fca095c7754877910e173400f8031048606942f880e30062095c46582311dd51f9e00f8031014e029419183810486346c07180db134623ec118825711be0c643f2d3fd1dd516260528ecb03c202a478483dd094a00cc00f85170a92162440f926d084610ec22084171e09069635187e71d1a1f940d2839310ee171444380e301b6007c0538031014a3a4c33f8bb31302471c35782410766389c19c838106323a44757851712ea25cc44d8933117625ac30c81f10ade3552757c0a9013202947a48ed71df23c3479084a503c23a6a4c0c0a9130226b44bb85171e9211dc4ac4e938bce3a4c0d247e7834a02a405287e70ace19cc33e85e71d270ce4357899c8fcb21dc07285930fc937261ee84a50882123c6e484249d1b21dc74647e790ee236a3f2c7e70fc939ee019801f082d1f9e01792e28fcb171444380a9014600cc00f80a51d5e39ec7628ebf0a9212ac0f283dd1d8211ec3f287e724da48fc21484252792144421d84411d263b0c75d850508313b060548ebf014639ec2468ec09d731ab420d41a590ee069477a415d80e203dc0ae4929a4da109246dc0e50b25069634d86af014a029c54991c7034a24a448d88d1803e00c412080a7014a0e5449c88db11a124a600f80310482029c05289a71252239446dc22f1da5069600f8031048202940538a9301463a247678f151de60a6446d81a51199236e0538f1501463a24779829901c6036c017801f04ba099c7818f1b067e0c646d492df1d720b2476f9193071e051c75141a581c6036c05180a711b6234446590370b620be46d49533059206941c788ac9deb02940538a93124a269400f803111c209041178ef31da73b241b18eec86ff029c052837e90ef21dc520437f870a0dfa0bfc1e3034205fa43bced3271226b405480a71e263c9c31b86091e59182e43b860b1f2d3a460518ef51d0e040c7484ef581ea03dc78f4ed38c6e0ce42f24e859d0a3bb414d8f10910f221c4ce4e8d81ca1652443c0a51da6028c74680e301b6007c0538031238e090477a8887058236a496f82c91dc60e3c0d088c3045e22b2443c0a31d1a029c78b8299110e232c1338f1caa9b26942f888e0aa97189c6e155498af60e3491554a194f615bc61753018c420a94a5085b49b5f156c2c64309a6020c225d7cbaf1b5e2e7aaa3c65f06595516343868919ba08bc59055439ca228baaa0d27f1ba154fe3ea87caa29f) (q (ReplayFast.packedGroup 6 0xd5c342831306bd07fe342831306be07fc23f84190d120c4ca3988b31146391c34286890a7d07fe18988c9111607fc18a8313052621cc0ce86850d120d7c0a58895116507fe46580fd111611fc021831506260a4c46481ff01661c9c94c8269010907fe342819d03fd22560d382051bd511fe44588bd0626232446588bd11760a9c44a86872696106418a830f06260a4c460847f0922231e34288c688ff03f4342868926a219bc396835f08fe22cc3fe8161098236ec24d8e20919b03c49a848cb86261a141af8e4291931a141af8d7a918f0d7c71d48c580b6053a461c48b1172182423ec7f51b0211f2460c6870d12019420d48bb862622ea45ec313057622ee342948e9173122c98648b58dca317a456c6870dae0c543138e1f1aea028c9aa4419805200bc18a830f01da22b4189868506be1a1c8e98dfd006e008434488b508324d0c71d48b5915a01ec01b80210d0e1a2431388b5083611ba45ac4b90c8d22ce342835f1b3522c64e2813f136122be07e8e389147228c4e348ad80420c54189889091471a1c34295450a4a349c1178b3e914312e41ce4891a2b6225a445c891111610ec34386890826397a448c45b0626224444bc68506be355a44ac039004a4622448c43b0c0d222e229843b0d0e1a24209843b08c2181c6ae41ff8d12052c0ff835f1bd605ac6cd488785b64bda43ad25123ba21c600b84228fcf1f9c131825d1de11f9e85382691e011f964de813d15411df63be89c88eff1dfc83e82631db11dfe134825d1db51df657f81f1149d1c9609881928e1b1c343a987e48e27299c580470d84ce09a412e8efe8da3187c5b0465788a6449a303c10d012914b6952841289ef018c091814c863304fca6a916c8467186c389417f8cfa19cc9b040e38da2038c42480a3014a4d8c18c81cd0cad038e0bf80e3003e00bc0ce81470da208cc9b1897d1ae22652119c0a901460294392887120ce069c7c4417f82fe1b4411984f71cba0e249c580a3014a073409b877d123623d418e895722d913de445852d117508ce07193630da205fc05180a509ee08cc0e688bd118e22d435e861b0caa1c2c11293ad118908ce368817f005e007c09b81470efa08ca27bc6d10146029427b81cd0efa04dc0bf82338efe08ca27bc17f118617ec45640e38da205fc051802f003e02940a681cd112e038c44588b90a6651fa071c01f005e053407186d1014602940e6889702fe3e4443884f70e1a265435d860710ea45b442b8807063a46b4553890f066609b447744f7814a1b44051801f005e05340e688971fe205fc352853e81c71f9c0bf86d1003e00bc0a680a3014a073444b899501c6222c29988b881c721c47c8862501ca038c05180a50d76182430388751fe645b442b88070cc20c748d68333044a4eb42e1864307e213dc1ac890e90e302a405180a50e4a3fb23f3c6d10146029400f802f029a073444b817f0fce259c4a4861b04651f9ea3f817e8f8b04e4119470d914614cc4b146d181b6081c10086d10fce1c343e2884992a615b44be47e781b6081c9ad877e8f8b036c103935b0062007c11d87c5271605fc3f38fe5109217ec6a3891e9093351c46647e7a7164eb446c817f0bea08ac6a389208f8b05fc46585fb0bea23dc9d688fa8eff255c476470da6da15e4017936301b61c34103417f82fe2672386c38d10910c669b1802f003e0532121c4770c364e342a5417f82fe0394019839d01ca00cc0bf917b238e1a6c356824301b6028c017801f014a081c0a681cd0632195e4ad865711710c66450891b12c244944b84243848609b447a424382fe039406d80a3005e007c01880a505260c642e987e90a724764103814d039a225ca108243110e1f9c4aa892f112a22d4118878c8b130a6414b9012863339b42c442b98cea19fc2f04273863a368a0e7c44f039d05fe0bf80c101c6036c051802f003e029c01880a5133a471c34e88d904c609a4139858905724dec6d48dc305921abc8d9824125be39740a3831912361c343bf8897203240047fb8363111640740b2833b1fa11dfe46c82630d3a471c06d80e304e60ae49bd86af01824b7c72e801f005e051c1348da91b8646cc01880a701460b2412083190e1a16249f5891b014a4d8c29c88b311ca05ec227893e8e1b029482f8f7f1fc605ac4454319803e00bc72e81470a4215a407180c10152028c04c8031014a095c19b833f0672171445b83f10a02225c18c870d0efe3d4c7f68fe71fde3fac7e784a507ba079c16c815c8eff1c341b1877e8e1b029c7c88ff90e1a3f4a3bfc0a31f263ffc7ec870d82ca222a18cd45110e10ae646c91c701b6038c18c826904d601ac05480a30132007c0538031014a08ec3bf90af216a41a48598f9d2152095c19f8339094a0f7422780f10b8a4114858842503c20b64386427391b209a4135869d238e038c06d801f014e00c405286af04e60ae418c823b0efe41a4854833906c642c215cc69d0d5e09ac13180db071e07fc3e282b9112209ac460801f005e051c45088a583e204e47fd489181b607fc00f802f028e028c05288b1112204e48008ffb067e261a3e2c0db03fe007c017814704d2028c05287c51162224409c888fa6ee3f82444cf8f20ba068c7fa47c584d2230400f802f028e22843c6c1f102723fd2139c26904d6036c017801f04e609b41c78905111e) (ReplayFast.packedGroup 6 0x24bc7b086e5104a13c425888871ecd13c641281970b7e4d1c7ad809f109a3dbc257892f1ec21b9417081e700da038c08593451eba4cfc319827509e23da2426c5bf12aa493241ecf6f0b7e24bc7b08f5103ce0a847b58513095e16fc4978f610dca0b8431a884d1042161e2c38f688b7f3d6408585bf1ede254c7ae8485012a456c7ab843b00b2097441e495392a63d94130810b012a161421d84671eae20f643b883c8b7f3d6408589571eba254c7b28d37012a16142338877171616fa4a9c26112770a844a98f6a8543042c04a85851ed211a47ab8f650542254c49d4d458876116c21983df1ec534de25c810b00e6029c9e24c9d81c617342e58f651aca3dba613c00f0022428257fc1db15fd2a865538f509303027c2ee8f6500e203bc07080df01b62a8473c810b13523da47aa8f5d093e0b3c14a8267130247da550c5dd1eca03bc021844f04d2021438b871f15421e647ae82cf174f0a541824aa19ed22a8424f84a31eca17747b74aa1821e3d547b480ef01c2010c2e2809f15423d947058ba705b20b6c7b08f6f06923d4428b8bf79ac63db25f9c12d29c52e9e0358bf310522bfe7a881dd154f0d247b04aa19ed20384021846112b61714112871f0e4220ec3fe826908c2180c832887723b23daa4fbcf69154203bc0868e79021e3d544fb8f5901be2bfc7b28aa704ad2bfe0878f55021a39e40b281db013e01ac7b480ef01c21124435851729fe3db438b92991052269416d8f611ac63dba553c03901c20e72550c49d093e29767b393d91ec927de0b282d71cad271e17c81ed022226bc7a889bd86763d7a4d9c4a124f926c61bb944a935f04347ae89ab04c226b64978f589357042c7aa84691ed6059c4e449a980e6043407649a783ba0b4c41449a5813e0b6493848d18192035424f849d0942128c7b28f671eda3dbc05493d9177e23447ae49a39aa24bb24cecf5f132b0cfc7a84479884a4b4c2e285cd1ede3d6423c91d6930f040c21e87f7117126060ed81d912eb3d4442a8f5292e710f47b18059087647c24b5c5cd0849259e2518f6e92ab08447ab821d08f116fe7ad8f571eba0b0414a8966843b087410c8f5b044a03840868f5d05820a544aa84670b7e21dc4b3c26715c1255601c917a85430f6449f849f01c625544ab85b31eba040c15085cd1eb20bcc4b384b51ece22e492e805092cf042c03980ec92c7099c4ab8f5c92b703f404242a1854210924abd1151ebd25564a98f6b0f763d8c1ec893f1ede09ec2e492d31eba1f74242883b10ee1804352929d1ebd254e085841f0a42254c236809492a701648ae49498206131249fc449088a10f473c893b9ed61eec7b1471b852a1c6a49cc33f1ebd0a861508602926712cca97492f86723d7a491c3dd07b63d947b1892188ce025a48fc09f2861243e08182df04be1124a12490581fe077c47b48c191823d6c93c877b0f7a18c430488fba7763d9a460c4b700e635b46b582ed25ea0ddc08590891eaa076c7a891ff227a154c1a688c1296523de2e5826111ee027c04e80111eb63d4c6df837705da0a4c14648f785a201bc5fb8e9b23ee08241078f5705263d6c15792cd13ee0dcc42348f59eaa04440ee8def1ec123b67b485c505a223bc071807b05f235b46b59187093e128c2508f651ede3db403c88d11eaa04446f78f6110ca3d4447687e291df000c0088e6491a3171425b80790bba3d64168826101c618ec0768f69021639e423088e711a23d9a473c0a1093a461a468c10b1cf217747ac82610b8a239c7b088d11ec6545c906917291db10ac07182610ba6171403c9517245e1c5c042803d25c604bca7648e7896e358a470c7e31ecd23461ef8c2091973d449819210913339bc31a4307a68e3d6a13dc49f00e2111c465827b249209ac13082671cf23d7c7ac8f570b0a0ce47aa8f6103ba0c1c969801311310c1e465827b2492099c7ab826b1cf23d7c2c28f5504c23d6419c8f6103ba040c16a83070526127c038926d24e2027c468427b84f609ac13082671cf23d7c7ac8f570b0a0ce47aa88d9876e3d8213dc5c9088e040c24f827b229a109213dc103088e127c13d87f7098909ee1ec8f630032002416a810311960c1414985c9088e4a649518839010a092c3018e791eb216ac02c827b1eae0a54468ca291eb5232e2238103093e38d43cd48c9895a4ec47b748c784ba12147ab47ad8f5a0da2460c38f0176075a45ed45b258634da325ceb50c9522ee45d8f3b0892447a45dc43d08863d2a459d0951dba05a481a48ad915a0a6414a8f74915b3dc414b90449147309c09f8a7c912f225c09c813d14b9225e4ec813f13652256984902691232244816848f1ed12246248848b1ecd106607e8d8911710c3e01c821d0eea106a0ffc31303fe225c342831306be224418786870d120c4c6f58d9b090a37f420c8e470f761adc46488c71c8616cc2488c9d027a282a20cc8911b3601cc20c89c725c636ec28a85131c7a393425b88ac9123106444a447f893e38b2187c47f062601dc0ff8315061e189c448802304ae191c31c88ac8daf12e492685dd00720e7223fc1ff0626225c23f83150626213c36b868506be12144598e47114637f236bc1ed0daa1b5c45d86b7240222cc4638d7b1c86075c0d38491151922ee342835e912b1a249f6488b893e11142624665804a10ca23fc6650cda))) (q (ReplayFast.packedGroup 6 0x3d741738f6105c63d6c1b182e51eb2083c71a80eb01a2044c01b927b245a0a040c486091c71208641089391eb12086130884d00de24ec71a864302563d4c04e80d1257a1e6490488211ec2390c73c82a110f63d52721ce3502563d4c04e80d10c8603ac01b8e431eca17443834e43873a45ec2e2843b230d208607580df05da3d6c10783f310423d9271ac64301d6037c0958f53005200bc06a81e503b2078c7b68f551ec237bc1508e4105e23dbc73c8f5d1eb2097c4108f65121e3da2713cf670b8a4f62603c547091126f66ea8f588c87190c3c3c9bd1ec1190e0958f53025a044c01a83930f0e389c91f8643097612d471a8f6c8c87389c91f87871bfa04ac7a9839312723d64097812d005e00d46b68d6b0c8617147388f651baa301c71ec1e301a2044c01b8363123e38ee0c484a51c73151c2448f669bab09841318f5d135239e2321c78702563d4c0968e2725de0e4c01a8dd50c863d6c37091bc9c6b3d9c7cb8363180d38b64508f649c4f1e1c6fe812b1ea6078c49c8f5900de0274097812d01a235b46b587411ed2127c24e8f651ece39c49ec4e0b89423da23c3c7871bfb221c7b44c079baa3d6a3c3cf6f0f0e04ac7a9809d01a2078c49c8f5900de297495e92090b960e4c49c8f59025a04ac01a8dd5220a3d6a52ec4ad095229723c3c6a30b8a3dbc0958f5303c60e4c49c8f5900de0274097812d01a2044c01b8021006a35b46b586830b3e37547ad8383041e0d8c3c38a3f05020a4c3048f671bfa1d0448f923f031208fc2a38f5722d208b47b686fd0dca301a6fec0370936120a3c3c09d01a2044c3c3927b247e4aec0c484ad0952151c7b2918f1ecd375614893dd0515177e2eb85df0d050dbe1b08290869f00d412b40d181a20d3c7b782e10b09056e6ea815a869f044c1b784b9097612d47b48f651eda3d9c6cc834f1ea2145c4cf8dd5a2ee36f21a7c0d11ada35ac095812f069e0d247b092571ba9366622489731cf125ae8cb8f5086df0344166803506de0a447ad82d90b090dbe01782cd0052034401b8021006a35b46b5832906de182e12b83718baa0dc21b7c037005e00a4010832906c203441668113006a04bc27181331ea212247a98f6706de17142ee8f650e0a182c6cc8f6c8e0b4f74514838286df190c1d793df152503461668029005e00d47ac82d105ae3d747ad80d11c3e0a2a068cf5905ae3d6c166803505220b7c7b784b51ece12e47b283dd09763db40148f6905ae3d6c1688f5d05ba3d8406b80d1019a044c01b8021005e0d84194837706de3d4c7cb875524da424c7ab820b0e0a010c73c897312d525d60f481e512e937c69718f5088fb128c7b38891107218241ed847c9bd7077c4d946338b960b7c131824b0ef61ff43194dd585b23d6a6e9c1e7253201b444389a51eb61c5c3ea8153001e005c41482dd05a63d647ae8dd31cf24d1c2e285dd10ba3d926e9c21908f10c1e0f3806d110e05946dd8dd30e2e4a643ea9245252a003c00b8da31ede1b5c7b2849f10ba26942e283069ba7221c6dfc461010536ee0f3806d110e000c004800500864a547ab874d24aa4cec3ef85c510ba3d942ee8f6f1b47128c1709270929f097c4a74d9b9eca17247b283d9093e10ec6c4c42524da1fdc43f49579ec63d941ec849f00e202a421d8887096636247b789571eaa11bc039810d13524d146ba82e71eb23d6c7b085d103ba24a44d24d8989660ba447ac9a908dd236644388d911163d9246cc43b0c0621fc7b6460387ce10ec2908d6d1ad611cc4a484a31ede4ec48c786030aae3d5c45085d9042e503241cc8870e6b3d9c448930c8c0707b403c82f901c6180c47a87348c07099c0718225087601e42338f6310ee180c7b089c71bdd180e443887b0f2e1e6c41c87fd0c06131c2e293d911211cd60f682f91cf2044413281711bde236439a48e189720ba407189a880a30b4407f820b04961dcc90487cd00a23db425093c101422382028c4b90fc64ee48bd8f671ec60f5c0284d8581f235ee0b8808284fb0b6c13e4d71a3ba108a6b2cde107ce0f7c7b18f691122114c4fd4d5d859a0b544d48f5c9aaf181c7ae4d4788d21f8a69bc1671ed5327639087fd10fd221e07e8101110d27de10982a70515260621e8e0492c710ec2358d851ec5255699a829092a71b64327493b81fe03ec443cf55054239e2426c4a31ed120f628b84269047004c7ad84290b8a4d1a410c07901c603b497a82cd05e20b9c7ad8f591eba083c64e824b0ef61ef46f887d78c12530c7b3463389363da423080fd098916fe07e91548b0f456c73c402b84323d6c1088f57007200c401582db1ede161c6f78f6d0a2e3d942ee88a08b0f0b6c7b782cf1eba26044fb4585925e3d82126c44f04c6173412644f189663db223cc10d05ca095c8ad8f5105423d5457f8025007a015c02c88770ca23d8c7b484530542043404a84f108d23d9424f83d908f21f5c3ed87cd104210044488c21090e3db42a385170b0513c67aa8f6b02ce28b21e5c10f1c410a861e582a112763d921e5c58512c63d5a150c5bf02160a847af8585012a3d5c23482671eba0f2c1a091b306bd0a8615089390b7d0a862df807302160a847b680e3096e03b417993450c990a867a8884d107a17142df892f1ec23dbc37281e705423dac28984f11046161a278c5bf268e3d6c4268f6f095e) (q (ReplayFast.packedGroup 6 0x151c2ad88791ecd05de0c18f6d00fa3d4406881131bfa05dc1a78f6f032e12ec94981e71ac63d821a7c1771ed203247b2807d1ea2044c23c8e7908920d3c2e284270fb645d49da858482ef3da40c18f6d02fa3d4c0648f6500fa3d440688035119205543058f6f08f239e42ca8f67073205da305c17d1ea604cc09880351ada35ac30548c99ed237f403e8f5101a2044c4648e7905423d540ed84791ede065c8f3447981923d9403e803508f209ec7ae48c980fa3d446fe80d1022612246b781e70b09208e25d8d628b2b12cc6d7448983063db40be8f53006e02847b3842989660dbe2ad84888307060c7ac836f00fa3d440f480c91eca145c0be8f5301a2044c6fe9293013e26c47ad43998b8a095a1b7cf6101923d94089807d1ea2267c3a687df24aa060c7ac81e90a2e01b40688dfd25262694411418381923d940c18f6f0ba201f47a881e90a2e03440898dfd184e4a4a0c1c1831eba01f47a881e901923d9428b80d102260ba46fe9293032f05f47a98037006a027c0508f5b032e3d9a0c1c07d1ea207a40648f650a2e01b40688113004224ec1b78e7905423d540c18f6f0732494439c81670fbe3dac4b191f0873300d404f8f5b073240220c1c93b00fa3d440f480c91eca145c06885d104c2060a1ccc17d1ea603247b2807d1ea2044c1b083771ec2267c1cc919086df24ec03e8f5103d203247b2851701a2097c2e68182832f12d414881910911060e8f99379085105f60c1817d032e01f40ba8c0901923d941b784a51ece23242f3436f813a065c7ac807d1ea207840c18f5d127605f42e280d104c21c1a0c1ca5d1ede01f47a881e1013a03247b280d1022600a401782e91bfa060c07689a9021e39e47aa8f6902ca127c8f3418394ba3dbc03e8f5103c202740648f6500da034424d84b509761ce47b38f6d1ed21f7c1ee85171b32108a0bec0c91eca23ec7ae817d1ec224ec52e8f6f00fa3d440f0809d01923d940688113005200bc94985171eda4f346f7417d82fa24ec01a859512ce060c1b78f5a82fb24ec52e8f6f032e3d6403e8f5103c203247b280d1022600dc07582f505de3d847ad836302fa38ec4b34a5d81923d9425681971eb2174403e8f5103c2027403680d11bfa259695e873924121f7c1288019084a111c7b44197806a065c52e893b12ca3d7252ec59514ba0bac17882e51eb63d844b38f5c94bb065c1a74595819223ec7b24197925e16520c3c6f3030d060e03e8f51013a078408980d100da4af40cb92bb245a45ac1cd81831eaa0ed4619496780fa3d4404e81e10226034403692bd032e4aec9168e1506c62f5c0ce916b076a080c7aa45959ec203247b2859511f7127c7b4459580fa03240ba88fb1bfa17547a881e1013a3d9403680d1022600dc0108029005e35b46b592bd0e82065c8ba899f1eda12ec4b386e10b2a138ca764967a37a0e7c7ad8361289523ee60482b90bc219f409a48d981c245ea44cce510b2520e6022841911f51e261bb8f5a8e9705947aa40c980fa3d4403680d1022600dc064849b096e12c47b68f671ed207a405088870e724a4c3fe85131ed61d2c21a843b08ca22e47b1474b819212dc7b6807d1ea2126c0f48f69110e03442588f67014201b439c87fd01c200842168091263639e2064c037019245ea2c3c2a11aca059c7aa40c980fa10ec3c491750e3a20e473c80c91eb2161c7ae874b260611943acd1731ec51d2e49d95048b0f00d42c382e50eb1032641c8e790f1245d438e874b241210ec068882111323d74064858690731e243a687fd08760a8423384691eaa3da47b18f6b107223647ae858711c2259a44cc43b01a2098c3de80849043097c4a787bd800e09223c4c07d1ea234dc7b0882101aa07a40ed81e10b0e3db47aa8f531eba0a8409881331cf21e247ac825f01a200dc6b68d6b073a1714738824f1ede1dec3de88988f130bc43c448219a6e3d8421d807d1ea203440898037005200bc94a8821073a39e42e281651eaa3da4720888711a2297269bc43b00fa3d440688113006e00a40f39295073a17144108e7902ca3d547b488d1110e161c52ec9eb1eb228fe2ee864c93d7098c477870690430a842348d371ea9161e03e8f5100da034401b882105ca0b9c1718f591ec23d6c0f3809f0b0e37f4938482180fa3d440688113005200bc07689a901de043c7b48e791eaa05940ed929523ce45d4001871d1b7d1e2603e8f51006a35b46b581e903c23db47a991a30262177c12b4759909a3dbc2ee82568c87043c7aa81651baa48422c3d2a31b4244120c4d1731cf105f63ac81970f121d54951820f147e09241808bd680fb00dc03e8f6f02fa38b4321807d1ede0bcc7ac818905de3d6c01080df05d23d741f9caed04be161a0c4c64300fa3dbc1798f5900de04ac7a982f51ec20bbc7ad836305d23d7449d8e3501d602740688113006e1dcc951922d1c7649c20bec64300fa3dbc1798f5905de3d6c10782e91eba24ec17a8f6101d604ac7a9812f025a03446b68d6b0b8a39c47b282611c7a05f4125407d8c8620847ae82e305ca3d6c7ac81890ee601f42e29279118e098c73c407d83121dcc32188211eba0b947ac806f02563d4c1738f6105c63d6c1b1820f025a0e0c71a809d01a2297495d8e391eca17441f988c71cf201f44f54e398c8603ac01b839c831304ac7a986431042) (ReplayFast.packedGroup 6 0x3da40768f67093e111c25d83dd1b123db210ecf5900a2038c0398261043a03b41cc8f68843b09840288f650b9a04847b782a11eaa0bbc17a8f5b1ec2087493c40cf80b2456a037c1211ede0a847aa82f3268e475c9978aff1eb6008c7ab915b013e01447b2807101de04347ae8f69059e0a54133849f23ed01460908f6f11c23d74037822d1eae099c1508f55019e1fec3cc887b1ec2014425c89c7086d08b602881211ede23847ae806f01be12e41508f55265e3d6413080cf0ff61e6443d85d11ec23d444d78436819f01440908f6f11c23d747b4893b019e2282028c1211ede23847ae8f691276038c03980290b8a17747ac82d104c201443cb879b25461ff4125820904163d5c02b803b019f0f7c1f38f631ece114c45c4051845a3d6c0908f6f11c23d742ee8f5904c20b442e2806f1ed224ec1508f5510f617441828f611ea20a4c4e382811eae01440678f6a8503015c964422d82423dbc4708f5d0bba3d6413082d10b8a01bc49d82a11eaa49e4951879710f61c6c2e88f611eae3d4402b89af23e101be0908f6f11c23d7425c80e305423d5403980ed059a0bcc17782f51eb23d6c7b08261041e01bc2e2824b043b4a8c3cb887a80df0a847aa81211ede0bd47b081dd05de3d6c04f88e11eba0bcc7ac826100de0b3449d8f6910f61e4c414849d1ece0f9c450412181c601cc01481210b8a172c2e48f591eca4d1c7ad8f69110e128c10e8f5700ae0844997803b01be0f5c1ef83e7045a3d8c7b3843b1185087609085c91eca172c7ac85c50502037c10e8256850304842e285c91eca3da425188870b963d649a38f5b05b6038c116843b08ce3d8c262847d0ff612c43cc93451eba099c5d3422d81224b44332412182423da20abc2d524e104860908f6504f63d7430381571ed604847b2827b1eba111c44382a11eaa11ac7b183ab1b3649b47b687f712ae1cd20abc157131a04847b28447110e12b403880e30542222c3fb87fd24da109421383dd0a223d9c7b684790966357439c415782423d9413d8f5d021a111c44384ad0c56038c2f2934502ae08b47b1846b1ed6222c3fb926d084a109c1ee851109e23d9a116c1211eca18ac2f2815701c609ec7ae810d268a111c44382a11eaa0eac6cd926d1eda1fdc259873482af09ec6ab4121824203842588f691ece2b247ae8157085a1f6404b8f632612194443b845318ad055e0908ac91eba055c25886110c4e18945d08d23196a34ac116859b11224c020abcb3b09623d9c7b480e1085a1f6404b88772612194458b412181c601cc014812102ae3d7413082671eb23d5c02b821100760f7c1f5940c82af0484071810d268a231c7ac412181c604847ac8ac91eba04349a2412181c635741508f5502423db40ef82811ec20e6c7ae893b02ae21ea1cdc1211eda0a847aa81df095e038c6ae8073021a35d47ad8dfd123d0a0625780e305423d544828f5d05ce26a2090c0e31aba0a847aa812101aa07740ec8f6111823d4a090c0e31aba0a847aa81211eba24ec0ab887b1ec2213447b415780de038c03980290f2e1e4c95191ef04964f5c7b382091eae0f9c02b803a8243038c6ae8073021a35d44d48f5b05ce3d8493c877725de1dcc6c0810d00520484140815709020e7a140d2790ee649ec10783950fae0a02090c02902420e6c240cf5306c2476c2a3855b1ece12a449184808ba30a847aa887b0f0d161e168849f088e17344a487f724da4a8c6fb40cf819e0a847aa81db05a201bc49d80e300e611744d98f6d0b0e26ac23385d1094612747b78f671bde180c7b0946d0ff51746168806f24f9033e16880a1019e00447b383e7096217447b5845d12921fdc9518da1049517460508d471ecd0fce24f81db02ce111428a83f3002621d21f9c167088a0fca244c4b505d226a223ccf5503be07647b685951ea50fce0ed85151ae10eae24f843d1afd0e7624f897312910e667b28f5905a2221c24d827b1ede12ec7b68d9912ea17349e1436f9eba24ec25c84b11ede3d9c12b821104323d5c7ad82670f290d3e0f481eb15410c1e1278f6d0942221c99d8f570086118413482eb9c6e0212127c4b7073a093c7b5845f110e00e41eb83df07ce3d8c7b3849d268e475c7ad88c31edd093e25b93b908c23d8c1ce93d9008a00cc7b3818d1eba09ac20c418d831a4d120cbc165133906360878f5503073da40becf5f067e0ce47a883071ec105de168929925462082068c25f05a224ec2e288e711da3d9a064cf5103ce232a03ed2e3005300dc0648f6502fa3d4c014849b095612941758f6c805337f40648f6500fa3d440bb8f5903063db40be8f53005200bc06881db03ce3d547b082a1104639e47b7818d1ed2243c7ae931d078a4f3a0c6c0df01d6164c2c683ab031a0812068c0c91eca05dc7ac81831eda093c1a78f6f032e12ec2e680d102ee3d640178dd50e0d0d3e0bb8f5901923d9403e8f5100da03442e8848912c9093e0c18f6d02fa3d4c01b80eb049e0284175c36f1ecd093e1758f5d01be05dc7ac807d1ea201b4068802124e24a8c1278f6f05de0fcc7ad424f81923d9406885d104c2093a175c1771eb203247b2807d1ea201b406882e905c63dbc7ad85d1013e480c882417783063db40bb82eb1eb60bcc7b7809f01a20b947ae893b00fa3d4403682f11ec2079c39c80d9259605f47a980c91eca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4840bb8f631ed200a404f8f5b043202847b3802b01ba4b847ab809d1ea6003c001807d1ea2079c07780e1002639e403a8f5d02fa4c0c0c08717248a47647b2899f0b2a3db20c0c0131cf2099401580ef08c202120bed295241e525a0bbc121001e000c03e8f5103ce00ac07780131cf205dc7ae810f1ed23d5422a81652682020a0bbc12101423d9c04f8f5b005603bc0098e7902ee1c7c3cc826b060a0a4c9f1417780260622090c07d1ea2079c01580ef002639e403588290e2e3da403a81210eb23d72090c07d1ea2079c0098e79005603bc06e80db005235b46b580751eba3d7c19b834101923d5c021826508c24552064c211134501d601580131cf2043c03a407980fa3d447b081e7005603bc0098e7900f2098c993407980fa3d447b081e7005603bc07080131cf24c0c0b28f5525fe043c7ae825f00f23d8c8ec8f65089205f400180111caa253a03cc045032e11548aa8717002248bc124402b83023d94064802b096e25d47b6402b819206047b2807902423d6401580131cf201f47a881e703b63d847aa92f51eb625fc21840c99ed203240c08f65005604847ac82d1002639e412f893b02ee3d8c022845522aa23bc0508e2682ef083c7ad80a7019206047b28079005604847ac82d1002639e412f893b00d60f7c0bb927101423d9c25880ed05de3dbc0c685c511de087621d87e2831b04847ac85cb131905de0c08f6502ee45ec0bb81811eca12c47b380a1086a17140c6420f819200ac0908f59002639e412f893b1c4905de0098e79005604847ac843b02ed065e022845512b50636064802b02423d6416880131cf2097c49d870681a329042c940c99ed2382c7b6802b02423d64168893b002639e412f807d01a203247b081811eca01e4251849d1ede3d9c0548dee81a303447058f6c81a306047b293b91ec63da40098e7901aa06047b2802b02423d6424e84551ece03449ec4155805205546f841819ed200ac0908f5905a2004c73c825f1276112424f85cd221d05f6035927122aa4a8c3de412182420bcc52f802a82433da403b802b05f2004c73c80e304d61184076812106de3d9413d8f6f097612d47b68f67069e267428b815b1b7a00143ef872100dd048601582f9024228fc7b241218b8a004c73c8461005609ac49d827b1ede12ec25a8f6d1ece06043ee926d0f321fdc43f8f55040e0ed4a26830b1eb60a4c514402b80563d72028c04500a101d60be8f5480df11244ad405188aa1062015c0131cf2038c01585c500a201bc7ac818d267637f47ab804300ea3d942e4844f1ede021425a84bb0e2e3d9c7b687d51b7a3d7c28b899480eb004c1268e7880df00ac07185cb0b9a3dbc7b282e9058900ae0098e79005601dc7ac826311ba004c73c802b00f201dc7ac826300ea226c351835700ea3d440098e7900de2232015c0e3002639e40148d6d1ad600ac090826304d201447ac8f571ebe4d1410883410672126c19b8dfd13463d8c22d820f1eca45640cb91151ea9083e7b18f611ede12dc258842d1eda1bf444888b4824300ac7b780e3002639e4090821d1eb2179416f820f1aea03b47ad8dfd05ce027c93c8f6125460a0403e8f5103ce21344f54281802639e422d84631ec63dac9dc884d264a3db210ec1210056038c9a282811eca0ae47b480131cf2113c07180291ada35ac443821d1eae084435189a31ec60eac02287df0e42256a140c49b005210bc140803d04a645c2140c0131cf23da4230888705d5048607180131cf204847ac818d26763d5c6fe821d1eca09361838f68845b086c12b421d802639e422780430936469c0428f670e2e12cc3ea8f6d107a2672090c02b1ede004c73c82df041e35d47ad8dfd24f248bc38b821d1eca12b4090421d802639e46a280131cf20224042804500fa3d8c98183df08ca10ca107c2df002639e424d8dfd02423d9425b84b11ed23db47b3846111ce18cc0f281eb041e3d4c7b08f5b06ee4c541058f568243113c887402b81c6004c73c82e91ed203b4443849b097212d425d8f651ece3db40c080a10fba49b4904802b00a2469c0218f5726763d6499292791ec23d6c98a82af06ee0dcc8494051802639e413182691eb24cec7ab402b81c63da40098e79096a3d9c25c8f6503021f7c39087dd241212ec7b6849b08c2221c0158f590bb6014449c80831ea23d7c037d1150e9501460098e79005235b46b58005008a010c7b18f570422268c1a3896a8057004c1268e78802701cc07181211ede01bc009802b1eba0ba431c80ec80573da4009806f0b8a01447b281211ede038c039849f088e087417980ed096a0e747b387f707ba24a2009c06f0b8a01447b281211ede038c03980291ada35ac0868f5d1ed2127c223822d1eb2176c00982671eae3d7c02b8211066e00ec1b889a307ae0fb47b184251ece49b44c34013845a3d640868f5d1ed201447b28447093e0a847aa80131ea225243fd879910f62a9a009c22d1eb204347ae8f6900a23d94223849f01de01bc2e2807105423d54039802903b625243fb87fb0fe649b43cc84250756109c43d801307ba3d8c7b088291ece01640158ee6845b01447b28f69021a3d7407080df01c637542c3406f80a23d94071806f1eb208b406f80e1021a37547ae85871ed108b60288f6500de3d642e681211ede038c1508f5500e608747ae82e90912) (q (ReplayFast.packedGroup 6 0x22ce078948c915b00fc83143f58a223f52019c6e107e9009e0198026907b189c41e48938aee494a446c1b10615221e04d8f80910701cc8df48798d7a508a43bc32729c90c361c5830c90eb187c8b7486b8ae64aba426c02129e521063109330804f007c013483d871640f241cc325175120861ef83e90a191f9608391ca8fbb041ca1e47d980c2470a3ebc0f31c651f4e14b94f88f8b017c1f084168e6f19cc8bf444d83d61b9439b443f8c7210b484c420b841622ec2268445087e3ce2105c20b0f8a11642288f3e8f8b445c22f8f348417082c88c434f8ce219fc33b834e8f7b05140a1854c8f3717b464947098af21c223cac6272a611e4e12b933b0b4616f23c4c31725591e1e31b92188ef7162c72d477788e636c42384773871a54723b7c25304451d6634a83950e8650143d0474b826e52da39ac68728351c6e41286308417082c8934707971e362a107c38b041d17a609f85e88dfb02c42ba913705491b9e3508d3e8ccb169c14845238a463194507852b1999106620c88ad1ee5190e34e8a410c6e548a178c35506ae0bc41164633a10e412c0b28f008437086c8eb460b870a549a260c49f0981180e02583ff0fa602d22edd1cf24c1174631688408b0f035c2f145858af6075c0e68389161d14ce25d859289e3127c435448183b607da23ec16b112511e633f8327064a4e54a104433827204f453b443184f616a48d493bc885f3ce42468f3687db3ddc82943eb87d60fb458b4419815622b4821829b209d0fde055829712550fbe734917a87db4ce41f583f716190fae8479338873f1f9409f813914250e7608380c2873715cca29416d82da4fe49058db88733129c96a436f81b608121b3c60f26ae0d9a1a0c9e72a020dea0abc38b02ad0c2e0928194823f047c1858d350a723222185c30b068234ba1a7ce6908690d062fb8b408617140436c93971a5217f45a0411f9a6615dc55f830b19765214515811f14450c2e65d861b0ad214843e24309962217ec64843079882080c84a43059962188c5ce42ef896a4f2a175c8eb1a690b7e3138e3085af0fbc24342d19b2e346c1d0812b268e0d6a162c62729b50ace0f88da683a30e3c0e8413b8ae604ea157c855054328a4a9c429da8760dea140c6270c9d04ee09d934e84f700dc0128146849f1dbc12785331999099605484b301d9097e36d83cc849f1dbc67f4249849228ca126c32325e5092e690824b1fae05bc75b424b82d2058c75042499106283a10cc6730d020d52107c3130799082e45d84551e81032642a835480ef01dc0644197a01622ca0c6c17506c6159423a8b5483134fdc27c41838c4602c42ba8d7c83030a74398832c82fb1cfc0a041778a4a132c1fe857109e5055e313951c82ab12143274121a88a34a206ec3890d8a1a2473540d991d61b9a06bc67f0ce20d4a06ac8551525032e25081eb105101f6092923680f303fc0ab407580aa394a015c4a101ee12342a481850eb648fc06c872908f6002405a40298202393a009c05f1dcd003e01480cb1eb216140158f6901963d6403c807d1ea2004c73c80751eaa059400780d701a603bc1708dbb1ede020438b8dd32081032e03e8f51002639e403a8f5502ca00ac07780cb1eae4c1c39087fd001e0b747b082df1ede3da4070846110fe2fda065c00f05a23d7416b8f5b0056037c4fb40798056038406f80db137a01d47aa800f002639e44978f6105a6060c7ae40758056043c014cf5d001e0b4c7b082d11359003e00780d500fa3d4401580ef01c2037c06d80131cf200a47ac8643001e3da401580dd0026234408840299ed223ec7b280131cf212842518f6d1ede1774127400f80523d64497800e805301e40148f57041639540148f57002639e4021807900fa3d4401580ef01c2020498181651eaa4bfc0cb806f00ea3d8a014c07900fa3d4401580dd002639e401480cb02ca3d5497f81210e2e065c7b181770ef64a8c90487df02aa027c0508f5b19a63d9a0aac0131cf200ac03e8f5102ca3d5497f81971ec64c0c077806b24e24f040aa8f6d27723d942248dc500dd05de03c802b00fa3d440098e79019605947aa92ff02421c5c0cb8f6300ca09240098e79032e3d8c01580dd01b600a41048007007601bc1ef8f648243003c0098e7900fa3d4406581651eaa01e401580ef00d600a46b68d6b245e048441481e104922bb47a982091eb64c8496682af036e0acc36f412180220922065c079005603bc0908f5d01960ed41848079005603bc0098e79010206040018176819704847ae8079001e01f47a8802b01be004c73c80cb02ee07840f481db1ea63db47aa92ff03021c5c917817d1eca243c7b786f307662bb43c4417d805601f47a881db1eaa4bfc0f48f6d03c23d4c03c80e101ba036c0098e79005205f40c488391ec5062603283df0076082412585c51b6105f6015807d1ea2076c7aa92ff03d23db40098e7908aa117c0be8f62830300ac03e8f5103b63d5497f81e91eda03bc0098e7922a202247b1893f08be3d940bed3b91ed505de0908f5d00f201f47a8802b01de03840098e7900d620a49389241286e1c5c95180070112092c21d84210b8a10dc7b240cb80fa3d4401580ef002639e40659210824301e403e8f51005603bc0098e79021e3d540ed921080f300ac07080df01b6375203ad1d91ec9003e7b080791eb2) (ReplayFast.packedGroup 6 0x5dc1fd81c316aa31cc62b8a85099620bc9a741778ca61a140bb87090ca632040e1817704522d5431386ab0996531c58293690be2320a00ec01d049d26ae00e89aa9427007450949c7803a271a1f6c01d07d91f6600e87d892e700744b94905803a24124bac01d12e91ef600e87bc88f3007423c4265803a09922a6c01d0a99004e00e8012934700744d1464b803a192a5e6c01d29d92f2600e9258978f0074a234bbf803a2efa579c01d15e50e8e00e83a2978b0074a624bb5803a491a407c01d101d0ca600e8328975300749f24ba7803a30925bac01d27292dbe00e8d7496cf007498e4b65803a4bd25b1c01d1c812c4600e8e1e961300748f14aad803a37ba4a2c01d235524ee00e916481db0074076403b803a00ea26ec01d09b9194ea1f81c3190224ec628861f07fa194a49dc4cb18aa070ca1f8b55298d20c666c86f6905f186c64646d18c421b4240bd44f25d51e6e0f883bc8d57314463a86ab18dd1b4611883828d4f14f43f443fb98e2132c642861907f505de91d817687f70fec5aa93f126991a3e69d8b648c5f50cc638417798ca05dc640862f287e0fec274865396aa4d343299215190d13a630f861918b505de6408177038650fc1fd84e882ef05dc64085790d82189c1c786df082650fc29d83fb1cc113a65b4862116aa215c9a6929f105e08c4274466b83e204e44a2462f8ae62a0a2a5c47529610cc62b584cd027a0cc452d43658f0e320a176c29120120bb437b42338c421b420bbc17718a62f0c6278c5718b62c1430c856b16aa215c8d68e7e82ef05dc1b28c6318ce31ac119893b08ee15b455687f086cb05dc2b8836507fa152c3178c7d0cd631ec3f4936914821484313839316ce1a3c2798661266d1a3e402883129bd19ae31785f1161118be1fe861f174d171e08481d28a972f243558bd086cb31e42668365274615fc8a28c8c86cb31e42668571191632342ce836512761fc21b2c4770c362d54335417782ee315c62e85fb160908ce2698c6082ef2d541198c7918c631fc30f857110ae200c0bb8c6e84672c442b6868f0c3e08cc6358c6d08ee166c941827516c617b4313936918d108ce11993a30afe13341fe861f0ada2d541b284770d4e152c40b9369108a189c7bd8b6e86cb325c668862e846713345aa879b192e32542cd84770c3e15b494194b104660d942e3913e955b18aca58479b8c3e2d54353879a8d1f15b45888b5518ce323c2668c8d0c3611dc11991450afe4e8c645868f0b3a36945564b11979a2f4c5e48bc507fa187c588862e8d5711dc2b683fd099a4e9c29086ab100a1ffc42291b716ea51c42a546a78b3611dc26683fd0ae24d3411994270d4e36925d3d3f10c5d2e3e195814696ab1aec6424b11978e14945e24b0f8d7a450a586c377243923e612988f895ff2fcc971442f885e3a2a576c3d907fd2b2e30d937295930ea41ad4abf8aee4a2a553c38926dd2a4e08e8a929543127c2114a938a8e061253bc6292a61297e1c782c294bb077c0fb4a578a0a50e248bc4db122d29563418379296519b6176866c94a749bc197865b0cc251d2523c57b0a1d28fe33886730a724682515c5a3042216f2511c4b71169223e246866e911322244474a13814a03b2444c889034e067c7be4295852a3e7a46cc3df08ce236232bc4410cad27de248804b087a0f641d5953f080127ae04d80a11f110936126829d23b5109e25684268c6b128c16a863493cf0e1c1bd415b8a2e056a05bc49d091a12fc96e80b6849f13742864249849e09224e3c6c30d060fb627184e1007509fe7bb83ed13ce3de20aac05722b6037c9978155042209fc2ea940c84ff09fc02b915b01be271c99749e78922416a13fc05722b6037c99781550422175ca06415584fe16e40aa49c78422426412049bd8946131213fc05704fd017602e824093671ae435f8c0e86db187c1b649b18a0a052a4d7c9af03b2078481949afa21240ba1c1c573027e458a14ec29d070526b625a84829357029c9ea499f813a353a4cec3750e4913462688d28932b03a44494987930e29542f68a52930f17c42fd8aca80e701cc02a952c930308ac57b497f80b2106a2c4c589001d25d69238cee92e71bdc5df86f892d707340eb857923b5020602080f902d602024b3c09f059e49c24b2c535190d258e04f809b1f5924163148905142e4e524abc4b323be00dc9ac49558cea19fc2f1494f976a2eb430e8d38927f09eca20493b8afe451249cc38f157923ee8d9852111f524be133874292532a1c2fa8a469247165c42c491f86be4252160c0a30581241648285ba829f00dc012814e921f243c2fd85ff1829243e52b8b00920b496411c85c291f74fdc82648eb827223aa09dc1390ae604ec330916c91ef3a5c1358ffa91df1c948d7819291db15cc09f935291d707c41394865a0de4184835903110ca3b3216ec2dd05b24342178c35f05e1239e61e8abb03e228c2404c19f29f90cc640483308cdb19d4336867b0d022552470c67f0cea19ec34093350a89237633f86750bc60d0c37b48d18326159228cc4d30b0214623ebc1d90fad047e2bd811e85a30c9c168447d83b211f21f9c10107e5222e080888a91970e3492548c98c3a2fea463c56d26e103ee07d95049183128c6af484d806a2132334c4a51d610d3e334834e9177127c4c044898152122245ac0a326b9))) (q (ReplayFast.packedGroup 6 0xae42f083550cfa21542c785930aee12cc2b243bd8d4a0d7c1de825303de003452085070b0e47b434486a301c610ac21685d70daa164420686810636163c2bb921309d214322c3c58701d6038454b45878d4a07bc9d1850706be1a8c2c3887704aa22d42f08b1f0a421aa443088690f8e4e8c32682f90726003407183b3162226545d98b2307722b1a45ac6a501c619340f7800d06be21dc1a1825304aa47b4344842b0bae177c36a840d01c626a458888b508e608f427f806691c32ba4a56902b173248542d88bfc90ef1a8c07185e312aa169c1ab88551cda193496c8b11108d161e35281ef001a4e8c283835f0d46038c1de8e6d0c9a0be42c382b90bc20d5458f885501922f3c290896d0d5221a43e3887711c2485430b864691c330645cc8743158d21de2bd87bd12291b5634484dd17991a46206847300aa143a2c3c0e30d4607bc00686a506be47b41de842b0bae4e8c12a864d0a0e1a244d48b11116a2bfc11e835506362ed4206847300ce13a62908ce8897b015428543bd8d46161a0bfc90f0c9900f601e8f4e80e718e4216807305ae1782068c55f0daa1a0a039c639085a12f201ec58117e22ccc4978c2e801b07bc35186a5001a18e42168c5d0bc214fc58f400d80e60ef4006834301a10036352853f04920ef403981ef163e094c12a86a301c60d7c7238e4b220e1a0c27485930c6e0ebc0bf858d0c9a443484489331446271c5b3944b20f2440c7dd803d212a43ac0d0800c89d31a8c5208590877b01cc35186a50b2618dc9b488dd0b1a178c36c92e910aa332216cc3b101d905769db846e80e707bc35186a50a7e01cc31c842d18ba2c7c2f0408d89d21a44624839517d617ec5754073a746141c35282490d5221a43e3885f101614fc1af910b220e128472381ef0b8a038c43b8073064623841a3834321d6414487b809f05b201b40f3808d0dae11c4a5c90ff0d6e2ed47dd83d702b9023687b910b220e1284326910d29ee0be4226865302020ef2039ce4b1c8e1a8c03986d708da52e46a8841a80e71a8c7258e47163e1a0c2648253220e442c21d80e30bc2193420f842b16060d245b19051212a21fc3fb9255011a408c9f38073287211ca58fc5d70baa11c4a5c91950c9921de352853f06be09247258e4727461a8c58f85e310ee18eca9483230766470258fd0df22161a8c33e867f0b4a0d5c42a907909064b8c881856723a6048c2a49485217a408c09e825d163d2cc636d8648875b0eb40764b03a746141c351835529ee054c28e84e895f7524466d490fa5520dc4369c6d30c9d1c2627084e30906064c2b145078d1a141a064c32301911a4657d85fb1859194e58185fb1889141e34884e99a0a17ec59843c3993e17e454241ef878618dc31c85930a0e0c6c1e1863706121a3431c862b03de13a42908f4f18ae224c2bb9381026e5102317c3df19d9141e1e18637061218ac283857f0a6a3d3a274c3c30c6e18ac0f783090ca6315c7a78c5109d2318c38443c383de1a24487862f0646255415c8343066e1f8c52088e10786280625b859287870c244498c5721f20f0c1ca8bd10bfe2bd2317c1ef0d461a9428385430d121a94071835f0a6a28047258ba70c5e17825d3c57b0cfa1ef42844507a74607bc34486a501c60d7c2a1853518ca28047258c570af6388c26d92130a0e2e9a632c6a506be150c29a910a8b230d7c1aa859115fd315e184891f168b17fc2fc8b388193032438245418bca178c25b912280bb0b0c02e82c683df1a94a1f854103dd280610190950efa17ec2ff8c8086130c242ff85f9168907be20986a506be43ec1f585fb0bfe280462b81ef18cd141e28385088a5f14bc6408c638bf62c2a591cd9f109514be2ff85f90a5e2c8a0f7c57103dd31863ec850c98bb18e421685e498a7529c680491990aa2462383c4db0e0d31462fc94a28b5b1e7c18e92b50b5a2162627d39909764862619c57b0d022ed4206925a984f050c3ec46fd8c461bf2612c6a305ce0ba42c34c15a56a4b0c3a1492f925e176a604c85506b52fee12980e697ef1a2436184db107254642068405109a00ea383c6890d861c1a5f9d30f07712f5e16980ca97a7048c1ab4a5994b215d45b04a8197ae2f4c54043a387462f1a5b5c17502f625b463b493f89b6524a48fcc770b0231c22f6c93f18411546a40835a84673ddc823417782ee08cc34c891f0d121dec64085510d321b0431b8a4111ba4e2419c85ec923f08cc64085510c6e4e8c5209389067252f42c645ed87de17922a8cc83074b17c45854365874a0e14350939906ca4862119c233190d0d96a9a8d1a8467320411985ed06c908ce1198551140920be3ca82288c5f12dc1f744e989d220bc62b4551846628042fd89c2846708cc60981f1033a080c4b28543123d06ae0d58550846708cc54281770d821e5464082290c5e321a347c275247118be360879512ca2da45e5868f10c218ba347c79f270508ce54186c102ee1e54347823317e62daa347c96502ee3204360879516aa212c4308c87225e1a3a5f9c62318ad2f5e2b7857518a52f4e2b68a7e95af09d49034a85950615d462a442f885e4dfc24584911d1d20c641886f88e132d5462b8c7318f232342b69141118d1aae1188ad68ca748cc44943fb90aa24520adc1e9022a056a0bbc17718c9093e08480c282ef194c9f881c30ca6) (q (ReplayFast.packedGroup 6 0x38c26d85770252224c4b692e3298605443de87730bc2039c322817f0499075607189452a7603b2068cc57175e433a064c3230742365c1578d1a807b003401e878701a2125c16280c881a3003416286a301a2365c68d819114523832064c6a50492367c06440d1801a0b146cf803d0f0e1a9412480d103fa0c22068c6a5007a092400683bd0f0e0a8406882c51b3e11cc21686b703aa0f0c17b41d58d6e0b14071810b22b6008c147915f071a15e40ea825514250f0e1c693da877b0a84068800d058a367c01e878708da0c2429781fd968a070c9ff41218ae22c52068c03d01a2003424b82c51b3e1a9401e8249001a1e1c06440d1807a00343c382a101a2104c6578fdf085a164a068c2a1007a05e4209800d0d46038c068842b085a530c233841b00be0ef47068121074e2514076864f02221b640fe87090abd0486006803d05420344209842d077a530c352824902f20b146cf92e3001a1e1c351835b0d0204842af43bd801a038c36b89450c990bde4af80c881a31b0c0bc84130d46038c23894b912fe456c2a684e107c20c5c07380d125c60d0c12642a18d4a00f429f417f868605fa126cdc1258a0f3419b817e807b0034162824d157e367c0068787007a0c2434686b90542291c29a8223051509564a283a704aa18ec17b422386460e8411142a1807a0a8215cc6390bc1093601e8535001a0b146cf803d05721e1c184824d0ad24ffa145d215150217fc2fc8a5113963f74578424da8c2371c00687870612498442f9131058a1a341e1862b0c761ba414583bd071a0e4c126936a877b367c1de43c3801a0b146cf94611b8e1e1c1848e6d0c9a0c5c1888e730516346ca4a83bd87864ffa15cc03d25220a863528542807b00343c3803d05422afc2c742a1807a00343c382c505424a442c742a1807a00343c3858f2402140429080e3080a10345da803d0afe00343518bf703de4ba442a82a107260ea42c9822718ba0ce45ed887d09790a866cf8a410192327c2fd8ca31629088e6cb8d1b29020a82090c56901934ffc09040678d460d4c1aa82550eb900f600686a301c60b1411e803d00ce0e84064929100e609144a2864f0db2142434886810ede1372064d3a3001a019c1d082c5007a032455f8ae90a0e14841c986a301c601cc6cf89450c9a18ac10ccc49282d032634480e3080a103427e9201179a27944a2877880cf00f400682c5047a1a8c033929100e64a24026808d0a1611b42878473148e1a0436c86b70c9e191c18b86d706b6080442a80c8811b1a8c0718405081a2ed436a825311f2088c1ad8a6f10aa365a033c03d04322afc9d186a300e6086455f800d058a367c15c8bb30a0e1484a0b8219157e4a240268521001a0b14033882f1b3e4ffc5cc8baf0bb5019e34084c9001a0b1455f8d9f0a4208f4033863b011a094c56a926110c24ffc5cc85ad193d019e16286a301c6193447c85e1062e137423480c300cd0ae6290850d0ad24ffc08f42198d121a8c0718405081a13f45da868313ca546a01ec00d0d46038c33e8219007a01cc1de403da746148410c800d007a0e845e7867f0cfa0b1435180e300e62514326890f1b3e19fc04682b8897b274c2fd8a3a807b19fc33e93a3043200f4285850d0a421b6408f86470baa023201ec2190cfa003435180e300e600f41dec5090db2054e4a2864e807b1a8c10c80730a42140400680e3058a054c42a89451b824dac01e4153801a038c33f867d2a7225140bf403da74600f2046d26110be02340a9403d8a0e2ecc01e42b98a0e505a01ecd9f007a485210cc5970cfa003416293a301c615dc4ca929117ee143429083f11b3e141c5e782191832485210ccd9f24c221844169215175e086201ec03d193d086636485b5193d0236351808c83df1a2436184db0d050236545808c82a72c7459540c9975e222452785fb156d02362678d0c807b17eca5f400d857218dc31c859303de003415c86370c7618e4351803d011a032412985d506861a2407183b301da1b1434184dd081a022c23740c9811a038c0f7800d0d4a0ae431c863b007a0e4c31b85070c560d7c07391a50cfa169c2d28e2125c60ecc010812315e603242388509021a254a046c0e30d4607bc00686a5057218e431d803d072618dc283862b06be10ac36b85d3011a538471083570e6e30cc5da83bd019314843548c4910d2194c6208d52811b1b14191952a807b1a940f7800d057218dc351835f02a603242ea86d7007a136c36184bd0a421a24341831b12da038c283872519d22fda01ec6a3001a1a9415c835f02a61754344803d0cf22bfc10c403d8d4607bc00686a5057218e40a9835f01921b5c2ea86370a0e18ac04683550cf600f425e44e981c62c4414044bd8d12038c23694b9080a2f32046c689068e0dc4367951b25ca143201ec5210d52023443487c7007a04820a9c6a503de003415c86370a0e18ac1af86a301c60d4c1a894bb25e2226c0a98855083e10ac4b68bb5081a0ef429086a9011a218442f88690f3e202c3e3851d007a047c66b43bd881a12f423942b98d4a0d7c0f7800d0d46161c32682b905ce4b7c1de85e50bc20d2458f852109d24da46d4810d08de14145ed8e5089d30e4c2bf887d02410ef68f686890d4610ac21685930b1a136c2bb88dd0906177c2b2885506ad0ae6352800d06be161c3518a41077a) (ReplayFast.packedGroup 6 0x7540ad83bc868f00f4006902928420c3435283cc82b7056c30d86230bea2b8a107c30d2052189435086c10d0e0ea49408217099e10341aa91e9068e083a206c67f081a4ae48f08347aa1e4b9a16bc03d001a038c1868625068e2dec32780ed021a0034312803d16f640a435282d688630c343c480ec879b0d7c2064347801a00f45c586a5233a4b8c1a343bd96aa1c2c64143478c4a40a43ba85a3099e19fc33e868705e10c4660e8b770c362d72178c6a10d822b24178430d876218fc9e342558812095216bc53f0eed097e2cf86a301c616f432886cd0822102468f86d484ab167c20886d483ab2c142fa8c5882b7324c30e8b6c823f2e6c34380e30b7619f433b867118c1035e0718b75179216ea01ec15b001a189434380e3007a035c08f840b0e022e6c33e86770ce2309ca8c411f83aa10c406b8225007a0674352800d02b6038c23c853f04aa0d7c08f8229120a00dc089884d03160c5c2c7838120f2440c88592cf03ca3eec0159106823f44ac21886a50d5221843cf853f06be392412680e3023e241401b884d0b1e097c8858be5136e521208fc11f1702485212ac03d02b6003407182551b2e08a40c5890484ab0b140ea912b049a10c412a42d1879a3f7a08fc11f27fe2dcc2ed813d169e275212fc4310bb62bbc2fa8bfe84ab2f3ca359214849b095409085710bea32d208fc68d2959035e01e81d50d4a00340ad80e308f2189434385c30b7a102c203867d0cee19c425e884d05ae10c42c780d705e20d7c29f81230256408c83c910b220652142a4813d15f5035e31285c308161e2429f8d490c8e12e47ef403d83aa056c00686250d4a0934205870117362e2c33e86770ce2168c12f83470a161434290811f099e00f41af80d707261844624403d849a056c006840b0e0219f431286a503aa2e6c5c586770ce2097c1a3850b0a1a047c2b485210f1200f4188820125ce540a12fc0e308f21a1c12f82f0849b0754352853f049a0b4418682c523c24b8a186c1d50d4a14fc12682c503aa1a9429f824d05a200340ad843123d2097c338942107e2103c9648d1b12be0ef2126c4310d4a0932168c00d0c4a16f4338815b0b860fc425e8bb103aa10c44af878905a2472c18683bc899f095c8eb8770897b189407185c317622dd212fc0e308f2189412f81fd07824ab2218c2550a4a33ec2fa8b2a881b168c12b80d6877b44ac354886110022f3c90a8b8116e617a496383bd0bea293212accdf0bea2c8201ec2c50f12038c23c86250d0e16ec5c5867d0cee19c42d182552a1600f41d38e210c8e12e423741d5801a056c31293970d464eb4202840f0b3e4aac07184790d0e1a940ea835f03322c94a94853f0492094c03b89c727ce04bc2c7824b290a442a0eac625087e1e240ea440588ce05549f543eb8c360e0a1e8d4b515390f36450864687872ae40f88a2e877b29943118a9086ab1894a108e030b790d0e27e868282b7056c1a1434985720d1e091814700c20c221a1c20b11510c5e61080e885173644163425f81c6097ca108065176a0a2c1ad425f8c4a19fc12f431187260f0495f8c4884ab19fc12a430981c6170c2de830788222f2211fc67f047d0bde34380e31792268ca1042b99e56408c0b59094855f229c56285c285430a842fa85ff14050a864e185f3139900f61a9825723ae0c4401e428b8c4a28ac8eb8acf0475097e2d1835b23ae4cec32442558ce207f2126c35f0406052c8119095073e17d43be423f947a16f20fec35703fa0d5210cc2e529f5082e2ff85f3167507f651594f082b71a94006862501c61a8c45b93ad0b3e01942a1853502b62e6c678825302aa1edc36a415b8d4a0034312802d116e4eb429a854303fa01942cf86a30a5a1054940919d23e20f7c0a487b727d64264592862b066e0d1c18390ff22063cac81190511e9e113c0ad41fd916e4eb4032859f0d46171431280e303fa2e6c6788bb504a605540f786d50076163c15189e52a361e3c08987b922f60d243c191970ea107f645b93ad00ca1a8c3128415250214eca1f83df27d605543db8b2506860cdc1078a3c83870e545fa417f8c3611dc3f5415787da159a073c039004a08fa006c00d09da348c2fa8b3881a3134468640c992da12cc0464073886253a201ec25f0c91003601e800d00e60324162822902950326006803d00e61b144178d970616055c064408d89b615dc46881250ac901ce006878700e60c2401e939d058a367c5e786a501c6150c29a926110c602348cd814b01a219344a280e70bfe082c98c83eb096e0f0442840e78386215a068c62b0c7218ec624894501da0e4c465408d80e614d4006878706120b1401e939d0d4a150c3db823d0d1a367c5e780e3011a1ef40a280e70b1e0342073c6890f0e1a8c07184db01ce484c5e6859307be0ae2046c28b02a215dc49f4073801a00f43528073029614fc0468021024a05e423986b71b1a456ca8f8129862e193a046d43927da11ca039c03d001a1e1c35180e300e6164c2c78639085a12cc26d85770bc215943de815080e700343c382c50d46367c5e7803d026e038c0738073128a19346e0862b0c7603b40bf810b0252003432786cd0c9a0b1411e8787007a04dc0fe852108e611c42e9808c83fb141c470417f801a367c3c38bcf007a04dc1e881298726141c10c8c530dd22ebc5be40e78d46)))) (q (q (ReplayFast.packedGroup 6 0xc1e1838142938707c455549bd84ae139411649b7971a04fc53449b582ee305a2c4c00f0b120a6c80f49a7846208bc4e0482184f620824d1caff23524b8a4bfcb93090d259636d83d4806700cc3d0420b989e082a49fd415285924be42a867a92531afc35d89ec923f19f43409528921f2c24163466389961a5c33145d78bae2e1247ac6a111e923e62b88c2291eb0ebc97842c1814e0b02477c12528711d2e95b874b06d123863e491c88487160412148df82ee317a46ec0b12725205e09e88168ebb16ac3ae45b58aee16d2192c5a70649232e51f86ac8bdb487c4774067864e019a0bfc6bb02fd094e93382528adf12cc2f641ab8ade06aa461cdfb14a90a8617082a0916b04046f544e987b613a21c6c63d07190d961b28d968487134c1214897a62221fa430ca110462225a42fc86110bd18461c7861091531b0c9b184db179907be204841126c62ed428e8bc903dd226e8c189aa912b0c8c604837c816f03dc05b48918d7e1aec5f048898d7e1aec5f6487d8c36326a43bc4cb00d121d607583b2828719f40a1951886a30c8c1c283a11a3628a41a8476f811a2afa192c3250edd21a69c2942c8aa32b14088408d84f60232145c55127b90a1e143828a90c74d1c92748618c3e188456c485f95c2188c58b4851823e11bc0bb478b86862afa12fc63704bd0a7e14f878b28b520be60f8c4b08ee30da2f0c82f1a71097e34f93a104be1782426d4d125ad2126360933505d913362668a9909a62a6a266c4cd09962aa2178cbc905e120be69e85f1169120b62108a04903b42ec3bb480f9f0a3fa400748099fb641623f5c6bf0d76302a122ca6f048a1bda037c04300dd1f4e0b0800e8f27162480847859aa21e121a8c35106f91e0e2b88bde835307c40d4477983e229823b9c1f115791dc630f86ca8d4b1a9455e475da9a24ac23a8c9f90d4a29f2217c571298d09fe348842f02c209fa20cc41902c2237a39bd3170c8d1c2e44994848e131c24797844f22211c2622d84411e611b9ea678c0e8dab4f3c2c94657804a00e405489c72511126624c8657223e111c88c46a98ac2159c36c94c08d4b07c461f467b997e1582231cd872121115e33d846308ae117479c469191222254812467b8cf6114c22d8f4a86a321541a8468d8d1a3c0229ac53512c9194e33c83d28a6b14d43294169a1be05a482545cd8b7e45540788fb88b971a442e585cd22011a4686c85c921c5091e1238f070b923c3a346d0d90893112486e467ba23e118479d42478b96091a33cc0df0401182677b8efb0c123bb2336c91f19111956020803f001d07ee07c81fa8ca728cc2958cfe8ca337b498b87f086af53c41ab46118d8615e439a41fd83fa32d22bac6110ada15d45584611951a15bc65545b589b616d41f085648bf7550c51a45f991a6202495b45f599c215c465b45f3a7663c022f4c62726f9176e9b188488baf15c45bb45d581fa020a2dac4db29ea25b22d6c22917bd164630e861b13ad10ce04a93b3273a527a0a2c9b5086627ba0a1c14502862f222c3c6c10f2914be55b94af18710b961728c248a5b040c4de45198d2a1462187c0f10fa50846108830e889b04042264431820210c2278c0f909e114962d388f88a3b00dc426450f813a27aa285c3730cd90c662b983188a0f1aec92144ed80d64902274c49d11850e361c6880e89a3079440e44bd85ca1e4a1fbc2f907ed11e607f89a68053077c014430f80460c3a015c1e50055090e2b68242838b041c0e2444d893e4dd2218c1df03f110369df92da82a315c443a40c9a77e2f1a046c08d0906054406443cd9aa2018c20d412182422c821dec40b17150e8e362882e86ab534c69243498d7e1aec57a4311a8d2343a178cb7528410a86257844c85170e141d1425f885a16320fec56d1a1d073e14582c282b70aec326411f839e5022062cf251e52113c87e403d945608ea006c15b007a0034062840b0c4a40a43238b8b17362284a3c40c582b600f435086c1001a1a1c35280e3018a047c3148a1704722e6c1298bb5007613743418795099e16dc1788123157e07f2129c59f01c62e6c2dd8cf104a6095208fc0c5007a0034312815b0d421a948f08a3d062207f431286a10d821a1c07195490af60d7c08f80770dcd07f601e800d20520a840ad8625114e1a8435285430a6a097c1af8203069207f212fc6250c8e18f4105c58d2731031601e800d0c4a191c31e84e9001a056c12f862506121a94343803d0eea19fc33e85a30c8e475c178812310aa18f45c584111736038c2a1853525222f14105858d018a24a49cc835f26910d0e34385b706850c462bb81ef0b6e047a16bc8a11be61bd2126c6a12571083e2cf93eb07be33c20adc03d001a1894323863d061a038c81482d7044a056c1078355077a0e4c32784e905f226a43bb8521049a2fcc1888654877b1a1c36086a10b6e038c23c8683061a40a41de812f25c50ef6997835a86ab038c1a3c6250c8e18f4218420f807a056c00682d700ca51bc11d81d58c4a191c31e84e882b700f400686250c8e18f418680e320521a843608687284219fca3b815b11ea193a0adc00d007a0b5c3128647041e056c379834682b700f416b800d20522c1c31292810d42396c352853b049a056c27491e082b7038c01e800d205250841a785a10cfe1b0434386a1042e0bdc44182391a06) (q (ReplayFast.packedGroup 6 0x2bd40778399097e4f4c3fa825924fe19bc149829711f10e6686e80e109222edc86b4213a5322c72069c09b00e2437457a88b5056a43742508af50f063c0408690d305a60b3c86a90d101a61fdc3fa926d1b0249fc10990db07ba12346de839908f6145c836854720960ddc8ff4213a1ba03bc06f86ef244a429c109922320120a4c1bb8b0d01711bbe24886ee81a72bd406990dc8f070ad486e84a115ea03bc26287f7097e123424890db0ddf435c1f089ac898b01ec0f68af509890ad687182b521a60434780810f210e2bd486e887f0fee131694c8782856b026c03890dd09422bd407782d50a5a1fcc414899f03d2175a042c08121b2438404290e121b6028408390870212434c03890dd15ea0ad456d90d0856b042408290dd01be0ad403782b1244501be780825900de429a15ac7210ffa0ad2042d0dd09422bd4077808509890ad657a90dd0942034e07784c4810b041c84381051e0201c486e84a115ea03bc3fb87f324da2c0c08490d3020a3c0486e80e11c1e0b4c16a82cf21aa438c868848327c64ec401c83d70cae0ad4804885d0dde17141a04081a1c2021404090db07ce034c7d2810912bd034e87080850102436c1f380d31e0204344afc95f21a5034e04090db01a62bd40778b2321a6043c8438b1f203605ac0d386e311652c8e1f3895f85aa257a58fd0dd09422bd40778e370d8d2c360d0906c8d8f01ec57a8b0d1165020686e84a115ea1ce43fb87f52532360493f808121a60424087810d1f4a421c780848d1ba21b1c4594b0da5ca18ca040caf521ba0b4c16790d521a202047d28b0d21ae2c7446c8f00961b376c3a485470a920674586906c963b09ac456408185f22bd408281071e02421c8d8808101f51ce657a90dd01de12fc2468fa5021225248694085a1ba438425080851f4a0414084810721a61ce4780806b210e43742508af501de1fcc581c997133e2c0c319499780d61fdc3f992990052000c041473995ea252486e4085a1ba43842508af501de038404d8085209601b40f488290e721fcc41384bf0922123486b90db231e151c2c185130797476486f4085a1ba438425080ef01c2037c06d8997210e042c1e58f0121a601ac0428b07933e2c0e42a906c810b00fc57a80ef0e2e09ac04240cb9e0200fc03590d3013643742508af501de037c24680b7097e4f4c14982970fe60964868899f01964c4c836837721a9265e04d90dd21c2128457a80df160600a403580011e020434869899721b602dc582c29305360a5c853922321a1265e0358f010fc64f6423486b3001a265a581caf521ba03bc07087170fe612fc248848d21ae436c8ec87e321be119c780803f1af52bd686e80e108762bd486f8451088a435c6e590d895f7406c57cca4b21b52bd686e80e115ea114c8ec90d695eb437422390d8949706740d0906d024a250a4afc9ad21c523e691490d090b34b94825478391661b26319816b0be9020604086c78c6617d6972901a8baf41b442a904a892f374480d43ed8fe64192090c3ed092e1e0c090829312be08a42fa8a990bad125e00691c720a90fb624b800d20a90d9e1f694d70075063618e83950ad21b1c36486930c5a167498f836711021eac42c88d3099206323c1c8f91835175e3c18bd8892f175c4af8569083a1b0c24b49c5949604e44e24af3a7c20fb2575c6bf0d961ecc5dd8225228e376417c826f14bd2ba64298369044a1eac16187c123991d2e0f6874a95b70b3c45a483d861a313c176824504264b9c584883c853f0e5414f49c181f2485a231cadb10da270222bc46308ad2b8e02088ae87830f0432644ad8346045c04e8071095a0b543a0923f15c3301c0c24a5f8c4e297a3c9c6c11479106620c85898b121e4a56ac0231c892b3e04f8e1a95932b2422784471dc92b2684f84611dc52b1e2a3858e95532be45a1822b17592a6e137913a94b71e7c4008a5a951f18745474a5b865e198452d4a6b8c3a09d453592b695330c0439848638646218c44a4a978c4a0e1c50b869d099e225212ac6a30d0e1b1412a83231cc51cc611588c90e62539a548c7c70f4e1ecc2fc4237847208dc01d46558caa020a1e8c3d115792a2e3128647276212d45db9420950303e404442f385e653ec19b837094df01c405084a524e1299e0eb81d3024a4fb2389ca670e2608ac5ac4a65878630ea376c06500be1bb2530c61f196d2956114828c8d5708bc3554a51a7a2191a526c2291d552816502844108b63b8a18cc3fd063105fe2b6817e948f08945dd4a4590e215746ed4871893a122c52244c1887a13021bac37525e512ae92287d50a2e12ac438825a947f0114041953d01f2422a272c4e5042d28f673482d69447288c78d826921610a7e180829e9447099c1358ef2940b426c2278ee094074b7c0eb49f9a1ca098c799482da00e3b940b0903a8ee72a0c0f88c12886b208421a475184f6051c5da8bd28cf7424c96c45359bda4c5c37a42b98a6a150c101867b057228ca33dc5350a8619ec13d843521fd19ee29a8543040642543a88cff0ee620b41e14327864e46ba284c6a1075221a226ec5790cf5007626e801d08d6142248fc673123d27be86c84ab21c127b692f92d9058d050e20581430b7527aea7891d7237527969a394f106f5275e00682ea93ab4f6444949d38b3a141a4e6c6a32609271e1a791eb0b75) (ReplayFast.packedGroup 6 0x2438e87210ed61ff43a3817121b601bc7d28109042b46c400689d080df069c0374171a1ba127439c40d380fa421c0a7904b03b601ec07d806b0006437407793b921b2127c069810921a6085494c896721a2087c0b880a1013a436c8368131002505c6001807b00fa421c9dc90d901a60424869806b029e412c0ed90dd093e03bc07d82152532259c86881710a16435210ac07b001105c603d807d210e4ee486c80d30212434c86e849f01f601ac23c87170011053e001812d825a4b8a07dc07d0006020633f86751c1e384c57f863280fb000c33f867501c2383c709810b1e0201f486b808115fe412c0b481610b26406c28293890a7d020603e90d701b6038406f8b6721a62c247d2810b1e024374040848d26ca436a065c00301be036c149829b052e429c868821500ca0ca4144408195ea22cc38c927f007e000c33a868101de037c06d8e0f1c26233491280b505260a5c02190a7033a4344836821500ca362c14481a3065210240a7901a80fb036c07080df16ce434c5848fa502163c0400186750d022bd486e80ef1c1e384c248807d20da02046ff88cd03460a4c14d901b214e049c03087d91b160f5c2d5941e8103037c0708b091f4a042c78080db16ce434c001867f0cea383c7098aff2096058480d808105260a6c14b90a721a229344c14081a1ba124457a866f04261c9a03ec0df01c22c247d290dd0922036c5b390d302163c04021866f0e461f248c1859500a3151c0284043800619fc33a868101be383c1498297008501466ed90da8087230c86840099e022bd44598a811f4a04248d8400388fe435c02890df00123c041858fa5020e421c0b890dd0212434c035808115ea03bc06d8e0f1c26032c86c849f01f6438c16a852d07e622bc3f9904b0006010402184791052406c85390d503b2048c1a6906d1aa21f642ac807c81f7437406590d9093e0c2c7d2805121be00247808107210e0424869808115ea038407d8d8500060fb46b190d487db01ac23c83ec81f7437406590d9093e014486f80091e021c843fe9064819711fc86b805121be0024780830b1f4a041c84381710212434c0408af507be37cc2e291b101f61c7c41d80ca88ff014486f80091e020c2c7d28107210e05c486e8af507e2021451f87210ffa21c486d84730fc50c2e23f80db01c2037c185908716ce434c0048f0115ea125c58288cc88ff11fc040449780123c0402890df02d205bc2fa430b80123c0401f805121be020457a90dd1b0a05c438c871d0e4249fc3b587fd0fae41b418590d7092e12342ab449795ea43740778dd1016a12fc80d849d15f10c2e0048f0100a2437c01f8af51b0a1c843fe871924fe437404084910e9221c46e88afa80df292c80d400981022bd486e80ef020a042c7d290870012435c248806f033a069c0d0901b20da292c18590db0a8e12744708dda80df04147d290dd0012435c2488af501de1d2439687fd098d002600488d921b100260828fa50216421c02890df0102437403790d70012123486d83e1295210a42a3906d0342076424b818502260474262d2e32095125e3ad87fd1115002686e849f0216421c0828fa500a2437c0408af5089a1fdc3fa926d1b0249fc6e8901b092e002421184ad8a2a216224bc1051f4a042c8438dd1203603bc05a8497033a06842a38399861641b2037c10b210e04147d28af521ba03bc248804b089a1fdc3fa926d0f9e49fc7748aed133202d482584e72036067482b405181024374077805121b201c424f83991f4a01bc0859087095a435c248804b098a435426087f70fea49b46c0927f0756125c2e58547030d13160859087021a434c04d8af521ba03bc16981dd11e112b6037810b210e043486983991f4a437402890d9010203bc070805908d6131424690db07c210a420a906d0a0a076480d84ad0dde438a262c06f021a434c1cc8fa521ba014486c849f15ea03bc26290a721da4892262c06f08d604340408af5195e05dc2dc864e80df0e647d290dd00a2436404080e101be036c78080d3210e2d9c262806f210e437424f8af501de43b406d80e101be2d9c869803f01de19bc05a8293052e067486882032626182c2c9406fa1a6429c0378d732449131604083991f4a11fe86e848d21b612449b290d681a73e9478090dd093e2bd407781ed098a034c3b487f708fe435c25f87d7091a17668368557a83a436a24bc0ef1ba202d43348afa87332bd40828109020e3c0486980d301f643740408051020a041c843810921a6038438b871f0fc21e648d8887b21aa164c37086f321c6172c31a42b587260edc23c83d31259034e84386c91e0102160828f0121b2042486990dd093e2bd48b987210ffa2522028c08115ea43749dc90d7010a3e9408281091e0246c486991730e3e014441d90db27b21714065c00d0c09021604093b921ae2bd486e80ef09220214869810f021a3c040658d4d21c6034c9ec88b921b5034e04085d9195e1bcc1a940cba10e1fdc3fa929924fe1b1c24b408581024ee486b90dd0922384c70780e105f2032c2348f01236202142c680510946436c87193d90aae39c2065cded07de1764326408595ea437407792f91639020686e90e109422bd404090d9010a3e9406990870216043c78090d3007e0ad486d848d019602dc17d93d2856b042c780803f021e434c15a90dd0942))) (q (ReplayFast.packedGroup 6 0x1c78090d31f4a006424887270fee19bc91288c105260a5c85388f921c5006686982131e01001e7d284910096014400f802100ae0154853901b0b66001c03d90d31f2a489411a87270032146a03dc491009601ec04090d90f9e11a420184ef21bd020600190870e4e1d2403ec19d22bd01ee248804b0006421c20f83d913ee10042e587cb177e1f5487088bb0a2e1312021c4a30942438c5df90e0800700040018f010086412c0af8d4b20350146000915a80931244301404380063c04014c0011c524b8a004c6b71f49001e0008094800701ec0f686c88003036c00186750086421c0008fa5020a3c04004819d000e05ac80d805b0ea1001e0008fa5020a3c0408490d3000e4384021908721ba2bd402490d100520ac412c8c9d15010126035809f15b500a60008fa5020a3c04035810921a6001c8708043210e077c86e84a1000619fc33a868101de037c707821f0512230c1b9906d21aa02741db9220801300040048fa48003001c8708043210e43742508af501de026c04084bf0fea1fcc3fc927f0ed6014421880b50002012401f8029214e3c0424290d305fa02e2028c07d2036010c8438051033a06841cc4081a1ba124404090d680fb437400390e10086421c2508af501de011c0d3807d21ae0204042d0ed0169020602890dd01c2123405b4043800e438400180e101be2c240878fa521a6020480d80850eaa032c14982970086434483681e5043e0a240d181171b29032e042872701be03845848fa502163c0402890dd1cea223c86b80b7a796436a042c0812036037c0708b091f4a042c780800315ea4a644598161025a412a040c10b021e014400390e1111a41b40f291b10006037c0708b091f4a026c0858f01007e043c86990dd000e43842508af50b9a0b4c16790d50a164342028c00700061a0486e854700a2020483685610db21b740428fa50342068c843901b0216043c86980b700c2018c12c90a70596435c14d849115b102de001854700a2020483680851f4a068c80d8127000e25b46da4085800e000c2a3808112da41b4028819d020e421c0cf901b024e2312040c051033a000c09883230325014686e800721c212840018af501de00247d2809b00a2421c085810f1e02434c035803f010204b482580b7299241b40218085016643545eb8722816f00fc035809b0eaa48fc94c87290e8222b417d80b2810b043c869810b1e02000c57a899d008606c443981612035020600390e1000607a40f5830a80a300247d290dd000e4384250800315ea03bc0f681df00a243541a2904b00fa435c0408583103e209c92a876d23a207dc80d863302ce053c86f4081800e438407085170a260f2c86c407d892201be876874880a3001c87081df21ba07b400180ef00a207dc21883b721a604340404051800e438486e8af5112d002686e800721c2128400180ef020a04240838f0121a6421c0358009068a43541db82d308622c1c3b24009820e421c08280ef209618cc240876925320022003c00315ea437403e908707ae001c86b80cb1e0203ec51f80450e2e1c64063927f00a241b4037874903ea02dc7d2406f80de3e9403e908700a241b40cf901b00b6000c0938085028d014600390d715ea01f406580fb1e0228fc38b87c9010a000c86e8131032a250c028406f800e435c57a807d019603ec7808a3f0e2e1f240429087000643740d0806f20da436c09881950a8e376a065c08500fa421c00181051f4a032c0d081a720da406c3928055171d032e00390d721ba04147d28491021a434c042800300fa421c1eb8af50e921c8c39680c70ffa230487180cb068a26740c3904b152641b2065c0030cea21a2042c00721ae000c03e908707ae2bd486e80ef033a0214086810521a63e9424887490e521cb43b587fd1182438c41190d5076e07e2042c08520da067400390d7000601f484383d715ea437478080fb147e01146ff871703ea3e9406380b78212434c1db918321aa151c1a28185023a412a042c19d000e435c001807d210e0f5c33f86750d022bd486e80ef01be383c05b8f0101f601ac51f8dff25323e9408480850176434c46193bb21a2436c24e8966816f067400390d700fa421c57a90dd01de043408290d31f4a12443a480430e561cb43cc87fd1182438c41190d5076e10e2003c00300fa421c1eb8af521ba03bc0698f01021a041402c90d31f4a026c00390df277211ac86c8071093e02dc065814f20360734023804301661c8c15a882921aa0b5441190e2829f11ac9ce40cb80fa421c0698f0100b204147d2800721be02dc23593b9021a000c33f867515ea032c2f38a87279a172a065d0d3210e43541e98a74816f06740d081a720da406c2829442800f034c78081051f4a0434869800300fa421c1eb8af521ba03bc065819d034201bc83690db00861c9424e80b706c20de400080070dd64342065c14f01a63c040828fa5000601f484383d721ba4fe43b687fd019605c41ef83e121b2436c246844c819743740a7807d210e000c1eb93f90ece49fc0698f01020a3e9408690d301de356405a80cb091a0f8486d43d783ba076c185d0d5068a412a0b8c1051f4a000c33a868101b6383c7098049008e429c80d81271105053e03e9087000619fc33a8e0f1c26059c57f904a81a701f484380030cea01ec07d814f2096076c06990df0d62) (q (ReplayFast.packedGroup 6 0x1bc86b8063003e020486c806703c241b40d89442810301ec870806f21ae018c86e805b000600041ef8467096e3c0407180fd01da0b34756906d024a06c473b8205050e00ea033c02b21be437402d843b000645e4040871700ce1754780400580de435c01590df21ba016c21d80030002421c0028467109e43648258515093e076c04087f3111502063ea92450846005c0ac4005a10e01bc86b8063000a02040488fa4800b3c0486e908700f6438403790d700b610ec0ce8093000a3e92049c101000622cc38c871d24fe1dac97e87d70bb100160ce8f0100f6438401590df21ba016c21d8003037241b40ec93f90ed21d9c94c922d1b0a00140c28547230211c203dc01f00f6412c091806f2872435a03dc02b00f6437a048c01f0006510c58689b881133c04042c87f03be040400187f70ff2265c94c876b11660224a7f81fb1f4a0bfc8538a1521a501ee2898003143101be03790871b1a0004037908721ba3c0403d820080df0fc4015805b000201bc825884f08e502060008e1880df01bc0338f0080df4374080805b0876000ca9e871d0e421dac3fe8481033a01bc2634079800201e416990e3155a4352025cf0100064a64048402ba1ba0004042802b00960202037c001092238647d2404b8006012c86b801f0002384c0ce8dff1f4a07240dc81cb00de14fa025d087014e024c025904a8127016c23290d908d63c04080843b003e000c27885170a7e43849c480930b1e151c0ed819d003e48fca6488ef20d9029e02d846521b211ac7808063210e040421d801f00020524a218113024641b44d7904b09e2145c29f90e12712163c2a380a7247e06140d091cb1f49029e780800301271c74048c8b301123e948d88e090fcd021686e805b0876000404290d708d6119410090dd1e0203f486c8003033a07040d88fa520da22cc38b8719018e49fc97e90db14ae012c089904b03c212ac0c294ab21c102160428d8d1e01021600f814b00f7000c0ce81c100f5020600f814a80f737fc7d2406f85be370a02dc05b003e148c86f405b8a7a007e00190dd003e437c02d89ff0002114422f90d71e02018c0484065894222ba02dc01f0006016c032846700de01d60068a3280df454c3598007103a2752032c01f21be000c86c84ad0d6a0034510405ba1ba000c86b921308da463c86d848b141100ae6a58f00803f141486b90dd09ce000c00f843b00ca43641ec805b00ce3c04022802b2a79019e0008d4a80b7141486b800109223e9405f805b1c32421c0ce81b920da019c8ad8f0080cf076408080030dc654f2032c5390a0a435c032848b2986436a032c003001a283200fc50521ae437427380030002007c86c80750fc63c0486d8455008a0146a9e848b07b600aa00fc50521ae140c86e843d003d00aea088718803f000c0008e1313f6150c2488fa500b6386420e9284800f000c2c7948521c1000e86e8003210e0004100801f21b2127c03880070006421c00081c10366071c80d906d00563c0434681610082412c103806700a2019487081c700ca4b8c2848e2308de19b2032d2e3025e142403240678006421c000820703ca078c87090d525c60ea40978065925e163a028c3b51e0203f404e8e0f1c2601441df83c921aa434c16991b10b7d014602f8001057e429c73982bd056e434c12c91f921a100ae35b8006803f001c35b80070006421c00f80bf2035007e780801f21ae115407e816120964b8c42a803720da00ac6f993d91142438486d90e30a92122c6ed855d1a9900ae00190871e020584825801f21ae04b4971802b1c1e384c48f80070146000421680671ce200fe5b1864c8057215483687e31bf2436c25b90e10a92291200fc0070006421c7078e1307be02fc80d816102de412c86f84652772215448f87e321ce4384836856721b6152400684610d5e31fa003c02b2096007c00390d71f4a000c843803f21be05a40b18f012036023c21d846700a2387486a4051a1b21454071804300da03dc04d81e700a243845df90e30b96368c936842680a3436407b809b00a2122486d848d229d014687185cb054100fe00f8003210e4b7c00f8003210e00ac8258e0f0002001c86b92011e02058480d8e1d21aa079c0368fa501ee384c100819d03620f3c836811d007e43842508e6721a20b8c1568a54807f03dc04d80012772436424f8e6721a20b8c4d5826521c6436c170927325f900ae00f802900ca00ac3468003210e4b9480d8fa510aa41b40d192e3005e010c0238001001a014486d803f0b9617949598c9480cb10ec0158003210e4b9480d8fa510aa41b40d1801f25c600bc02180470002003402890db007e172c2f28d2d1c3a24fa028c48d003100ae972901b1f4a215483681a325c6044c00390d700561194233805121bd00ae6f287e321c200ac86d405182de3c0201fc2e9096a388200fc001000e435c0678f0108c2007c0ce8fa50002001c86b80cf1e0200fc8698051214e09640498d7312b5014600f819d1f4a000400390d7019e3c0401f90d301ee019458e871924fe0c3c05990d105264b22025c12314ad007e00190870002080200cc0f70109001e00080070876115404a8f00800f3e942488003210e001c00f8e1d00324b7a00fc003210e010c24880f7003e0674037401f8006385c8434019a1aa0294053837f20da43441b1890a800f) (ReplayFast.packedGroup 6 0x4ac556834d21c635442e7803b04121bfc08c811b10221352023c0a30012436c25280710142000441482cd00f203b486984bb21c62b3c99190d0808700ac00f8001012d00ae00490db002643641ee801f21ae00ac3fa90dd020222e201fd3b31f4900ae002901b009e002486d90dd0f9a36042458ddb0802151c2d581770b1d007e00f843b0012436c00990d907ba129403880052036000c000846b21ba3c0408080410106038c02587170faa10942e58aad21aa07744d289ab21a1007e00990d70012436c86e848b0202436426087f70fea49b46c083ab1bb6172c2a3939e8027002486d80032772435c86e8101002610ec2348f012a7a006639087fd1171004e6f69387096e00149dc853b157e1632004c00520360024843801300923e92009c009210e004c86b800321ba040400c84b109664364870802b087a077c0fb819d1ad2022200cc03f21ba00248438019000a406c00f804321b2463c3f193bb0a8e11a4836847d1e01010e0218f0116a235a401f8009000a16540e885792511010e00190dd093e01c401f8009210e02a4002901b000203b416680431b5e41b2021c09d03b2067c4e0403f8012421c86e81010026435c00190e103be00ac0fb819d1ad23c0422a80848057004c86b801900061da494c953d1e0200ac6a390d880571d9400f80030026435c3b492992a7a3c0487084ab005300a4825401f8026435c21d843d0fc64362004c0a90002437400f90d9096203b4000800301524374004801f21b212c49ec802b2096004c86b8f012a7a4a6486e8f0101fa01ac000803f21aa079c606804316de2694868403f85ea00fa015ce21270e024200fc0030026435c0048f012a7a4a6407e806b003e3e94000802b20964b8c42a802120da027402381e503c6438486a84b304ca0ec42c94047893e02a40009271059a03b425a90e3159e0b54868932321a500ae24f802b0006004c86b80091e0254f438b9245253203f4035800104b643842ca826520da0b3404e81e124e100ae002806520350026004801f800a406c03e801910aa412c2ca90e103d2001480d811500da026c00990d7009e000c00090dd002e03dc0ce802b0942436425887e3142610ec23482cd23ea007a015c43d093e096c28b874d0fbe3812009c019000a406c00180131f4a032c86c90dd002e03dc0d381a3210e41b43dd8f010d1a195438b8855209612ac03d401387c2001480d80030002017c91a819d00563c0402080470876437407e80830e321cf4009841b09ce0504032c115022e175a009c0011ce6285c0098bb700be000491a84b31c460a8a023c05f000248d473983e11c26105453b87c48057017c0009157003300140328fa5008e014c059801921ae119c0154019816a067405983e709620064836808121c20794002901b022e437c0018db90e76031c57040b580ca3e940238053000248d2059c0651f4a011c0298001246a020487090df21b214444f780052036006483681170006067405990d709a2151c17785cb0bca2872023c081008e4382040c081004a3082040d36521ae24cc259800520360064836811700ca3e9486f80030002383c7099235033a36e439d80c70102421c0e3928925d2151c0c281e103c6412c6fa90d48103001480d90df003241b408b81d902da437200cc0651f4a000400c90e1010206748a489428103437486f801921c212cc2ad93cb21ae001480d80030102412c08a8db90e761f5477480b881030064870855b096602a4000812b23fe0eb4a164019a1ba01947d290df0006020405a81b3210e077c08081f70eda1ff400c887e816b01947d28d69008d02060328fa5008e06746b44065800a406c0328049210d0196002901b00ca01f683681a3002d0196032804700f71654870406f80022482032c07d002d0166002901b0093069c00b4047a1be001480d8f010082000c03290dc80570f84a09918e8033111410e90d8802f437407b80052036011c001802b21be006486b845109de1d240248727002e05f200cc02b21be4374002901b008e016486d848d093a117400c4059816a0f7c01590df21ba001480d8047000601bc87084a1115e3c048c7805908ce504a037c0b5043a4374037908700f63c0423387e280df02d410e83df0002020405480031166463c214854700de41b205ac02b000a406c02390dd21b2127c86f8003000222bc0678f00805700ac86e80f7000a406c02380bf21b211a43f190db091a127405a84c30e5902fe86e80052036011c24f80bf21ae124421e8018817f00ac000846b012d00ae86e80052036011c0018f011bfe435c05f88b300561c8424687fd21b6032c86c80f71b65032e23287e2817f43742308f0080df001480d81a3022e1c5c38c80c724fe0614002901b034600040f281e321c243542598b6516c601ba05cd18f21b102de07f8be681670fd4a2c8db8814f123420a805f1f49024e234809481230b9410a4087aa7a4ca44384045808a3612040c9211e0101ee07880031166024c38e90e10ed62972037d0d1061e434a031c0031569016e2338de4805722cc0788e3e803f3c040018087116646c43f38a151f49001603790d70056437402d801f000a13dc8258063093e127486c90db08ce02a402191b10d6a019e0068b3e80c701ec870806f21ae00ac86f800300c6145486c83df096e22646f94063800a))))) (q (q (q (ReplayFast.packedGroup 6 0xf42f3400993c208ac4e54007967e30fc6988ba51532300a002cae516922bdc554951480071c3410d800304d6099c77d40039e4609a485c40018016421c00f801521ae001c00090dd0012436c2468fa50fca384c1ef805f0006004c780843b000a406c02080fd01061c6439e819d0fba41b408b814109ce005a00fc00300263c04000843b000a406c02090dd01fa020c39087fd00124c3486d4015802a437c000843b000a406c0098f010082002486d800309de014486e4015800210ec0098f01000e002486d800308ca437400a90d68003437400490db0002435c0098f010006021a000c00707be45ec25b90e121ba33b48f580131e02002486d80031c1e384c0008855123e41b42b3854908c227f2000c007096e43840098f0121ba03f4871849b0b8a001480d80410012436c0508003209607a400f800121a60b548d884ec803f004c78080fd21c6002486d80a121a24e3c16d871b278100068718007096e43840098f0101fa1714035800b210e002486d80a10002007c15090d4803f03ac1e28e591b520aa415593a3250e27b2009c00700de004c86f90dd0012436c002901b0006435c02783db08a2122c27783ff0fa2204c00685368027001c0008092800f002c84380010402004c7078e13003e215448f850909ba001a00fc00b210e00041034017838a106a009c00b210e00040098201033a1adc00b8fa480330ddca8340139e02004c86c8449000a406c020800921b64364252800321ba03f497c8082802b54f407e80188027412c86e80052036045400490db21b20f74038800b210e02840018001091a122c7d290d700be1f9473987dd033a41b40f0801301fa040c78090d30f760aac15d90df21a2429c28a9179041a3732009c1e1000a406c08a90d90016421c00490db00261d1492a922d14de0614166854921c22c2425d90e305aa0b6c86982ab21a1004e0f080052036436400590870006543428a90df0f763c0434680410106018c38b400b8006000400581df21ba01640808fa5003e435c8e5819d03ee1da400a90dd00b23e9400f90d7000200a48e5805f250a0e3c009800921b6384c1ef80a7082e15ec39a402980b23e94009802900d617ca014c00b21ba040400490db094e077c050866700b23e9400f90d70026002c86e81010012436c25381df000600a400a862f21c60b5416d90d321a21ed40ce8cf6802b004c02c8fa521b200549d9868c802b002486d83dd253249b486e8101000a406c0018aa1002a53ac7804029a1ba040400490db0fee458200fc01300b23e9486e800921b6000c04385f28027002c86e81010012436c25380052036000c21d801f21b2004c86b804f07b6122c04384bf1e021fdc23487cf1316437a009c01f21b210ec02c8fa50016077c002901b0002119423390df1e0200ec009401f887601647d2800b21ba077c00490db000600041ee802921ae007c86f851115421f6c3b5803b27f100a600490db07ba002c86e8101094e000c2458087097e3c043fb801524da2a8200fc43b00b23e9400590dd0202077c001800108d6012c3b4803b03ed005600585170051004e0208d8525361d1a005c00921b6002c24e90dc8017004c870801f002a438c01590d503ba004c86f90e10012436c0508005203600040058f01008203e4023804280170054871802b21aa4384000803f00160114023c9ab05b9002e00990df21c2002486d8005203601b400580712096436486e805b21ae13bc2458046808b438400a90e3097600ac86a81dd0012436c0508001257a1e6402c8fa50146014c022819d017a0a4c07682e90e1e434a022c1dd0012436c05088290eca000c9fc90dc802b005402c8fa4808701ac02140158026438400a801f803e437200ac02b21aa0b840ee801321be002486d80a1000a406c00a8f0100d6010407c8043a3ea361200ac01521ae00ac86a82e121c2016c86c807121ba077400490db0142000c0008101242e00ee0ce91ca802b00ac86a82e103ba004c86f800921b60284002901b000613bc01d8f01002a01b4005904b008a3e94021804709164372023c00921b60f6c002901b009e000c1ff87cb0fa21f24138847b0282151c0ce819f290241b2022c48f1bcd005600490db0142004c86f802b21aa0774170803b1e02001480d801500863e94079848f2a824aea021c43b2765005600990df0056435400a803f8202437200ac00921b602840ee82e100763c041ed8005203613bc027800324e24aec8f7873f0f9e49ec3b283ff091e3e940298d6916a2067414980b71b72434c00a932304fa434201dc06b08b203e48fa80448057004c86f80052036000c86e802b15c63c02015c01321be437400090e100b23e940518aad21c6007c080802b21b2002486d83dd25a649b43fb888a805700040518aad21c6002486d84b7007603b45b282cd05ce4344869852d0ff613a441290d70c620f7c2338e00803f437c21d8451088a435c6f290d880274384009801f0056016401f868c80770024000908116ca4e3a015c003000a406c87080431e02010407c80830e2e4a64015801321b201647d2805f0076412c0ed80468077438401580591f4a017c051801f18e2004c86c800921b612941ee8003000a406c0218f01008203e404187170faa109434b929900e2148405080011c1e3844709804703b20f5c0ee906d21aa) (q (ReplayFast.packedGroup 6 0x10c0d1850f0142026c04f8faf01d629220d1c00f032606dc0759407096a0ecc0d181b8836f0684007819300861a1404d809f036e35dc44381b903821a64a2483752755070604d809f23aa3eac04f809b110e47fc7b98fb1231e258c28b81028373010c443809b013e35dc0c9868503720dd434e897e8373026c021809f1f6606843f88fb1035e3eaa0dbc1a1001e064ca4387f124be068e0d181a10fe2010c04e809b1f163e347c181af8dca26820d0c193001e010ca2e91670d0a028404d8d830a1e476c9799089006a1a0c2c6809b0142027c7d780eb097612dc33281c11319003e0d781a103264a24021809b001e0e3c9e781d70af6005c09e889e835f010c0d08193071e06bc9e781d70ad20274050809f12a225ec0dc8992835f010c04d80a10a1e027c7d783771f7a1b141c780992a962c440db8fb71f320edc49b41a18d8a010c0d081af0a1d07068a582571f4d0686362819300860e3c0d08487035e074c2bd9498835f06ec20e41a1a79e4a22081c93112f20e544884043834217ac02185790839010e0218103034217ac04e80a1013e07040d79531056e50a483a41af8242027404f81c5035e252c1b68912835f027405086bd035e47f20e2c09d013e251c1b6890c835f206c3d9881924d606bc48441c19312010c08181a1142e1a6404e80a1013e50a417690748087068408180bb071e026404e80a1013e010c313942920ea0aac325410383420704313809d0142027c08190750556193a0e0c38f0c4e25740d085eb0f2a027405081c1124e26144b491fd10361ecc93541c1871e189c4ae81a10bd61e5404e80a1013e24dc4bd8089002e1ec41b541b98c3621e20d0c1bf034210720d1d49b23b506862f58d790d861b140d08019052201340759288834317ac8fd80a1013e36dc71592fb12ae38ba0cfd21f0bd506568e3899a832715e4361841c830f0e9c3294185901220b20becc1f189631344178ac282e3333c7fe416f8d4a28ca0b6c59f04bd05ae365916d0f4e0c741998af704562d4a0b4cd9d07a9016e02d8e8104c63e6a02dc26900b5059e2f8839e82c31b3c21987b682bf0084012848311a10566410917a829f2d8c4b9414986aa534c53041438d420e1c1d787ed24c6226c37b412d825a277a0a0c14104ba099c8424141a0fe098483e413184ba09a477e412d8ef22d5a093cd25024717c4695411d80fe2cca08dc6cb1ac204663d39546822b04f45294113a56a0222087c369033e4ada081c6c5083a03a42bc945c82030e3c36c8a6281ff451c5dd86cb05f208943d987ef0585014e30e805281fb08bc4e440fb827a271207cc2310c422eea07bc619167903d60b088d481e7169c5fd40f18bb60482077c6a304a5036e34488a881a700342f040cba20a44e2063c62d180902fe4f380bd854e193a05cc2252a4902de2ce8aca816b140420940b38c4a050c01640af875e0c8c293912d132102b623b861b02f61d7c3d692b703ba1e8c3ce87a5108a46dc9468761226a153c91881ad0cba135c26c827704f202bc056860d095e489a058c2310b36187418e8275256a518c6ee87a30f3a013c3978845251a2104464860f0c26376407a81a3091e0b8425481e324e9029e953889481271a3c47e8dd6811302240068c0315de2fa404289e9010e08bc5fe4089811202440068c0281231a74356408d90da196c673408997962bbc04485ff180502260428bcb17fa17f4577408597d218944f4808927de089404388cb010a2732044c9e917d202244658017024221b432d8c010e222f62044cbff15de17dc5e54087802e048440b408591962f2c3128b9b15de08e448d869d176a229c8d980850d861844046878a810b2f645cd8c0117e2121c23b878f0bee094c5ff408386be0d5a040c231177501f609c8abc80f71a641d7832300f646ec48c835a80f72a7c1d783230f0204bc126407995221b2a037cb8d136e294a035c13f14a50196771806382be3af202fd5130b79016e12e8e8280b30c8c145405384ea0a7a028c59d151d012e3498ec6809347843ba404796a62ee41ca8b5e8013269c0044045869608b2021c18f132101065a88a66807f0ebc191829c805719f42db850c80532e0c6984017802e00fc5ef8a0f0052308c0158b85024219ac54e946715d5005e01f8bdf0052308c1ca801719c900fe0158b85007e337400f804100860e4c54b4043807e337400f804100562e1454b83af19c2010466f8ce50d261ae4090862d10fa4792020c02b170a0c8c362803f19ba18a44b08b25272e4fbc1f18041046e0a9c0998380807f00fc00f800b164208bc00f802b170a048467286b90c4e283c64d861f17761b2c5ef87a7070e0cb41998ce10cc204e454e895d19aa52448a2404180560a045c2403fa31a007a01ec62b0a0d00ee189862707160ea462786a1061a4b9c41e890e8057004c6118029a38e007a00bc017003f00346714017801648ea009cce100260a4c2d68a9d0c3a1aec0908b210602283c6b3879a80272a64590400ba71233840058cdf0c6e311c5208b850782308c1d78b2115322f7a005c01319ba18945bd8c9b12c2002c5c2801596224ab2009c5f11641002e34e8b2119c20a4c0058cdf0b3a2c4c3158a0f19c20a4c8e38c23060208ac54785ad153a052c10180b1027222943c68e09001d002e8d98625275a22dc2cf840f08ca) (ReplayFast.packedGroup 6 0x1fc2908153010a0f0c55c813902e502160ce80f30109054e5d08049215634ba097d2b7026e04e40068ab91a5a07f434e81ef157d02160068d2d110233ec0428ab91a5e18441ca869506221e82079c38f275e005206ec905231a00b203dc3870d8a15f4aa540498c4a038c0b892ad021a054c015918d274e04bc312823f255a0be434390290d421b0451e812100f60374290846f07e203cc02485970312272451880890e620c744ec89db0cc6278a0c4c1530056463434390290d421b04312823f147a4e9c097846f07e201ec29081838242005c044813d031103ce0158153231a1a1c81486a10d82189411f8a3d01c611bc20783f105e200ac0908153274e1a84097807b17621a1c36082170992037429080f328d64d320b8c30d01da192c627852882a71a1c097815304520d941af88f482a7038c1a38007801a001a097c625145640a426740f38056005a06ec65b11122244436892880574ab43508625173600ac933840b077a0b5ca3c40c5801a321a015c62516f600ac5cd917b01ba00340718c870c4a2dec91e89a9018903760a9835f00571a840a986250d5a4da4a9b865123662e6c097857b01ba00ac3ba85c30b4610442828c2916260d9c31e863f255a053c30393891bd250ac0e68393067605d407989c90112214c11589de81e7018c5858bcb16d2304c54c8c8480c706145648461088e018c752402b8af648ac35086870056104480280f2805715ec31285bb0b4600aca17864e825f1a848d986250d5a54dc360812f1b86140428185c324ca229c9b4865123c24b8c08f89ff04fe3152097c1530c4a4da49c486c10d0e0e440979005255a086403d412f8d421b7431286870b76170c33e812f0055054e3508625030605c43bd815283074d8c1054171875220c2097c06101e71b0466240d786460e841c280a68197229c56285c0815b0d7c0004077801a2bda007c00f0159006e007801a8003167c000942080df2f6c51940018d461abc20380e3081e2ed435186870b3e0004079800d275a10140cc8b250b72035c097840b0a7d000621680e30d461a1c2cf800d08ca1acc9d684050332101c2078bb5164a04bc5ba852500ee0d4c17a80ed0002102c3c282370b720fc4112843b0b56171480692c10c6e1e2430081210b264664a7088371bc62cfc917806f04c2032a097c12f27ce092c5194143832e01d2068c387245603440a1416d94824e1c19c816c816328940f88c2e801750ac370800b08764e2419c80b102db1a649d186370a8102c637080b100162ccc117816d106a1e9c089416d8bde05b41fc8cac82db373c2f78d18826314ac67a400b9a2a003400581771a261a6435681211a1a33d400b8a25010e04c4118808902862e5a005cc77030625f400a8d13162618ac68886ad024205b40058a2713ba16444e9827502e1002e356800b0d5a0484098817182e2022200ac62516f600520c1c6991a2506061178afc82e30ebc3128d0916f616320b7c22906c904c68928cf4820f04f452d410392560fdc14c90ae81cf162c4a240cd8b162d9a058c3af2855028600780b0813f4ad49d48f7a8137052c101816f02e1026630e85d0801f00340074011866e4a9a007c099001e0044479400f813608944cd869d01ce00440078195013e028431293ad0eea2e2c8d982030b4626c49009465099e04c44e4877d02723fe2050d435013502763d487428137026c18088d68137039c04d809f0302196c0c189508023003c45f801112f6065449b809d0142026c4b784d3035607c444f401180222684066899b0d0a02241c380d11981039e00788be81a326442a99262819b003c45f92770272227a04cc195126d00464c98011013249ac04440998022266c050809f0f5e21149478615131a0264042891c8133262404e809f0c524fbc11294628023264c1c386b912a2186c4cd800f033e027404d954b0aee22fc4358016801f266c0ca800f0452004202bc69d10c5010e09e80168023015c008800f013a027c044804306d60e543d587c10772235c18088f28087027404f80431201015e00788e91206027404f94630456233a021d3f311c5004600786990022501c02180572892444c122809901da027404f888720e22c24082810906760ce4432405780860044007809d013e015c44380cd126641c435b8ecd01a24184083929704c9034604f809d20e646ec44394070d821a1431f8de920de0edc3278625148253ec467848301ce1d4a066c043001e004402b94070d321b042c6857925d224cc342809d013e1a0c19a907080af1a6412240438d32003c122801100861654a0386990d821a1404d809f28923ea419a8dac8023003c34c809d0142027c008824520e90046007801100871b0434281bd037e486c36f40118d32028404d809f048a3eba007c0a10136027c0218193001e06840d18faf0a1e00448898a48802306dc02181a30136028404f8faf001e00447de94e116c9004605081a30136010c0088fcd034206bc7e540118086026c05081a3001e143c8ea8fbd036e064c8ff8f7903423f2c14981030a2e144c7e28fc923b23f0402b80111282034202bc50f013602846c1838f262e552c23481bb290a1f4c74740118136028404f8faf002203342e285dd1f4e16cc1288fa1254648bc98a87970e2e3edc130917306063a3c7cc80570216394a0dbc193001e))) (q (ReplayFast.packedGroup 6 0x3469891c7002e02140068acd0b560484035861726d2034a042cabb274e080c47389bf0296363c2908085073616bc1c14085845e16c409d89ce80d701ac1fe8cc6810715e406685c680f7189c1c790bf0c9501be2cc859d1a71017e35e853080b324ac08182951f69013637c84bb0ded00ce18680ec801f471c00740298242458a00ac9c900c62c2a007d2ad001e189400a84bd145627349cb93ad081e08ea00ac00f0c4a00544e693970b3e00ca00ad2ad001e14a402486251a91003e314800f0242005c0108089002a16f4a05822507e24ad434e87a52366201c290919f2832286200ac671236614840078021011200541c7806f00b1005600780270cee19f41628629207e005405293af005215f200ac671001e00848d985210b3e165c1628089002e021402683f11716089495a879d00f6005402f407b8d2e21da02fcc2b19fa031c680404d81120c7435f80170242060c3318a18801f0084465862917361a1c34e92b32366003c2cf88b7041e017c06d84fd066e0ce4243804d0d05003e46582c5010a003c59585f718e1003e34e91b3058a022404b867714ee009c0418575013604dc03d8c3d185e306c53d8935001d026e31482c5004e020c959867714ee19fc33e88cb0d3a285c04d9449243a0cec09a80ad171608e417b40ad8b6e0c2204bc2c5010a232c31489c7142e133c157869d23662e6c2de940b267a140401380970106107424380c12266091a04bca170c52133c34e91b325660b1401380970d82512419a8342812f020c46589c7243a04bc04b409ba43a0abc2cf834f099e021404b812f29ba36445c540978406064c21088e50bee293a042c085145d020e545889280f714840378083151a01ec55d4083a56e1e943b0874f1196020c0f8817303521d7c0ba8b6b12da0472041ca31141201ee30d948a80df048400b84cb28ae51ec95b405980b202244b88aab143204e40f88273002a340202cc2c5185500060ea800102a632e2000cca5004218a402c8089177608942e183bd0001016601082c50c522f3c65c8059180604840a9884b0d96522c3e087a70f66228c2fc8395127203fa02ccbcf181e05c456888ed19e500060008059012d000600082c5001a0d7c15c4059862a4ab2000c027058a18a41af86a3001a4e8c9d688b70002083c0168155033203bc04d40298d5252242b3402783aa0162010c0d10042236c013806f0cfe0cac482802880df0e1c50b8593096e12ec84c89e480b314cc589402781a2008450080590c523524072802680b314cc2f2402780420344657862912750086010940b004e00a402c86a3041d01660138021281618a406886c5058a1a1c191805900de2e6c1f18d51153e37d419e802d0a76032c03d406f864609b4314805f0b7a0e1c36282c50d0e08dc0418381031604cc0958125153e25d4056800d00dd02b618a8f1902b60b1a041c629017a16f203dc203028501661918629004202fc2de4029870e285c014832313c900a6314805f2816285c1368254804f18a4010805f28160e1c3628a17080e009c01493bf17520324482832902662c949a34029a9e20ce400040278042502c0138029006710fc34d87e923b2179a014c2c50159009e010940b080e18a402f85bd01a20e1c1628029004e2414194818b017a4612014c0210e0218a402f80e9142e09b4482803300f600a2019c19102ad00a613680d10042016448283230c5216f41c386c5058a1a1c0148683026619ec95640298c5200842de82250e020b140688017176600a41c9940b07e20e1c04180d905f2003401940d9920e073a041c68b044a0a9c326862b0736036202cd40b080e18a402f85bd070e032415392ac804319c401080830d8a1a1c2cf867d0cfe279c14180dd045a4f741c38791120a064402c40dd8b42167c33f802113ce0a0c1c386710cfa1b1450b8687045a0374206835a81bb003406e91b31a5a321c2fb8b3e81bb18a411c85c308222a5c29d40838cfe00849ee83870f2219c4068818b120a0c1c785802c80430e1c33f879101a2020c1d180eb00420372075c2c501a2062404183a30b3e005c074817d01c2081c3438cc10ad20e4c1c3867f0f2216842cb86291792062c8c280bd0b862d1c1f886470c9e18ac17c82ab05a20734290813709f2201442280eb032a30ac61e8c2f0486306a0cad39b1d8d03ae68a8d331a5e02dc65d408381d20344162818902fa03841038687198203ac2cf86710cfe19f41c386c5142e18a4116819506be020c69f9481004246148ad80bd0fce1df44eb9096832b19c48d98197231a14045c582390329065e465857c832b03848ad867123661a1c2cf867d01d608b416282070b4218a48c68a510a02047c0c9cb0b0cda27fc3b9908c82fb0e1c33f87910b3e19c433e8a17058a18a4a8e856703222154482918d010500ce2ba8bb31a5a0bac0be9147077205c43df9131006506262cf80d1070e19fc1a087910c52192418a83ac82e3332c30d8d40818f1a4c063406f929a081403741538c3634c2097d4dd239500a600683d100520fac65c40d98242133427987ff2262003406c8ad0810b30ec67d8085024202248928016810b0224042898f025e005469783950cd62ae45758cb50c3634aa097cba1009234bc1ca8555167503ce2c3802a810b04bc3d2879f0e9e1f040068d2d0d3a232c59d91b31906) (q (ReplayFast.packedGroup 6 0x1d8c0d581fd035900660e7801905560ddc05d8021070e074c1628393031215a40c582f90d7600f205dc0210316006417c818907260b1435d81f1007b451c0f1401983120084006859b0c3209bc00c81f1007a0622030c00b08ee076a00cc189004200342cd8619050a09bc1c381cf0c4e006416580bb031a0214090803d807a193200cc2b10482018400c41cf85020b1496f412b89be04aa0c6c38f26f6189c3254165977617c403b4161810a07c40c48173001a186435d885702ca079c0b084db0aee2c6c117806682cb15fc4ca89d682c3002c10b818882ab079c46381da810b02140de40cd845e073a042c62702e606240b081e70d2a0e3c04281e30bd215ec10d81f301121b0c26d851d031a0e5410981550d46033409b8abf02ca1bb40ba854d0a8a2ba210dc18902e600340b0838f0c4e186404281e30d7608660648088810b06240f380850016275c10bc4d3228a076a0b9c2c500020e3c0b9409790de1b2c04b928d0f4e1d2a006c00d1a4d01be006806e842b00344c04001801a000203ec00d00f905ae006816a808f00340234005801a0012109c00d1a59083e0068aa8841b00343f5420b801a1d72104c00d0dcd081e00689b2840b00344a74201801a333a0ffc00d127107f600688a283f70034a0041f9801a46620fbc00d258107d60068ae683e7003452141f1801a32920f7c00d12b107b6006897683d7003449e41e9801a2fba0f3c00d19fd07960068bc083c7003461f41e1801a2dfa0efc00d195107760068c1e83b7003465c41d9801a2a520eac00d157907460068a68839f00345a641cd801a2e320e5c00d174907260068b5e838f003447f41c5801a332a0e0c00d181d06fe0068d0a837b003469a41bb801a33ca0dcc00d17b906de0068be2835f003449241ab801a29f20d4c00d14e5068e0068ad08343003458c419f801a2e520cec00d165d06660068ae4832f00345574195801a2ca20c9c00d154906462f7805283170034426402b801a00aa0c4c00d1a6106060068049129d05f6711800a82ef136c0054173a75e02ca0b8cabf001505860b0879482df157c005415b92da002a079d44906760ce48e3843b0d3214d400786e101e64b7c30388510a0a018c51685f10bf503ce007843b1b82193c36c8627047a1c3435b92011bbe10cc079812d02b505962da8abe80330b1c00c81cc82c30c4c95441558f5a4adc0ba879d0e2a158204ec09d11a503ce0b0845301e6111c0aa416182c2110487890c305363f0a0b0cfc721e60a6c863415b82b6427c220909c82b7114c223909a82af532c6154155a1820a6c7df41539da2152479b40fb81f622c20a1c11f00a503ce22390ee816703cc059409b954e002a039c09b00e502be04d80ae8277026c1e340038136000a022c09b008904d604d87928267026c179413181361392097c09b147904ae04d8326823b026c4d14119813608b2081c09b137903e604d884881df026c1e640eb8136195a074c09b15fd039604d85ec81bb026c1f740db8136177a06cc09b06e1034e04d9332819b026c41c40cb81364e92063c09b1cd1031604d8d50817f026c34140a78646029a04cc0a114d5009601180250b51004e04d8b891b15002e0058c2f238e02fa005c00b018e02fa005c0c5144a002c35c8621046200a40098099074602241ca8555166500a6273813d005103160658cf5018a3434066822f166503365128087017e14e402980c51a1a17f459940cb972e031451280bf1a1a33d434e8b33045e021c04c857b071e02fc356841d00a604c40b0400b818a02fc0058d1481930e5407f40c7801e3432062c00f017d030630f86b91ac204643b840b18136330204ccab1144a026405880c51a2a02fc060800f027209cc686808916660c8c11783330f4a1e7c3b087c1077622ac1c98b9727ba15d40ba81a8818b02fc007800b80163432060c09913e2026405f800f1862002c68a86b9294230d430c8a79027206048b140bf801a344a015c001005502668e3800d058a026c5598b9d017e34b40608d1b02de34741378d15166a02641158843146646b424940c197f22b045ce8b3504560c145dd40bf973a088c5fc8ac1017e03e468b40bf97f24eb41128d1d0c3a2eea05ed457002d026e369800d0d0a1a1c04d81ff1551026e0ff86850d0e1a2411e82490a7e381a04bc3951aa9021626d926880a7025c02980c51906003c9b4938719023224585835d18e208bc6098695010a022460a81f318090216062800f1902025c641809b190a18649c3835d18262c2c11789ff16aa0e8c3b98a8302720ccc8b1879f28be021204dc09b0d4e0312056cef921060594824409b9906025e062800f074a3202042c6c50ad2014c06286851982370c1c48a5880a71b6c36c86cd018a021404d85ab02ee014c6a18b71012e26d446f8c9916162a645ea89ff04522a2446e81391979014e04b80531822014c04d8b610462316c30b8b5510ce2f0c1148a7f150a458c09c89fe80a7014c04d86ab0c2e2d5442b9163235a04dc196865f1ac20ff41f8809b0d5646b4196831b0b5608f40bb86d90d9a185c0628685002e2c6c55f80ad0ce6163c336848b12fe432a056c09b0d5616ac11e8177157e163c33690cc80a72c2c04d86ab012e2da46428c13150a014c1148bca81371b6c06286cd0db2552a04bd1c7018902169028c8080d7) (ReplayFast.packedGroup 6 0xae350805b0056024c56f85f1174100ae01a8088800300d404486a103120004006802b0126016c10985f1033100ae00286270c9218ac0c48001001a000c0f994b1000601840c44001800a000c00580350092009c6848393005600d4024830d0c4a0884002807b000100ae9bd82c1035e02e40ff40058006002c01a805b05f20014312800f0092009c2758b7b0426062418a8d090b3a0e4c16c81eb035e07b41dc84d30d2e01a43df40058006002c01a86a100b60014015802f238e46cc2908031002e349401b813d11f6022201bc0891392278454c89f4806300c4019c123167900c6018822f0112005c18e80930662277a018c08901262b7a017c02b000a048401a805b042600340c0820f02c900ae3138b7b01c62c42002c005006a1a843138b7b00761b043ca803f00b6009404880530a6a181c564877d0bee2992012c21301060032002c025006a000c00586a100b6043401583a924320e3400682130be2261c03b817b000900ae01a8007004b000c18686a100b61b048e391b30d5e02448da8529023a014c29a86070b1a214407985050029000e01a830d0d42016c360877b005e136c9b18033004a000c17c814f1352251418a811900620d7c8d98091023a014c29a88510a0a005403185fd0bee28da012c00f009218440154003806a00bc35086c100b604ac2bb84db0ef6000c3ca88d102be01cca204003806a00bc01286a10d82016c0958037000634249b1857709b60e342b788d0800700d401784db00b64d8c01985771b82000c2da856527b22144082810b03a61dba001cdc1006a1a8418686c1005e136c02d81190e0e009431580f90aee1dec0ba80e5007a0d7c8d980910866014c29a8003023e272456f88550a0a10645848014807b1abc7ca8004806f00d4350802f004a1dec1d486f31126120c9d880eb066a02ba012c64d006a1a8401793630c8e189431386db24321bdc019857709b61dec186805b0d820be44d48109008a00c419a812f017e214401292e907ca105c072815d140500be01a86a10ef60484017861701c60104106803705f219144a286f7072600f201bc64d005e189402d8041042601bc01a820d01c600cc31386db0db2185c02193d9114200dc27088d10a7e0134082810b14cd010e006812100860fc41078d60808714fc236849900a5010601a802f01c600cc31286a10c4e091436d86d900b61b048e391b30d5e148411e806b06760ce419a80430a7a04bc050808b00822bcc0734043806a1a84357806b066a0ce41c991b30a4200bc31391c701c6189436d861702421dec186805b0d821bcc097864d05f246d46f489a910a203bc0bc896b0086040407a86bb228e0512035c02f0c4e189401a86a1238e038c01982450db61b6430b830d00b61b0437b8d090c8a0474035811913d61b5c27189332112008c108814d10a2245408280f080d71a848e3835b063601ac5d78cf9010e28b2035c23d00d604dc3868ddf008217c45328140826f1aec09091b9026d01ae090806b00821c3459689cf10da2c9a020cddf008104de2318adc80671a843bd8032821b062400681c7012606ba017c035005e012408640a190a254841f8812101122ebc00b818328a2277c51880a1145904360908d9f01ab02245d78bba815f1abc0034043824227241a49147008604e2018c23d0d5e1f9c03b8189041e06940cc402f8c9e191c186805b015e0294018802f0152095c06a85630aca1bcc340824c81ab1b742bc85e901a3003c00040af8d421dec5884035806a189c06886470c9e18f4588404d80b618f409b403f86de053a01cc03900463ae46e340358452016c36086a1061a01241d7832324c64f1c05786db0dba370406a8035009a28a438281190ab200fa026c359061a1a841d7804d01da00e4011810d278e016c36088f5114221446e3841b0d5a04ea06ac6a1075e0c34191805b04ae33ac06a835a826f1ddc22b805281f71a8437a40d181a20e1c2f440f5847a2ebc74c8263201d03c611e80f101f6059c50840f18b121a445bb40e781ca1582049c231256a1e8c3ce8845251a0c7404940838be2019a02dc05b0c6e193202dca4107261a7c9d1863705f20b9c073843b01e2003c3f493870d5a4fa4290833b25be038c62393691cda367c11e86d9026e1aec041824f1b5204348c183af0c860ce497482450bca05d42ca846502aa03ec430805b0efe18240d380f510a608cc53641558242451c09cc12102ae005a041c6d905ce0e4c04141378db24b7c17383930202020e1148da91bd2460c04181d702ea04dc3d68088820301ac69240f185f229041c9810101e207bc0c486bb0c360ea48a381ea820329041d48a4127464da41738101230636a2080c0e7188e40a431b8a4127460b9c17c83930d3e162c4d4823d041e32841228189001a04e40c483f108de530c1af8ba281cf0be49d1805301c640a408080e70b162c440b6800d041e29041c9818903b60fe409ccdcf106a1f1c1dc81e282034e8c9b486270c2e2904814805305f20e4c2bf878702da002c35e81f3031206b400683f903960554118882a817704e403a40ab8462078200cc3af02c2062401086bb03160b141c386270032063416182c901560be405d838700320c8c8c2818d020202c20d6d14703b906361128189004200340ed8151002d02ee090839306464614365914702ea)))) (q (q (ReplayFast.packedGroup 6 0xe540dc407780621e52013c7e3003d00860f88001040e01d400680210346071430f8026804307c4000820700ea0034002802103b2189c0ff861f01fd01d600e81e280e306fc1ca81e880570094038802b000d01c601280b9011201d400081c5001a072c11892b50f462114397831d004a02e4038818903f6166c6ee809915ae027c42085c91b9101d60e5800d046200740f18059800e4ad43ce9131063a0e54a2a88bd02ea067434a87a10afe16040ad403f8eb202742bf858102ea056a012c025003a000400c820703e2003401f81ab03ba079430f831d017645b201fc0250002189c00c820703e2003401f81a303b207fc0d4861f019100fe0f8803f0002003400281c50c3e03345dd403f804a000400c820703e2003400381c103d206e430f885710de46dc03b807f00fa53340c440278d961ecc42b91ad021e3552012c1cb00e61ae4012820503e200340038027032e076442d885710de1cbc8d691b7046201f4196803f19861604a668321063e123c05f819b108100fe11880c0804f076c00681f100e61ae4102885b0e5e007403388dd03c5009600081bd0043008400e81e30d7207c41028b87033a1ae40f8800d000e2fd4011c03302ee2cda010c6b9040a00740e481e103a20acc03a401d8002025c162820f0042009404280830d46007417c80230312081c0f8803f0dfa44e413a81a880470e140118494803b00943518097058a08f4010808300b2035c00e40238742029a00ec025000e0b1403d8021012e083c11e86a3010602840f8800d03120074113802302161934013862b0a96007a011d17d0cf2001c11380231426009c0ad401d800e0b14012807b0042025c107823d0d46020c0508059003a008c3ab802702ee019c03c870d16620cdc06c402780de2b1c85b8ef904d6019a011c007019e456c6a5802302e20a3c0378ac71f4642dc14b90ac803b025c00382c5004a01ec0718021041e08f435180a103e2021406f812902220a3436c808b064a0074013932c814301d40038d5b2722030c1ce8b5102e211bc65787570c9a01bc2e980e9015901661a88187051a0164061839d12ca04a2010c1db058a025c107800d031202e4042808300ce0224a73831d04ea1e8c6ee8021108a123c56b407b812e01ec0064097804a001c1628093a5562732042c2c503ed020e16281ca80fb00cc0bb8b1a804b0b14012405b8456072a012c025000e000431280cb0426001c071802f00b62e2c11281f700ea01f4042405b800e102c02d401f82ee020a003c00701ce0b14090801f0172025c04981b6812f025c09e8074812f000400f80b9040e048400382c5012d007e0a582010242039c29f82491b56007ca6581e6812f039c0b5407982d21c32013c2071029006e1ca86b9012d001e07380070242005c08a8074800f078c00080270172001c0db81bb063a0e5403c801b039901e600081bb072a039c0908aea803722f40ca40078002009c05c820701ce001c313838f024221bc41f80790c4e0fc400083fd001a22dc2e18213148e062410481af016e006a03cc207038a03240dc4007804e02e4003402787e2009c00b8001037a1ae40ea81cb01ce1b441c1800d044a2e2a013c1f10002039c00c8207004e06ec0db80790325009e0008019040e189c0f880e7011202bc050813f072a07fc07f401b804e03440be89050035039e07381da8127024c5dd4021a9ce08ac3994019804200340c4861903f200640f88857100605840ea80170632076a050c0a10375032e35e82070066032a075cf470a923d32073c61b031103968a28188807f06840dc807f1775002e01f8c21006a002a05fc6bd0d961bc402f40a9815200e205cc22900330004010800d0312166c05c8035006e0e24105801906fa00ac3408121007211d441940b983b606f40c48021001a187c03586b9228211dc66181e6808312d402040b3824a5292057c1f12915028609f81a2812707341158194810f021c84f80611dc9021e02980631dc50196031805300c902160f89162810700cc0b7407f845e003203dc04d00cd01ce00081bc80b7016c033406f83ea06f2035c56d03b5014e223805280d3110c029406388c2014a030c44f00a50176225805280b717dc029404d8bfa014a024c45300a5011622080528087116c02940418a8e4a2201fc547090d002e2b0800a807b158c00540398aca002a01bc18f001500d62bc800a806715dc00540318d86002a017c00f016500b600094d880570004042401b800200b2002c3950cd601d2001d1750035000602d8001001e000c0198d2480070004007800500060a0411e400380560004007800300622ce2001c02b0002003c59c803d007200d435080010d5e46cc8e3800f000a000c186805b0d821c3408c934706720cfc19b802f026a040c04884fd09fe014c5028709006e2a8c01f85f7076e2d6a01fc07f175e3bb201ec0390d42000435791b3238e003c002830d00b61b042978b39028204644f5833715aa04d447b8a11012213f401dca0500a500e63508001238e003c0028ddf0c9e370436c8039007614bc0a08b3880771adc21986ad14cd00e635080010d5e000c02d89eb0672008c684918322b500c6000805b0d421abc00291c7001e377c38689eb066e00e409a885080570014140802a805f000435080050c4e003c00186c1071e161c52f813100b9) (q (ReplayFast.packedGroup 6 0x4c28080b12721004e007807d2766028c005801b002a143405c86d90c9e191c12784b91621002e00d800f013a01e4282800b293a015405c800b001e01f400d827b0fc63784059801e8017003c03e939d001e027400d80790a0a00b436d9397004601f4281802102b200ec05b8005005608c405786c5002a0e1c009827b00020c5c0558593003e16040054021801e01f407090e9004100b6007809d00f2140c00a8005005a0cac05880d2805b003c04e80790a0601f400d8505028e01540168159017100b600d814700aa0086007807d0036027403c827b0a0a02e43f180cd1bc2010c010400f80be00e4007803d0175003e02f800f086e00b4011803f213e017402290a32402427201fc0230092014c562909a807b064400380b6801f017c007802c8073017c0168005071215ec219402d80be00141d1802d0e6e1b6421a402d8046021c00283a3000e017c05d8191016d008e00d808a802b001400a83a30115005600d801502ee19cc0008ac700f213ec04c84df014a02e43f194a50079006e1d18004802b19cc03c8099276613fc2c28917014a05dc0008ac709f600540ac805b005a016403640158ce601e404c800f81c20252005d0c51df201a486440058002017c04f8005006605dc033801b0112003c03c80210286141400a857f0142008c0328a190016020a011c85500d5002e34a809f00f20224033817700660e543ac87a105f22204442879f0f562a4408988d3044a05d451180390016293a00ac09f00f2019c0a1850502b605d442a801500ca2864041803f04ce5152010c7e31402007a00dc00500ea0082002c01b008e015c011800500e5011e563804680372b1c00780890036015c023c0470059006e2bd807316560e542aa8b91071e329c67e856d0c36006a023c09f00f202940238057165601340038cf8808f2b14044831d158e003c3dc806123b247ac023804f019201cc595839513f10186030912900c63d0a027c52109a61a5435e809f083e47648f580470a3212e42f18923101900b60169121009e01143819128805b012402780530e06446a005c3e109fa002a010c08b0af6008405380c302b606c40da81b3018200b2032c065011e0612032c08700ca2022037c62d167a18b400385c5024d011e02380708007000c0384011802201c2010c0710042030c0e7932b12a5008603880c3039e4cac6e080710186073c995864f00e201bc04e86cd0152008419b80c7018a02e6237814280431694000800d014e02742f38593085647641f483e70a7a1434010801e8153185c006808b00de02a40e78007013a033c05c822901a202643de8cf0817301bc067861701aa00340e780070116000405380bf01a2026405c917b258903560e782290115033e0e7808b045201c419b86cd039e0034061932b014e027406a809901ba050c27e80ce81ab185c0e7800701a3048406a40cf82661932047c05300c63a92010c021011e010a030c05300c23d32066c641096e03ea065c099002d02f605e814b0242001c1498baf01160a4c11e8d931fea02dc3109162815f01cc4e18a18807b010c01e4035806a02ba02bc581001d011e19b80da8057011c015400380ae000a064c04710e9030e02392968183011c50140bf808e1f0a05dc04714c902e602383fa816f011c29740af883a000a056c0470e2502ae0238c408153011c68340a7808e4f3a052d0050005028602391c4813f1a74001409d8d36000a04cc5390005025e0238c428127011c5804091808e30e2045c0470405021602389f48107011c4f94081808e2d6203fc047177901f6538800280f7148403cd1b3000501de5a5800280eb011c36a4073808e30aa010c047004101c6959800280df011c6ef40279bca009a036c0030a72003a035d3f50071003e001800f1a5201345a04067958a4e740b8405f8122000a02dc80f008a239202cc5811555010e027805900b6010c0758ed480b744742a4907a80b3018c0248152809f013c03180491e79013e7a680432241011e8e38002806f00dc44e402f913a00dc69280011a5205fc659402b870e0e240964025845e205a011d483146900860d88202803b52944234019a81e000a006c7e90005001e0078002800b022455588eb1a01000e002800302e6001a002c01d03c600040de81cb000a188c0ed40058d72072c00281f10d961f1c42d872f00ce016c8b1830111560a940d381d4800b0014003803302ee00340178002801b0294054400583ee079c002800d03b6000403782130df60622006c4d3000201bc07281c4800b000c04980068007003403a8073000a006401280b9000615b405581e100b206e2001c073000a00842c084d30d2a007400c80250172062c03a86b90056000400686cb10de2fd40e18b0f00be1e9c4058397008e085419985190a3e045c00140218032009405c818b000a00340ef819f03d215b4040400380da1b2c3d382312072046c1968163009e0f6c18f8003252900660008019004607c40c5800500e601ac5fa802103d101ae00080190046062c03986b900ea07c443791b7000a01c403c8581118e0622011c38f000200640c5800500ea01cc35c862700d60862002c0010046006403b807500e60754002808880ef001c03b80238396008c05c807500e6003411880590111008e0e58073001a1ae40f88023000d01e603a8001038a) (ReplayFast.packedGroup 4 0x1c5cf4009800a02f400980090002001c694400980261a4c037800b0012001c04f89c900f6006c3748881020e15c458b401b813e272403d813d000e024c1c9839515e2026c2b5885f001d0026003801b0026002c00e83950726002409e801e8013004c00489e101120c041c48323006e0dec54d8a0a803f006c009800b003a0e541c9809f00f6007c19987a5100e413404d8088803f006c009800b003a0e541c9822b15a60c8c01b8b7902fe2eaa00ec06f0d26012c3748301110227843cf813d04ce0cca00dc00b00de1a4c009801b0726001c0568085027a53ba00dc007002602b40058085027a0ccc3d28807013e0204037807b209a026c03f8051012d004e0028013002d005603b84f4802717c400281211392027c03d800116822c541fe861f25425062008c0310069000e1c38002801f51f432c865b26cd002e00b80058036003c04e807900fa001436280070002002c36c8033016a193c3238ac70082181c31c80430172037419594a48017004c003800b001e01f40118015000a143405894611b8e39ec00f80110c9a18e431d855101d9004636d800f00fa006c0028645002217944aa801d004d007e007807d000e0054005850d28c24b8c000801b0046193c32386070c7205642c98bb700ca1c2c03040138036003c04e8079000a))) (q (ReplayFast.packedGroup 3 0x94005c019000228d400580070d7200342658a2d085e2822006c0071436287c07e8151140d002e06580028013006400189c90196001c002813d001e03dc59c4003800e000c004800c8007002c001804d1675002e0018d22800b00140904009800a14f2001c0030026001c04840038026027c00080070012000c6948005002e01ec002806f0242041c440931f07260e540448323005d000e003800300262ada004c0070002000c0048013137628ec51c801102fe282a001c0030002001c0098d288007001400b813f0ae6000c3cf8801065e198400a400380de1a4c44086e9072a00242e2839300060222004c0130012) (q (ReplayFast.packedGroup 1 0xc00c80cb000e001467c800500021ae40058009045e00a430c8cfc800b002c003800502920232000c007000234a400180190196000468080050012) (ReplayFast.packedGroup 0 0xee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39861 : (runProg 6 (evenMask 217) (s39861,get4 s39861 0) p39861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h26 h28 h30 h48 h52 h64 h76 h79 h84 h90 h91 h102 h104 h107 h112 h116 h117 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s39861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,Z7074,(R u1 Z3 1)⟩,⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R Z4843 u76 76),(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1735,(R (R (R Z5568 u48 48) u112 112) u117 117),Z1735,Z1735⟩,⟨(R (R u52 Z2687 52) u56 56),Z6368,(R (R u52 Z2687 52) u56 56),(R (R u52 Z2687 52) u56 56)⟩⟩,⟨⟨Z162,Z3882,Z7404,Z162⟩,⟨Z1049,Z4994,Z1049,Z1049⟩,⟨Z1897,(R (R Z5687 u48 48) u112 112),Z1897,Z1897⟩,⟨(R u121 Z2963 121),Z6717,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4251,(R Z7753 u28 28),(R u7 Z343 7)⟩,⟨Z1193,(R Z5121 u84 84),Z1193,Z1193⟩,⟨Z2173,(R (R (R Z5801 u48 48) u107 107) u112 112),Z2173,Z2173⟩,⟨Z3318,(R Z6808 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z618,Z4644,Z618,Z618⟩,⟨Z1498,(R Z5267 u102 102),Z1498,Z1498⟩,⟨Z2413,Z6076,Z2413,Z2413⟩,⟨Z3517,Z6920,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3754,(R Z7113 u104 104),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R (R Z4874 u76 76) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,(R Z5608 u107 107),Z1773,Z1773⟩,⟨(R u62 Z2790 62),Z6452,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4024 u48 48) u76 76) u112 112),Z7471,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1100 u30 30),Z5016,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1986 7),(R (R Z5713 u102 102) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z6738 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4404,(R Z7809 u104 104),(R u1 Z405 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z5150 u48 48) u84 84) u112 112),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2242,Z5837,Z2242,Z2242⟩,⟨Z3359,Z6836,Z3359,Z3359⟩⟩,⟨⟨Z654,(R (R Z4671 u48 48) u112 112),Z654,Z654⟩,⟨(R u91 Z1580 91),(R (R Z5293 u48 48) u112 112),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2541 121),Z6136,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,Z6953,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3803,Z7201,(R u1 Z37 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4900 u76 76) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u52 Z1821 52),(R (R Z5637 u48 48) u112 112),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2868,(R Z6548 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4096 u48 48) u112 112),Z7539,(R Z296 u102 102)⟩,⟨Z1123,Z5042,Z1123,Z1123⟩,⟨(R Z2053 u56 56),(R Z5741 u102 102),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6759 u104 104),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z462,(R (R Z4486 u48 48) u112 112),Z462,Z462⟩,⟨(R u91 Z1376 91),(R (R (R Z5177 u48 48) u84 84) u112 112),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5871 u117 117),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3417,Z6865,Z3417,Z3417⟩⟩,⟨⟨Z689,(R (R Z4751 u76 76) u84 84),Z689,Z689⟩,⟨Z1637,Z5519,Z1637,Z1637⟩,⟨Z2611,Z6208,Z2611,Z2611⟩,⟨Z3615,Z7010,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,Z7295,(R u65 Z69 65)⟩,⟨(R u52 Z977 52),(R (R Z4930 u48 48) u112 112),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u52 Z1837 52),(R Z5663 u107 107),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u57 Z2947 57),Z6614,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4184 u84 84),(R Z7594 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R Z5067 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R (R (R Z5770 u48 48) u112 112) u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3211,Z6785,Z3211,Z3211⟩⟩,⟨⟨Z548,(R (R Z4564 u48 48) u112 112),Z548,Z548⟩,⟨Z1447,(R Z5247 u102 102),Z1447,Z1447⟩,⟨Z2344,Z6008,Z2344,Z2344⟩,⟨Z3456,Z6892,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z716 7),(R Z4778 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R Z5547 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2660 u116 116),Z6284,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3661,Z7054,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3715,Z7078,(R u1 Z7 1)⟩,⟨Z811,(R (R (R (R Z4852 u48 48) u76 76) u102 102) u112 112),Z811,Z811⟩,⟨Z1746,Z5579,Z1746,Z1746⟩,⟨Z2735,Z6392,Z2735,Z2735⟩⟩,⟨⟨Z166,Z3966,Z7416,Z166⟩,⟨Z1070,Z5001,Z1070,Z1070⟩,⟨(R Z1923 u117 117),(R (R Z5692 u48 48) u112 112),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6722,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4379 u102 102),(R (R Z7760 u28 28) u104 104),(R u71 Z363 71)⟩,⟨(R Z1207 u56 56),(R Z5130 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2185,(R (R Z5812 u107 107) u117 117),Z2185,Z2185⟩,⟨Z3323,Z6812,Z3323,Z3323⟩⟩,⟨⟨Z625,(R (R Z4651 u48 48) u112 112),Z625,Z625⟩,⟨(R u126 Z1536 126),Z5272,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2427,Z6100,Z2427,Z2427⟩,⟨Z3524,Z6926,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,(R Z7153 u104 104),(R u65 Z25 65)⟩,⟨(R u26 Z873 26),(R (R Z4879 u76 76) u117 117),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1791,Z5616,Z1791,Z1791⟩,⟨(R u126 Z2816 126),Z6468,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4035 u76 76) u117 117),Z7501,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1104,(R Z5021 u107 107),Z1104,Z1104⟩,⟨(R u7 Z1993 7),(R (R Z5723 u102 102) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6743 u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4420,(R Z7824 u104 104),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z5155 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2250,(R (R Z5842 u48 48) u112 112),Z2250,Z2250⟩,⟨Z3376,(R (R Z6843 u28 28) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R Z675 u30 30),Z4704,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u91 Z1586 91),Z5298,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2556 u117 117),(R Z6152 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3589,(R Z6972 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3809,Z7212,(R u1 Z41 1)⟩,⟨(R Z938 u27 27),(R (R Z4910 u84 84) u102 102),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1825,Z5645,Z1825,Z1825⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6555 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z4116,Z7549,(R u7 Z306 7)⟩,⟨Z1127,(R Z5047 u117 117),Z1127,Z1127⟩,⟨Z2083,(R (R Z5749 u102 102) u117 117),Z2083,Z2083⟩,⟨(R u62 Z3191 62),Z6765,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4516 u102 102),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u91 Z1384 91),(R (R Z5188 u84 84) u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2310,Z5964,Z2310,Z2310⟩,⟨Z3427,Z6871,Z3427,Z3427⟩⟩,⟨⟨Z695,(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112),Z695,Z695⟩,⟨Z1646,Z5524,Z1646,Z1646⟩,⟨(R u52 Z2619 52),Z6232,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3620,Z7023,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3864,Z7309,Z88⟩,⟨(R u52 Z986 52),Z4935,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1853,Z5667,Z1853,Z1853⟩,⟨(R u121 Z2951 121),Z6644,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4203,(R Z7633 u28 28),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R Z5103 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,(R Z5775 u117 117),Z2145,Z2145⟩,⟨(R Z3233 u64 64),Z6790,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z555,Z4587,Z555,Z555⟩,⟨(R Z1470 u30 30),(R (R Z5251 u48 48) u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2348,Z6028,Z2348,Z2348⟩,⟨Z3471,(R Z6896 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4819 u48 48) u76 76) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),(R (R (R Z5552 u48 48) u107 107) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2664 u116 116),Z6308,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3670,Z7060,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3722,Z7083,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z4862 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,(R Z5587 u102 102),Z1758,Z1758⟩,⟨Z2743,(R Z6411 u28 28),Z2743,Z2743⟩⟩,⟨⟨(R Z190 u84 84),(R Z4000 u76 76),Z7437,(R Z190 u84 84)⟩,⟨(R Z1075 u117 117),(R Z5007 u102 102),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1937,Z5697,Z1937,Z1937⟩,⟨(R u57 Z3021 57),(R Z6726 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4387 u107 107),Z7769,(R Z386 u104 104)⟩,⟨(R u120 Z1217 120),(R Z5137 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2194,(R (R (R Z5819 u48 48) u112 112) u117 117),Z2194,Z2194⟩,⟨Z3333,Z6818,Z3333,Z3333⟩⟩,⟨⟨Z644,(R (R (R Z4658 u48 48) u112 112) u117 117),Z644,Z644⟩,⟨(R Z1547 u90 90),(R (R (R Z5278 u48 48) u107 107) u112 112),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2451 u79 79) u112 112),Z6112,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3534,Z6934,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,Z7176,(R u65 Z29 65)⟩,⟨(R u26 Z882 26),(R (R (R (R Z4885 u48 48) u76 76) u112 112) u117 117),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1813 u107 107),Z5626,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2848 u56 56),Z6492,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z267,Z4072,Z7513,Z267⟩,⟨Z1108,(R (R Z5029 u48 48) u112 112),Z1108,Z1108⟩,⟨(R u71 Z2016 71),(R Z5730 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3120 u128 128),Z6750,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4435 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5164 u84 84) u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2257,(R (R (R Z5848 u48 48) u112 112) u117 117),Z2257,Z2257⟩,⟨Z3384,Z6849,Z3384,Z3384⟩⟩,⟨⟨Z679,(R (R Z4733 u76 76) u84 84),Z679,Z679⟩,⟨(R u91 Z1597 91),Z5305,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2573 52),Z6176,(R u52 Z2573 52),(R u52 Z2573 52)⟩,⟨Z3595,Z6979,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,(R Z7253 u28 28),(R u1 Z45 1)⟩,⟨(R Z943 u27 27),(R Z4915 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1829,(R (R Z5654 u102 102) u107 107),Z1829,Z1829⟩,⟨(R u57 Z2938 57),Z6572,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4140 u84 84),(R Z7568 u28 28),(R u7 Z312 7)⟩,⟨(R u7 Z1135 7),Z5056,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2093 57),(R (R Z5757 u107 107) u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3199 126),Z6771,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4527 u48 48) u102 102) u112 112),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u91 Z1388 91),Z5229,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2320,Z5980,Z2320,Z2320⟩,⟨Z3441,Z6884,Z3441,Z3441⟩⟩,⟨⟨Z701,(R (R Z4766 u76 76) u84 84),Z701,Z701⟩,⟨(R Z1656 u128 128),(R Z5528 u117 117),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2632,Z6248,Z2632,Z2632⟩,⟨Z3637,Z7040,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3874,(R Z7333 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1027,(R Z4975 u117 117),Z1027,Z1027⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R (R Z5673 u48 48) u107 107) u112 112),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z2955 121),Z6672,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4224,(R Z7707 u104 104),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),(R Z5109 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2154,(R Z5785 u117 117),Z2154,Z2154⟩,⟨Z3256,(R Z6796 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z564,(R (R (R Z4596 u48 48) u107 107) u112 112),Z564,Z564⟩,⟨Z1479,Z5257,Z1479,Z1479⟩,⟨(R u62 Z2365 62),Z6040,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3498,Z6903,Z3498,Z3498⟩⟩,⟨⟨Z770,(R Z4830 u76 76),Z770,Z770⟩,⟨Z1712,(R (R Z5559 u48 48) u112 112),Z1712,Z1712⟩,⟨(R u52 Z2670 52),Z6328,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3679,Z7064,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3739,Z7095,(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R (R (R (R Z4869 u48 48) u76 76) u107 107) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1762,(R Z5598 u102 102),Z1762,Z1762⟩,⟨(R u62 Z2777 62),Z6428,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z194,(R (R Z4014 u76 76) u107 107),Z7454,Z194⟩,⟨Z1082,(R Z5012 u107 107),Z1082,Z1082⟩,⟨Z1949,(R Z5704 u117 117),Z1949,Z1949⟩,⟨(R u121 Z3045 121),Z6734,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4394 u48 48) u112 112),Z7799,(R u1 Z395 1)⟩,⟨(R Z1229 u84 84),(R (R Z5146 u84 84) u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2210,(R Z5828 u117 117),Z2210,Z2210⟩,⟨Z3352,(R Z6829 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z650,(R (R Z4666 u48 48) u112 112),Z650,Z650⟩,⟨Z1568,Z5287,Z1568,Z1568⟩,⟨(R u57 Z2509 57),Z6124,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,Z6940,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3795,Z7195,(R u65 Z33 65)⟩,⟨Z909,(R (R Z4890 u76 76) u117 117),Z909,Z909⟩,⟨(R Z1817 u107 107),(R (R Z5632 u48 48) u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 Z2857 120),Z6524,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z271,Z4084,Z7521,Z271⟩,⟨Z1113,(R (R Z5037 u48 48) u112 112),Z1113,Z1113⟩,⟨(R u71 Z2022 71),(R (R (R Z5736 u48 48) u102 102) u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6755,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u26 Z452 26),Z4448,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u91 Z1372 91),(R (R (R Z5172 u48 48) u84 84) u112 112),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2282,(R Z5858 u117 117),Z2282,Z2282⟩,⟨Z3390,(R Z6858 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z683,(R (R (R Z4744 u48 48) u76 76) u112 112),Z683,Z683⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5312,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2605,Z6192,Z2605,Z2605⟩,⟨Z3610,(R (R Z6996 u28 28) u104 104),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3835,Z7275,(R u65 Z65 65)⟩,⟨Z971,Z4925,Z971,Z971⟩,⟨Z1833,(R Z5658 u102 102),Z1833,Z1833⟩,⟨(R u57 Z2943 57),Z6592,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4164 u48 48) u84 84) u112 112),(R Z7590 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R (R Z5062 u84 84) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2102 57),(R Z5764 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3207 126),Z6779,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z515,(R Z4548 u102 102),Z515,Z515⟩,⟨(R u91 Z1392 91),Z5241,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2334,(R Z5992 u28 28),Z2334,Z2334⟩,⟨Z3447,Z6888,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z707 7),(R Z4774 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R (R (R Z5535 u48 48) u102 102) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2656,Z6264,Z2656,Z2656⟩,⟨Z3645,Z7044,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3878,(R Z7358 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,Z4983,Z1041,Z1041⟩,⟨Z1888,Z5681,Z1888,Z1888⟩,⟨(R u121 Z2959 121),Z6713,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4233,(R Z7738 u28 28),(R u7 Z339 7)⟩,⟨Z1182,(R Z5115 u84 84),Z1182,Z1182⟩,⟨(R Z2162 u58 58),(R (R (R Z5796 u48 48) u107 107) u112 112),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3260 u128 128),Z6803,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z606,(R Z4619 u107 107),Z606,Z606⟩,⟨Z1490,(R Z5262 u102 102),Z1490,Z1490⟩,⟨(R u126 Z2384 126),Z6060,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3505,Z6911,Z3505,Z3505⟩⟩,⟨⟨(R Z782 u48 48),(R Z4836 u76 76),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1724,Z5564,Z1724,Z1724⟩,⟨(R u52 Z2680 52),Z6356,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3692,Z7070,Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,Z7075,(R u1 Z4 1)⟩,⟨(R (R (R Z807 u76 76) u79 79) u112 112),(R Z4844 u76 76),(R (R (R Z807 u76 76) u79 79) u112 112),(R (R (R Z807 u76 76) u79 79) u112 112)⟩,⟨Z1738,(R (R Z5570 u48 48) u112 112),Z1738,Z1738⟩,⟨(R (R u52 Z2689 52) u56 56),Z6380,(R (R u52 Z2689 52) u56 56),(R (R u52 Z2689 52) u56 56)⟩⟩,⟨⟨Z163,Z3883,Z7408,Z163⟩,⟨Z1051,(R (R Z4995 u48 48) u112 112),Z1051,Z1051⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z5688 u48 48) u112 112),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u121 Z2964 121),Z6718,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4371,(R Z7755 u28 28),(R u7 Z344 7)⟩,⟨Z1203,(R Z5126 u84 84),Z1203,Z1203⟩,⟨Z2175,(R (R Z5803 u107 107) u117 117),Z2175,Z2175⟩,⟨Z3319,Z6809,Z3319,Z3319⟩⟩,⟨⟨Z620,Z4646,Z620,Z620⟩,⟨Z1499,(R Z5268 u107 107),Z1499,Z1499⟩,⟨(R Z2423 u48 48),Z6080,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3519,Z6923,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3755,(R Z7133 u28 28),(R u65 Z22 65)⟩,⟨Z859,(R (R Z4875 u76 76) u107 107),Z859,Z859⟩,⟨Z1787,(R (R Z5610 u48 48) u112 112),Z1787,Z1787⟩,⟨(R u62 Z2792 62),(R Z6456 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4028 u76 76),(R Z7479 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1101 u30 30),(R Z5017 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1987 7),(R Z5715 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6739,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4408 u117 117),Z7812,(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5151 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2244,(R (R Z5838 u48 48) u112 112),Z2244,Z2244⟩,⟨Z3372,Z6838,Z3372,Z3372⟩⟩,⟨⟨Z657,Z4676,Z657,Z657⟩,⟨Z1581,(R (R (R Z5294 u48 48) u112 112) u117 117),Z1581,Z1581⟩,⟨(R u121 Z2542 121),Z6142,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,Z6956,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3805,Z7203,(R u1 Z38 1)⟩,⟨(R Z915 u90 90),(R Z4904 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1822,(R Z5639 u117 117),Z1822,Z1822⟩,⟨(R Z2877 u117 117),(R (R Z6550 u28 28) u104 104),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R Z297 u102 102),Z4100,(R Z7541 u104 104),(R Z297 u102 102)⟩,⟨Z1124,(R Z5043 u117 117),Z1124,Z1124⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z5742 u102 102),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6760,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z473,Z4490,Z473,Z473⟩,⟨(R u91 Z1378 91),(R Z5181 u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z5883,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3422,Z6866,Z3422,Z3422⟩⟩,⟨⟨Z691,(R (R Z4756 u76 76) u84 84),Z691,Z691⟩,⟨Z1638,(R Z5521 u102 102),Z1638,Z1638⟩,⟨(R Z2612 u116 116),Z6212,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3616,(R Z7011 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,Z7299,(R u65 Z70 65)⟩,⟨(R u52 Z980 52),Z4931,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u52 Z1838 52),Z5664,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6620,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4187 u84 84),(R Z7596 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R (R Z5069 u84 84) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),(R (R Z5772 u48 48) u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3230,Z6786,Z3230,Z3230⟩⟩,⟨⟨Z550,Z4568,Z550,Z550⟩,⟨Z1461,Z5248,Z1461,Z1461⟩,⟨Z2345,(R Z6012 u104 104),Z2345,Z2345⟩,⟨Z3458,Z6893,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z719 7),(R Z4779 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z5549,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2661 u116 116),Z6292,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3663,Z7055,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3716,Z7079,(R u1 Z9 1)⟩,⟨(R u1 Z814 1),(R (R Z4853 u76 76) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1752,(R Z5582 u117 117),Z1752,Z1752⟩,⟨Z2738,Z6400,Z2738,Z2738⟩⟩,⟨⟨Z180,(R Z3976 u76 76),(R Z7418 u104 104),Z180⟩,⟨(R Z1072 u117 117),(R Z5002 u102 102),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1925,Z5693,Z1925,Z1925⟩,⟨Z3018,Z6723,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z365 71),(R Z4380 u102 102),(R Z7763 u28 28),(R u71 Z365 71)⟩,⟨(R Z1208 u56 56),(R (R (R Z5131 u48 48) u84 84) u112 112),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2186,(R Z5816 u107 107),Z2186,Z2186⟩,⟨Z3325,(R Z6813 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z631,(R (R Z4654 u48 48) u112 112),Z631,Z631⟩,⟨(R u126 Z1541 126),(R Z5273 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2441,Z6104,Z2441,Z2441⟩,⟨Z3528,Z6929,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3775,Z7155,(R u65 Z26 65)⟩,⟨(R u26 Z875 26),(R Z4882 u76 76),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1794,(R (R (R Z5618 u48 48) u107 107) u112 112),Z1794,Z1794⟩,⟨Z2825,Z6472,Z2825,Z2825⟩⟩,⟨⟨Z247,(R (R Z4036 u76 76) u117 117),(R Z7502 u28 28),Z247⟩,⟨Z1105,(R (R (R Z5022 u48 48) u107 107) u112 112),Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R (R (R Z5725 u48 48) u102 102) u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3107,Z6744,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z424 65),Z4422,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5158 u48 48) u84 84) u107 107) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2251,(R (R (R Z5843 u48 48) u112 112) u117 117),Z2251,Z2251⟩,⟨Z3378,(R Z6844 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z676 u30 30),Z4708,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1588,(R Z5299 u117 117),Z1588,Z1588⟩,⟨Z2560,Z6155,Z2560,Z2560⟩,⟨Z3591,Z6973,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3818,(R Z7217 u28 28),(R u1 Z42 1)⟩,⟨Z940,(R Z4911 u84 84),Z940,Z940⟩,⟨(R u52 Z1826 52),(R Z5648 u117 117),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6556 u28 28),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4124 u84 84),Z7554,(R u7 Z308 7)⟩,⟨Z1128,Z5049,Z1128,Z1128⟩,⟨(R u57 Z2086 57),(R Z5752 u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6766,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4523 u102 102),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u91 Z1385 91),(R (R Z5189 u84 84) u117 117),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2316,Z5968,Z2316,Z2316⟩,⟨Z3428,(R Z6874 u104 104),Z3428,Z3428⟩⟩,⟨⟨Z696,(R (R Z4762 u76 76) u84 84),Z696,Z696⟩,⟨Z1649,(R (R Z5525 u48 48) u112 112),Z1649,Z1649⟩,⟨(R u52 Z2620 52),Z6236,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3632,Z7024,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,Z7320,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 Z989 52),Z4936,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1859,(R Z5668 u117 117),Z1859,Z1859⟩,⟨(R u121 Z2952 121),Z6652,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4206,(R Z7648 u28 28),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),(R (R Z5106 u84 84) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2147,Z5777,Z2147,Z2147⟩,⟨(R Z3234 u64 64),Z6793,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z557,(R Z4592 u107 107),Z557,Z557⟩,⟨(R Z1471 u30 30),Z5252,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2354 62),Z6030,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3472,Z6897,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z725 7),(R Z4821 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),(R Z5553 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2665,(R Z6310 u28 28),Z2665,Z2665⟩,⟨Z3674,Z7061,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3729,Z7084,(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z4863 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1759 u102 102),(R (R Z5591 u48 48) u112 112),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2744,(R Z6412 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4002 u76 76),(R Z7446 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1076,(R (R Z5008 u102 102) u117 117),Z1076,Z1076⟩,⟨Z1942,(R Z5698 u117 117),Z1942,Z1942⟩,⟨(R u57 Z3029 57),Z6731,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z387,Z4391,Z7772,Z387⟩,⟨(R u120 Z1223 120),(R (R Z5138 u84 84) u102 102),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2196,(R (R Z5821 u48 48) u112 112),Z2196,Z2196⟩,⟨Z3337,(R Z6819 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z646 u79 79),(R (R (R Z4659 u48 48) u112 112) u117 117),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨Z1553,(R (R Z5281 u107 107) u117 117),Z1553,Z1553⟩,⟨(R (R (R Z2452 u79 79) u107 107) u112 112),Z6115,(R (R (R Z2452 u79 79) u107 107) u112 112),(R (R (R Z2452 u79 79) u107 107) u112 112)⟩,⟨Z3545,Z6937,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,Z7189,(R u65 Z30 65)⟩,⟨(R u26 Z884 26),(R (R (R Z4887 u48 48) u76 76) u112 112),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1814,Z5627,Z1814,Z1814⟩,⟨(R Z2849 u56 56),Z6500,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z268,Z4076,Z7515,Z268⟩,⟨Z1109,Z5034,Z1109,Z1109⟩,⟨(R u71 Z2018 71),(R (R (R Z5732 u48 48) u102 102) u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3121 u116 116),Z6751,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4436 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R Z5165 u48 48) u84 84) u112 112),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2258,(R (R (R Z5849 u48 48) u112 112) u117 117),Z2258,Z2258⟩,⟨Z3385,Z6853,Z3385,Z3385⟩⟩,⟨⟨Z680,(R Z4734 u76 76),Z680,Z680⟩,⟨(R Z1603 u79 79),Z5306,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R u52 Z2576 52),Z6180,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3596,Z6981,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,Z7266,(R u65 Z62 65)⟩,⟨(R u91 Z958 91),(R Z4916 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u52 Z1830 52),(R Z5655 u102 102),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u57 Z2940 57),Z6576,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4142 u84 84),(R Z7578 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1137 7),(R Z5059 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),(R Z5759 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3204 126),Z6772,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z493,(R (R (R Z4528 u48 48) u102 102) u112 112),Z493,Z493⟩,⟨(R u91 Z1389 91),Z5233,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2325,Z5984,Z2325,Z2325⟩,⟨Z3443,Z6885,Z3443,Z3443⟩⟩,⟨⟨Z702,(R (R Z4767 u76 76) u84 84),Z702,Z702⟩,⟨(R Z1657 u128 128),Z5530,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2651,Z6252,Z2651,Z2651⟩,⟨Z3641,Z7041,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,Z7334,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1030,Z4977,Z1030,Z1030⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5674 u107 107),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u121 Z2956 121),(R Z6680 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4227 u48 48) u112 112),(R Z7713 u104 104),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R Z5110 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2157 u58 58),Z5788,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3257,Z6797,Z3257,Z3257⟩⟩,⟨⟨(R Z572 u28 28),(R Z4600 u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1484,(R Z5258 u102 102),Z1484,Z1484⟩,⟨(R u62 Z2367 62),Z6048,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3500,Z6905,Z3500,Z3500⟩⟩,⟨⟨Z772,(R (R (R Z4831 u48 48) u76 76) u112 112),Z772,Z772⟩,⟨Z1713,Z5560,Z1713,Z1713⟩,⟨(R u52 Z2674 52),(R Z6332 u104 104),(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3689,Z7067,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R Z7097 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R (R Z4870 u76 76) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1763 u102 102),(R (R (R Z5601 u48 48) u102 102) u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 Z2780 62),(R Z6432 u104 104),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4016 u76 76) u107 107),Z7461,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,Z5013,Z1088,Z1088⟩,⟨Z1977,(R (R (R Z5710 u48 48) u102 102) u112 112),Z1977,Z1977⟩,⟨(R u121 Z3046 121),Z6735,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4396 u48 48) u112 112),Z7800,(R u1 Z396 1)⟩,⟨Z1235,(R (R Z5147 u84 84) u102 102),Z1235,Z1235⟩,⟨Z2212,Z5831,Z2212,Z2212⟩,⟨Z3353,Z6830,Z3353,Z3353⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4667 u48 48) u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1574 u27 27),(R Z5288 u117 117),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u57 Z2512 57),(R Z6130 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3551,Z6946,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R Z7197 u104 104),(R u65 Z34 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4893 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1818,(R (R Z5633 u48 48) u112 112),Z1818,Z1818⟩,⟨(R u120 Z2858 120),(R Z6538 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z287,(R Z4088 u107 107),(R Z7525 u28 28),Z287⟩,⟨Z1114,(R (R (R Z5038 u48 48) u112 112) u117 117),Z1114,Z1114⟩,⟨(R u71 Z2023 71),(R (R (R Z5737 u48 48) u102 102) u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6756,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z453,Z4452,Z453,Z453⟩,⟨(R u91 Z1373 91),(R (R (R Z5173 u48 48) u84 84) u112 112),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z5859 u117 117),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3412,Z6859,Z3412,Z3412⟩⟩,⟨⟨Z685,(R Z4745 u76 76),Z685,Z685⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5509,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2607 u116 116),(R Z6194 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3611,(R Z6997 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3840,(R Z7278 u104 104),(R u65 Z66 65)⟩,⟨Z973,(R Z4926 u102 102),Z973,Z973⟩,⟨(R u52 Z1834 52),(R (R Z5659 u102 102) u117 117),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u57 Z2944 57),Z6600,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4168 u84 84),(R Z7591 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R Z5063 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),Z5767,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3208 126),Z6780,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4561 u48 48) u112 112),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1393 91),Z5242,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2336,Z5996,Z2336,Z2336⟩,⟨Z3449,Z6889,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4775 u76 76) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R (R Z5538 u102 102) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2657,Z6268,Z2657,Z2657⟩,⟨Z3647,(R Z7048 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,Z3879,(R Z7372 u104 104),Z141⟩,⟨Z1044,(R (R Z4984 u48 48) u112 112),Z1044,Z1044⟩,⟨Z1893,Z5682,Z1893,Z1893⟩,⟨(R u121 Z2960 121),Z6714,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4236,(R Z7744 u28 28),(R u7 Z340 7)⟩,⟨Z1183,(R (R Z5118 u84 84) u107 107),Z1183,Z1183⟩,⟨Z2163,(R (R (R Z5797 u48 48) u107 107) u112 112),Z2163,Z2163⟩,⟨(R Z3261 u128 128),Z6805,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z609,(R (R Z4623 u48 48) u112 112),Z609,Z609⟩,⟨Z1495,(R Z5263 u102 102),Z1495,Z1495⟩,⟨(R u126 Z2393 126),(R Z6062 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3506,(R Z6912 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R Z783 u48 48),(R (R Z4838 u76 76) u102 102),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1726,Z5565,Z1726,Z1726⟩,⟨(R u52 Z2681 52),Z6360,(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3694,Z7071,Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,Z7076,(R u1 Z5 1)⟩,⟨(R (R Z808 u79 79) u112 112),(R Z4847 u76 76),(R (R Z808 u79 79) u112 112),(R (R Z808 u79 79) u112 112)⟩,⟨Z1740,(R (R Z5571 u48 48) u112 112),Z1740,Z1740⟩,⟨(R (R u52 Z2691 52) u56 56),(R Z6384 u104 104),(R (R u52 Z2691 52) u56 56),(R (R u52 Z2691 52) u56 56)⟩⟩,⟨⟨Z164,Z3886,Z7412,Z164⟩,⟨Z1054,Z4996,Z1054,Z1054⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R (R Z5689 u48 48) u112 112) u117 117),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6719,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4372,(R Z7756 u28 28),(R u71 Z361 71)⟩,⟨(R Z1205 u56 56),(R (R Z5127 u84 84) u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2177,(R Z5806 u107 107),Z2177,Z2177⟩,⟨Z3321,Z6810,Z3321,Z3321⟩⟩,⟨⟨Z621,Z4647,Z621,Z621⟩,⟨(R u126 Z1530 126),(R (R Z5270 u48 48) u112 112),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2425 u48 48),(R Z6084 u104 104),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3521,Z6924,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3756,Z7146,(R u65 Z23 65)⟩,⟨Z864,(R (R (R Z4876 u48 48) u76 76) u112 112),Z864,Z864⟩,⟨Z1788,Z5611,Z1788,Z1788⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6460,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4032 u76 76),Z7490,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1102 u30 30),Z5019,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1990 7),(R Z5716 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,Z6741,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),Z4416,Z7814,(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5152 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2245,(R (R (R Z5839 u48 48) u112 112) u117 117),Z2245,Z2245⟩,⟨Z3373,(R Z6841 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z661,Z4688,Z661,Z661⟩,⟨Z1583,(R (R Z5296 u48 48) u112 112),Z1583,Z1583⟩,⟨(R u121 Z2547 121),Z6144,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3569,(R Z6961 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3806,Z7204,(R u1 Z39 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4907 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1823,Z5642,Z1823,Z1823⟩,⟨(R u120 Z2908 120),(R (R Z6552 u28 28) u104 104),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4104,Z7543,(R Z298 u102 102)⟩,⟨Z1125,Z5045,Z1125,Z1125⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5746 u102 102),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6761,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z484,Z4494,Z484,Z484⟩,⟨(R u91 Z1379 91),(R Z5182 u84 84),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2294 u76 76) u112 112),Z5956,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3424,Z6868,Z3424,Z3424⟩⟩,⟨⟨Z692,(R (R Z4758 u76 76) u84 84),Z692,Z692⟩,⟨Z1640,Z5522,Z1640,Z1640⟩,⟨Z2613,(R Z6216 u104 104),Z2613,Z2613⟩,⟨Z3617,Z7016,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,Z7300,(R u65 Z71 65)⟩,⟨Z982,Z4932,Z982,Z982⟩,⟨Z1846,(R (R Z5665 u48 48) u112 112),Z1846,Z1846⟩,⟨(R u121 Z2949 121),Z6632,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4188 u84 84),Z7602,(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z5071 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2131 u107 107),(R (R Z5773 u48 48) u112 112),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3231,(R Z6788 u104 104),Z3231,Z3231⟩⟩,⟨⟨Z551,Z4570,Z551,Z551⟩,⟨Z1464,(R Z5249 u107 107),Z1464,Z1464⟩,⟨Z2346,Z6016,Z2346,Z2346⟩,⟨Z3469,Z6894,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4780 u76 76) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z5550,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2662 u116 116),Z6296,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3665,Z7056,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3718,Z7081,(R u1 Z11 1)⟩,⟨(R u1 Z817 1),(R (R Z4857 u76 76) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1753,(R Z5583 u117 117),Z1753,Z1753⟩,⟨Z2740,Z6404,Z2740,Z2740⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z3978 u76 76) u84 84),Z7420,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1073 u117 117),(R (R (R Z5005 u48 48) u102 102) u112 112),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1928,(R Z5694 u117 117),Z1928,Z1928⟩,⟨(R u57 Z3019 57),Z6724,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4383,(R Z7765 u28 28),(R u71 Z366 71)⟩,⟨Z1210,(R Z5132 u84 84),Z1210,Z1210⟩,⟨Z2187,(R (R Z5817 u48 48) u112 112),Z2187,Z2187⟩,⟨Z3326,Z6815,Z3326,Z3326⟩⟩,⟨⟨Z632,(R (R Z4655 u48 48) u112 112),Z632,Z632⟩,⟨(R u126 Z1542 126),Z5275,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2449 u79 79) u107 107) u112 112),Z6108,(R (R (R Z2449 u79 79) u107 107) u112 112),(R (R (R Z2449 u79 79) u107 107) u112 112)⟩,⟨Z3530,Z6931,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,(R Z7158 u104 104),(R u65 Z27 65)⟩,⟨Z877,(R (R (R Z4883 u48 48) u76 76) u112 112),Z877,Z877⟩,⟨Z1797,(R Z5619 u107 107),Z1797,Z1797⟩,⟨Z2836,(R Z6476 u104 104),Z2836,Z2836⟩⟩,⟨⟨Z262,(R Z4052 u84 84),Z7509,Z262⟩,⟨Z1106,(R (R Z5025 u107 107) u117 117),Z1106,Z1106⟩,⟨(R u7 Z1996 7),(R Z5727 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6745,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4423,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R Z5161 u84 84) u107 107) u117 117),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2252,(R (R Z5845 u48 48) u112 112),Z2252,Z2252⟩,⟨Z3380,(R Z6847 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z677 u30 30),(R Z4716 u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u91 Z1590 91),Z5301,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2564 52),Z6158,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3593,Z6975,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3822,Z7224,(R u1 Z43 1)⟩,⟨(R Z941 u27 27),(R (R Z4912 u84 84) u107 107),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1827,Z5652,Z1827,Z1827⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6558 u28 28),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4136 u84 84),(R Z7558 u104 104),(R u7 Z309 7)⟩,⟨Z1129,(R Z5052 u117 117),Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R (R (R Z5754 u48 48) u107 107) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3197 126),Z6767,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4524 u102 102),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u91 Z1386 91),(R Z5192 u84 84),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2318,Z5972,Z2318,Z2318⟩,⟨Z3430,(R Z6875 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z699,(R (R Z4763 u76 76) u84 84),Z699,Z699⟩,⟨(R Z1654 u128 128),Z5526,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u52 Z2623 52),Z6240,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3633,Z7026,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R Z7322 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z991 u28 28),(R Z4968 u102 102),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5670,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u121 Z2953 121),(R Z6656 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4212 u102 102),(R Z7649 u28 28),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1169 71),(R Z5107 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2149,Z5778,Z2149,Z2149⟩,⟨(R Z3235 u64 64),Z6794,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z559,(R (R (R Z4594 u48 48) u107 107) u112 112),Z559,Z559⟩,⟨(R Z1472 u30 30),Z5253,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2356 62),Z6032,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3475,Z6898,Z3475,Z3475⟩⟩,⟨⟨Z758,(R (R Z4822 u76 76) u117 117),Z758,Z758⟩,⟨(R u65 Z1703 65),(R (R Z5555 u107 107) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2668 52),(R Z6312 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3675,Z7062,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,Z7089,(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R Z4864 u76 76) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1760 u102 102),Z5592,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2745,Z6416,Z2745,Z2745⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4008 u76 76) u102 102),(R Z7449 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1077,(R Z5010 u102 102),Z1077,Z1077⟩,⟨Z1945,Z5700,Z1945,Z1945⟩,⟨(R u57 Z3030 57),Z6732,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4392,(R Z7777 u104 104),(R u1 Z389 1)⟩,⟨(R u120 Z1224 120),(R (R (R (R Z5141 u48 48) u84 84) u102 102) u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2198,(R (R Z5822 u48 48) u112 112),Z2198,Z2198⟩,⟨Z3341,Z6820,Z3341,Z3341⟩⟩,⟨⟨(R Z647 u79 79),(R (R (R Z4660 u48 48) u112 112) u117 117),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1557,(R Z5283 u107 107),Z1557,Z1557⟩,⟨(R (R Z2453 u79 79) u107 107),Z6116,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3546,Z6938,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,(R Z7192 u28 28),(R u65 Z31 65)⟩,⟨Z887,(R (R (R Z4888 u48 48) u76 76) u112 112),Z887,Z887⟩,⟨(R Z1815 u107 107),(R Z5628 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2850 u56 56),Z6512,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z269,(R Z4080 u102 102),Z7516,Z269⟩,⟨Z1110,Z5035,Z1110,Z1110⟩,⟨(R u71 Z2019 71),(R (R (R Z5733 u48 48) u102 102) u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6753,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z436,(R (R Z4441 u48 48) u112 112),Z436,Z436⟩,⟨(R u91 Z1368 91),(R Z5170 u84 84),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2262,(R (R Z5852 u48 48) u112 112),Z2262,Z2262⟩,⟨Z3386,Z6856,Z3386,Z3386⟩⟩,⟨⟨Z681,(R Z4738 u76 76),Z681,Z681⟩,⟨Z1606,(R Z5308 u117 117),Z1606,Z1606⟩,⟨(R Z2585 u58 58),Z6184,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3608,(R Z6982 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R Z7267 u104 104),(R u65 Z63 65)⟩,⟨(R u91 Z961 91),(R Z4919 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1831,(R (R (R Z5656 u48 48) u102 102) u112 112),Z1831,Z1831⟩,⟨(R u57 Z2941 57),Z6580,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4162 u48 48) u84 84) u112 112),(R Z7588 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),(R Z5060 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2099 57),(R (R Z5761 u48 48) u112 112),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3205 126),(R Z6774 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z500,(R Z4532 u102 102),Z500,Z500⟩,⟨(R u91 Z1390 91),(R Z5236 u102 102),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2330,Z5988,Z2330,Z2330⟩,⟨Z3445,Z6886,Z3445,Z3445⟩⟩,⟨⟨Z703,(R Z4770 u76 76),Z703,Z703⟩,⟨(R Z1658 u128 128),Z5531,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2652,(R Z6256 u28 28),Z2652,Z2652⟩,⟨Z3642,Z7042,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3876,Z7337,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,Z4979,Z1032,Z1032⟩,⟨Z1871,(R (R Z5676 u107 107) u117 117),Z1871,Z1871⟩,⟨(R u121 Z2957 121),(R Z6688 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4228 u48 48) u112 112),(R Z7734 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R (R Z5111 u84 84) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2159 u58 58),(R (R (R Z5789 u48 48) u107 107) u112 112),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3258 u128 128),Z6799,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z599,(R (R Z4608 u107 107) u117 117),Z599,Z599⟩,⟨Z1485,(R Z5260 u102 102),Z1485,Z1485⟩,⟨(R u62 Z2368 62),Z6052,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3501,Z6906,Z3501,Z3501⟩⟩,⟨⟨Z779,(R Z4832 u76 76),Z779,Z779⟩,⟨Z1714,Z5561,Z1714,Z1714⟩,⟨(R u52 Z2675 52),Z6340,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3690,Z7068,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3752,Z7098,(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R (R Z4871 u76 76) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1764 u102 102),(R (R Z5604 u102 102) u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u62 Z2781 62),Z6440,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4022 u48 48) u76 76) u112 112),(R Z7463 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1097 u30 30),(R (R Z5014 u48 48) u112 112),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1981 7),(R Z5711 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6736,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4399,(R Z7803 u104 104),(R u1 Z398 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5148 u84 84) u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2213,(R Z5833 u117 117),Z2213,Z2213⟩,⟨Z3355,Z6832,Z3355,Z3355⟩⟩,⟨⟨Z652,(R (R Z4668 u48 48) u112 112),Z652,Z652⟩,⟨(R Z1578 u27 27),Z5290,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u57 Z2518 57),(R Z6132 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,Z6948,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3800,Z7198,Z35⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4894 u76 76) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1819,(R (R (R Z5634 u48 48) u112 112) u117 117),Z1819,Z1819⟩,⟨(R u120 Z2859 120),(R Z6542 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z294,Z4092,(R Z7527 u28 28),Z294⟩,⟨Z1118,(R (R Z5040 u48 48) u112 112),Z1118,Z1118⟩,⟨(R Z2024 u104 104),(R Z5738 u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6757,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u26 Z456 26),Z4464,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u91 Z1374 91),(R (R (R (R Z5174 u48 48) u84 84) u112 112) u117 117),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z5864 u117 117),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3413,Z6860,Z3413,Z3413⟩⟩,⟨⟨Z686,(R Z4746 u76 76),Z686,Z686⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5515,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2608 u116 116),(R Z6196 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3613,Z7003,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,Z7293,(R u65 Z67 65)⟩,⟨(R u52 Z974 52),Z4927,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u52 Z1835 52),(R Z5661 u102 102),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u57 Z2945 57),Z6604,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4170 u84 84),(R (R Z7592 u28 28) u104 104),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R (R Z5064 u84 84) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R (R Z5768 u48 48) u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3209 126),(R Z6783 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R Z4562 u48 48) u112 112),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R u91 Z1427 91),(R Z5243 u117 117),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2339,Z5998,Z2339,Z2339⟩,⟨Z3451,Z6890,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z713 7),(R Z4776 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),(R Z5540 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,Z6272,Z2658,Z2658⟩,⟨Z3649,Z7049,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z158,Z3880,Z7398,Z158⟩,⟨Z1046,Z4989,Z1046,Z1046⟩,⟨Z1894,(R Z5683 u117 117),Z1894,Z1894⟩,⟨(R u121 Z2961 121),Z6715,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4240 u117 117),(R (R Z7749 u28 28) u104 104),(R u7 Z341 7)⟩,⟨Z1184,(R Z5119 u84 84),Z1184,Z1184⟩,⟨Z2164,(R (R (R (R Z5798 u48 48) u107 107) u112 112) u117 117),Z2164,Z2164⟩,⟨Z3263,Z6806,Z3263,Z3263⟩⟩,⟨⟨Z612,(R (R Z4624 u48 48) u112 112),Z612,Z612⟩,⟨Z1496,(R (R Z5264 u102 102) u117 117),Z1496,Z1496⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6064 u28 28),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3509,Z6918,Z3509,Z3509⟩⟩,⟨⟨Z798,(R Z4841 u76 76),Z798,Z798⟩,⟨Z1729,(R (R Z5566 u48 48) u112 112),Z1729,Z1729⟩,⟨(R u52 Z2682 52),(R Z6362 u28 28),(R u52 Z2682 52),(R u52 Z2682 52)⟩,⟨Z3696,(R Z7072 u28 28),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R Z7077 u104 104),(R u1 Z6 1)⟩,⟨(R (R (R Z809 u76 76) u79 79) u112 112),(R (R (R Z4850 u76 76) u102 102) u107 107),(R (R (R Z809 u76 76) u79 79) u112 112),(R (R (R Z809 u76 76) u79 79) u112 112)⟩,⟨Z1741,Z5576,Z1741,Z1741⟩,⟨Z2729,Z6386,Z2729,Z2729⟩⟩,⟨⟨Z165,(R Z3931 u102 102),(R Z7413 u28 28),Z165⟩,⟨Z1060,Z4997,Z1060,Z1060⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z5691 u48 48) u112 112),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6720,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4374,(R (R Z7759 u28 28) u104 104),(R u71 Z362 71)⟩,⟨(R Z1206 u56 56),(R Z5128 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2183,(R Z5809 u107 107),Z2183,Z2183⟩,⟨Z3322,Z6811,Z3322,Z3322⟩⟩,⟨⟨Z623,(R (R Z4650 u48 48) u112 112),Z623,Z623⟩,⟨(R u126 Z1535 126),Z5271,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2426 u48 48),Z6092,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3522,Z6925,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3757,(R Z7147 u104 104),(R u65 Z24 65)⟩,⟨(R u26 Z866 26),(R Z4878 u76 76),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1790,Z5615,Z1790,Z1790⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6464,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4033 u76 76) u117 117),(R Z7491 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,Z5020,Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R (R (R (R Z5718 u48 48) u102 102) u107 107) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u52 Z3079 52),Z6742,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u65 Z421 65),Z4419,(R Z7823 u104 104),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5153 u84 84) u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2246,(R (R Z5841 u48 48) u112 112),Z2246,Z2246⟩,⟨Z3375,(R Z6842 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z663,Z4692,Z663,Z663⟩,⟨(R u91 Z1584 91),(R (R Z5297 u48 48) u112 112),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2548 121),Z6148,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,Z6965,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3808,Z7209,(R u1 Z40 1)⟩,⟨Z917,(R Z4909 u84 84),Z917,Z917⟩,⟨(R u52 Z1824 52),(R Z5643 u117 117),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z6554 u28 28),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4108 u117 117),(R Z7547 u104 104),(R u7 Z305 7)⟩,⟨Z1126,Z5046,Z1126,Z1126⟩,⟨(R (R Z2056 u48 48) u56 56),(R (R Z5748 u102 102) u117 117),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u62 Z3182 62),Z6764,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4515 u102 102),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1381 91),(R Z5186 u84 84),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2295,Z5960,Z2295,Z2295⟩,⟨Z3425,(R Z6869 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z693,(R (R (R Z4759 u76 76) u84 84) u107 107),Z693,Z693⟩,⟨Z1643,(R Z5523 u107 107),Z1643,Z1643⟩,⟨(R u52 Z2618 52),Z6224,(R u52 Z2618 52),(R u52 Z2618 52)⟩,⟨Z3619,(R Z7017 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z87,Z3863,Z7301,Z87⟩,⟨(R u52 Z983 52),(R Z4933 u117 117),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1848,Z5666,Z1848,Z1848⟩,⟨(R u121 Z2950 121),(R Z6636 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4200,(R Z7613 u104 104),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R Z5072 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,Z5774,Z2136,Z2136⟩,⟨(R Z3232 u64 64),Z6789,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z553,(R Z4576 u117 117),Z553,Z553⟩,⟨(R Z1469 u30 30),Z5250,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2347,Z6020,Z2347,Z2347⟩,⟨Z3470,Z6895,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z722 7),(R Z4818 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),(R Z5551 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2663 u116 116),Z6304,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3666,Z7059,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,Z7082,(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4861 u48 48) u76 76) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1754,Z5586,Z1754,Z1754⟩,⟨Z2741,(R Z6410 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R Z189 u76 76),(R Z3996 u76 76),Z7427,(R Z189 u76 76)⟩,⟨(R Z1074 u117 117),(R Z5006 u102 102),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1931,Z5696,Z1931,Z1931⟩,⟨(R u57 Z3020 57),Z6725,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4384,(R Z7767 u28 28),(R u71 Z368 71)⟩,⟨(R u120 Z1212 120),(R Z5133 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2188,(R (R Z5818 u48 48) u112 112),Z2188,Z2188⟩,⟨Z3328,Z6817,Z3328,Z3328⟩⟩,⟨⟨Z635,(R (R Z4656 u48 48) u112 112),Z635,Z635⟩,⟨(R u126 Z1546 126),Z5276,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u112 112),Z6111,(R (R (R Z2450 u79 79) u107 107) u112 112),(R (R (R Z2450 u79 79) u107 107) u112 112)⟩,⟨Z3531,Z6932,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,Z7175,(R u65 Z28 65)⟩,⟨(R u26 Z879 26),(R (R (R Z4884 u48 48) u76 76) u112 112),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1803,(R (R Z5625 u48 48) u112 112),Z1803,Z1803⟩,⟨Z2840,Z6484,Z2840,Z2840⟩⟩,⟨⟨Z265,Z4068,(R Z7512 u28 28),Z265⟩,⟨Z1107,(R Z5027 u107 107),Z1107,Z1107⟩,⟨(R u7 Z1997 7),(R (R Z5728 u102 102) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6748,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4428 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5163 u84 84) u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2256,(R (R Z5846 u48 48) u112 112),Z2256,Z2256⟩,⟨Z3382,Z6848,Z3382,Z3382⟩⟩,⟨⟨(R Z678 u30 30),Z4732,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u91 Z1592 91),Z5302,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2572 52),Z6172,(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3594,Z6976,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,Z7227,(R u1 Z44 1)⟩,⟨(R Z942 u27 27),(R (R (R Z4914 u48 48) u84 84) u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u52 Z1828 52),(R Z5653 u102 102),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z6560 u28 28),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4139 u84 84),Z7561,(R u7 Z310 7)⟩,⟨(R u7 Z1132 7),(R Z5053 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2091 57),(R Z5755 u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3198 126),Z6770,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4526 u48 48) u102 102) u112 112),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u91 Z1387 91),(R (R Z5228 u48 48) u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2319,Z5976,Z2319,Z2319⟩,⟨Z3437,Z6878,Z3437,Z3437⟩⟩,⟨⟨Z700,(R (R (R Z4764 u76 76) u84 84) u117 117),Z700,Z700⟩,⟨(R Z1655 u128 128),Z5527,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2625,Z6244,Z2625,Z2625⟩,⟨Z3635,Z7037,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3873,Z7332,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,Z4971,Z1023,Z1023⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5672 u107 107),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2954 121),Z6664,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z334,Z4216,Z7705,Z334⟩,⟨(R u71 Z1171 71),(R (R (R Z5108 u48 48) u84 84) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,(R Z5784 u117 117),Z2151,Z2151⟩,⟨Z3255,Z6795,Z3255,Z3255⟩⟩,⟨⟨Z561,(R (R (R Z4595 u48 48) u107 107) u112 112),Z561,Z561⟩,⟨Z1475,Z5256,Z1475,Z1475⟩,⟨(R u62 Z2358 62),Z6036,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3491,Z6900,Z3491,Z3491⟩⟩,⟨⟨Z761,(R Z4828 u76 76),Z761,Z761⟩,⟨(R u65 Z1704 65),(R Z5557 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2669 52),Z6316,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3677,(R Z7063 u104 104),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3738,(R Z7090 u104 104),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R Z4866 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1761 u102 102),Z5597,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2772,Z6424,Z2772,Z2772⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4012 u76 76),(R Z7450 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨Z1079,(R Z5011 u102 102),Z1079,Z1079⟩,⟨Z1948,(R Z5703 u117 117),Z1948,Z1948⟩,⟨(R u57 Z3032 57),Z6733,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4393 u48 48) u112 112),(R Z7798 u104 104),(R u1 Z392 1)⟩,⟨(R u120 Z1228 120),(R (R Z5142 u84 84) u102 102),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2207,Z5826,Z2207,Z2207⟩,⟨Z3351,Z6822,Z3351,Z3351⟩⟩,⟨⟨(R Z649 u79 79),(R (R Z4665 u48 48) u112 112),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1563,(R (R Z5285 u48 48) u112 112),Z1563,Z1563⟩,⟨Z2507,Z6118,Z2507,Z2507⟩,⟨Z3547,Z6939,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,Z7193,(R u65 Z32 65)⟩,⟨Z897,(R Z4889 u76 76),Z897,Z897⟩,⟨(R Z1816 u107 107),Z5630,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u120 Z2856 120),(R Z6516 u104 104),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z270,Z4082,Z7519,Z270⟩,⟨Z1112,(R (R Z5036 u48 48) u112 112),Z1112,Z1112⟩,⟨(R u71 Z2021 71),(R (R (R (R Z5734 u48 48) u102 102) u112 112) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3124,(R Z6754 u28 28),Z3124,Z3124⟩⟩,⟨⟨Z440,(R (R Z4443 u48 48) u112 112),Z440,Z440⟩,⟨(R u91 Z1369 91),(R Z5171 u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2268 u48 48),Z5855,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3388,Z6857,Z3388,Z3388⟩⟩,⟨⟨Z682,(R (R Z4740 u76 76) u102 102),Z682,Z682⟩,⟨Z1614,(R Z5309 u117 117),Z1614,Z1614⟩,⟨Z2596,Z6188,Z2596,Z2596⟩,⟨Z3609,Z6986,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R Z7273 u104 104),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),(R Z4920 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u52 Z1832 52),(R Z5657 u102 102),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u57 Z2942 57),(R Z6584 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4163 u48 48) u84 84) u112 112),(R Z7589 u28 28),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),(R Z5061 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2100 57),Z5763,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3206 126),Z6776,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4540 u102 102) u117 117),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1391 91),(R (R Z5240 u48 48) u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2332,(R Z5990 u28 28),Z2332,Z2332⟩,⟨Z3446,Z6887,Z3446,Z3446⟩⟩,⟨⟨Z704,(R (R Z4773 u76 76) u102 102),Z704,Z704⟩,⟨Z1659,(R Z5534 u102 102),Z1659,Z1659⟩,⟨Z2655,Z6260,Z2655,Z2655⟩,⟨Z3644,(R Z7043 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3877,(R Z7355 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1038,Z4981,Z1038,Z1038⟩,⟨Z1879,(R (R Z5680 u48 48) u112 112),Z1879,Z1879⟩,⟨(R u121 Z2958 121),Z6708,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4232,(R Z7737 u28 28),(R u7 Z338 7)⟩,⟨Z1177,(R Z5113 u84 84),Z1177,Z1177⟩,⟨(R Z2161 u58 58),(R Z5795 u107 107),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R Z3259 u128 128),Z6800,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z603,(R Z4616 u107 107),Z603,Z603⟩,⟨Z1487,(R (R (R Z5261 u48 48) u102 102) u112 112),Z1487,Z1487⟩,⟨(R u126 Z2380 126),Z6056,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3503,Z6909,Z3503,Z3503⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z4834 u76 76) u117 117),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1723,(R Z5562 u117 117),Z1723,Z1723⟩,⟨(R u52 Z2676 52),Z6348,(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z3691,Z7069,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3753,Z7107,(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,(R Z5606 u102 102),Z1765,Z1765⟩,⟨(R u62 Z2789 62),Z6448,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4023 u48 48) u76 76) u112 112),(R Z7469 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1098 u30 30),Z5015,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1984 7),(R Z5712 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3055 121),Z6737,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4400,(R Z7808 u104 104),(R u1 Z404 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5149 u84 84),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2215,(R Z5834 u117 117),Z2215,Z2215⟩,⟨Z3357,(R Z6834 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z653,(R (R Z4670 u48 48) u112 112),Z653,Z653⟩,⟨(R Z1579 u27 27),(R (R Z5292 u48 48) u112 112),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u121 Z2535 121),Z6134,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3564,(R Z6949 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3801,Z7199,(R u1 Z36 1)⟩,⟨(R Z913 u84 84),(R (R Z4899 u76 76) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1820,(R (R Z5636 u48 48) u112 112),Z1820,Z1820⟩,⟨(R u120 Z2860 120),(R Z6544 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4095 u48 48) u112 112),(R Z7530 u28 28),(R Z295 u102 102)⟩,⟨Z1121,(R (R Z5041 u48 48) u112 112),Z1121,Z1121⟩,⟨(R Z2052 u48 48),(R (R Z5739 u102 102) u117 117),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6758,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u26 Z459 26),Z4484,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u91 Z1375 91),(R (R (R Z5176 u48 48) u84 84) u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z5868,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3415,(R Z6864 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z687,(R (R Z4747 u76 76) u117 117),Z687,Z687⟩,⟨Z1635,Z5516,Z1635,Z1635⟩,⟨(R Z2610 u116 116),Z6200,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3614,Z7009,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,Z7294,(R u65 Z68 65)⟩,⟨Z976,(R Z4928 u107 107),Z976,Z976⟩,⟨Z1836,(R Z5662 u102 102),Z1836,Z1836⟩,⟨(R u57 Z2946 57),(R Z6610 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4172 u84 84),(R Z7593 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5066 u48 48) u84 84) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R (R Z5769 u48 48) u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6784,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z547,(R (R Z4563 u48 48) u112 112),Z547,Z547⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5245,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2342,Z6004,Z2342,Z2342⟩,⟨Z3454,(R Z6891 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4777 u48 48) u76 76) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),(R (R Z5544 u48 48) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,(R Z6276 u104 104),Z2659,Z2659⟩,⟨Z3651,Z7050,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z161,Z3881,Z7400,Z161⟩,⟨Z1047,(R Z4991 u102 102),Z1047,Z1047⟩,⟨Z1895,Z5685,Z1895,Z1895⟩,⟨(R u121 Z2962 121),Z6716,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4248,(R Z7750 u28 28),(R u7 Z342 7)⟩,⟨Z1187,(R (R (R Z5120 u48 48) u84 84) u112 112),Z1187,Z1187⟩,⟨Z2166,(R (R (R Z5800 u48 48) u107 107) u112 112),Z2166,Z2166⟩,⟨Z3317,Z6807,Z3317,Z3317⟩⟩,⟨⟨Z615,(R Z4636 u117 117),Z615,Z615⟩,⟨Z1497,(R Z5266 u102 102),Z1497,Z1497⟩,⟨Z2401,Z6068,Z2401,Z2401⟩,⟨Z3512,Z6919,Z3512,Z3512⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R (R Z4842 u48 48) u76 76) u112 112),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1734,(R (R Z5567 u48 48) u112 112),Z1734,Z1734⟩,⟨(R u52 Z2686 52),(R Z6364 u28 28),(R u52 Z2686 52),(R u52 Z2686 52)⟩,⟨Z3707,Z7073,Z3707,Z3707⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39861 ok39861)
