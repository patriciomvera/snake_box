import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s42043 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260753) (lf 122052099571744) (lf 57349)) (node (lf 15369281699) (lf 8634112140179386712092) (lf 15369281699) (lf 15369281699)) (node (lf 125907840311491) (lf 126457528238156) (lf 125907840311491) (lf 125907840311491)) (node (lf 16711999689) (lf 16443179096) (lf 16711999689) (lf 16711999689))) (node (node (lf 221195) (lf 3506557) (lf 122052099571754) (lf 221195)) (node (lf 1351106279510409228) (lf 8633895980591412068404) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 981897982156300482) (lf 128658296356966) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 202317723713584) (lf 738665108095631368) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1728659) (lf 1080989262411497483) (lf 1071965570347958342) (lf 1728659)) (node (lf 12550856883) (lf 9150503894947532996662) (lf 12550856883) (lf 12550856883)) (node (lf 1728659) (lf 1103473178237517846) (lf 1728659) (lf 1728659)) (node (lf 2105589) (lf 7453160222693544607756) (lf 2105589) (lf 2105589))) (node (node (lf 837756402579759250) (lf 8265096191712208519192) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1126004372998078618) (lf 8412670166292385923136) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1008928926708908190) (lf 134701180911652) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326241) (lf 855766398478565398) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1204359) (lf 3244383) (lf 8781505953182282924068) (lf 1204359)) (node (lf 10847144907794593103878) (lf 8633895976193365557292) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1630279) (lf 8634103163766457532500) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 1130534361105285182) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112710479093893) (lf 981879282806915079) (lf 909823887658270768) (lf 112710479093893)) (node (lf 7449468971) (lf 8043699249423435006004) (lf 7449468971) (lf 7449468971)) (node (lf 129756131049668) (lf 1130488177992351752) (lf 129756131049668) (lf 129756131049668)) (node (lf 13651122103079349665842) (lf 7453232278088559411208) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14295441541) (lf 16643981319) (lf 14295441541) (lf 14295441541)) (node (lf 30239992635415) (lf 125356540198966) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577716375) (lf 137999044313114) (lf 16577716375) (lf 16577716375)) (node (lf 3260675) (lf 101164465340428) (lf 3260675) (lf 3260675))) (node (node (lf 4228128799) (lf 8855473066865280729112) (lf 4228128799) (lf 4228128799)) (node (lf 7084410014100092207262) (lf 128655746220096) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6778806339) (lf 1103490771497566246) (lf 6778806339) (lf 6778806339)) (node (lf 3375405) (lf 84667764391962) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074084997) (lf 3424615) (lf 909828290939273254) (lf 11074084997)) (node (lf 11879637129) (lf 8633995055385167888428) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453701) (lf 123159932829786) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177957) (lf 138002265931850) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187975) (lf 12214255627) (lf 111063023091786) (lf 1187975)) (node (lf 62126769446929) (lf 9150566944242804670516) (lf 62126769446929) (lf 62126769446929)) (node (lf 13893198023) (lf 909801899371872264) (lf 13893198023) (lf 13893198023)) (node (lf 9224480056518695862450) (lf 101164197216264) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10256632915856606773254) (lf 8412526029114077249560) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651826838) (lf 109963645616186) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769369) (lf 137999715434528) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195149) (lf 855760900920426508) (lf 3195149) (lf 3195149))) (node (node (lf 53328528777241) (lf 94568469331996) (lf 53328528777241) (lf 53328528777241)) (node (lf 1153027620231119024) (lf 8412724213885960978504) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13134604253569890156580) (lf 138001460477994) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3359035) (lf 999883785980543002) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1630343) (lf 3359091) (lf 999890383050309670) (lf 1630343)) (node (lf 32438747504683) (lf 9150611975841031946284) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979623499) (lf 9150639026026098540640) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503521126143666798638) (lf 828744803935240200) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 2214731785) (lf 13422362635) (lf 909831583702794302) (lf 2214731785)) (node (lf 132503030833297) (lf 131953475846196) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192777) (lf 1130494775330652172) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130743) (lf 891787498916200456) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 8412580072309605793816) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 8634112156672061128762) (lf 16711622837) (lf 16711622837)) (node (lf 1126021967331868874) (lf 134705073340448) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326231) (lf 909809593067241494) (lf 3326231) (lf 3326231))) (node (node (lf 11208532131) (lf 8633995046589074866204) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 136352864600136) (lf 15235342531) (lf 15235342531)) (node (lf 16577847527) (lf 134701986218032) (lf 16577847527) (lf 16577847527)) (node (lf 3195205) (lf 12348751904) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548869) (lf 3424597) (lf 7453232293481722200100) (lf 548869)) (node (lf 12148121765) (lf 128653330300956) (lf 12148121765) (lf 12148121765)) (node (lf 112713432342661) (lf 9150666036628746534988) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175112393) (lf 134706147819630) (lf 16175112393) (lf 16175112393))) (node (node (lf 24740152582149) (lf 105562176487435) (lf 101166881570864) (lf 24740152582149)) (node (lf 96768634421388) (lf 8486367063997741006900) (lf 96768634421388) (lf 96768634421388)) (node (lf 1053962173398212802) (lf 9150666053121420951658) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 17248952559) (lf 891787497707929608) (lf 17248952559) (lf 17248952559))) (node (node (lf 12013756563) (lf 1053968763756265483) (lf 999910174259609674) (lf 12013756563)) (node (lf 12550824083) (lf 8486457137089800208438) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369477) (lf 1130500273559961622) (lf 48933972369477) (lf 48933972369477)) (node (lf 17249018097) (lf 747674506507845644) (lf 17249018097) (lf 17249018097))) (node (node (lf 981886983952621714) (lf 9150539907251877609496) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738356211743) (lf 119859653066816) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332689952801) (lf 1130525563267301412) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309861) (lf 82469278318614) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3408225) (lf 891802892078989348) (lf 1597587)) (node (lf 11745419427) (lf 9150422824656682041388) (lf 11745419427) (lf 11745419427)) (node (lf 12027736542807803314182) (lf 8634112170965712289876) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1630363545428901930) (lf 134703328460868) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 918820095555379332) (lf 11543085067) (lf 891817192172601406) (lf 918820095555379332)) (node (lf 11879702695) (lf 8855355988668131672116) (lf 11879702695) (lf 11879702695)) (node (lf 129756131000460) (lf 1103473177297993736) (lf 129756131000460) (lf 129756131000460)) (node (lf 2007251) (lf 909801896485928968) (lf 2007251) (lf 2007251))) (node (node (lf 14295670941) (lf 8264843990133075312664) (lf 14295670941) (lf 14295670941)) (node (lf 11437512784544503578662) (lf 9150666024534118629430) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135254830104726) (lf 137999044395034) (lf 135254830104726) (lf 135254830104726)) (node (lf 3416479) (lf 828759097855049740) (lf 3416479) (lf 3416479))) (node (node (lf 6375596059) (lf 9150638986443679940632) (lf 6375596059) (lf 6375596059)) (node (lf 864796144030826654) (lf 8265060189303468556360) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15772459235) (lf 134701315129382) (lf 15772459235) (lf 15772459235)) (node (lf 3178801) (lf 101165405175834) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3441003) (lf 1071957877524906022) (lf 13221601413)) (node (lf 1368201) (lf 8412670155297269645356) (lf 1368201) (lf 1368201)) (node (lf 44535120453641) (lf 126458467762266) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676909) (lf 16442392656) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302663) (lf 1053947873035026439) (lf 12348751952) (lf 1302663)) (node (lf 91882494649641645491191824) (lf 9150593965840568942644) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16040714439) (lf 137997836746760) (lf 16040714439) (lf 16040714439)) (node (lf 958549) (lf 7231979435594699227144) (lf 958549) (lf 958549))) (node (node (lf 12282159251) (lf 7084369463003828371480) (lf 12282159251) (lf 12282159251)) (node (lf 101717107974297) (lf 112162668904506) (lf 101717107974297) (lf 101717107974297)) (node (lf 1794139) (lf 16844668960) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 7453376395475658784780) (lf 3326221) (lf 3326221))) (node (node (lf 87046200935750735069642768) (lf 9150395794262824747036) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1597507) (lf 8634103157169387765832) (lf 1597507) (lf 1597507)) (node (lf 15369543845) (lf 138002265882666) (lf 15369543845) (lf 15369543845)) (node (lf 3211583) (lf 909818389160312864) (lf 3211583) (lf 3211583)))) (node (node (node (lf 9740205138888510980100) (lf 3424633) (lf 12348686378) (lf 9740205138888510980100)) (node (lf 90067113590792198824411146) (lf 126455380754476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291179273090748661770) (lf 136354475212896) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192090799) (lf 675614716265152520) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5436088337) (lf 1053958868151468043) (lf 104459510874174) (lf 5436088337)) (node (lf 8855301943827497320592) (lf 102266795671606) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 101553901350691461298487312) (lf 1130507969470382092) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2039929) (lf 8191264170624869285896) (lf 2039929) (lf 2039929))) (node (node (lf 50031738707987) (lf 105563317338136) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622809) (lf 128655343566906) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 1130494776941264932) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 7453232285785140805654) (lf 3277083) (lf 3277083))) (node (node (lf 15235080355) (lf 8634031075386093895708) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 116561923440716) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 1130534360165761072) (lf 15503777959) (lf 15503777959)) (node (lf 3227975) (lf 104458973855776) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3178841) (lf 792723700276658212) (lf 286739)) (node (lf 15369412773) (lf 7822230229749414133804) (lf 15369412773) (lf 15369412773)) (node (lf 125907840311429) (lf 119860995244116) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876169) (lf 1130512370872401982) (lf 1876169) (lf 1876169))) (node (node (lf 81000833945388945089052676) (lf 1116976279532273688) (lf 7305766433879904206896) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 7822320306140008218676) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535388872717) (lf 137999045009434) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153054011731837104) (lf 6125057697579801018376) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14295441555) (lf 1080992560946429959) (lf 1071978764487606360) (lf 14295441555)) (node (lf 169332575739954) (lf 8412724203990356328502) (lf 169332575739954) (lf 169332575739954)) (node (lf 1531287650886656068) (lf 1130512368188047382) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 17248952513) (lf 891789696731185164) (lf 17248952513) (lf 17248952513))) (node (node (lf 1279039888305635340) (lf 8412724187497681911832) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11732412989545260630046) (lf 8486529200181396406336) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 17181712606) (lf 1103478676869480486) (lf 17181712606) (lf 17181712606)) (node (lf 3260711) (lf 909811792090497050) (lf 3260711) (lf 3260711)))) (node (node (node (lf 872488965) (lf 3375461) (lf 101166210170918) (lf 872488965)) (node (lf 15503581351) (lf 105564659515436) (lf 15503581351) (lf 15503581351)) (node (lf 13893181639) (lf 8855491114249139077204) (lf 13893181639) (lf 13893181639)) (node (lf 1126030764565946594) (lf 1130514570432561222) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 139275) (lf 1008905281637974068) (lf 1071961177267748926) (lf 139275)) (node (lf 16040452263) (lf 8412670159695316156468) (lf 16040452263) (lf 16040452263)) (node (lf 6376005711) (lf 1103478674856214536) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 7305703361494888349704) (lf 2023635) (lf 2023635))) (node (node (lf 954862087519273106) (lf 6641602569237720039448) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 105015777091735) (lf 8043645209526441345082) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332425) (lf 1130511268944838682) (lf 53332287332425) (lf 53332287332425)) (node (lf 3383707) (lf 855785093665898508) (lf 3383707) (lf 3383707))) (node (node (lf 10671579287) (lf 136349643374616) (lf 10671579287) (lf 10671579287)) (node (lf 175926223028272) (lf 112163608428616) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 1103503965637296166) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 855768597501820954) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 3309935) (lf 8781505954281794551846) (lf 1105927)) (node (lf 12416491657) (lf 8412697176895033917484) (lf 12416491657) (lf 12416491657)) (node (lf 48933166948361) (lf 131956025983066) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856929895) (lf 138004682096720) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695903) (lf 12885426187) (lf 7305793463174249873470) (lf 1695903)) (node (lf 132503030849709) (lf 9150611980239078457396) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750412365) (lf 1130534357481406472) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007253) (lf 855758701897170952) (lf 2007253) (lf 2007253))) (node (node (lf 18143619768329) (lf 8412535036313332006936) (lf 18143619768329) (lf 18143619768329)) (node (lf 136902151184567) (lf 8265123232001670463546) (lf 136902151184567) (lf 136902151184567)) (node (lf 50033349713947) (lf 16845832224) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260687) (lf 8781559983183671934988) (lf 3260687) (lf 3260687))) (node (node (lf 87046201075363972785569808) (lf 8043618171436002656284) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 5033746499) (lf 8855473093253559795784) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365607) (lf 130849736343594) (lf 61029808365607) (lf 61029808365607)) (node (lf 3350935) (lf 111055640805408) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10268778629) (lf 3539321) (lf 909831583300042794) (lf 10268778629)) (node (lf 1417261) (lf 9150666019036560490540) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 126459138850916) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080995317913796782) (lf 6051225685288554807304) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11879456905) (lf 14630838362) (lf 1071961172301512766) (lf 11879456905)) (node (lf 3557187619) (lf 7822320307239519846454) (lf 3557187619) (lf 3557187619)) (node (lf 5704933395) (lf 134699570364428) (lf 5704933395) (lf 5704933395)) (node (lf 206716307144792) (lf 1071931485487497224) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 85232590957989897410068490) (lf 8633977029991542095896) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 32439015923739) (lf 9150485886046581620800) (lf 32439015923739) (lf 32439015923739)) (node (lf 1576312652513787934) (lf 134702523777060) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3391773) (lf 891813891356016662) (lf 3391773) (lf 3391773))) (node (node (lf 55528357404677) (lf 8412724189696705167388) (lf 55528357404677) (lf 55528357404677)) (node (lf 55530505183301) (lf 9150593979034708475980) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 134703463465030) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162443) (lf 909835981346619424) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 7231979450987862016036) (lf 1106053)) (node (lf 125906229436549) (lf 9150395803058917769260) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412634141899923931268) (lf 8855446078252865290324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2040009) (lf 104461457096766) (lf 2040009) (lf 2040009))) (node (node (lf 95118293082253) (lf 1116978478555529244) (lf 882802289357127728) (lf 95118293082253)) (node (lf 4228259887) (lf 8633977045384704884788) (lf 4228259887) (lf 4228259887)) (node (lf 1495239061920055308) (lf 138003608412254) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 974899) (lf 738665111585325064) (lf 974899) (lf 974899))) (node (node (lf 10537345157) (lf 15704342539) (lf 10537345157) (lf 10537345157)) (node (lf 12416622757) (lf 8486529194683838267446) (lf 12416622757) (lf 12416622757)) (node (lf 14967005335) (lf 1103503964563554326) (lf 14967005335) (lf 14967005335)) (node (lf 3187075) (lf 7453223273088327909388) (lf 3187075) (lf 3187075))) (node (node (lf 10537353356) (lf 9150593950447406153752) (lf 10537353356) (lf 10537353356)) (node (lf 106115691372719) (lf 8855473088855513284672) (lf 106115691372719) (lf 106115691372719)) (node (lf 2097377) (lf 1103486373450989606) (lf 2097377) (lf 2097377)) (node (lf 3195179) (lf 828753601236353050) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3506533) (lf 7453277330577507614758) (lf 4630618117)) (node (lf 12416508069) (lf 8633977040986658373676) (lf 12416508069) (lf 12416508069)) (node (lf 15503777987) (lf 131955623329876) (lf 15503777987) (lf 15503777987)) (node (lf 16175177963) (lf 138001997561926) (lf 16175177963) (lf 16175177963))) (node (node (lf 385055) (lf 837769590141796359) (lf 909835988728627270) (lf 385055)) (node (lf 35737416622125) (lf 116560312827956) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449731147) (lf 1130507969201946632) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 855785093397463048) (lf 2056371) (lf 2056371))) (node (node (lf 1237015) (lf 9150359763266782461976) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 7527172404258653405242) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972287513) (lf 137999044771866) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260681) (lf 1071957875780075532) (lf 3260681) (lf 3260681))) (node (node (lf 14966579351) (lf 8412490002516081475612) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389105) (lf 9150539933640156676168) (lf 106115691389105) (lf 106115691389105)) (node (lf 8634112179769926238370) (lf 138000520839210) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424565) (lf 909811793030365210) (lf 3424565) (lf 3424565)))) (node (node (node (lf 581639) (lf 3457393) (lf 891803991590617126) (lf 581639)) (node (lf 1515697) (lf 8634085127377715462188) (lf 1515697) (lf 1515697)) (node (lf 13490512009) (lf 125359358771296) (lf 13490512009) (lf 13490512009)) (node (lf 62129856897071) (lf 1130534363252768862) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1140957193) (lf 1008916274136809483) (lf 8781532989073698357310) (lf 1140957193)) (node (lf 11879686289) (lf 126455917625396) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192783) (lf 137998104789004) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147447) (lf 882780299124572168) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893321) (lf 9150422813661565763608) (lf 10268893321) (lf 10268893321)) (node (lf 12953526453) (lf 9150593969139103825978) (lf 12953526453) (lf 12953526453)) (node (lf 122610245066955) (lf 138002265882656) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211543) (lf 7453178242589612261398) (lf 3211543) (lf 3211543))) (node (node (lf 3422855203) (lf 9150449837458353291292) (lf 3422855203) (lf 3422855203)) (node (lf 14161584323) (lf 9150639012831959007304) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219142) (lf 1130507971886301232) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473729) (lf 107764488110112) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13490069641) (lf 3391869) (lf 111056043720746) (lf 13490069641)) (node (lf 26941055082509) (lf 7527091336166825705524) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314784459) (lf 131956697071716) (lf 129207314784459) (lf 129207314784459)) (node (lf 1076488969238724782) (lf 7453178234893030866952) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5570256915) (lf 1117015861950873696) (lf 909834882774548548) (lf 5570256915)) (node (lf 12282405043) (lf 9150485880549023481910) (lf 12282405043) (lf 12282405043)) (node (lf 14295916739) (lf 134700240994326) (lf 14295916739) (lf 14295916739)) (node (lf 2056379) (lf 6124994649384040972300) (lf 2056379) (lf 2056379))) (node (node (lf 120407060603027) (lf 8265060162915189489688) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911276699) (lf 8412634137495366893632) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321423) (lf 1103489671851704356) (lf 15101321423) (lf 15101321423)) (node (lf 3178785) (lf 1071957876451164182) (lf 3178785) (lf 3178785))) (node (node (lf 10773348927598900822020) (lf 8486529180390187106332) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681079912863791333380) (lf 9150611993433217990732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 12348989520) (lf 1892581) (lf 1892581)) (node (lf 3490125) (lf 111056580591648) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 90117) (lf 3342673) (lf 130849266335776) (lf 90117)) (node (lf 99517413499043) (lf 126454307012636) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182403) (lf 8855491109851092566092) (lf 125908377182403) (lf 125908377182403)) (node (lf 2040039) (lf 16845832280) (lf 2040039) (lf 2040039))) (node (node (lf 352267) (lf 3539325) (lf 122052099637290) (lf 352267)) (node (lf 97318390243469) (lf 100067638165556) (lf 97318390243469) (lf 97318390243469)) (node (lf 1053955576194228418) (lf 9150666050922397696102) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 202317723467824) (lf 747672307484590088) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10403111059) (lf 1117018060974129252) (lf 111056580640842) (lf 10403111059)) (node (lf 12282388643) (lf 112162400469046) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 1130494776001740822) (lf 14698569923) (lf 14698569923)) (node (lf 2105581) (lf 8781325796003048243212) (lf 2105581) (lf 2105581))) (node (node (lf 981871590655615122) (lf 8412670144302153367576) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564735) (lf 116561118134336) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 137999715794980) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 891795194960723990) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335431) (lf 3277151) (lf 7453367401470543560740) (lf 1335431)) (node (lf 10847144912192639614982) (lf 100067101294636) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630151028807) (lf 8855464092651374805076) (lf 56630151028807) (lf 56630151028807)) (node (lf 58830516477995) (lf 1130512371275055172) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112711552835717) (lf 1008900880973791243) (lf 8191264192615101841456) (lf 112711552835717)) (node (lf 4228243495) (lf 8265060178308352278580) (lf 4228243495) (lf 4228243495)) (node (lf 112713499443340) (lf 137997836353544) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023669) (lf 747672310303211528) (lf 2023669) (lf 2023669))) (node (node (lf 14295670937) (lf 16644104312) (lf 14295670937) (lf 14295670937)) (node (lf 34638307581975) (lf 126456051843126) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577519767) (lf 1130493676758532122) (lf 16577519767) (lf 16577519767)) (node (lf 3285391) (lf 909804095509184524) (lf 3285391) (lf 3285391))) (node (node (lf 6375612447) (lf 9150620972045170425880) (lf 6375612447) (lf 6375612447)) (node (lf 864796144299327662) (lf 9150666030031676768320) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6778806307) (lf 1130512369261789222) (lf 6778806307) (lf 6778806307)) (node (lf 3457325) (lf 7453277323980437848090) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3457383) (lf 101166210482214) (lf 13221568645)) (node (lf 1450151) (lf 9150503889449974857772) (lf 1450151) (lf 1450151)) (node (lf 48933166964805) (lf 125358956118106) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177933) (lf 138002265997386) (lf 16175177933) (lf 16175177933))) (node (node (lf 1302673) (lf 12482723851) (lf 111063023157322) (lf 1302673)) (node (lf 11215908654132681342992) (lf 119858847760436) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972619) (lf 1103492968507588616) (lf 14966972619) (lf 14966972619)) (node (lf 2007157) (lf 101164197281800) (lf 2007157) (lf 2007157))) (node (node (lf 10268893331) (lf 8633886957998994522136) (lf 10268893331) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 7822338323837052616762) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426767385) (lf 134701314785312) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244301) (lf 8781505939988143390732) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293661) (lf 8412526031313100505116) (lf 53330676293661) (lf 53330676293661)) (node (lf 140750441922744) (lf 8634085142770878251080) (lf 140750441922744) (lf 140750441922744)) (node (lf 1603345245796859940) (lf 138001863180330) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3391803) (lf 909817289648668704) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3252619) (lf 909823886718533674) (lf 1122313)) (node (lf 58826892337187) (lf 125355869110316) (lf 58826892337187) (lf 58826892337187)) (node (lf 58829979639883) (lf 128657893703776) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503516619794991923246) (lf 7010438362724686807048) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288473609) (lf 1053954470104891403) (lf 909831584239665214) (lf 3288473609)) (node (lf 12953460881) (lf 136351522422836) (lf 12953460881) (lf 12953460881)) (node (lf 53331750363153) (lf 137998104870924) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023655) (lf 8781541966586139164680) (lf 2023655) (lf 2023655))) (node (node (lf 50029725442067) (lf 8633941001194523066392) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953526425) (lf 8855473085556978401338) (lf 12953526425) (lf 12953526425)) (node (lf 1126021967331868826) (lf 138003608223776) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162395) (lf 82468741054486) (lf 3162395) (lf 3162395))) (node (node (lf 12013838499) (lf 9150503880653881835548) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 8634031101774372962380) (lf 14161633475) (lf 14161633475)) (node (lf 16040911047) (lf 138000521101360) (lf 16040911047) (lf 16040911047)) (node (lf 3342661) (lf 130854232637472) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155659) (lf 3473749) (lf 909817289648717860) (lf 155659)) (node (lf 11611185285) (lf 9150666010240467468316) (lf 11611185285) (lf 11611185285)) (node (lf 125908377215173) (lf 131955086458956) (lf 125908377215173) (lf 125908377215173)) (node (lf 1974501) (lf 138004682702958) (lf 1974501) (lf 1974501))) (node (node (lf 42333143932933) (lf 1105931) (lf 101166881636400) (lf 42333143932933)) (node (lf 129754184655012) (lf 9150449850652492824628) (lf 129754184655012) (lf 129754184655012)) (node (lf 1679437) (lf 131957099724906) (lf 1679437) (lf 1679437)) (node (lf 16175194289) (lf 909801896485847048) (lf 16175194289) (lf 16175194289))) (node (node (lf 14161240211) (lf 1117019160485757030) (lf 1071967769371279434) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 9150539923744552026166) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12544308436063486623812) (lf 138001058545686) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17249018081) (lf 76968632778764) (lf 17249018081) (lf 17249018081))) (node (node (lf 1286173) (lf 116558433779736) (lf 1286173) (lf 1286173)) (node (lf 96111964126363120197550110) (lf 8412724209487914467392) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332287299617) (lf 1103512761596231716) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162407) (lf 747682203089240090) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597603) (lf 3440993) (lf 909817290051633188) (lf 1597603)) (node (lf 12282290339) (lf 102266124582956) (lf 12282290339) (lf 12282290339)) (node (lf 12027736546106405347334) (lf 8855473099850629562452) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1630361895557480490) (lf 138001863344196) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 918828891648401540) (lf 819754097288069172) (lf 909831590682116158) (lf 918828891648401540)) (node (lf 12819243183) (lf 9150503893848021368884) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 1130494775062216712) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 999873890375516168) (lf 2007219) (lf 2007219))) (node (node (lf 14295670917) (lf 8412417942723020161048) (lf 14295670917) (lf 14295670917)) (node (lf 11437512784544503578646) (lf 131953610063926) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135254024700054) (lf 1130500273828397082) (lf 135254024700054) (lf 135254024700054)) (node (lf 3449251) (lf 7453277316283856453644) (lf 3449251) (lf 3449251))) (node (node (lf 4228112407) (lf 128653061865496) (lf 4228112407) (lf 4228112407)) (node (lf 860289795624386718) (lf 8633995070778330677320) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789635) (lf 137999850012710) (lf 15369789635) (lf 15369789635)) (node (lf 3211569) (lf 101165405241370) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1351813) (lf 3457387) (lf 7231979452087373643814) (lf 1351813)) (node (lf 12416589989) (lf 8634031084182186917932) (lf 12416589989) (lf 12416589989)) (node (lf 48933166964745) (lf 8855491117547673960538) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906480301) (lf 16845045840) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433735) (lf 1080969472745799744) (lf 122058139484240) (lf 1433735)) (node (lf 11216124835161333678096) (lf 123157382692916) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040845519) (lf 134699301928968) (lf 16040845519) (lf 16040845519)) (node (lf 958517) (lf 7305766411889671651336) (lf 958517) (lf 958517))) (node (node (lf 12282224791) (lf 7379517368183718068248) (lf 12282224791) (lf 12282224791)) (node (lf 136901614297269) (lf 8412670162993851039802) (lf 136901614297269) (lf 136901614297269)) (node (lf 52232909905995) (lf 134701985955872) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162383) (lf 891789697939456012) (lf 3162383) (lf 3162383))) (node (node (lf 87046201075363972919820312) (lf 98966515908636) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4765294659) (lf 9150611991234194735176) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 16844980266) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244351) (lf 91264834125856) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9740205143286557491204) (lf 3449251) (lf 12348751914) (lf 9740205143286557491204)) (node (lf 90068884478223274941366282) (lf 8855491092258906521644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385855918090) (lf 8634112179761805312100) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411994831) (lf 675614716802023432) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5436219409) (lf 1117009264881107028) (lf 999903577189777470) (lf 5436219409)) (node (lf 1466419) (lf 7379562420672666271798) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298454544) (lf 1130512367516958732) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1693419988264583256) (lf 8781559980984648679432) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85231410240267290920763402) (lf 7822320290746845429784) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9150449853405433594008) (lf 9150666026733141884986) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 53332690034767) (lf 137999715483684) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293467) (lf 909809593067323414) (lf 3293467) (lf 3293467))) (node (node (lf 1017911383462019235) (lf 9150539909450900865052) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 55530505150531) (lf 119860458373196) (lf 55530505150531) (lf 55530505150531)) (node (lf 127008828350631) (lf 134702926594110) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260743) (lf 104459510726688) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548883) (lf 3227993) (lf 909828290805055524) (lf 548883)) (node (lf 15369281669) (lf 8412526040109193527340) (lf 15369281669) (lf 15369281669)) (node (lf 125908377182341) (lf 8412724220483030745172) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712081609) (lf 1130514569895690302) (lf 16712081609) (lf 16712081609))) (node (node (lf 81000834017446539126980612) (lf 10201653272) (lf 7453340386469849055280) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 8043681235024925491252) (lf 1433647) (lf 1433647)) (node (lf 1495239061920104516) (lf 137999850315814) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 974965) (lf 7010501413119470108680) (lf 974965) (lf 974965))) (node (node (lf 12147990675) (lf 1080992560946429963) (lf 12147990675) (lf 12147990675)) (node (lf 169332575739940) (lf 8486511180285328752694) (lf 169332575739940) (lf 169332575739940)) (node (lf 14295916741) (lf 1130514567211335702) (lf 14295916741) (lf 14295916741)) (node (lf 17248821441) (lf 909804095509102604) (lf 17248821441) (lf 17248821441))) (node (node (lf 156132597514252) (lf 8486511163792654336024) (lf 156132597514252) (lf 156132597514252)) (node (lf 106115691405495) (lf 9150611986836148224064) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843422) (lf 1130500274633703462) (lf 1843422) (lf 1843422)) (node (lf 3309863) (lf 84667764310042) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3391845) (lf 909818389160345638) (lf 2483101701)) (node (lf 15503646887) (lf 7527172396562072010796) (lf 15503646887) (lf 15503646887)) (node (lf 127007486189767) (lf 9150639019429028773972) (lf 127007486189767) (lf 127007486189767)) (node (lf 1126030764565946570) (lf 134703462613062) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 139271) (lf 1116991672695062580) (lf 891820490707484740) (lf 139271)) (node (lf 16040583343) (lf 8486457135990288580660) (lf 16040583343) (lf 16040583343)) (node (lf 7449747535) (lf 1130500272620437512) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 7453277314084833198088) (lf 2023603) (lf 2023603))) (node (node (lf 954862087250788484) (lf 7822194189957278826520) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 105015642841239) (lf 8633941019886220738618) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769429) (lf 1130512368456482842) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 909828289194442764) (lf 3178761) (lf 3178761))) (node (node (lf 12819095707) (lf 6641602571436743295004) (lf 12819095707) (lf 12819095707)) (node (lf 175926223028256) (lf 8265096218100487585864) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007331) (lf 1130525563401519142) (lf 15504007331) (lf 15504007331)) (node (lf 3277107) (lf 8191210137324945391642) (lf 3277107) (lf 3277107)))) (node (node (node (lf 73735) (lf 3342703) (lf 882796791798988838) (lf 73735)) (node (lf 1515685) (lf 8634058105779951190060) (lf 1515685) (lf 1515685)) (node (lf 48933703852041) (lf 136354072559706) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856929871) (lf 134705073340504) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1695919) (lf 954873081225707592) (lf 7453367415764194721854) (lf 1695919)) (node (lf 12953460911) (lf 125356405981236) (lf 12953460911) (lf 12953460911)) (node (lf 62127843434573) (lf 1130485979237498892) (lf 62127843434573) (lf 62127843434573)) (node (lf 2007221) (lf 8191210127429340741640) (lf 2007221) (lf 2007221))) (node (node (lf 48930482233367) (lf 9150404799263056248856) (lf 48930482233367) (lf 48930482233367)) (node (lf 12416639129) (lf 8634058113476532584506) (lf 12416639129) (lf 12416639129)) (node (lf 1558297154224275530) (lf 138001460477984) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293455) (lf 693636808134836246) (lf 3293455) (lf 3293455))) (node (node (lf 1335331) (lf 102265050841116) (lf 1335331) (lf 1335331)) (node (lf 5570617411) (lf 9150620998433449492552) (lf 5570617411) (lf 5570617411)) (node (lf 65428391780423) (lf 138004682096682) (lf 65428391780423) (lf 65428391780423)) (node (lf 3375425) (lf 5369053216) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13490004101) (lf 3187075) (lf 104458973855786) (lf 13490004101)) (node (lf 26941055131685) (lf 131952938975276) (lf 26941055131685) (lf 26941055131685)) (node (lf 129206509478091) (lf 9150639028225121796196) (lf 129206509478091) (lf 129206509478091)) (node (lf 8855513644349823500462) (lf 6125012661583527231496) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 96766755176584) (lf 14630469643) (lf 8781650082664010203198) (lf 96766755176584)) (node (lf 3557187603) (lf 8043681236124437119030) (lf 3557187603) (lf 3557187603)) (node (lf 6107586579) (lf 1130525561656688652) (lf 6107586579) (lf 6107586579)) (node (lf 1153058410315284664) (lf 1071931485487562760) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 102815008792731) (lf 9150485864056349065240) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414164371814629418) (lf 109964048269376) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1576312102422429726) (lf 138001058660388) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3440925) (lf 909828289865531414) (lf 3440925) (lf 3440925))) (node (node (lf 10773132750418740527108) (lf 8634085118581622439964) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042054213) (lf 123158993305676) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175128805) (lf 138001998348358) (lf 16175128805) (lf 16175128805)) (node (lf 3195211) (lf 108857020432416) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 7453340379872779288612) (lf 1204357)) (node (lf 8412526040113556504708) (lf 98967589650476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 9150593983432754987092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1117024664420122824) (lf 138001460691006) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 112710479126669) (lf 10470088732) (lf 882802289893998640) (lf 112710479126669)) (node (lf 7449485359) (lf 8855337974269622157364) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 1103458883646619656) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 828753600028393480) (lf 811091) (lf 811091))) (node (node (lf 12147990681) (lf 1117024658043895920) (lf 12147990681) (lf 12147990681)) (node (lf 1098979476296319140) (lf 8634103147273783115830) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14161600663) (lf 1130525562327777302) (lf 14161600663) (lf 14161600663)) (node (lf 3195139) (lf 738667310608580620) (lf 3195139) (lf 3195139))) (node (node (lf 1302559) (lf 123155503644696) (lf 1302559) (lf 1302559)) (node (lf 106115691372703) (lf 9150620994035402981440) (lf 106115691372703) (lf 106115691372703)) (node (lf 1859683) (lf 1130507971215212582) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 7453232287984164061210) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3539301) (lf 855785095410728998) (lf 4630814725)) (node (lf 11208532105) (lf 9150485875051465343020) (lf 11208532105) (lf 11208532105)) (node (lf 15503843527) (lf 136353669906516) (lf 15503843527) (lf 15503843527)) (node (lf 15906726117) (lf 1130525565549002822) (lf 15906726117) (lf 15906726117))) (node (node (lf 647199) (lf 900819990092513334) (lf 108863999836230) (lf 647199)) (node (lf 62126769446959) (lf 8265123228703135580212) (lf 62126769446959) (lf 62126769446959)) (node (lf 6375989319) (lf 1103489669972656136) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 882806691161735176) (lf 1859795) (lf 1859795))) (node (node (lf 84022336846697872777953286) (lf 94568200896536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651925158) (lf 8043681238323460374586) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865689) (lf 1130525562596212762) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293449) (lf 7231979437793722482700) (lf 3293449) (lf 3293449))) (node (node (lf 14966841503) (lf 8486276978811053899804) (lf 14966841503) (lf 14966841503)) (node (lf 141300197744825) (lf 116561655005256) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 16443179050) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 8191264180520473935898) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1122439) (lf 3482023) (lf 909818389563260966) (lf 1122439)) (node (lf 1450121) (lf 9150593961442522431532) (lf 1450121) (lf 1450121)) (node (lf 13490495625) (lf 8634112177562782056544) (lf 13490495625) (lf 13490495625)) (node (lf 61030076833871) (lf 7453115184498247565320) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2214731789) (lf 1026930675263766600) (lf 891817185193279550) (lf 2214731789)) (node (lf 16174686381) (lf 9150639001836842729524) (lf 16174686381) (lf 16174686381)) (node (lf 53331750395977) (lf 1103472078054785036) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798647) (lf 882780299661443080) (lf 7986798647) (lf 7986798647))) (node (node (lf 12416393367) (lf 102264782405656) (lf 12416393367) (lf 12416393367)) (node (lf 106115288703129) (lf 123157785346106) (lf 106115288703129) (lf 106115288703129)) (node (lf 122610245066907) (lf 16442327072) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227927) (lf 101165136347158) (lf 3227927) (lf 3227927))) (node (node (lf 2886000675) (lf 105563585773596) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 128656283091016) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219110) (lf 1103489672657010736) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3522881) (lf 108863999754272) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13490135177) (lf 3416479) (lf 111056580591658) (lf 13490135177)) (node (lf 1351106279510458404) (lf 7822239241346715402292) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129206509461699) (lf 136354743648356) (lf 129206509461699) (lf 129206509461699)) (node (lf 1974385) (lf 693629114774667272) (lf 1974385) (lf 1974385))) (node (node (lf 1237139) (lf 15033491552) (lf 107758045757508) (lf 1237139)) (node (lf 12550840499) (lf 109963377180726) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 137998775877654) (lf 14295916691) (lf 14295916691)) (node (lf 3113076) (lf 675616912738271244) (lf 3113076) (lf 3113076))) (node (node (lf 120409073885339) (lf 8855355973274968883224) (lf 120409073885339) (lf 120409073885339)) (node (lf 137451705688242) (lf 9150503900445091135552) (lf 137451705688242) (lf 137451705688242)) (node (lf 15101321375) (lf 1130511269615927332) (lf 15101321375) (lf 15101321375)) (node (lf 3211553) (lf 7305766419586253045782) (lf 3211553) (lf 3211553))) (node (node (lf 10773348927599370608644) (lf 8634103132980131954716) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 112713432342723) (lf 125358016593996) (lf 112713432342723) (lf 112713432342723)) (node (lf 16712081639) (lf 16443179088) (lf 16712081639) (lf 16712081639)) (node (lf 3178833) (lf 999910174259494944) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3375445) (lf 122052099637280) (lf 155653)) (node (lf 125905692565667) (lf 8855491083462813499420) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747322053) (lf 9150639015030982262860) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892553) (lf 134705074077790) (lf 1892553) (lf 1892553))) (node (node (lf 614411) (lf 3383707) (lf 130849266401322) (lf 614411)) (node (lf 130304007577741) (lf 8486340042399976734772) (lf 130304007577741) (lf 130304007577741)) (node (lf 1053962173398221003) (lf 131956831289446) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16175194349) (lf 101164196823048) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013723795) (lf 15301640203) (lf 999910174259544138) (lf 12013723795)) (node (lf 12282388627) (lf 8265096208204882935862) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 137998775959574) (lf 14698569875) (lf 14698569875)) (node (lf 2007277) (lf 693631311247785996) (lf 2007277) (lf 2007277))) (node (node (lf 981886983952629915) (lf 8486457120597125791768) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35738356244535) (lf 8265123235300205346880) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018385) (lf 134701180977188) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195173) (lf 891795195497594902) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597575) (lf 3318163) (lf 882795692824231972) (lf 1597575)) (node (lf 10847144912193109417990) (lf 7084387488397454164012) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12027628456416746422278) (lf 9150611997831264501844) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1630363545429098570) (lf 134703328395332) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112711552966797) (lf 1053936877918584843) (lf 96762929479728) (lf 112711552966797)) (node (lf 7449468967) (lf 8412634130898297126964) (lf 7449468967) (lf 7449468967)) (node (lf 129756131049612) (lf 1103472077786349576) (lf 129756131049612) (lf 129756131049612)) (node (lf 2056437) (lf 747672310840082440) (lf 2056437) (lf 2056437))) (node (node (lf 12147990661) (lf 16643981323) (lf 12147990661) (lf 12147990661)) (node (lf 65425170161703) (lf 8855491097756464660534) (lf 65425170161703) (lf 65425170161703)) (node (lf 135254830104774) (lf 1103473178505953306) (lf 135254830104774) (lf 135254830104774)) (node (lf 3318163) (lf 76971719868428) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 126454038577176) (lf 2080595991) (lf 2080595991)) (node (lf 864796144299327646) (lf 131954281152576) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7181492323) (lf 1103492970520854566) (lf 7181492323) (lf 7181492323)) (node (lf 3506477) (lf 855785094605422618) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1155205) (lf 3359083) (lf 101166210547750) (lf 1155205)) (node (lf 12416508041) (lf 112161729380396) (lf 12416508041) (lf 12416508041)) (node (lf 40136939708425) (lf 8634112174264247173210) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177901) (lf 1130525565817438282) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433745) (lf 900825483422728199) (lf 999910180299456586) (lf 1433745)) (node (lf 11216124835161333678124) (lf 8412724202890844700724) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16040714443) (lf 1130514566271811592) (lf 16040714443) (lf 16040714443)) (node (lf 991349) (lf 999900281473581064) (lf 991349) (lf 991349))) (node (node (lf 10671562903) (lf 9150395792063801491480) (lf 10671562903) (lf 10671562903)) (node (lf 106115288719541) (lf 8043699252721969889338) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691792317210304249880) (lf 137999849668640) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260685) (lf 7453367388276404027404) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293657) (lf 8486313007608072929308) (lf 53330676293657) (lf 53330676293657)) (node (lf 140750441922736) (lf 9150593976835685220424) (lf 140750441922736) (lf 140750441922736)) (node (lf 15369789637) (lf 138001997414442) (lf 15369789637) (lf 15369789637)) (node (lf 3473723) (lf 101166210138144) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9739988966106397196292) (lf 3375481) (lf 96762929217578) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 8634112148975479734316) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979607107) (lf 9150666047623862812768) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192090855) (lf 7305586267904576503816) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5435957257) (lf 13691314252) (lf 8191264200311683235902) (lf 5435957257)) (node (lf 16174817457) (lf 8043618185729653817398) (lf 16174817457) (lf 16174817457)) (node (lf 101553310987325458780586000) (lf 1103478675124649996) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781943) (lf 909801896888844296) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738724379) (lf 8855301930079440338968) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711688377) (lf 126456320278586) (lf 16711688377) (lf 16711688377)) (node (lf 1126021967331803290) (lf 138004682096672) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195163) (lf 7453223278585886048278) (lf 3195163) (lf 3195163))) (node (node (lf 15235063971) (lf 112160655638556) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 8855392030659290234956) (lf 15235375299) (lf 15235375299)) (node (lf 16040911015) (lf 134701986283568) (lf 16040911015) (lf 16040911015)) (node (lf 3162439) (lf 891817184522125344) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286731) (lf 3490133) (lf 90165859401764) (lf 286731)) (node (lf 15369347237) (lf 136349911810076) (lf 15369347237) (lf 15369347237)) (node (lf 125908377247941) (lf 136353133035596) (lf 125908377247941) (lf 125908377247941)) (node (lf 16711983305) (lf 1130511271360757822) (lf 16711983305) (lf 16711983305))) (node (node (lf 42334217805837) (lf 864774695634010119) (lf 1071957878195994672) (lf 42334217805837)) (node (lf 129754184654988) (lf 105565196386356) (lf 129754184654988) (lf 129754184654988)) (node (lf 44535388921925) (lf 136355146301546) (lf 44535388921925) (lf 44535388921925)) (node (lf 141303419363505) (lf 74772159660040) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10537345171) (lf 15436144742) (lf 130849266401360) (lf 10537345171)) (node (lf 1482805) (lf 116560447045686) (lf 1482805) (lf 1482805)) (node (lf 1531287650886656082) (lf 1130507970141470742) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 17249018049) (lf 101164465258508) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143888236557) (lf 8412697165899917639704) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732417495893935505438) (lf 9150593972437638709312) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1585320401457315920) (lf 1130534359360454692) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211559) (lf 101165404782618) (lf 3211559) (lf 3211559)))) (node (node (node (lf 873787397950718084) (lf 3490145) (lf 909817290588504100) (lf 873787397950718084)) (node (lf 15503515811) (lf 8412580083304722071596) (lf 15503515811) (lf 15503515811)) (node (lf 12027736546106338197510) (lf 9150621005030519259220) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407411962059) (lf 1130525565414785092) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 918828892453732493) (lf 864790093561856052) (lf 104465953325118) (lf 918828892453732493)) (node (lf 16040468655) (lf 112162266251316) (lf 16040468655) (lf 16040468655)) (node (lf 5436465227) (lf 134699301552136) (lf 5436465227) (lf 5436465227)) (node (lf 2056439) (lf 7010555456314998652936) (lf 2056439) (lf 2056439))) (node (node (lf 810733705035399300) (lf 9150287705672744402968) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 101717107957911) (lf 136351656640566) (lf 101717107957911) (lf 101717107957911)) (node (lf 135254830006422) (lf 138001058578458) (lf 135254830006422) (lf 135254830006422)) (node (lf 3482023) (lf 792710505600253964) (lf 3482023) (lf 3482023))) (node (node (lf 6375596055) (lf 9150666008041444212760) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 8855355999663247949896) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 134701315194918) (lf 15369789603) (lf 15369789603)) (node (lf 3244337) (lf 1071957876719599642) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1613957) (lf 3244399) (lf 7453340380972290916390) (lf 1613957)) (node (lf 11879620745) (lf 9150539918246993887276) (lf 11879620745) (lf 11879620745)) (node (lf 48933703852101) (lf 128657491050586) (lf 48933703852101) (lf 48933703852101)) (node (lf 8855504637150434525356) (lf 138003608223824) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1695879) (lf 1116998269764829248) (lf 130854232637520) (lf 1695879)) (node (lf 11879702701) (lf 8634103146174271488052) (lf 11879702701) (lf 11879702701)) (node (lf 1071978770998051014) (lf 137997836812296) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2040053) (lf 7453340364479616499720) (lf 2040053) (lf 2040053))) (node (node (lf 6715326495144419672198) (lf 7822239225953552613400) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526455) (lf 9150539925943575281722) (lf 12953526455) (lf 12953526455)) (node (lf 52232909905947) (lf 138000520839200) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211535) (lf 909804095912099852) (lf 3211535) (lf 3211535))) (node (node (lf 87046201075363972919820304) (lf 9150404801462079504412) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033730115) (lf 125357748158536) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 16845045802) (lf 1892455) (lf 1892455)) (node (lf 3277119) (lf 1071947978161569824) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9740205143287027277830) (lf 3473785) (lf 130854232637482) (lf 9740205143287027277830)) (node (lf 90068884532267570048622602) (lf 9150638997438796218412) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385788735498) (lf 8855473108646722584676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411994799) (lf 8191029983444245594120) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 9731940489) (lf 14227767307) (lf 1071961172301447230) (lf 9731940489)) (node (lf 3691421747) (lf 9150449851752004452406) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 1130514566540247052) (lf 1728595) (lf 1728595)) (node (lf 206716307161204) (lf 74772696924168) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 85232590831888008332066826) (lf 8265042148516679974936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1531963) (lf 131953878499386) (lf 1531963) (lf 1531963)) (node (lf 12913153249393756454942) (lf 1103478676735262756) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326235) (lf 7453277321781414592534) (lf 3326235) (lf 3326235))) (node (node (lf 1351717) (lf 116558702215196) (lf 1351717) (lf 1351717)) (node (lf 55531042021443) (lf 8412724216084984234060) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143297191) (lf 138001461477438) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293511) (lf 999903577189629984) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548899) (lf 3277145) (lf 101166076264484) (lf 548899)) (node (lf 125906229502117) (lf 8486313016404165951532) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 8486511196778003169364) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2040049) (lf 104461457031230) (lf 2040049) (lf 2040049))) (node (node (lf 81000834017453136398098442) (lf 810733703893778460) (lf 855780692129726512) (lf 81000834017453136398098442)) (node (lf 3288719403) (lf 8265042163909842763828) (lf 3288719403) (lf 3288719403)) (node (lf 1495239061920104460) (lf 138001997799494) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974947) (lf 7305649318299359805448) (lf 974947) (lf 974947))) (node (node (lf 14295474323) (lf 1117021359509012586) (lf 14295474323) (lf 14295474323)) (node (lf 12416622771) (lf 9150593966940080570422) (lf 12416622771) (lf 12416622771)) (node (lf 134154714497220) (lf 134700241387542) (lf 134154714497220) (lf 134154714497220)) (node (lf 1157561459784024256) (lf 76971182915596) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 156132798865420) (lf 8634085116382599184408) (lf 156132798865420) (lf 156132798865420)) (node (lf 106115691405487) (lf 125357211287616) (lf 106115691405487) (lf 106115691405487)) (node (lf 17181712606) (lf 134702523793446) (lf 17181712606) (lf 17181712606)) (node (lf 3326247) (lf 84668301180954) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3424613) (lf 828759099599880230) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 7822320301741961707564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503794375) (lf 128657088397396) (lf 15503794375) (lf 15503794375)) (node (lf 1126029664987136202) (lf 138001997496390) (lf 1126029664987136202) (lf 1126029664987136202))) (node (node (lf 253969) (lf 12080021511) (lf 107764488208452) (lf 253969)) (node (lf 1071961176731410598) (lf 8634031088580233429044) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5302214727) (lf 134702523547656) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 792708306576998408) (lf 2056419) (lf 2056419))) (node (node (lf 954862087519223940) (lf 8264916047727113371672) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 100617327796375) (lf 9150449853951027707962) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287332377) (lf 1130514567479771162) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211529) (lf 101164465651724) (lf 3211529) (lf 3211529))) (node (node (lf 14966579355) (lf 7527046286976412385308) (lf 14966579355) (lf 14966579355)) (node (lf 1441187619047604256) (lf 8634031099575349706824) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15772442819) (lf 1103512761730449446) (lf 15772442819) (lf 15772442819)) (node (lf 3375413) (lf 891797394520850458) (lf 3375413) (lf 3375413)))) (node (node (node (lf 188423) (lf 3408241) (lf 882796792335859750) (lf 188423)) (node (lf 1351817) (lf 119858310889516) (lf 1351817) (lf 1351817)) (node (lf 13490512069) (lf 8486529217773582450784) (lf 13490512069) (lf 13490512069)) (node (lf 62129856929839) (lf 138003608223832) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 927837191354318982) (lf 1008916274136809479) (lf 882809985938522174) (lf 927837191354318982)) (node (lf 132504104607919) (lf 8634112153373526245428) (lf 132504104607919) (lf 132504104607919)) (node (lf 53331750412361) (lf 1130488178260787212) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 8781505937789120135176) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346057) (lf 100065759117336) (lf 48929945346057) (lf 48929945346057)) (node (lf 16711622839) (lf 8855419042361449857082) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275482) (lf 134703328296992) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326223) (lf 828747003898052630) (lf 3326223) (lf 3326223))) (node (node (lf 2617548835) (lf 8043645193033766928412) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 126457259802696) (lf 13356277955) (lf 13356277955)) (node (lf 65428391780391) (lf 134702523875376) (lf 65428391780391) (lf 65428391780391)) (node (lf 3408193) (lf 909823886718533664) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10268844169) (lf 3219847) (lf 1071961172301299754) (lf 10268844169)) (node (lf 26941055131661) (lf 136350985551916) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410282221763) (lf 128658162139236) (lf 120410282221763) (lf 120410282221763)) (node (lf 1080995317913600174) (lf 828747002958528520) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1204243) (lf 1026943867054456843) (lf 891820483728162884) (lf 1204243)) (node (lf 3959873587) (lf 8265042165009354391606) (lf 3959873587) (lf 3959873587)) (node (lf 1745107) (lf 1130534357749841932) (lf 1745107) (lf 1745107)) (node (lf 2056427) (lf 8781650052977196253192) (lf 2056427) (lf 2056427))) (node (node (lf 120407194837147) (lf 109961363914776) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371814629402) (lf 7822338327135587500096) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321435) (lf 1103486373316771876) (lf 15101321435) (lf 15101321435)) (node (lf 3490077) (lf 101165136740374) (lf 3490077) (lf 3490077))) (node (node (lf 10773348927599370608674) (lf 9150593952646429409308) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 55531042086981) (lf 8634103159368411021388) (lf 55531042086981) (lf 55531042086981)) (node (lf 16711999717) (lf 111063023394890) (lf 16711999717) (lf 16711999717)) (node (lf 3375437) (lf 108857557303328) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 855774094523088932) (lf 1335429)) (node (lf 1368103) (lf 7084369473998944649260) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 123159530176596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925227) (lf 1130525565012131902) (lf 1925227) (lf 1925227))) (node (node (lf 112711552868493) (lf 10469212171) (lf 891809488611885104) (lf 112711552868493)) (node (lf 3154468903) (lf 9150485879449511854132) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871693) (lf 1130480481410842632) (lf 130305886871693) (lf 130305886871693)) (node (lf 811059) (lf 7231871349203642138632) (lf 811059) (lf 811059))) (node (node (lf 14295474329) (lf 16107233392) (lf 14295474329) (lf 14295474329)) (node (lf 1499191) (lf 8855464076158700388406) (lf 1499191) (lf 1499191)) (node (lf 16577716423) (lf 1103512760656707606) (lf 16577716423) (lf 16577716423)) (node (lf 3219847) (lf 828753600296828940) (lf 3219847) (lf 3219847))) (node (node (lf 2214846491) (lf 9150611964845915668504) (lf 2214846491) (lf 2214846491)) (node (lf 105015911309487) (lf 126456722931776) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913040483) (lf 1103489671985922086) (lf 6913040483) (lf 6913040483)) (node (lf 3260715) (lf 747682205907861530) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9463472261) (lf 3359079) (lf 882806693175001126) (lf 9463472261)) (node (lf 1368229) (lf 109962706092076) (lf 1368229) (lf 1368229)) (node (lf 8486430125394151096454) (lf 8634085152666482901082) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726093) (lf 1130534361642156102) (lf 15906726093) (lf 15906726093))) (node (node (lf 647215) (lf 1035927978913873974) (lf 108863999901766) (lf 647215)) (node (lf 62126769446957) (lf 8486484157588052852788) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449731143) (lf 1103490769484300296) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 891813890416492552) (lf 1859763) (lf 1859763))) (node (node (lf 10256524826167014998022) (lf 7379508360984463310872) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9076653869361651925142) (lf 8486403096093294919738) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 1130534358689366042) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326217) (lf 7453340366678639755276) (lf 3326217) (lf 3326217))) (node (node (lf 53330676293663) (lf 8633850931400998748188) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197744817) (lf 8265123239698251857992) (lf 141300197744817) (lf 141300197744817)) (node (lf 1603345245797105732) (lf 16845832234) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3522869) (lf 84668301574170) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1237127) (lf 3506545) (lf 909818390100131878) (lf 1237127)) (node (lf 1515657) (lf 123156845821996) (lf 1515657) (lf 1515657)) (node (lf 110514207752328) (lf 9150621011627589025888) (lf 110514207752328) (lf 110514207752328)) (node (lf 61030076833839) (lf 630578720528236552) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288473613) (lf 1117002667811340360) (lf 891817185730150462) (lf 3288473613)) (node (lf 106114751766673) (lf 128654940913716) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843418185) (lf 1130493675819008012) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130791) (lf 7453376393276635529224) (lf 16712130791) (lf 16712130791))) (node (node (lf 101715094462601) (lf 7822284261949826400280) (lf 101715094462601) (lf 101715094462601)) (node (lf 136902151184565) (lf 9150611983537613340730) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610245001371) (lf 16844980256) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 855766396733489174) (lf 3277079) (lf 3277079))) (node (node (lf 3422871587) (lf 8633977032190565351452) (lf 3422871587) (lf 3422871587)) (node (lf 13624729795) (lf 9150666034429723279432) (lf 13624729795) (lf 13624729795)) (node (lf 16040911075) (lf 1130512369932877872) (lf 16040911075) (lf 16040911075)) (node (lf 3547567) (lf 111063023042592) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7379382255801213173892) (lf 3441021) (lf 999910174259494954) (lf 7379382255801213173892)) (node (lf 1351106279510458380) (lf 8043600170231632674868) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129207314800843) (lf 8855491124144743727206) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856716849) (lf 693629115311538184) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269907) (lf 15033171979) (lf 1071964470836396100) (lf 1269907)) (node (lf 12148170915) (lf 7822338321638029361206) (lf 12148170915) (lf 12148170915)) (node (lf 1794259) (lf 1103472078725873686) (lf 1794259) (lf 1794259)) (node (lf 2105595) (lf 7010438364923710062604) (lf 2105595) (lf 2105595))) (node (node (lf 120409073901723) (lf 9150503878454858579992) (lf 120409073901723) (lf 120409073901723)) (node (lf 137451705688218) (lf 112163071557696) (lf 137451705688218) (lf 137451705688218)) (node (lf 14967070927) (lf 1130512369127571492) (lf 14967070927) (lf 14967070927)) (node (lf 3244321) (lf 7453340372176197894166) (lf 3244321) (lf 3244321))) (node (node (lf 11611185315) (lf 9150611967044938924060) (lf 11611185315) (lf 11611185315)) (node (lf 117111478853827) (lf 8634112166567665778764) (lf 117111478853827) (lf 117111478853827)) (node (lf 16175128777) (lf 16845832272) (lf 16175128777) (lf 16175128777)) (node (lf 3211601) (lf 1071967769371164704) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 828753601907441700) (lf 286725)) (node (lf 125906229436579) (lf 9150638988642703196188) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840344261) (lf 128656551526476) (lf 125907840344261) (lf 125907840344261)) (node (lf 16712081637) (lf 138003608961118) (lf 16712081637) (lf 16712081637))) (node (node (lf 1155085) (lf 100064618266635) (lf 909828291610361904) (lf 1155085)) (node (lf 130303739076749) (lf 8412580087702768582708) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053962173263995074) (lf 136354877866086) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 132507192107185) (lf 855758700152094728) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161207443) (lf 1053968763756265479) (lf 1071967769371213898) (lf 14161207443)) (node (lf 12550824099) (lf 8412670160794827784246) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 1103478675795738646) (lf 1744981) (lf 1744981)) (node (lf 140754267570412) (lf 7453178237092054122508) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 981886983818403986) (lf 8855392002071987912728) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738356244527) (lf 8634058116775067467840) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690018337) (lf 1103503965503078436) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227941) (lf 909809593470238742) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3342687) (lf 7453376408669798318116) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 8043618180232095678508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 125358553464916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545429098538) (lf 138001863278660) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 774704907479523460) (lf 1080958476085461003) (lf 882809992917844030) (lf 774704907479523460)) (node (lf 7449600047) (lf 8633995059783214399540) (lf 7449600047) (lf 7449600047)) (node (lf 1062962225558880396) (lf 1130493675550572552) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007267) (lf 8191102041038283653128) (lf 2007267) (lf 2007267))) (node (node (lf 14295474309) (lf 7822122132363240767512) (lf 14295474309) (lf 14295474309)) (node (lf 65424633159703) (lf 128655075131446) (lf 65424633159703) (lf 65424633159703)) (node (lf 122059885166742) (lf 1130494776270176282) (lf 122059885166742) (lf 122059885166742)) (node (lf 3350935) (lf 999876089398771724) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 8855491081263790243864) (lf 4228112411) (lf 4228112411)) (node (lf 864796144299262110) (lf 136352327729216) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504023779) (lf 1130514568285077542) (lf 15504023779) (lf 15504023779)) (node (lf 3522861) (lf 909828290133966874) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074117765) (lf 3391851) (lf 999900283486847014) (lf 11074117765)) (node (lf 1515687) (lf 8265096202707324796972) (lf 1515687) (lf 1515687)) (node (lf 48933703852103) (lf 8855473103149164445786) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676941) (lf 1130534361910591562) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695889) (lf 1026926277217255488) (lf 1071967774337515594) (lf 1695889)) (node (lf 11216124826914795126800) (lf 8486511179185817124916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14966972615) (lf 134699301863432) (lf 14966972615) (lf 14966972615)) (node (lf 958565) (lf 1071957875511640072) (lf 958565) (lf 958565))) (node (node (lf 12282175639) (lf 98966247473176) (lf 12282175639) (lf 12282175639)) (node (lf 12416639157) (lf 8855355991966666555450) (lf 12416639157) (lf 12416639157)) (node (lf 12691900407449987383320) (lf 16442015776) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3293453) (lf 882782498684698636) (lf 3293453) (lf 3293453))) (node (node (lf 87045020344130017658339344) (lf 8633886960198017777692) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 140750441873584) (lf 123158724870216) (lf 140750441873584) (lf 140750441873584)) (node (lf 15906676933) (lf 111058526748714) (lf 15906676933) (lf 15906676933)) (node (lf 3522875) (lf 855775192826560544) (lf 3522875) (lf 3522875)))) (node (node (node (lf 79791760533807327459983364) (lf 3408249) (lf 111063023042602) (lf 79791760533807327459983364)) (node (lf 58827831894059) (lf 9150620983040286703660) (lf 58827831894059) (lf 58827831894059)) (node (lf 99739700883462732043010058) (lf 131956428636256) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192090831) (lf 7453160220494521352200) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3288604689) (lf 13690830859) (lf 8781560010671462629438) (lf 3288604689)) (node (lf 132504104607889) (lf 8633913996089433210934) (lf 132504104607889) (lf 132504104607889)) (node (lf 101553901283135817486237712) (lf 1130500272888872972) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023607) (lf 909801897425715208) (lf 2023607) (lf 2023607))) (node (node (lf 50031738740763) (lf 9150449835259330035736) (lf 50031738740763) (lf 50031738740763)) (node (lf 136902151184537) (lf 8855491099955487916090) (lf 136902151184537) (lf 136902151184537)) (node (lf 1126020317460381850) (lf 1103473179177041956) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244315) (lf 828753600967917590) (lf 3244315) (lf 3244315))) (node (node (lf 12013854883) (lf 8265096193911231774748) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 9150539935839179931724) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577781959) (lf 1130525564072607792) (lf 16577781959) (lf 16577781959)) (node (lf 3211591) (lf 909831583300042784) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548875) (lf 3539285) (lf 7453277329477995986980) (lf 548875)) (node (lf 12148056197) (lf 7527082324569524437036) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289221) (lf 8412697198885266473044) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040037) (lf 891817187676307518) (lf 2040037) (lf 2040037))) (node (node (lf 80999653353768227677749252) (lf 1053925884748972056) (lf 7231979457584931782704) (lf 80999653353768227677749252)) (node (lf 129753983254668) (lf 7527172400960118521908) (lf 129753983254668) (lf 129753983254668)) (node (lf 44535388921869) (lf 136355548954736) (lf 44535388921869) (lf 44535388921869)) (node (lf 17248952497) (lf 74772696530952) (lf 17248952497) (lf 17248952497))) (node (node (lf 12147957907) (lf 15435874315) (lf 1071978764487606352) (lf 12147957907)) (node (lf 1387172460461703204) (lf 119858981978166) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1531287650685304900) (lf 1130511268676403222) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 17248952545) (lf 855760899175350284) (lf 17248952545) (lf 17248952545))) (node (node (lf 156132798865434) (lf 119856968712216) (lf 156132798865434) (lf 156132798865434)) (node (lf 11732417495893667069982) (lf 123158187999296) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401054597152) (lf 137999849701414) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227943) (lf 855768595756744730) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3514795) (lf 8191264186018032074788) (lf 1089541)) (node (lf 12282355879) (lf 9150449846254446313516) (lf 12282355879) (lf 12282355879)) (node (lf 13490512067) (lf 126458065109076) (lf 13490512067) (lf 13490512067)) (node (lf 9224444023324234498250) (lf 1130534361507938372) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 918828892453707908) (lf 900818890580885556) (lf 104465953390654) (lf 918828892453707908)) (node (lf 12819226791) (lf 8265096207105371308084) (lf 12819226791) (lf 12819226791)) (node (lf 5436465223) (lf 137997836435464) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 7231916385199915925512) (lf 2023651) (lf 2023651))) (node (node (lf 954848893111255172) (lf 85772107743256) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 105015777091751) (lf 7379562422871689527354) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568218308758) (lf 1130507970409906202) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3514795) (lf 792710506137124876) (lf 3514795) (lf 3514795))) (node (node (lf 6375858207) (lf 131951596797976) (lf 6375858207) (lf 6375858207)) (node (lf 35738356162593) (lf 9150503904843137646664) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772475619) (lf 137999850078246) (lf 15772475619) (lf 15772475619)) (node (lf 3260721) (lf 7453340374375221149722) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 855775194571587622) (lf 13221798021)) (node (lf 1450149) (lf 116559775957036) (lf 1450149) (lf 1450149)) (node (lf 44535120437257) (lf 9150666044325327929434) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 130849736343632) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 12886007872) (lf 130854232637528) (lf 1433759)) (node (lf 106114751783085) (lf 8855464075059188760628) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535523156041) (lf 1130525561388253192) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007269) (lf 855758701360300040) (lf 2007269) (lf 2007269))) (node (node (lf 1253401) (lf 8264961083723387158552) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 116560715481146) (lf 106115288719513) (lf 106115288719513)) (node (lf 52232909840411) (lf 16443179040) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 909804096448970764) (lf 3244303) (lf 3244303))) (node (node (lf 87046201075363972919787536) (lf 7527109337371195686940) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5570601027) (lf 8634112164368642523208) (lf 5570601027) (lf 5570601027)) (node (lf 61029808365639) (lf 138003608223786) (lf 61029808365639) (lf 61029808365639)) (node (lf 3309887) (lf 104457765732384) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9731907717) (lf 3506553) (lf 882809985133166634) (lf 9731907717)) (node (lf 90068884532267569981440010) (lf 128654404042796) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113813212455107) (lf 9150621013826612281444) (lf 113813212455107) (lf 113813212455107)) (node (lf 1080995317913796814) (lf 693629111553441800) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 11879456909) (lf 1053962166686400519) (lf 999903577189843006) (lf 11879456909)) (node (lf 3959857203) (lf 105565330604086) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 134699570298892) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583256) (lf 999873890375827464) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85232590957989897477251082) (lf 8412616101106624823320) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638576050203) (lf 136351925076026) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393756454942) (lf 1130500274499485732) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375389) (lf 855785094336987158) (lf 3375389) (lf 3375389))) (node (node (lf 55528894341157) (lf 119857237147676) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 8634085144969901506636) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805189808295) (lf 134703329247300) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342663) (lf 1071961172301299744) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 101166076330020) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 8633886968994110799916) (lf 125905692565637) (lf 125905692565637)) (node (lf 7822338331541218279556) (lf 8634085149367948017748) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1974473) (lf 138001460625470) (lf 1974473) (lf 1974473))) (node (node (lf 112709673787525) (lf 900805696441352220) (lf 8781505959779352690736) (lf 112709673787525)) (node (lf 3288719399) (lf 8412616116499787612212) (lf 3288719399) (lf 3288719399)) (node (lf 1495237412451287052) (lf 138002266234954) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974931) (lf 7453223270889304653832) (lf 974931) (lf 974931))) (node (node (lf 14295670931) (lf 15704580202) (lf 14295670931) (lf 14295670931)) (node (lf 12148170917) (lf 123157516910646) (lf 12148170917) (lf 12148170917)) (node (lf 14967005383) (lf 137998776270870) (lf 14967005383) (lf 14967005383)) (node (lf 3162371) (lf 1071933684510359564) (lf 3162371) (lf 3162371))) (node (node (lf 10537361549) (lf 8855446045267516456984) (lf 10537361549) (lf 10537361549)) (node (lf 106115691405471) (lf 8634112159970596012096) (lf 106115691405471) (lf 106115691405471)) (node (lf 17181712606) (lf 138001058676774) (lf 17181712606) (lf 17181712606)) (node (lf 3162411) (lf 7453223280784909303834) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3457381) (lf 7010555472807673069606) (lf 2483134469)) (node (lf 11879637157) (lf 8265042159511796252716) (lf 11879637157) (lf 11879637157)) (node (lf 13893165251) (lf 9150666041026793046100) (lf 13893165251) (lf 13893165251)) (node (lf 1126030764498763978) (lf 134703462678598) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 647185) (lf 12080021515) (lf 107764488273988) (lf 647185)) (node (lf 1450033) (lf 9150539922645040398388) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 138001058430984) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 792708307113869320) (lf 2056403) (lf 2056403))) (node (node (lf 954862087519273092) (lf 8633850929201975492632) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 105015642742935) (lf 105565599039546) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426865737) (lf 137999044706330) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227913) (lf 101164465717260) (lf 3227913) (lf 3227913))) (node (node (lf 12819095703) (lf 7822194192156302082076) (lf 12819095703) (lf 12819095703)) (node (lf 175926222913568) (lf 8855392028460266979400) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772442787) (lf 1130534359494672422) (lf 15772442787) (lf 15772442787)) (node (lf 3391797) (lf 909811792493494298) (lf 3391797) (lf 3391797)))) (node (node (node (lf 319495) (lf 3441009) (lf 891803991053746214) (lf 319495)) (node (lf 12416589961) (lf 8412724198492798189612) (lf 12416589961) (lf 12416589961)) (node (lf 110514274869385) (lf 9150612004428334268512) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856897103) (lf 138004682096728) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1187857) (lf 1008916276754251848) (lf 882809986475393086) (lf 1187857)) (node (lf 12953460909) (lf 9150620987438333214772) (lf 12953460909) (lf 12953460909)) (node (lf 62127843434569) (lf 76973665943564) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147495) (lf 7305793433487435923464) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233353) (lf 8633913979596758794264) (lf 48930482233353) (lf 48930482233353)) (node (lf 136901614297241) (lf 119859250413626) (lf 136901614297241) (lf 136901614297241)) (node (lf 1558295504352788506) (lf 138001997414432) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162391) (lf 7010456384819777716246) (lf 3162391) (lf 3162391))) (node (node (lf 2885984291) (lf 8412580074508629049372) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 8855491107652069310536) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 138001058758704) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440961) (lf 104465953177632) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110511187435657) (lf 3375485) (lf 108857557303338) (lf 110511187435657)) (node (lf 24741897609229) (lf 7379517383576880857140) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206375243971) (lf 9150666049822886068324) (lf 129206375243971) (lf 129206375243971)) (node (lf 1080995317645164718) (lf 7010456377123196321800) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1812127763) (lf 1053965465221333003) (lf 891820484265033796) (lf 1812127763)) (node (lf 92484965266054652776169490) (lf 8633977046484216512566) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14698586323) (lf 1130488178931875862) (lf 14698586323) (lf 14698586323)) (node (lf 2056411) (lf 675616912067182604) (lf 2056411) (lf 2056411))) (node (node (lf 102814874558611) (lf 7822338305145354944536) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414162721943142426) (lf 8265060184905422045248) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195727) (lf 1130507971080994852) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522845) (lf 101165136805910) (lf 3522845) (lf 3522845))) (node (node (lf 10773348923200854310916) (lf 123155772080156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926090784102505085681668) (lf 8855464088253328293964) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504023753) (lf 138002266783818) (lf 15504023753) (lf 15504023753)) (node (lf 3457357) (lf 111056043720736) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3162463) (lf 855774095059959844) (lf 1597573)) (node (lf 10846928735012479320070) (lf 7822239236948668891180) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8412670172896167501956) (lf 8486529211176512684116) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61030076801067) (lf 1103512763341062206) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 95118293049477) (lf 918828887084204043) (lf 891809489148756016) (lf 95118293049477)) (node (lf 4228243499) (lf 109963242962996) (lf 4228243499) (lf 4228243499)) (node (lf 130305886822541) (lf 1130485978969063432) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 7305658325498614562824) (lf 679987) (lf 679987))) (node (node (lf 12147957893) (lf 16107044875) (lf 12147957893) (lf 12147957893)) (node (lf 34638307680295) (lf 9150611981338590085174) (lf 34638307680295) (lf 34638307680295)) (node (lf 14966907031) (lf 1130534358420930582) (lf 14966907031) (lf 14966907031)) (node (lf 3252619) (lf 7453232280287582666764) (lf 3252619) (lf 3252619))) (node (node (lf 2214846487) (lf 125354526933016) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309471) (lf 9150639008433912496192) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181475939) (lf 1130511269750145062) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 909811792090578970) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122437) (lf 3408231) (lf 891813892429758502) (lf 1122437)) (node (lf 12416589991) (lf 7822338316140471222316) (lf 12416589991) (lf 12416589991)) (node (lf 1646665) (lf 9150593986731289870426) (lf 1646665) (lf 1646665)) (node (lf 15906726061) (lf 134703731048522) (lf 15906726061) (lf 15906726061))) (node (node (lf 81605370723245044590002182) (lf 1116992772206690358) (lf 1071965575314260038) (lf 81605370723245044590002182)) (node (lf 62125695672337) (lf 8634058110177997701172) (lf 62125695672337) (lf 62125695672337)) (node (lf 7449862223) (lf 1130512367248523272) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 909828288926007304) (lf 1728691) (lf 1728691))) (node (node (lf 10256632915856673923078) (lf 7527082313574408159256) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9076626847213796245654) (lf 8855337977568157040698) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287234073) (lf 134701180551200) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178765) (lf 855760900383555596) (lf 3178765) (lf 3178765))) (node (node (lf 35736342732825) (lf 9150359765465805717532) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115624272048) (lf 119860189937736) (lf 106115624272048) (lf 106115624272048)) (node (lf 1603345245797105700) (lf 104461456883754) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3359031) (lf 1071941381092147226) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1368199) (lf 3539313) (lf 91265371340838) (lf 1368199)) (node (lf 828759099600830600) (lf 8634103141776224976940) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1663051) (lf 126458870415456) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 6051207670890045292552) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5435957261) (lf 13422878792) (lf 8781541996272953114686) (lf 5435957261)) (node (lf 132504104607917) (lf 9150666023434607001652) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192781) (lf 1103473177566429196) (lf 62128917192781) (lf 62128917192781)) (node (lf 2040055) (lf 891787498379329544) (lf 2040055) (lf 2040055))) (node (node (lf 101165338640520) (lf 8265006119719660945432) (lf 101165338640520) (lf 101165338640520)) (node (lf 12416622745) (lf 125356808634426) (lf 12416622745) (lf 12416622745)) (node (lf 120410684874907) (lf 16442392608) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293463) (lf 891795194289324054) (lf 3293463) (lf 3293463))) (node (node (lf 6644097059) (lf 9150485866255372320796) (lf 6644097059) (lf 6644097059)) (node (lf 14161600707) (lf 131954818023496) (lf 14161600707) (lf 14161600707)) (node (lf 15504007367) (lf 1130514568956166192) (lf 15504007367) (lf 15504007367)) (node (lf 3178821) (lf 12348686368) (lf 3178821) (lf 3178821)))) (node (node (node (lf 106507) (lf 3473789) (lf 5906235434) (lf 106507)) (node (lf 1351104630041640972) (lf 8264961099116549947444) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129207314768067) (lf 9150639029324633423974) (lf 129207314768067) (lf 129207314768067)) (node (lf 202317723713616) (lf 8191047997842755108872) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1466515) (lf 1053967664244621323) (lf 108857557385286) (lf 1466515)) (node (lf 12148170899) (lf 8486421108292781178934) (lf 12148170899) (lf 12148170899)) (node (lf 1728707) (lf 1130493676490096662) (lf 1728707) (lf 1728707)) (node (lf 2056429) (lf 7305586270103599759372) (lf 2056429) (lf 2056429))) (node (node (lf 120409073868947) (lf 112160387203096) (lf 120409073868947) (lf 120409073868947)) (node (lf 137451504287898) (lf 8265096213702441074752) (lf 137451504287898) (lf 137451504287898)) (node (lf 14967070879) (lf 1130514568150859812) (lf 14967070879) (lf 14967070879)) (node (lf 3277089) (lf 855766397941694486) (lf 3277089) (lf 3277089))) (node (node (lf 12148056227) (lf 125354795368476) (lf 12148056227) (lf 12148056227)) (node (lf 117111747289283) (lf 9150621000632472748108) (lf 117111747289283) (lf 117111747289283)) (node (lf 1974503) (lf 12348989528) (lf 1974503) (lf 1974503)) (node (lf 3244369) (lf 5906235424) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p42043 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf1c6688e4723ce0cbc02980851b6e0a5c8eb520990e61f92903c4af00b206a405f874f0e3e1fa4212520590ea1d32060c0c11c1547f63bc81c8a3a303dc02a91fca38b47643bc47af8df21bdc0c247238d721ab402e805f067e4712060cdd30df21ebc010805b0182032406591b919a20e9c69e83b91aca47343918de88f5f374c37c8d650f5e37a41dc83a3063a0cc41978d1f1b6e01540ed829d0496095c10f8d8d19a21e2c01980e102a2228638c873300c91ebe6e988a104e6363413a8cf5008e0a543d786f90dee35948f3825119a21c8c0c580a70186470c0c2831d06620cbc69e8d1f1b6e03dc0ed91d08e47014c07391e7052a020c39181bb036e06cc72c8d1f1a7a47240a8920181ee47fe05f91fd8e9e47de38f875b02791c8e14a80830df20eac1d38331065e0eb468f8db702a21c8a8fac1b323711ebe4508dd301061be406280cf05260abc1558db71bd209cc13a8d8d19ea011c053818b23ea0e8c1d68d650f5e094466847af8e46053c0a88d1f01f60532391c0e723ce015c0e387790efa1dfc38c871f0e461d2c39b87af017e01b416584d71ca147d66e988a1055637a41398d8d055e36dc0ed8293063a0cc468f825119a235948f6c057043e1e2c38c873301c6479c8e88151000a01928e8c05702a204ec10f91cf8eba213c3c851bd827601943ab91b390e61cca450c6f9239e22848f683a32366473c45091ed23d246f46e948a18dee22848f48dd30dea1adc35680c3037606dc0d98e591a3e34f407b91d123e947b61d68dd30dee1be48e78a270dea294c13388a123d2020c90080c501a647fa8ded1bd1a3d473e8e78dd2a3ab0ee470551cfa3da0eb48fe91f723d2020c8e780c501a60a4c15782ab1b6e37a402b91d4a39f020c02e86f907560c7419883371b6e015c0ed829d043e1e3c38f874f240a47a41718d6501aa12ac8e752058dfa0f1a901d1d71ca147b68f691fda3ee47a468f92031ba646f68fe80f501ee46f2901cd1f00aa47dc8f483ad240603140698293055637a46e9808323a9480e8fb92018df20eac1a68e0aa3ff0aac6f491d5a3aa35928fec0550df20e8c1d3831d05260abc0a08db70ebe076c10f91fb8e4a1e4a8fcc59f0c4a1cc63988844a3ef1bdc37a86b70d5a06ec0db81b31cb234f42a791f59c8e47ce8bb852e908f21ec42351f181d2071a8f7c793017e1c943a951ed8df246cc1d151eb8df21bdc8f051e99aca479e0cd86f90dee06740cf8d3d23c2347a8f2c1db043d478e8d98d1ea3c3040c0c451df8586477605f91db8f524766439874aa3af1bdc37a80eb05861ea438c874b017e12b425791c6a3ab1be437b80e705861ea43d787190e461d2c3bf80bf239239642c08583039a062c8e681851a79474e12783c6a3a334f46b291cd2392020437c86f70dea153c5298a2704ce05b43b2871d0e9a473e05f80e91ca147360c5818d19ea472e02280a6a3931bdc37a84bb096e471e71e91771c8d471637c80c901960eaa8e1c6f92383030c06283aa90b31a04396c72d10b146fe1e383a6a37b46e469e51bb842245d28dcc6f90dee06228dbc6b70d5a10f42638528a36b0cbc70551b38662382a1d2c6b70d5a14aa1d1c3a5019e0e8a8d8c6f90dea0acc33c80d1074d46be36884050a2946b636886f2a357079c0f486c08ddf143440686ef0e5f1cbc43751a9828e0cfa8d3c09b0951469636b86eaa34705940c7513390ce1ca63948879226546168c287c0a343219c8cfc87b0f6d1cae434872b0fae0ec28cec2b707611cc6398887790ee1bea1a8c6e10d9a1c341a886f290534634414519ba2aa00b23e9c7310fa546662778554a32f1cc43e983b2a32b1f4c3dfc8850f7d2026404872b10fb21f437d515786221ee637d91570f71464e0e191918766463e3ea918d8e5221e437d518b8d8a1bb23b9c773231321ac4045187900a20664428818a30b2214432437d8df20df28c1c86b0f710b5617382d501a920f601380290b7113ce04d8198879f1bec43b887d0e621cac40c883d106a154c2de85bf0d2e0f3c01d85db03aa13ca8c0c647081a1282279c4ef09e60fdc00b87df10e61c5a8bfc63d08f212828bec58d10d221ac415517b803600a420b5179862e03fc096514187ba45028bbc4c107ba12228bac6d306b20c6a8b9c0fb025945c62ef86c0a2df1e2c8b6c8730f510dfe37c837ea2d7030c0638580a2d31fac8b3c84f0eb9459603084c122c710f48b0c5df0bce1b028afc2fb06354576066802ca2b71b1c2e191598df620d48abc86b10f945560f181e50d81149e371852700c2130421e5153898612228a8c4cb01a9453e35786bb0a51453625684e8903f21cc40f514b81f604ba8a4c6f50df22da28a3c4e5228b1f9443987faa2870ab433b514189821202296c52d0d62149a89fc6fd0b3144f6662854f199d44ee3898706a27313fc28086bf0d52086418d51378df60ec443c887b0fa9086610c82070059446643e872b0f7221e43948867223144d636c85410ddd44ce36286faa2631184897c553225b1bec40c912b910a21da894c6c50dda16fc893c867106721ec41947a38df61e8c42d887ea24b192c383512388c2155a890c10b0305447e36286d90ddd447627c84fb0059446e36291198dde1a6418746558ca6195405f5117857a1a0a88ac2f5070a0dca375c6c50dd5444e26e84e117e1) (q (ReplayFast.packedGroup 6 0x241c33e82bd057e198c69a8da71c8a06a402b9259097e47ba918d2310f1d198e37b86f50c423934331805724e623ba331c4b90c42393437e86f70dea198c38f878f24b2349c6b4854f04a60f1c5c34663909a198a483c51f23d60a6c93884b90c42197c426871f0f1e241c6d9891180ae4962483c6f70dea24442ff890724ea3112488c6f70dea24446259275a4b249ce2a78d26a4e3020c37a86f722ee0a6c6d3805724b21e3c38f874f0dea1bdc8bb91eb1a6a0a6c28f8e45097e06a405f8c8581ce3562059d1e70d6a1ab42f880b3190a498637a926104ca3202642c0b323ce497c35686b50be206dc8f580c1248a0a6c37f86fd190a349c92c878b0e321ea43488d3701d619f463e4c858dfe02cc938828b0106479c35686b50be2030492286fd0dee1a44642867d24c236ac71a81db097a095490f91e302ce3122938d1e70d5a1ad42f88a68a4df1d2c439873ea4db0124055526b889637324fcc0dd04f20b1a4e2c03d014d26ee4dd89c503de27e2930c6f916c9311e02e803f02b201f2059c0c11b8a02cc8f386ad0d6a17c492286ff0dfa1a446e5867d17a2111c6e640b3887e479c0db91eb248a03040598c47243e4982934c4b9097a38c24d0c7ef0e4f02fc39387548e4b1e2c3c987190e4a1ccc3f689a0988f479c92f86ad0d6a17c40db91eb0182311c92252678e3e49963a780be988f1bfc37e869116c7487c14d86f90dee48ac6948dc51b9632bc25e867d188e2d8c0b3922d817e1d2c3a787190e3e1ccc3f489a1a45a01a2059d1e70d5a1ad42f881b723d6030492286ff0dfa02cc932869124ce2682701c8630fd130ae2c08524934301ec4d086b70d4a097422d86190a2a320c615853b1c05499e33e8dcaa4cb10fc93052638f2620943f65261a4be1ab435a85f10dfe1bf4348925c98fb1be437a8c7d16c60994163525f80ae01646d1525d81060a6c37c86f70dea4974259867d18fa311c5b18265058e1ea438c874b0f1602fc92c81671a4d49766d58e3524b212f492e40b3887e479c0609245053602cc05b80eb1b9636ac71a925924bb1e4c39287ed0855496e35b86ad0a4949660ed8220a4a303a46a65245a48a4944659925381c23532928c25d1bad493637e86f90d721ab419f924b878e0e8a924c3d108594916060924923ce364c152924b033606dc0d98d2b01024912925d1e71b2603049298db9249a492c928524d83b60a9402b86f70dea47ac695924d0442175c6ee91771bbe188428f8de724af153c626524da4920a9402b878f0e3e1d3c92652558bae109a929c0831b71494692482a5248b375c129825d2489493e02b91e51b71493605f924b9a9a06740cf8d2b23d63422924c6f70dea12e425e8ddf22ee3772923c5d7085549166a68d6f1966488c6845243a2ee38ea920c75b027548fe69991771a6948f6032800502750b2616480bea477023c16192398e8248de43a87aaa46748cc05f523590c61d6a919c75b2463218c3a751e7847a479a164c75305921ec639287b0a45f06940d48d1aa45b0024213522b8102020c694521f81d6038c66451e7855e1bf437c921f23cd48a669481a51a0935ce6b982731b79489e4398756a43f03040cd81bb036e06cc90e80830542487c6b78cff1a4635046c480e7097e48040a88d73048a329a912c18b2395487e060921d0542020c0db81bb0336487c6a68d091bce12fc91192251965480602a9200a44b09146eb522380aa00cc0708151244301948ecc0bf23b21cca90fc0c1243a06dc0dd819b04e6091c90f80e701d6357290fc2a10106487c3d487190e96342c7038055097e02fa90fc2a1058e19f46fe521d848e36f290dc84f0ed146d637e86f9018646fa6bdcd7b194e11146be40c18dfe03048da828b23aa47a470552198b9a10b290bd2090ef147a637c83b923af0cbc1d151d5a3d246d46c68db703aa015c8eb86f9242e37a41558dd301060a7490c91d507560e9c18e83b9043e1e3c43187230e9e035425580bea3ab374c14e808300ae1be40dd8e59239202fc3a7871f0f1e479418e91d4a433030490b8de91aca1be40708cd1243206dc90d91d5a3aa0e8a90dc6b90d5a095c19f521985561be416b83a6a42f46d406086ff24170adc14551e3852e015c37c80bf23be1d3c1d6871f07461e3c18e821ea36b482c06082710df20a0c6e98de901060a548f1819b037606dc72c8d1f1aca472402a80e7017e1d3c38f878f236a36dc8ef9213a3ca0eb418e83a2a36b478c0cd920b0182374c04182831bd20a540dd8e59239206dc68f80551aca039c05f874b0e321ea413882c30df20eb48da83a2a3c7482c06082830dfa1be48f182af23cf0eac1d3832f078d478e6b2920b01820a0c6f4921319a2374c6db8057052a020c13886f923ce478c1d183ad240546ce8d9878aa42b069409d51ed855e0cfa8f1d20b01820a0c6f48dd303b60a5418e91ed23c5484e1288e0aa42321cc3c5520f8dfa1be41d583a7069a0f1a905ccf50182482c6b280db00fe1bfc6e9828f241e06ec0db81b31cb2347c69e921302a24842909c0552392479c8e880bf053a08dc6db520f8182482c15586f9241d48461268cd0a41f47541d3520d90ea1d92905c6ff0519475e06086ff0df2030c06283a705ba0a3406086f9018603141d382dd1bd20eb48e180c704e21bf437b86f5013a03b42428e511aca) (ReplayFast.packedGroup 6 0xa6c37b86f504ba077c8bb8d131afe33140ea80e300660c9c38f82c70ca208843c587190e66242238fc0570f5a1c7c39b890980ca21360a88d58864f09cc6e441df84ba015c05980c1248a0a6c8f386ff0dfa1ad435685f1109a24246be8ca7243e12f42eb86911b0619f42248bd10e4a184430c8221044a31b464181df064e44a25cbc44b1c8524260609245016621342ea83210dfe1bf448485d70ca232fc3488b97135d2426922921f03aa479c35686b50be2015c060829b04421e2c38c8733121232fc0198065172f055471c4b6787ae12a2484c0c1097a1e2c38c87a912120304922829b0dfe1bf43488cc90cfa31f465749098f161c6439980330e4a019422481511ab9213602b829b19fe327c68881d501c612f42eb82210e4a112468b4321a3ce1ab492286630df22d9c1d186b901660cfc1908d051b92015437c83a3063a030414d86f70dea1ad435691770be2324c06984891b1e371401484bd0bae47d45cb8909044a48a43c7871f0e9e213405f82c10cbd324e37a86f722ee1be435b86ad19260e9a8f1c0d109112d9e0598b671a0a2d9c33180b3248a479c0608dc923c6363a930c0d10755478e6de86f50dee45dc02a829b069a478c06984891b8a352401483c9097a175c073819f23ea10b43f4922b24cd478e37a86f722ee1be435b86ad0756324e0dd852e96cf198c1908df723ce0c8406092451b2e1ab435a86f50dee45dc2f8829b1be6175c9308a528e3b1bdc37a91771c690c86041866301660304922829b23ce1bdc37a83211b4e340c6a291770b9e12f46d14321a48a097490f82530106198c05980c105361bdc37a871d04e633fc6bf91e322ee067c6be84bd0641198e9228c9324e6030493b86210cc6324c5b384b9010a491414d8321033e1c7413991e2a4271bd45d051e384a6350238ec1db00ae1be413587970f321c6438e87a90f1a484c16145d58df20d8c1a983a28643076c02b829b0df21bd48f180bf04e61d3c38f878f24b247942ea831d06420e8c1b2835915ba323493ec6cb061e468437652778cc6324c06084b9010a491414d8d4924ee09746575277833e488c93b527b817e1d3c93cc71f0eb6050293bc2531ad549ce07380e304ba328a92bc19f034a3482331cc93018202cc9228d050dfe1bd4310825319fe0a2c33152378f32477691b82c69927479c059924c990b09cc66e4b67a3ce365c06091e7248a363c31086ff0dea094c1458d690cc709cc53745cf833e09741298cab244635a2162cda70bae38c2059c0b3036e47ac06092450536479c37f86fd0dee1bd49158c850b9e17441628da722ee497c6d184bd16ce198c328869119251d0643a874099271be437b8c5116da09940b388efa3ba0b1a331d1e7248a2d9c060866311dd2d9e0758daa91df03048f386f50dee45dc6d184bd24be491414d86ff0dfa23bc16387a90e3249cc3488c4a91df09cc6b482531b2d198e33e8daa858b03048f381b723d602cc2e785d1190a48ac92286f70dea0b148bb86630cb709cc6bf82531bed0b1606085d703b6015c922829b0df223bc32d826b0f2e1e6438c871d0f521e348f2831d07460eb4162867d1c69196e06085d70cb6194492286ff0dfa1be437b86911c6a31445b680eb02ce478a477c0c10bae491414d86ff0dfa1be41398d7d04aa1a4471a921f096619f4477826516d923be0ed80570df21bdc37a8c4b16ce49e40b38719017e1ea43a782cb0e3e0eb43c783a30ba70c748f245d18dee1bd46938d350bae45dc69945cf990a06dc8f5922b248a479c06086ff0dfa1bd431085cf1a4e17441398d2304a6174c3488c8a8ba71bf437a82bd078e2e822e8c1b723d6076c02b829b0df21bd413587970f321c6438e87a90f1a479418e83a3075a0b0c0718a6f11de32822e7c0c1190a02cc8f385d10c42495c6d9851f1b46174c2e78c930c4249dc2a8927ca4e71d2c3cb826b04da075c0b38d69017e09540718caa8ba303046428621016617542e885d724e649dc2a8927b24fb44ac1b89148a4f7325428f8c98a2571a8437d912b10c149e63a58797017e059c13752778dee1bd462652759c6a147c72652738182321431092578dee1bd492b5271a2b216fa642c1b723d648ac05980c1248a0a6c8f386f90dee1bd46c78d2900ae175c6e291770a3e49c46e48dcf097206a42a780bf0e961d343a787190e3a1c7c3d487f30f1e321410f831d07460eb416586511899321637a86f70bae37148bb8dc909721bfc37e801508da19443488c50857f011c05340b3836e47ac06092450536479c37b86f5016645dc28f82bf1b1e373c6948dc9097e021493880570a3e373c37c81a9190a02fc8ef874f075a1c7c1d1878f063a0892642c51f1b9e153c0d4808500ae321405f927181d6372a642c271010a015c3a6874f0e3a1c7c3b287f30f1e0894110831d002200548e1816d08ce062c245808d015a338a477c6ff04aa0a2a15fc1b70166147c8f580c1248a0a6c8f382bf0cc618845298d2711de36ca529c08300ae076c92c826b0f1a241e43a879891df03048f39245016606dc15f86630c4212e4041829b0dfe1bdc37a81a90a9e23bc529828b04a6095448380bf0e9e1c7c6cb878f24b1241e0718cb68cc7020c0db851f0dea1bdc8bb91eb1a6a369c72281a903b612fc64291e2857f020c28f86f50dee45dc8f5829b04e6))) (q (ReplayFast.packedGroup 6 0x66c06880530dee1bd437c92fd017e1d2c439873f2532334c01880fd030e062c048848b090a344c2478d16914322843a552fd8106341297dc6f70dea12dc25d8d1322ee3442979c1b300a60c8c94d8d5301c20544032873310e61d2c97992f9853a370297bc18b030d4bd625b80bea5e706cc6a980e1036a38740cd8053253233a403f92ad017d4bc66ec83231a11250e37c82ab12854bbe07b81a501060dbc191816b25a24bb691a8766a5d746fc59952e9904a1e7a973c331232d4b9669e836f1ba51f3e0d380810f9d4b8e07d92728fdf1f443f746638dea12ac3318db725c30ab496fc68b0ce91f3e1c5816b0f9e20943b5526fa4de02fa96ec74d017d4b6e0708d44a5b336e41b78dd8a3af1be48eb52d798fa071a96ac05301b2023c03392d397a21d0a968c0f702754b3e37c81b3259b0aac1d352cb810609a2964c753017e12c425b84bb0e3a35623e1c87b0f854b1e02980e1033e071c09d92c5a46a1df2961c84f0f394b0607e91b8a57f023c95ec79f104a1d1a95dc0ef05060afa95cc8690fad1c9e3938802a56f111469846ed8dda21e637d886710f621e295ac6b70a494a7e42787508ddf1b14277853b0ddd1cbe397880ca32f1be41dc83a28f83465c3e0486990d621a2922c753017d477669791eb1a19201e8f58d2c8d4b21ec40343118d960c42190c2ef0621098613086a506424a7c8f592451bb2343402a8d53033e477406780d1036a38746e080e70dea020c14a92b51c4219d433c867b0b9a23bc52984bb1b3617b470852b5897e4ada8eed1eb248a34346a9819f00aa376437b86f50df206240148dc123ba4ad471092b7095612e42448e12a56f0a5404180e7017e1d346f688750f32091c13581db1b354ad635686b72526132c959c4c90a5d4ac62ff8678a3bb37646e082950106039c37a80d325620ac46cd8a5303b61734135866f0f3219ec8ee52b1856a4abe1238deca54f097465c528b847237b2922d1eb0dfa4a2c92283c525414a961298290a48b1ae435686ff06860cf411c828b24894a2e35c86ad0dfe49148df834325160cf28dfc3ad237e45228b6c79722da0b0a950c6f50df24a8294fc3210d4a1bf41e2929ea54346fc599529f9a421a9469583211a5e1bd41d78ba086431a94190924b1a554a2e11c828a86434a3435c86ad23d64a940d9832125160cfa352c2610d494a761dc8d2c8d4b1a9494686b90d5a1bd437c8a6f05ae0e8c1d381b704b24a5e121833e8d4b452435c86ad0d4a34bc92282d7237e096495052458dea29ba8dfc6f5237e0e145d051bf8dea2c9a352c2590d491f4e1d887d30f811a968f586f50d4a0b5c53746a58dea2e8435c86ad067a452437a8ded070a2c9a130c261229117560db833e84c31ae435686f904c24a342ea86a523d64a940d991bf067e0e9c1219244861f1b2c18746a59a5a1756130928d0dea0c842ea92870366348467b8d29253a32840a889aa84c3098494f92971a5d098694f831d0d4a4a946e08261254d4aa66f68239047e35dc1398dd8a54f0c749528dc1010647ac6868ded254e09cc13b8dd919d2095c65c92a9033606d470e8d5324464ab625b84bb09624aae38e8e12a55303bc8f58d0d0dee1bd437c8189004200a46a9819f244612ac06a8489055a384c25c8e20a54f37b46bb824b1bb24a6467482751b814a9637c928d128706cc1d546a585ea0c7494f86a50f8222143da86f50df234bc648928d07460eac69481b719ee348469685d506b20ee494e8d2b194209cc0a8830f12854a7e94f92a51a5247ac6828323243a363a952d29f07064a92352c6a507064a7c1bb82f5254b34a494bd1eb252d4a8e33e8c8aa543090c19d529fa53e4a841298d2ca543348c1398d2b04b234b294fc3830dea4a7c1c28ba125421bf412c83c4a5431bf41e1529fa3d60e0c94b5119a2321bea94bc6b90d5a1bd4593833d048e0d0a944c59d22511a9635286b90d5a1bd41ba82f505de2c9c56e834706364a2494191eb06794a2635c86ad0df234bc9469297074e06dc19f9289046e479a94ec25704a234ac1398d22a3d706c48f552998dee1be494c529b8dee1be40188ce9253303f40cb8186a52f1bd4696834d06b22a02946c2b3055602ca922c1b30dfa49141598321078d46fe0d986fd0df20adc05982b3064246fa93fcd290c4234d289ed13d1941492e93f82b70dfa1be4925927f251a0adc05982b30d721ab437e86f9067e06dc8df52958992178c33c52938dea49ea948c295052e363a947c4cb0b014a3615b928b81661bf41e392898df20e8c11991b08b9f12ec25b85cea50f1be40db833107554a1607689c4a50703f48fa52818186472a93fd27705661bd419080d124f719e42ff867486431be4190527380ba06dc9395277856e02ca939c3310299495e92b8cf7033a33ea933c26b240b02fc9028798992721cc3cb4c8599263214671524d82a20192914c6f70dea37248bb8dc49b0748c48f24ca790c61e3a649c27904ea35aa63ec77d17a3218c39b49098dee1bd46629177197d1c7e0a881c68cc71bdc37a84b9097a173e6d391771b45077e02a927a8167077c8f386631b4e030492280b3249a363c04186f50dee45dc6d184bd1a060a6c2e78d4483bf02cc8f381df24991c6607580be83bf094c0ef4327910a1f02190c3a7069a0eaa0efc0570642198c05980c1248a) (q (ReplayFast.packedGroup 6 0x71a32ac1e1064634bc04080e10272066c06180532482385c96d802f006200cc01a8ce91aee383405380a9257609c424d92f11c260a5c25691de870f0544070813903c2066c06180530df20eb41c3831d074619541918d2f0102367c9208e1725b600bc0188033006a33a46bb8e0d01524aec24d92f11c260a5c25691d900d94b6e0f08d2f01ee0544070819b00a6019c39988730eae04f294dc1db1b81490670b84531c35367e0f086f9063a0e8c1918d2f01ee0544070819b00a6062c6cf81c923e747dc3be4d9f8df20c741d183231c36162c70b4d7f82a235f607089d380a601b232ac3ad0df20e1c18e83a302a207840cd80531a4e366c04080f7070a19540c5866382d647dc3b346558dfa1be44e981c30b322d6a1c3c15101c207840cd8053070e0e3c693808125a21d5c3ae8873109e1ccc3a88655017e198c6b488a180660192331c0e100a601940188ce125764a446c946558b9e36cc0dd8d9b075e198c6c9442982a2038414b91bc870f0e1c1c7c05302a2066c1c792d10eae21cc399875d109e1e440a880e10336034406780530dea46f4032829d054a001c11185cd0cf2374a1c7c15101c207840cd91bd053a34a21c3c1e10332062c0a880e10272066c06880530dee1bd4693808101ee4b443ab875d0eb621cc42788630e661d443b3816b02da0e1c6d39177090a126c6d18dab1b3e112401a8066870f02040cd86b90d5a153c6d981bb0686366c8df838708c602fa0f0c1b50caa07846be8db283c306d48f58429071e35ec0f0438f8dee1ab437a86b7010602148f98dc883c307841c781b5036647ac0cd80531afe37046a480e102a24a6c05f874f1142218c0029240a537034406786ad0dea1adc15392db1ba522861c78d4902a203844504d7f871e06cc0cd80530dee1be4926929b02a235446a9930b053e00c407e80bf030e1d2c0c588730e7e023c13a8d7ea53749340f0838f0366066c02992f3000a4a6c09d829f24654bee14f82951bb14bce0da81b323d6066c06880cf00a61ab437a86b7249a228405f829f0542388496dc6790bda14ba450c05311414936070924981ca3572214c1e1071e06d40d9819b00a638746b18dcf01c2020c14f8429017e1d2c3a7887310c61de43ad92f3075e381c11f8de6885306d437b86f5249239148bb8e3b095e39320f0c38f0caa06d40d9819b01a2033c06480530dee1bd418e81e11b6638746b180e102a2373c7038083053e08e46c480332446019439988730fca49247229177091238ec01583c907ae08d471685cd088a10a2924c0d1019e1bd425a84b91c76396490cc5ed0cf1078632a81e11afb363c32a8d7d0b9e0e3c6a281510366366c96d819b00a6020c14f92209afb00c494c8ce08b9f1bdc37a85ce83c307846bdc4bf259247220f0c38f0366014c0f087e510e61ccc6bd80331afa48646a94d7d9af600cc0f087e510e61ccc1c780531afa352490cc0e12499382e1538dd29afb07843f488630e9e066c029806301060a7c6be80bf01c2487c6bfc23f1a9935ee0f087e910c61d3c0d9819b00a635fc11c8e0b1aee3504041829f1af535fe0f087e910c61d3c0d9819b1b7a08f40418d771afb014c14f8d511af7038405f4d0f875e0b2a0f0c1e11a1e08f4068805300c61bdc37a8d7f22ee12246be83c907ae35ec2124e0b9b7a08e46b54d0f80a606cc18e81e11c16343c90e4e0b81a2033c06486f70dea384c8bb84891c2200ac1e492190469343e041838f03360a7c91182471aa107861c7816104c206cc0cd808503c218846e08d49054e36f411c92231ad5078618e80531a1e07842e692491c1617b46be82391be5382e6c682391c15078606880cf01921bd411a867903c23632687c085071e06cc0cd80d1019e1bd497d8679010a014c2e692490bda38446ab8d0f1b894bee7108d651ba6343e14f9222871f19540b08261036a06cc8f5819b00a6340c67d8d0d1a36038497d8d0501060a7c05f874f10c61fa41c7831d1a1e344c31092c91a3d343e06880cf0192014c37b86f522ee1224688802b07920f5c11a8d0f0b9a4c262228426871f47ac0da8d1b25f606cc68686551a06341414f8cfb01c2066c0298083017e1d4442787cd071e0ebc685823f1a114bf62c484eaa593034406786f519a7179433c4655836a06cc8f5819b00a6334c32a8cfb1a1a346c07082a325f64bf405f874f10c61e3c8f28d048cab018c32a92c901c2487c6a652c999a606d40cd805326120a8c8de81511ac64a6466c807f261a1e4c41292c8a61b47946a451bd80a648f44128793043e004400391bc8cab334c0da819b00a64c24151930d0caa358c0a8923d104a1e4c8f28dcea47b014c39d875f24794c3607080d926174a6466c4655a6120a8c669819b01a2033c02986f50caa213c3a88791043e089400685cd017e19e4980c4bf2391195698482a319a647ac0d986b90d5a08741a1816104c2066c06880cf00a61bd498088c126160b6c33a8b2b1aca194432a9231a4620892985c6f915d2288c1328d48a613334c0d9819b00a64a6c6a980e102a2019439988730eae04fa983c68b1ac94c1637b8b0ea60735648bb8d56a6031d740cd92ff80a6054409f52f7909e1f32979c19b00a61bdc37c81510276071c07a92f699a74bcc66951c5817e47140e74cd3a3d606d468d92fb036634341518cfb01c2) (ReplayFast.packedGroup 6 0x362413a91d11a5e49040c692d4a3a30ebc5184d8983c2021c0cc8d291b82348e0c683af13b53376029803300ca1cdc43187ad058e343c1398dc08cc70e1c0f0819b0186014c6c481b923a233fc6bb8d2319ba48946b5836f0cc5474611e8386a3931d2c05f516f870e45bc0dc8d899b1208e4703516f82a233fc11c8d0a9af7001c0344a25875e0dbc51247cb870e35ec33d81e1070e48ac0cd80530b9e479c6cf80bf0f961d2c43987a91a1e4a2a6cfd2fb053237023e5c0bf11de1d2c43987a91a1e37041398d768b9f4b241c3c1e10336034406780530dea1f2c6cf81b7239219d433d9255070e349c6a28d9b1b66173c04080e1017e1d2c43987a922de343c6c9516fa3a247221c3d1c90f96014c1c391db1ac603848e88de7075e45bc0ed8dcea3b7495406880cf0dea472433c85cd03c2066c02991db1a4203848ee922b1a5248fe0ed9304a3bb1bdc37a84b7097648fa8edd25501a2033c37a91c90cf217340cd80530dee02048ed91dd24924c1425b84bb260547760ed8d48a3b70384040838724aa034437a80cf239219d433d819b00a6474495691dd017e0ebc8ed82caa55b034406786f50cf212dc25d929b075e45bc0ed9228a537178c6ee51dd83c2472495680810c9e034437a80cf0cea4a6c92a819b00a61c9c8ee52ada3a234aa94dd3071a99477606886f5019e472433a867b0cf247442f18ddd1bc6162422484ea870f495406880cf0dea472433c85cd1b3e06dc3e583870336014c8ee8d532536387404080e1255a4c1292acd9f036e495415192f8a4ab367c0db8d9b053e363a8e4cd9f036e47248e6d1cd054a0a9c6cd51cd9b6e0a8c71051c9a49a367c0db87cb24aa36dc6b28e211cb2374c0f08d3d0102066c02991c9017e1d3443a87990eca034406186f70dea0dbc0ed826904e247340b5816f0026153c7239177091238f41eb8e2f088a481c7285255a49a367c0db87cb03c21bdc37a92551b66387469d8dcf06de4c2425c84bd2487490c72253099b9e076c0f08d3b0102066c06880530dee1bd405f874d0e9e21d443187990fd209bc3108e4522ee122471d83c907ae175c9848e2ca4ab12fc92681e10336034402986f70dea4954130922b1a5249fc05f862122ee12243a785d11a660f241eb88631a621fa49845255897e49340cd8053010202fc3a788630fd2495498a8751109e208c98b854f1b914c5e0cd8572a62b034402986f70dea117c24483c907ae370c6c793172451495625f924d0336014c04080bf0ea2213c3e68d9f036e1bdc35a86ad0dea4c548bb85f124a94c5e2eb9308a4ab034437b86f51b3e06dc25f819b00a6020405f8751109e1f3498a8489079245dc3a788630fd24c5c6a28d5d1aae112492a53178f96367c37e85970dea1bdc06881b7097e066c0298081017e1d4442787cd262a121424591770e9621cc3fd86f9262e0dbc5b28b5b0b121c742eb8daaa62f385c70885890892139298ac19b0dee1bd49888e130a9e4c4e3108c4ca6231bdc37a86f906de2d5c1c88b690a9e153430f8da7192e0c96192831f22554c3e3108b529b3f1f2c6cf5305a3de0882979c6f525bd1f2e1c381b90376343467d87cb1a160ebc12c8d088f970e1c0dc8d0325e6078467b8081037634341518cfb01c2066c06880cf00a61bdc37a87cb0442173433c8d1f0bae34448bb8d13097202fc3a688750f3234141b7862104dd4bce0ed8d048f9706e41c381e119ee340c0dd8d0d0546066c3c788630f9634141b7838ca3b31bdc37a84b9097a4c0a32bc6570449474606886f5019e4b7a8b7c29701a2033c37a86790cea173433d82210caf45bc1654387870e195c8e881bb1aa51d7e3c988250ebe050232bc657070e07848ec8d20a5e3096470351d986460a8c8ec52db83b60dbc1388268a3b303dc0cd805302821d7442787912619474609c8d9f8d5a1adc2944657870e351232ac6f70df24c141c28b56871f1bdc5c44387870e19541c786571b3e0c748cb8d969b3f0e1c32a838f037636cc0f08d2702a203840cd805325a21d5c4398779039e16246d546578caa06ec06880cf0dea02cc33c81390d5a1adc2f1852e871f05440708053071e1df443187370eb601940a8819b00a6001409e438f871e06ec0a880e10336014c0e781c70316367c3ab875d10e6213c39987a90ea21e44032802f0006001c01886571bce16246f146578336034406180cf0dea0a5c16182cb017e0884138867b0cae029c33a8cf49b3f066c0708151039e06ec0f080531b3e34ec2c38d389b3f066c07b813c871f0e3c18e81bb232e381c0f08d2d01020544070819b00a636f48e8829d017e12c425b84bb0e3a37da450c053114119561c3815101c207840cd80530caa367c21491d91a5e376407b92d1258e1d5c0c5818d10e64904674873300ce4aec0198d76a3b3066c32a8d9f02a2038415191bc9b3f19540f0838702a2066c0298d271b364b443ad88630f96363c14f8d6986de0e2a32ac1e1070e05440cd80530caa349c6cd808101ee47646708d9f03164a041388d8f053e0dbc96d92bb1ad2075c13491f7a3ee1e6a96dc1e11a4e366c6c7836f0dfa0f1437c8b36a3e72f443d64d9f83c2349c0a8819b00a6367a8ecc1e11a4e05440cd8053031a367e331836f1b1d198e07b80810cc519560f0815101c2066c02983231a5e03dc32a818b23e6)))) (q (q (ReplayFast.packedGroup 6 0xe4430f83248977014c8f2416983520a8498840ad8dee1bd4056816922ee131424284891c76122c1e483d71c5a00d422284bb1c9915465e8879a8977020402980e5095e12ec14982b31c3a069c90e44bb895e039437a86750cf219ec2e684e7228a46d20b4c0ad1c8a154464c81690102014c72680e5095a12ec14982b1056636cc70e8dcf03b6069c05f874d0e9e21d443187990f1e09bc8f28623064912ee25d92928e4712b402983d10e4546d602987238892109a25dc0ad1c8a393406384c91c761c8c70e8dcf097646d49175207a3ca1e2c3928ced90e617343d492070ce112ee37c81e1074e0eac22480ad1c8a0f4425680e502d2020402986f519da109c2e686710cf612ec14a8de723b70ee470344bb895a02fc3a5874d10e621d43fd8799097533b618e8e45095a039404080530fd21fac431884f0e9e1d7405f829d1b660cdc6b18d8924d11c8e05684c91c7611241e880c7095a03940b4808100a61bd40d38dcf053e02fc3a5874d0e9e21cc43a88630ff61e643f484270b9a19c433d84bb89ce122c230848d091e09b47168cf304cf09c493640ad815a0acc14980d30a9e1bdc37a82672492384c70b848907924b22133c0ad05620ab414980d30a9a153c0d481690102014c37b86f504ce1c8c8bb84850912122c1e483d719da1734337867b247e378c71a8e2701c612ec8ed523f8352020402980e509624b2405f8e230e96113c43991d98ff6139a676c1a9010233b46f18e351c4e038c25d84450cc533b60d4808100a6039425892c9247e368a391c053192e39046d380e50962076c05f93050e9a1d3c43a88630f321e3c137821f0b4a0c92133c0ad0196099a056c0ad25250b9e16a83b90e4502b6056854f0d5a1adc26484c525aa14ba056d28724820a7c676854f035205a404080530dea49a472080f701ca12c405f874b0e9a1d3c439887510c61ccc3b287990fd21e3c0b580ad0cf217348ec8e311a82369c19181db044d02b672080e5018e1324718844905ce02b413452418a9e1bdc37a8dc904ce13140128488944b09d45124ced80ba05a4133829f250e153c0d4808100a61bd472080e5096202fc3a788630fd21e3c67686790b9a47647188d4124b2369a8ecc4b11af7014c224842a99db02042a78e4101ca06a402984b1017e1d3c43187e90e9a21d43cc87650e9621cc39980c7099238c422482e704d202b40b58b4980261092173c0531af502b60c586ff04e20b9c05380ad00921282173c6ff0df21294676808d1691099e2a792c7245105a60b2816904ce476492082b305ce3872920cd1b03c21be41738e1d07560e9c18e83ad22de358a903c67b059547668ec80810dee1bd492084c509120f2498482930566385c9039248a6134904943c4c5252549068ec854f04ce05a40b281e10df249a470982b307560e9c18e83ad22de35628ecc54f0dee1bd41b79241004a03348ec426784ce0b9c70e82b3236b4a1c70342e786de373a133c6f900ba49041339249056607841d392870a9e1bd496a84c501aa19d417391b484cf153c02e924126121bdc37a92d5098a12241e4826705260acc9648e1684cf1bfc37a854f25aa1bdc262848509120f5c25483c900ba078433a80d50cf203bc04d85fd04ce385c94391b484cf059422492c904ce277296ace1305664b52984c05d03c21bdc37f86f51b92131424284891b820f5c15992870952035407791b4a5ab4a1c6fb524186de4b5492053038b9a4c1296ac36f258f153c0f086f70dfe1bd46e484c5090a12241e483d709524b1c6e592c98102481e0728449240d4b1e149829901aa03bc6dc52b79a8238d20f0d24d03c14ab61b78170a55712cc38e52a9a3d236f23aac755017d4a2e1b786f50df218845b452699a36153c6894e0b9c160a7c1508e111a823882705cdc11b8a350470552558f36218c3ad8386a45b382c91651c78dee1bd48e352498dee1bd47088e1d22ee153c7095241a452153c6e7522d9b820a84710521d817e1d2c439873300d148662458484870f014c0a8813c83c30e1c12181e0a427098493f8d3c88db18842364e0b853e382a8edd1db017d480e2b484210d5a1adc29751db8e9621cc3998053006a111403451d9891237228e8d1e91c0d45265e887fe9a831bd490c47cb853e0dbc009801502e2119413741e183c20e1c1238dd683c30e1c96481e08cc7014c9164653934210aa2e7c36f166d07862e78d6500a607841c385cf23ce367c6a9922b0336034437b86f50ca6352431091d9017e1d3c43187e90cc634d48bb84891a660f241eb92b70849198e1b785cf070e1bfc37c8d510472350414582731455194e1308d4906de45222e7c38701a2033c37a85cf0cea479c32983af255d194e2e7838701a21bd4067867523ce1bf41e286630f96367c0f0922b0336014c90181e12456066c02991df0dea194c5d047cb857a484c15e86f9166e0e1c132921c8cc71bf41c380d10dea033c2e7867523ce0f1433187cb174945be0a892c68f970ebc9548dc08cc70e1c06886f5019e173c33a91e71b3e1bf41e28ba5075e388433184b3097212f4955466383c248ac0cd805311dd173e1c386fd0dfe1f2c2e791e7078a367c331823d051536260a892d099bb49a471e84b51c8d198e331815102ae33746e691d104e645ba66ece1d03723432331c67b03c248ac66e86630062) (q (ReplayFast.packedGroup 6 0x38407180e51a9a35241b787170f161e5c38e8d591aae351428f81df068633ec6b28b3d86461f863108ae68f17131c71a4717879e038406c80e519b2038c6a68d4906de035c0f080630dee1ad435686f50df2108438b879703be1e2c72885f1090a36ac24d85d71666117459e479780be0aa406a4717815a130c38b478b88421ad435686f50df2077c2f88d591aca351431092b487a73904728862107a51c5e1e780e501c602b4265931b1c82378c6e5836f0c42090c1e9c4210d6a1ab437a86f9258e36aa1e7c0ad248e0a7c1b783d308be130c6a08717079e1c741fcc6f50966334c8e343cf8dee1bd405684c309120f5c8bb8e23192a0f24242848b08be15a40408da31a2e193c38e81db006a014c22780690e661cd443988750f161e5c3f0822104de0fe42d283ce9a2f117c95547179a8202b41e984c3248e1bd425e84af1ca2334c37b86f5098612241eb83c90052009414f808103c2014c6d58e2703b600d422280690e6621cc38b878b002e479407b831d1a2e05340ad8dfc9c57113c2724c998dee1bd424483d7004a121437f82a9193203526a0c3d30dee1bd405684c309120f5c8bb81e10b02121424583c9248e0a7c04081a700a602fc3a588730ff61d3c43187e91a82160c38e8e3908a613926a0c053084a2cce22584451c550f4e05681e107a64b545998cdda63238c25cbc2b11a812cce056924707a64b54255836f097212b42318b331ca20ac471e4b338dea1be425583830d721ab459981df19ba2e5c6db851f06460d0c5734b3387061ae435686fd0dea1be498a851f068646fc1e28b32a62b0e0c37e86f50df237746ab83c525e30ebc5994e3d8dea19e42f18e349b5f01b4426cc7d039d0f4e923829f034e02b40408053017e1d3c431875b07a636bc9458e310a3e344c07b884d027936be1e99247053e02040d38053017e1d3c431875b015a196c72b914d1b5e38f40b48e310a3e344a8a6c6f519a5395e0298b9701ee04f40aa8e56a25f0aa49794e3d8dee02b40f0865b0b02160c923829f0102069c02980bf0e9e218c3ad874d10ea1e643a588730ff60dbc2b486f51b5e076c137846102d22e5c64b866f0cf6453493a8d16992f014c9814b979c7a147c68f4169834e02040b4465b898e132c71e43d3a48e0a7c04081a700a602fc3a788630fd202b42b4865b2516325c5cb842507a644ba970c0531c970024034465b815a1bd432d8e4b1c8e132c6694e4ba48e0a7c04081a700a602fc3a788630fd21d3443a87990eca1f2c99082b125e1196e9709247053e02040d38053017e1d3443a879906de392c6d38ddf03b6196c1344e4ba48e0a7c04081a700a602fc3a788630fd21d3443a87990eca1f2c98a84250896392a990d247053e02040d38053017e1d3c43187e90e9a21d43cc8765015a1f2c98a9320a5c302b437a93231c8e132c9705323a48e0a7c04081a700a602fc3a788630fd21d3443a87990eca02b43e5931526420ab4978d2f108494c8602986f526361094216844b0b9a19e472b531b8996394298ac0532635491e0569315263a491a955d2ab238d4c7622f9229095e372a923c6f703c2130c2c085830dea12241eb83c9090a122c22f92291b86491c22287e510e61fec2728dcaa62b02b40f09287262a4c6466e5315a62a0a9c0d380ad0102014c05f874f10c61fa43ad8dc9263a4c7e6e2851f1a0a03dc09e81551b994c761e89246a6371124212524780a6491a6d7c0531b46147c68180f7027a05546d753198dee1bf426393178b32160298ac0ad250e374a978c44b1cad4a1e37a84cb250e334e1588cd2a50f069c5b692c9250e4bc428f8d8f1b9a3414988c15526130c8c8de52f1a5aa38c42568e34a5ab12d42578e40a5930a641518d92a50f069c0408053017e1d3c43187e924d637140d380810a3e363c0b48d04a4d7014c6e483d1248f49ac2124b6d8996077e37a92e082d303dc19181de815b1bdc37a80ad02d24a1c8bb8e3b25e24b245b68e1d2526474672c91d1054212f4040805303b6175c9824b6da59202040d3836f1cb2491c6f38e4d0dfa1bfc37c867d0d222db2923c6f50dee45dc96a8e591c7612f41508053017e1d3c43187e90486396471d84bd00a6491c6d952f182d2373a96ac6f50dee45dc71d84491c994b2607192f11bcd4b1e2f892b58bae2d82943c1691c8a4a1c95a8e1ca3a336cc8e891e6a56b02b40b480b323b7078437c82ab23b60e9a949c19d1ac54a1e05681691cb24a2c6e7524984de00440b546618cfa1984920c0530dee1bd42248d7b0ca2139c24584250792121a91fce11074e0ee46f94e2d83c21be430fcd9b0c3e0e9a710c31d075536261eb8c9981de12a2331c3ab066e14ba30fc3b91b2d15360608e2082d31ab437a86f702d245dc95a43918062024a192c5d70cc505a6056854f260206a404080531c8203941928293017e1d4442787cd1b9205a49468e1282d3153c7208e470dfa1bfc37c836f02d20aa430f41698a9e05a472343258a9e390407280ad1c8e153498081a90102078402986f91b920a8405f874d0e9e1d4443a8863109e1e643ad878f0f9a0c941c88e1307560c7419b92691b1235621c8c36f0721187e3488ddf0cfa2db21c8ce410dfa1be42cb8d590b122d6a192c2a103c21be46d383251c260eac18e84ba864b369c0ed82a1192e06a4040836f04de) (ReplayFast.packedGroup 6 0x112471c8dec8e2f08fc16243cf8e9e218c3f4874d10ea1d9439191b5079e384a162c1e10d721ab437c82c505560e9c1d583b9067e1c5c255871d03be030498084bd24e91c7625584af1c4246fa38bc71d0e2e0b140f08e211b551c5e38b871d858a1be415581e10e39381e00380648e2f1c5c16286f9055607841d383b91b564c646f94dab9c0e1bf42cb8dab23b5381e0f082ab0df20e9c1dc8d509b5702b437b858918811c5e16281e105561be41d383b90e2e06746a847178e2e0b1406086f9055607841d383b91b2e078416282ab0df20eac18e808100a60a942eb8daa8e2f078416282ab0df20e9c1dc87171bf936ae91880be8e2f0b142658dab09921be415581e1074e0ee438b8df29b5706a49494717858a1be415581e1074e0ee46cb84cb058a1be415581e1074e0ee438b8e0696930a748f24717858a02045a4829d0df20aac0f08716969311240f082ab0df20eac18e8053017e1d2c3a7887310c61fec3f4878f169246d400a82269693193c15586f50b9a19c4983867b25f90b161628b491c2d3256056857296930b1405686f70df21a2e5ab836f1b9510ae2eb8c48864b1bd434542c588560c946cd82c5015a02040298b4903be47342a68dab0dee1ad435684210bae17c46244b49815a020426384cb098638442a68e130bae0f4439186530cb71f9c219c8750fe50c96192842b895612bc25984ad03be471a192c2c503c21bdc37e9317034e0b140408053098e132c26191cd017e1d3c43187e9064a368c64a8da6864b02040d38053017e1d3443a87f30f32130c26380ad064a112432d8e31085611ac3108dc4864b02040d38053017e1d3443a87f30f321d2c43987330996131c26180ad064a38c421592e108cd0c9604081a700a602fc3a788630fd21d3443a8765015a0c941b78b4902e10c9604081a7064a374a162c0ad0102014c37b86f5058a10cc8df8e4b1c3a366c70881a900c245dc70981df239a153405f874b0e9a21cc43a87330fe6194c1e4801525c210fc8a251bf8dee1bd425884ad2485392e21981df239a02040d380531c9602fa8a2d3030879392e37b80ad0df2392c72ac36f16ad392e3a8884f1046069c0568dcf0ade37362c28dcc9c8f014c05f874b10e61ccc0348007260938be17080d488670b1405686f70dea10cc70891770992384c2a693131b81194e2368dc088670b1402980ad0ca612ac04081a7239a02fc7238751109e208c2198453034e12ac2b98e5488671bd437b80ad1c9638bc6268bbf08663124328861718a138be3a688750fe61d940d384ab018e02b404091c71ba6119c1b7848b091a123c0b78e2f19ea062c728c0490151392e3a588730e664b82723c0ad0dee1be4675cb5706de3712329c1a70956020426284c91c62368c15180bf0e9a21d43b287990fe610ac23387cb1b8910ae15180c70102122c246848f1c4633ac0248dc525b602aa162c08100a612bc224865303be47342158e1d03520b12215c65303be473422484af0102014c0d382c5817e1d3c43187e90842109421583c907a2345c1628e468ca71124257808100a6392c70e8d9b035239442a691cd0bae194a728c0d3095e020402986f5098a384c72887230d17173434586709ca31fa4431874f25f202fa725c4af0842020402981a71c96473426680bf0e9e218c3f4874d10ea1d943a588730ff61ccc0d38449095e02b404080530dee1bd4212842b07920024009848700ce05c40b6848b06de13946e981c10bae3512725c4c5034e1124257808100a638e405f829f1c7b0a8c6c74e3980a61d343a7887510c61d943f48425079f069c056808100260f440b8836f1b9102b692680ad03c20f3c7104e2d8a9a389e15981e1241d388637b913f0b0136ae708851f1a1a386c07b81a502aa47fa32bc1e100a61bd437c82b3074e0eac33a8679075a0c7433d85cd0bc64a6c32b8da29aaf02fc3a5874f10e6218c39987e91c96109230fc449095e014c30f8293056637046cd81db1aae10941e483d11a2e384a6abc6f50fca1fb443988250ff61e4c27582210cf617343374d5382c21be40ce92571aa6350619b83aa8c3f12bc37a86750cf219ec2e6861e9a2f1bdc37a84888c3f10ac8a284ea879f0f3c05684c70996187c70880b303c2034c37c83cf015a131c91f861f879e02b4265861f1c2e02cc0f080d30df20f3c30f8e170e3b0e9c1dc8dfc8c3f0f3c05684cb0a9a130c37e86ff0dea1c7430f86911a2e479c7098dd90c424a8a68bc0ad09961bf437f861f0d220f3c2a6871d0542112426184c7095602040b080530d6a1ab437a86f90be235043108d17017e059c5b44d4180a6377c162925c9a2f1d3c43187e9192b11240298c948c3f090c30f4cd3817e1d3c43187e9089232561e884248c3f0f3c056871d0986034c0f086f9192a187c70983a7077237da30fc0ad09961ab426386b50be20f3c2a680d303c21bd437c862116c2175c30f4c95879e02b4265854d0e3a0a8426184ab01a602040f080530df2059c05f874f10c61fa43c78e2d03b6175c39182271c42384a38ec0ad09960f3c38e8c9523ce370264ac0ad09961bf437f871d0d2211241e7854d098e058435a86ad0be21e2a5b1c29b054a364a3c5c05300c636e46c785d716c51c761e780d303c21be46e08717874e0ee46de43cf815a078435c86ad0dea1be41c183cf01ae))) (q (ReplayFast.packedGroup 6 0x99c0f086f902e20acc1d5842b229a0cbc38b442b818210ac2b992910cad15ce0f086f905660eac18e808100a6132c2648da31c760a5c0d480bf1b063712215cddd09922e5c32b868b1b7105c613380ad0dee1be40b8914d099233aa0b8c26702e2069c0d2871d1c22147c686417184ce0f3c21580ad0102014c37b86f502e238446cd9177052e384c6e080bf03b61d3464b88750cf219bc3b287f3018a19ec477827104ea09cc6748d77008e02ac053848b031611ac132816e82e302b437b86f91caa099c1e78299085637140b880610bc610fc227843d07aa370a215c0ad0102014c37a80d30996132438e8da31c220a8c05f874b0e9e21cc43187a90f1e10ac2e686710cf60b2c32a831d23ca3712215cda300a649646e243cf818202b43c54267818202b437b86b50d5a1bf437f8421079e1a4413391e723aa17c425d842b1b25099e06086fd0dfe0f3c34880ad0f16099c0d384bb0a99099e1e7922d015a03043c582670892020402986f70dea02fc3a5874d10e621d43fd87f30ae615346e0867d08da139c90c8e128ae70f3c916808100a602fc3a688750eca1d2c4398733015a030437e86ff0d221e2c224857306de32622b9c6f70ae512ee33e8b62879f099c22480ad0dee1bd41e782b30cea19e42fe8bbe879f099c8a681e10dee0f3c0d3871d0b02160c30f43cf889203040408053079e4bec6ab43cf81820f3c25d92c9052e366a25dc3cf04ce11240b8c08100a602fc3a788630f1e1d3443a87650e9621cc3d48733015a1bd46c78dc11c8e01a42e68005000e19bc0b8821f0cf60e1416543cf818236e2133c0c1015a1bdc37e86ff0dea0f3c13391e70d221e2c25d81a70e3a15346e084c30cfa198e7098621189512ee05680c1079e099c8f386fd0dfe1a443c5922d0892020402986f7017e1d2c3a6887310ea1ccc3b2866319320dbc25d854c993302b4040805322891e2e37b86f925b22d5a331c6fd0dfe1a4437b8db90ae7374c25dc67d18a1099e1e780d303c21be426582670e3a3504917426789960f3c069842103c21ab437c86b70cc6099a1e7c449018202b437e86ff079e1a443c584bb034e15345b1867d0ae637625b1c6f718a115ce0298d930ae6175c39244bb81820f3c05983cf09761124060878b015a2d8c1738d9a96c7020402980bf0e9a21d43b2874b10e61ccc05681611c8e01a42eb80050a9a4b940b8478ba39a2d8c8ea44bb8182058422483cf08421ab435a85f10dfa1bfc348878b1ba50f3e06984490182078402986f50df2132c1e780b903521c746d98de7074e0eac1d6831d240e373a1e7c0c1079e12ec64ad2910d170a746c944bb879e078406986f904ce0eac18e84c50102014c05f874f10c61e3c34584bb1b4d1a2e040805319a50f3e37c80d303c2099c1d383ad0892030404083ce8ca701a439988730fca10922b9c1e101a61be41d5831d249e364a1e7c0530dea36e46c78297017e391c676874a858b185c59d426788920b1426280c701a61124060808100a61bd497d80bf0e960f3c43985cd0ff619c433d84e71c72122c7098dd9091e12344778ce904ce3832162c4c5018202040298db91b820a6471c80be8183078416282a9018212ac2b98c95256e194c2a684b90d15194e98080ad03c2194c98c8e34992b15cc25584b50d1732647204573895612bc25984ad238e2e5c64c8e3085cf1bdc37c8e548183030416282e723d237f2173c0c1015a1bdc37c868b1c2d030616282a903c203040d38d52818315cc16281e105521be41d58337063a0e9c8f4838301821bd46d5854d05ce19d22b9c0c1058a0aa404081e100a6373470580bf0e9e218c3ad8573229a325470e93191c21325605681e10dee1bd437c86531cae326464a836f16a6188466e4c9580a64c7a329c6f70dea1be471d8dcf1cb245dc1b7930f1c8915ce040805301820b141548dcd1c1602fc05686f70dea15cc3298c949b9b030416280ad0102078402984491b9a48b405f874d10ea1fcc6f98dc10a9a11b464c8e129be71d3c43187e90e9a21d43b282c5015a02040f080531932109471080132559373689782c48ca71d444278823015a1bdc37c8b570ade0dbc6e64573858a0aa497980c1858a0aa40f086f90ae60e0c1d591e91aa60c7419b86530e2e03046d5c08100a636f415080bf0e9e218c3ad8d0b25a205446a84717899237ca329c573058a078415486f907560cdc18e83831aa6020402984490ca603049018717098636ac15080bf0e9e218c3f4875b1c9511b61e8846c9c97109400983d10282344a6d5d2a905891c5e8e88dce8ca71adc2b982c503c20aa437c83ab066e1ab421084cb0a5d15ce3298573034e1c742638e108ae7194c38b80ad0dee1bd42b98c959b8238442a691772626384a2b9c717245a020402980bf0ea2213c4118653015a1bdc37c85731caa373c2638dc48ca70b1432981a71b55194e38b922d015a020402980bf192a1d3443a87f31c9638742a684c31c260f443294e4b8e2e48b40408053017e1d3443a87650e9621cc3998c95089202b4725836f228b05c400280689c97373c2618e218e9e218c3f4926a9b5708fc6f64c958102014c05f8751109e208c64a4717815a1bdc37c84cb09921c7438b8ceb99d6384238ec1a70352387238bc08100a61c7405f87171b560a7c6f64dab8e2e36f238ec717098a) (q (ReplayFast.packedGroup 6 0x369c689832315d1022635c86ad068607841b7865301e202240a08465a51636da0a0c32304ae342a044c36f0dee1bd437c88b915ca2b9c23186230c42119407b8db703b605a40a0875d0eb6213c43187210f3a1d9c00b826902d600bc04482710316029c67a4653801a1bd437c8cab193e2cf466845d384ce484c0ef81e1001a32bc6e08d8f1a0a015c07b832302821d744278791049a35ac1fcc1d5043d099e15681df0dea4a5435686b716da14ba0efc26703be0fe490945d185a603521fcc25b001a1bdc35a86ad0dea1be46558cb9198a33441b7862116a644f428f85f1256a32fa0efc1df0996132492d432f801a328c0748cc884cf003465782571b7907860f0829f053a366a0f0ce3d1b8102b612d8cb8801b1be40f0800d015a099c15783ab066e4b0492b426787f20034059800d07f2389a056c71703c20034197871704ce0fe400680ad1a4e34ac14b86630165099e38b800d04ce0784197c6f9055e0eac19780ad1a59099e00686b90d5a17442e991eb04ce187e967894307720cfa2e9c0e1015a34822e8c00d03c21bdc35c86ad0df2174414983a707560eb418e85d323d61ebc0c4833f031603d41dc8c950f15174e37c800d03c20a4c1d380ad1a4e0a5c94e8d2a8ba31c5c1fc800d070602b469a8d270ba212e471645d1815a34d4042800d03c2014c37c80bf0e9e1ea4694886305661e3c2e983aa87f3003405681e10d721ab437c82ab074e0eac1dc8807067d003605681e10dee1be40068654863f132c8a6400d87f202b437b86f5063e45dc00687970c3e17440d083a523d634822e8c6f50dee45dc05681e10d5a1be435b85d10cae34ca2e8c6f50dee45dc0f086ad0df21adc33085d1015a014c3294661815a014c8f586539a5648ac69e80e3097a02fc3a5874f0ea621cc43188250ff61fa442880ad1a7a12f469580e30cc234da30fc4c52299003637a86f7063e45dc0568053001a02d405d842b0986345c1d283c907ae47ac6988d33166600d4329400d8dea1bdc18f9177015a078437c861f07f20c7c37a86f722ee078435686f90d6e003432bd1eb0ba306240148489098614ba006d2c90cc6117c05680531a7a34ac69385d1097a038c32b8d1707ae34c42228e470e4a00341104657815a130c32b8d368cc71bd437b9177015a078402984c51a2e00a41eb91b91a6234ac699922b006a111407180690e6621cc3a580bf095e34da18fc31f0fe5188e3458d1e8a97377c6dc86211bd10c7e331914d07f2198c3e58717259202b46958d351a66349c071831f0a3e33dc69c81ab26210c7e0568d2903b6098431180851a56038c64880530dee1bd437c842b1a76477498280bf192e1d3c33788630cf61e3c47791e504ca1b6c18f8b570a9644aa3e5c4210f9647ac1d247cb815a34d41e884b507f202b469580e31a7202b4029844b084a1f94439873300da055c6904797a5f6367c6dc466387f2132c33191eb0d5a1adc9594663815a132c215924d099212ac0298d2b1a6a34dc6998299010a334a1fcc0ad03c21bdc37c865507f2078437b86ff0dea198c3e592c10f5212142448d890f2d1f2e33180ad03c21bdc37a86f90f96217c8bb84891a6600a40c4485f87f21fce0f086f70df215cc3d447cb87f2473433180ad03c2014c37b86f50f96117c2448029079246e469e8d270ba212f421687ed104a1e4c056805324b234a23e5c42107f21ab435b87a923d614aa3d4c0ad24251e2e682916f1a91198e056866303c21bdc37c85731a6d198e33183f903c21bdc37c8573015a098437b86f51a6634f48bb927e8cc70fe433187178df21bdc0f085728d171884682466381ca12ac056826100a634f4153922b24fe130c21580bf0e961d3c43988630ff61fa49204657815a34f469385d708421ab435a85f1054e039425580530856243c05f874f10c61fa46bd43f9815a078437b86f907f219562b98d2e87f3077c05686ad0d6e132c264865507f2195c69b4655899219521fcc0ad0996132426286ad0d6e0fe469a8657a3d614ba1fcc1e10dee1be42b980ad099610ac25580c7249a0ab437a8d29053e0fe41e7848b091a123c2e68d3119aa19c402482db0155195605681e10dee1be430fcd330ae703f40c444bba4121cca215c1ab035e346c8f58d3a87f3021422480530dea0f3c05f85cd0e9619c4439867b23b10f3e029808513421c8a1c7cd9b0a9a1bdc35a86ad0dea17c470885d718890b1642f87dd0fb60eda133c0e324a502b692680ac81830ebc59840bd8caa0e3a056c0c1015a02cc05680c11c4d02b605e82671c2e02b41734267817a372a0b8c73300d902f606080ad0dee1ae435686f50df205c425580bd095e12cc25691bf238e0fe432b826722ee147c7098da7079e4a1a133c267095e12b425580ad0dee1bd437c8e111c62122498e83d706de388c22782c484cf12bc25691bf015a1bdc35c86ad0dea1be4914826722ee147c7098da7079f0d0c689836f06462b92133c4ad095e12cc8e386f5095648a433780ad0dee1be4708836f16aa135c3028b3a82e303040b880b301821bf437f81710d2202b41e784bb02e248b40408053015a099c06086fd0dfe1a441e78573034e02fc3a688750fe61e643b2874b10e61ccc0b086f70df210aa2b9c6f70dea15347088dc10cfa45dc331442ba38e374c97287cb19322d5426e846682e3) (ReplayFast.packedGroup 6 0x40e48198ea11f363da41b781a701ee152c0608fc924aa020c14c826f03ae094c80442bf810609bc13681d704e20afc804454b8a96069c071805306de0a64968875710e61ccc0298083247a20943cf8e0704dd0c96151832506463d647b68f6b0102069c1b781db04de1e6443a87c91ec215361d7838c864b0c9473c8fa31eb206ac2148f908a97055482e4325834e020402b82a3064a418c7b6836f03b603dc232c26f24f21e6a192c2a300ae0204192836f03b609bc3cd88630f1e4792192c2a3034e0c947b54463828209ba192cea901c646f4133c15520f509862c084fd0acd08fe31f828c82834b0c3b440c1a0820c8c7b940ad81121ae435680ad23d6187a056c089015a465c19240ad84b6091412b831d015a098404486f905560ee41d381bb056e0e0c00686f70dea44f46578b8716a60dc41d887d510f61edc1a38311157d02f64398762815b0224973925704ae00346558caf053a18840608cd0811308fc6fb823f1bda0224056823f048a02140b086b90d5a47ac19e82610dfa0f0405e8463028208ec3cb82670f2e375c6a881ab00aa039c1d78d7323bd099e04291eb19f6342423283af04cd0506044823f015a091412a814085cf01fc06e8279006e023a11fc089015a097411f41418dfa0f148f582a90d721ab41a1808502c2098496480bd08c6118423281ab028235346a28323261a1e4c4128753017e0374985414183564b248f582a925320b9c0a083af190a477a0a0cce71ade36e413b8037028111968f58cfb1a1233fc0d080e7075e477c1398d04847f003437e8cb9078a08fa133c6f500b2232468882670c4508fe0068cb319460ebc0068caf19661bfc94c8c9d051a09d451840ad801a02b411f8241196d0cbe014841c864b096c122c00d196d02b600680ad0112096c12242a980aa015c681424582c209848f5800d195633146518c9f0546068419180c119a2188465740c1810a015c0068cc9065e12b405f874f10c61e3c060822703b632ba060c2ad064902260068089018232841228d2c81830304957808881831bf415483c50df203046ef8d591b920ebc2e7431f82b214aa173c0e701b6339a060c08905521bf41e28249001a32cc060831f0a990aa6044800d0a96022400684650552022412082e68adf10d429542e7801a33449458cae8553022415486f505ce132c96f42e781120034173854b848232e2232c24119890b9e044824105cd0f4e902826e84cf13245cb4089811234b4006825d194102260448ded03c3003495341df898e17c20b3c27901ba477a044c1df01124b2435c86ad0dfa0f140f081671b4e377c6ac8057075e039c1e98e4503720d0c689832315dd059e0f0808903be099c0dc86b90d5a0d0c37e83c525921bd437c84650a9635146a48d6519f60c8c0b3454b817a069c04083af01ce4a84231862300aa02fc3a8884f0f9a152c31081691b1d152e0d38db71ba60c8c6b444658dea1be42a592d925d5078604481e10cc50f4e6ac81a701021bdc37c9301017e2e2459b874b02ca21cc3bc81cd0b0e390a110c057044109a62b780bf253e208a0f0c6fd01120f140ef92c9034e020437f82b50e32099c2a6805b0ca603b406a84c70d22497c32a836f07a607843a688750f3209a40ed846484d309a413782730c4209546c646559ba635246e583af0cfa2e92329c08903be1bf41e287190dfe1be414681990ca61c5c04481df0dfa0f1438c81990ca6099c37b931703b6015c1b792c9034e0204263865510ea1d3432b83d387a638d232ac36f01021e64945826904ea33d2329cd491a46338a2a6c00d0dea1be46688caf194618841b792f084cf022437e83c50ca6153406092c90caa099c6d947198dea1be42a592d916d1077e0ef80d10dea033c93d47179a8a289467046538dfa02241e2865283bf02240ef86628d1703ac25880be8cc737241b78ddf0dfa1be41e28d59075e2cda330c751017d153637f86f9051a06642a6836f0cc2198c2a78d63144a33ca331c6f70df22cc451383af04ea3362330c6f70df235346738de7031a153c4e8454d8dee36e46718d491b9e06341d7854f13a9030600686f70df232bc6598ca3227a0dbc06041df83be363c1b780891b261bdc37e86f9078a35141d78b310a9e15346d941e1895a1c620efc08903be4b2437b86fd078a07842a6865581da015c0d380810ca60dbc0ed86610e9a21d43b2879904d209c44e28655031605bc0b580f724d1198632b8de31aba393407392f48caf12b405f80eb24a1195601e80ed0d5a1bfc35b80ab188e128422b85248ca71bf42cb86f71b7235246e78dcb075e153c2c48b8483c31bf404483c50dee1bfc25281990a9a1bfc14686f70dfa1be42cb865306de07842a789d1168a2d445988a27011a070c66c46538dfa165c6dc8ce31a92373c6e5848f075e16245bb41df801a077c65745d3831605aa0efc36f0dee1bf40ef854d89964c5a1c7c05725dd0b9e006913d05ce32ba133c54f05cd078637c8cf31ac639340c6848f139d077e37e8597001a1bdc37c913d199e3324651858916a1059e1b787e0828349bc04940898d6a1ab437a86f90112050490981a7034a1c747098d9b1b821534686851f0c4217c4708838f0bae059c5b04141828234bc5b6842a82832db438e4089a45600340ef82672426174c05686b90d5a0d0c37c836f0112))))) (q (q (q (ReplayFast.packedGroup 6 0x170a2dec6c70b7916fe36385be903b21ac420481790d620d23b8c87b0ee1204e43188128f0f218c3c347f190e647223eec8730fe11f6e3ee87da8f8f1f743e347bd8fba1ef23d3c7dd0f4d1dde3ee8776902b20bc416480d905e2072403c82f10191fe641787f88eeb20bc3ba480390b6212a3fbc85b10851fce42d87f68fd3216c41b46a1910a1a823f2c88510891f463e888528fc71f4441347e18fa2205a3e6c7d110051f2e3e887e28f1320943c442f7909e0bda3dbc84f10451ece42788148eff213c3bf471b90ea1c6a3c2c8750f091bee44186fa8f5f220437d472190fe1bea350c8610d410bde3d982f6802f1c8400b471b8e36005a267c0e100a6133a3d5c36f034e0a7c1c547a980ae2d223cfc0f700aa4852190c6cb06411e6636f91ac8f2f012c8bc46318dea18c211ac05f0469158e37b85628c6b1bd431a45658dee15922b3c6f70acd158637b8560887b018421e414d80ba053203ec05b00f9172e36785ca8a2b1b4428a46338dea18ca31bc6f50c6d18be37a862e86371b4c18d46f38d9a1bca1c0c6f907010dee37c837a815b117c056442b834e10aa006c00d12111dae0ad92e28ec71b4c8af475f801a33423aec00d199d1d6e0068ccc8e9b00346644737801a331238cc00d19651a2e0068cae8ba70034651454d801a327a0b8c00d194103060068cb8817f030405f904d21263ebc83882970102076c7f380e702e23cf413a818d04d61e7c4128747011e00c401b87191d9905c68498fe71f5e0674838808108ca3b340b8815b21550afe8b6826a82e303ec02b805d029a06e4872817104e24a040c582bf071b055c87142bf81ce01b439b88630efa07242c390e282e3076c14b805704d61e6443a874d0d1643820aec6470e0d02fe060805d02ba0afc0b88fa31d6640e48318f2b0102069c02982a306de076c06c826f0f321e7c43a88250e9a1dec3b580bf01f6421c7ea818d02de056c0a681b9071a428a1c8c157039105c614c81711f363c1c7cf8f9100fe09d40ed876282e3069c0b8805707223aa47918fd101c600c41d7818d0ea2133e96b80648723015c0d3808105320dbc0ed854d01f609bc3cd87990f3e218c43a88250e6e1d343a3875d01c602fc3ad839108c6001403285d30f2d0e4607180570102062c3af8797006209d40c680690722133c7fb47979e26055c7a7475f80ae2284032802f006204b418c8f188ebb0a64745875d1cb5174e13a875e82e3020414c90331d423f2478f836f01c60634018827502e10afe0ae80c1057e3e8c759903920c602040d3836f00a60a8c0ed826f0f321e7c43a88250e9a1dec3b590871faa038405f815b01f60384040805d029a06e42e990a3031605bc1c6c56b0392055c85042bf82ba030415f8f9f20663aa404081a700ae3f441c6879382b6419a3c7c58b08a636ba3c5c5b500590e3607d805d029a0e343a8c15720f50e360dc907d075e038c1c681cf0b0e41ea1c6c2990efe213c3a8868b20f10afe0ae80c1057e0e342a6874b82b63e9a2a6c1db01060a640d3836f04de1e6443a87c902b615347ee438d82b6410215fc05d057e015c1c68e791f2203ec0a68fa703723eec07d83af0342038c04182990ba6062c3b480bf0e9621cc3bc87648ed312c47db4765838e055c7dc45d381860114096928101520c643b3438d83b6015c041829900ba069c1b7826f0f3221d43a687c901f605340dc838d075e3fec3458ff6871b069c14c838c857f020c14c805d1f363f240d3836f075e03ec0a680c30ed221d43b2879904de0afc00885d28ed31f241c6471d84a63e5a0aec15d04ba421a0aec0c10e3a05743a9425184a2402a3b3c64b05151d4e12e906682bb0a6404181db0ea605747838f9104ea1d8e135879910ea1eac3ab415d83b60a640ae8f331fba1d7606e8275031a1d7a3adc75b04ea3cca0aec1db02ba09d413982511e3105760ae829901060dbc137879910ea1eac3cd88630f0e1d5c78980dd0ebe00fc3ae475f81060dbc137879f104a1d1c2318005011d1d5e14c87568ebb062c78980fb025a0c3418c8fc3006e07ca3a9c75303b6020c02b8299034e0dbc13787990f3e21d4412874d0ef61dac3ae846302de03d412e829900ba3f740ac80e7075e07340a680bf037215ac862475d81da062c4e2827104ba1d6e3cc88750f560a647ee875781ce0ebc161475384ba3e9a231c083034e0dbc231816a8e3b40cc7cd8fc9075e039c1b782990e3a41023a7c0830efe1dec42788750f3a1d94924471d8106094480481d704e645b41374171a57e09b2060c1710182119238cd01b04a242aa232c25d215503060608fa32072418c7b68081034e0dbc07b80570546076c191846487f3069c32b92c5038d030614c832501823e7c7b581a706460fe483347178c9612821fcc0f700ae1d7c02b825107f2402a060c29901823d6419181db0106015c8f2878f10c61e6c13582730cc73e5c1288fa68183076c041829906de09bc3cd88630f1e015c14c91e504ba030232bc1a700ae0c8c968465581ee194e02a91f6864b09748204171864a41348498faf1d9a3df407b81a502e23f9a311c0f7034a1ccc4398757070d01b6071806d21c2114c871417182a2038c02b90e1027a438c3ab845310e605c230fc02b0052086c8c081348b9f1a2c25885890e9621cc3bc87fb039e0af42744325864a) (q (ReplayFast.packedGroup 6 0x1943b2c733244e21fa38ec06d04ba1c747d18eb31faa2cf43b2426d81ee09b259ec15116791d96070819d0eca2cf63b58f6c944b162c0e4476581ee09b40198253201d1c7612e806d0e3a3e7c75480e30ed63dac0d280f71fa21d940a8825184a22282143c2870e0d1e7e3cd8a25246a0c743cf474b87761c1a38ec25d00da21d43a5871d1cf12cde3c78453075a274c4e28732966700ac20c471d8ed63d640a889090e391d2e43a832500da1d2c0ce80e703b6015c3b58b3302a23e1c59b82531ec92cde14a808304e600cc135887b0f36241c5e892dd09ae01a2599c2531212039c8158f650c46274c229902c96630a54041826b10f61e6c4838bd125ba135c4e94a538012109242dc58703924b1409e4325864a3e6a3e4c7f123f9187e0ce81db00ae00f403e843f00b61f241388273014e062c30f885b14a5187e05380ab1662128438183c70c3d2cc61fd8405080e2b940998ae7804e086a572c11303fe00b242dd02b095e116481347c981ce0a54041826b120e4b7486084af08b242e23a5c875064a01b43a580c5018603b43e4814f10be0d8c1d447c9808a1dac73380f7033a076c14a87c915ca217a3e4c3ab06da0dfc0a082fb0612062c096474b80da0c9443a804501ce06740ed8057052a09743e4814f1dce3b94041885b0b1649143f892e90ef209ac0e482710e951f2603688750ed6097473387c915cb054c7734abf856619da3e4c06d064a21d412e819d03b6015c42f87c910b63b923e4ccc30e6e01140738295010649143f892e90ef209ac137827104e60db40538e970316071c3e483ad0c3e1c1a42dc4ab096212bc2598ee91dba3bac0dd806110b5294e0738295010649143f892e90ef21fec13581c704e209cc15e80ab2056122c2734a278ad604f4976816c944b06743ce877f13ab071c1d683a290bf0c74198885f1ccd27463dc830e938b076c9088c93043e09bc18e836d074121d67ee806d10ea27143b58f6102aa3fe24e2c875138a3f724e7c25113a5271648482531f8505060b5814104dd26868aa821a92c72f440344943899224de1ea843c9213038c14a82730aa1232636986cd06d522e61e58426910b18fc1454883836e220607d814c90ff069407b813c90eb21d4745487b852a48dc135487584ba3f72439c3d508aa106a435c7fb09c9218e31e870690c345642e0485f8f52473c3cf485b85660352429c8190ad6154a192cfc900da0c9475090410ed63da40a880e70c46274c82d845320b9213e1ea841a8f9f054407b80650e66489c1c347c987760e8a2a8c1d7006609ac2a880648f5700dc0eb8797811e4af413546538ca609aa15fc08304e6075c15f47938aa201a23a8c3db07b21b0230fc047050e187c055863d126e0af44b1461f808e0a1c05586430c7a269a1a0c2b3075109b603282518e66489c09e40bf83e61e1c3cd406d817e09b40368fa320c6424c0ed829f06de0c7430f406d80da09b405f834120e2419c7918fd1075e3e7c0c687512016069c18e82511d5200c421484cf1ed6053c07d804b0632066409642519e463f441d78f9f031a09443a8c2970cc7037401b8279109d0e363fc87ae868309b40ed829700da02fc18e83411e0e09d4135879b194e1ea21a0c1db052e0d04137826b06de09d479e406d84da02fc18e806d0cc50e2e0a8879e80db0e2c13680bf063a01b47cf90711d52069c7e884291ed61e4c3a8838c8ecb094c805474b8316029a1c6c31d08523dac83883af052e1d2c10f800703aa0e34267474b863a10a47b59071075e038c3c891fb0efe1cec0e388a1071b062c3cb900a80db09b41c580bf063a1d2c7668fe70f5247ec39d838d00d91d2e0ed8297063a1ea43c68791120e1dfc137826b06de09cc73c8f911f2e038c1d7842903423d643a5879703161d923cbc0fb008e1e5c09683190ea71b9c19d438b84da02fc18e838b0cc7424c7d19063053e0dbc0ed861f84de0d063cd8ca7043d0ce619c86b306810e2e1c587528a9709c424580aa88cb498c213438b84da0a5c05f831d03b61ea43c6890704de09ac139846506de198a136c0bf063a3e6c826903320720dbc14f838b1e3e09d4136879d25ee1eac1d78fc887173e6c82681a720660a7c1b79039017e0c741928ea10a963da402e8fc9075e0e2c3e48907008a03ec137826d03a600440eb8271005a1f3c804818b015e187c18c904080db014c03645cf81d6173a428c1a924011e3e029878e857f0a5415f461f803e187a427c07f2475059e03f81669097015c982484580c2458a1e7c4b5079d1c9602c87249087067c91145278a4e14a2420c3dd22c9118e14f8462906f0394715483589624bf2417c2991a1d11b6042846c82d30a8c0b4482d80c246da1c3c19f070d10a60cf8428904f12bc8da4825853a294a034c05300d10196029806480d7014c035406780a6019a2e0c6c70b8105ae040816a843f015c10f409380fe024a135c08304d505b6040816c884f0164213408f80fe023a234c08508d1109602c8424885b0164216416f810205ba111c0570445089e02b8226844b015c112413d80aa04f209fc055027d04ee02a813a88cf0214233446b810a11aa048c07f0121025603f80949047137c24943138d960c4a288c6c90a21143e364850e8a1b1b24286426f810609ba378c6c50de1142e364850a84db020c13645c38d8e) (ReplayFast.packedGroup 6 0x5040328fa705560a741dc824b1f2e22840d48733033627120d4c2ab053a020c02b88a10e661fc44e2876903763eea032c251033a066c155829d03b606a4789803100ca1ccc9088c930f5209bc18e836d075506a612880ef0352067405d819b05560a741428ffb00ba194c30f84c71ffa3fdc7f885d708921c94488438f88aa10f2128c4d104a10dc625887f084a309441c182b71e663f743a38df5226d09460ed829d04a209bc1b682ab07720e3c12581db053a094413587970106015c3a787330e721fc44e2877f03763f0c1b88f650ad640ba3cbc03304ee3c043e78f128e9f228403280311e31134614e84d10e66076c649826b04e209bc1b687390efe48443d4831d04b23f740778045014e062c4ea465380ba06dc06a456b839203dc51344d19142096412790128283050403682591f4d050607c8b5700da050407784d11e7a3f9c0c6829d0f2e406c12590aa8aa34b4c04844d1970a0a740ed836f04a209ba231c7cd09d50e860ad812c86e33c640c68fc284af06e40a64141970a2d5c07c829d03b6020c02b814104a209bc1b78f3d0062019439987350e721fc43a0877f1fce063404881c909a24382128c29d0106015c3cd890717a2329c96e806513a624442558035006210fc21185cd1e8a24dc7a4414180da2d5c07c825104ae42ac12b829d02823f9c09c82b7008a029c0c5846306e20e82267c63d0c690dc614e81db11421ccc9088c930f52244413786db06e20cac8ca83b088c7133c12580332035095e14e81db0106015c1b78b6104de062c3cd890725762f4465392dd114201944e98911095600d421f84230b9a408c49b902684a30a740ed82511efa0dbc5b0826f03161e6c5e888a100ca3d94018825684a30a744ab91bd064642ac07b82510743092c80d4257a5763c020a0c2710506154480d40f996ae01b407c82570742030c07880ef1cb63a2c0c68463033a0aac14e81db01ee05041b683a707723afa1d0c25b0742118e733876b1d7d0e8675f829d0742396c745818d0f2e092c74b43a1877203dc0d282ab053a076c041846302820db442f83a103763ba45b6885088c703dc0d2829d03b648941388652871f06dc15583b906620e82142c19d034a3d8207ccb57053a076c041805700da03e407880ef1cf23b347458e5b170a3b941b7818d0e9e0504137816b03920014483873f25ba134404840f980da03e412bce7904ae3e9a07ccb57053a076c041805700da0a145c2838f0ad633047668e8b06de118c3a7826f01f207243ce890724364b7443b885302dd15ae14e8797049a095c809438f853a076c0c5818d1d163f9c01f836f04de1e6c91a87870cae3d8407d8159049a04b47e1830d006e09dc0f9428596ae0a740ed808300ae01b41428b8516ee3b34745836f071e1d3c1378e6703921e74483805d24364b740b784ab0ad63ba40dc851f01aa3b7415684bd1dd52dde12d806c850b01b45ab829d03b6020c02b8285170a096c766836f04de1e6c483923525ba195c2558e6700ba03540dc8ee916db12c47724957834e06947be428596ae0a740ed806d055a2db47668e5b06de489413782850f360df4319923512ae195c733815b1d7d2db6156829d03b6015c5bb8b6d1e992dde0c58b76970b069c0ce8fe696ef0b349424b6d81063cf47a8836f034e12cc1e94b6381b200c40324b6182d61ccc0328005000e118a0b5c36f053e02f4649816b002209ba0b5c36f034e05aa5abd04116ab09640364b53874e2d461d48b4986020dfa5a2c39701a92cde0dd861e966304bc09b80ff0635242633b86750b5e18d243dc4f5235d21d62c584e48f570f2c21242678cce0352036c267210e099c03690668f3f1d4420d474780620634267471d89962afa30fc2b322a1134e2d48634864b18e431a406d84ce3e9c19281db052e01b413a826b25d21d1c06e808300ae099c43a819d031a491404a90c109a621ea036c26700da3e9a136c9d322921392036c2671e6621d4192826700da09b475f861f0c47055c861461f833a187c07382971ee606dc38e80c50c451c760ed8057218201140738b3104e2029c0c590c30cab114c2c589d318fa0722311d0c1166e430a30fd0c301ce188c4e98453218109b643a819d01ce0c9414b826700da03b4136814f0c3e016c04180571ee606dc07d814d063a1ea48fd86552489187e0a990c284db21d419282670c3e099c1928875052e09b40ce80f700da039c04180572186216c86291ff037603b402d86558956035415990c709664302136c875064a099c0c5928504e209b430fc0ed0c3e05647b9426d833a0a5c0ed865504d5099e036871d04ce09b23cbc2770f5509b67d18f2b04ba3acc06c80310ed63db40d2826d02aa4282133c71d00da0c9414b826701ce1e5c7cf8f0703b609d4135879b17a21dac7ac825d1cf200c40a880648f2f1e7c3cb8f23121205445a24909806206346e3819d01ce133c0328733017a1bec3e3876b1ed603dc214911502d51e5e14b81db121200c43cb49098ed63c040a8890904a63c623cfc79f04ba3aa259ec49101211e7e3cf8b3d02a60974773479f8f3e2cf612e876b1ccd1e7e0ed829704ba03dc0ce80e71cb609d40c6826b02820db43cf479781ce063413a879684cf3e4438e806d10ea3c8c12e8ea9167a099c5a24b3d84ba3aa406e8b3d168b1dac7b54b3d8062))) (q (ReplayFast.packedGroup 6 0x1bc22e3c0250032190c2e38418a05f409c75e44bb802a001c25d502d85da392a815c59d0b79409e224844f2165408e39992090849406e3248706a027018402e84491f0a05447fa500f8dbe3fe2805c06100be016c22384531d3d40266758d209ff747cc1634fd5819a0324030805d1faa16027fcc06100ba13d42954ff19ac60334064806100ba160436f8fd589fa14aa7e8cec302a63982769c05d00b639b41918ed29f9305447ed4ce98c920854236cce9063509be21989070c4211b4137854906da06227e1c7390fd61124212800900cd1c9639282209f770f2c22184249f7307547d7c2a504413e9e28a813292c713944b187fe9f4700f4076807c9f3f457421e4f9b899210f27cbc0c7018a19e27c3c49b1edb0f5c2404f6b89fe0f943604f698aba4502113c29d044d3d9618e832307563b3a7acc4710f393d46209804b0b953d3e31686c09e9b02947a4c64b094915ce2b981988c5b131431683e509053d1643388330b793cf637c87069e6713d437386c09e5b1b841aa86f29e570fcc78fc59f0b793c6637385289bd31a5c34c8de89e0f0fc42de4edd9dba1fa42df86950d3a49f2780d1a1061d3b763dd886d061e1a648c54ecd833201140554ebf88f2129a759c59d0b7a124c754c7f910713a862d486309d2f023424cc7210fe61262745c6e70a4933568c1881719aa0c42411c38d104539e632885a50c49399e32580a505190cbe00d832e9cb740c482086212091215e40b88569cb3167c2df8ceb99d620ea72bd183061d3956362853d16ad39368d291271a41392e36d85a52255391e1fa915a9c8b137433f4e438b3a1b1c8954e4180f6057a71ec3f50b7938ee403850a9c731b1471ad18d1c63219c3784e2f8dd6369e6d388669c5b1b14715c53316ad389e36c91289c4716fc710c7e90f75387617683108adf1b8c2b74d039a061bea70bc6c5192f14cc3d7887d100e325a709c4610c49383623085529c1714d4703c4ef0a1937d62cf826508c218aa6f9c4ef0a6a37a6286880f86221ef440745dd8bba1b026f3c36919ed378e390872d0cfd377e3908ddd8fd216f242cc8590e4137662d386c09baf1b6465f4dd38e62189a6e7c2f506e537362cf85be8aab13bc89685549b5f1ef46d74dcb90de447a177c2ef22ad371e27e85669b8b1b4c3834dc38a6635ba6e0c4ef1943328443e4dbd9012142a6dcd18d10a936de3628b569b671b7c38686f29b5f21c48c54dab828e13d428a85290a56131c1c74da78d9646321b9c26510ee0c9c1b945f787b213d420e85f7082d0e3e1ea838e897312e41e885d70859368e04284b70fe1367e0ea81f29b37364c88485891ff1364e2c2858b1ff5363e85b844f219136366478a751ad62e9a6c4c3f322b5360e2e18d7ba24e462a6bbc42f0059358e02e8d629ae7167c2e04d6f90f2447a6b5c2bd226d35a65cb911e8f9f1f3c2124d658c6e18f424047e18a8e1f8439e4d6380c214b26aec0311ab3123c0484d53809604ca2f6c5ed046934d601b8d349aa345dc8a0863d0c6135361bc83a29a930aac1d44d458e361cd26a0c04f005934f60eb8277259534ee2d886e50d8134e606380c50ce934de16e864b013a0a32135c29503ae09cc1354d35891e09e40499239058d34ce33e82ca9a0b13046824d31833e48cc09f4d2f87060dea696c3a706f22d4a3ebd1830fad34ae1c98d2986020dea693c2ab0755348e26591429a4316742df4d1f85ae0f1a68dc2090635344e3868706826f03f40c04131826e006c0984d118d9621da687c4f7235d343627b85149a1718e43834d09899619da682c3dd0879340e3bb81929093205c4244cff8dee1c1a67dc7090e0d33de36f86f299eb14c420fc8090a21105620a801f083d33ce390872d0d0533b61768ceb8f7a0c3a674c6bd0b95339e364912c99c31fcc24b4cdda25a271266cc38d092d335634e85bc99a71a9441985bd0d36142a314c8770fca18a2668c6e70a5d0cf6373833c999f1c3c3834ccd8e1e1662664c721100618aa662c40d0b9533063738147067932fe36286ec997316a43174cb788f21582659c3e90a2932be37381470a5132ae17583109947201c43786ea9943462428643778d3e0dda64fc71105ca0f1a64ec8670dd50576367815c99331c443834c9790d2143434b86ea992b07142c74c938d2a16f2648c5ad0b5600b2642c38d0929312e0bd8c4589fa158a5d2c2d11c5d2e5e95c83b2970f0d8c1e3476f864e1dba5c2c7770df52dde40c89c496db1b443834b678d8e21da5aac08500fe2d525b0c085010627525abc8790dd52d5626f84948323070c0c84a2790d21baa4eac59f0c552716277855692af021425c87f090bf12145b3848890a7039406c80e31e5912ee21384bb00d121462d7862e8f9f12ec03347a9807a02a23cec57d0f3713f42b047978362040c0c0455b8ab644823c5c10905f606023b4c15b029904ee0d5832302751d3e27e85750ac1188e06f80390922024a269c63b09a5092e052819880db00cc034406580da0194311824a8e8f16dc3c5462384b2188c7ee46578b721b022b5c2ab05d113461f083df0d810f4e041829f06de0f4a142c3230cae473c10f406580ca092c03680e104b23f72128c4f50a29092e036825b04b23afa0d4c25b1d7d01960328b5520cd05060ea88a12366087a07cc2f9063501965ab806d01f2) (q (ReplayFast.packedGroup 6 0x20c2ff890f0b4a332281cc64d0e42021404188030c5616942fc890ea0171924322900b1201229648986451149228e26f858c8f4722dc365838d0e0622dc44f87a316aa166445148f78e06166247ac6b306f5228e03f808311ee18fc31d88a3207223d2826d18306252d860bd8ef28f47227c3d1873116c222a432489048e631b2c39847a38d9602140418629010a01fc04187a304fa19f4642489f913e191c47348e38f4609f244fc9050d96413444f863f0c96238a826c08300fe40e60f7901384fe1e9c36586fa913f1b2c44f863d202540a6180833aa027402c45248e391c6402e3988b609acb3594318472585f60e0225dc4bb0e493ebe0dd85809f13012c09a4f8587ea35ca5fecd210b7e167c5fe4f8397aa19445ed4f658dce147c19f4bff985a0fd45ff4f458b86215c340461f80b603b430f4ef583aa0a8c10f47a981da1ea24dbc03f01f6056409749b5936a26e41fa89b69de713dc2b14ee9836a04da769c6c10ea23ac62d9802c9d571c443484467879a12342334ea786fe0eaa74cc5e31f353a56085855f031112e626184b89cff040c9394e7d8c7a16d423b862e917f1c3c45f4e6d803e0f5c7b582f91f4d1da607d832d0ed119c60db83a88cdf19bc06986709cd701240534e658086116c03e4dab8dae36aa6d7c2ed225536ae2ce8f452315358e2eb8fae923b1b8c30d491b89de142a414c78d043d163e414858e8f0f15740c1466389de1cba047c27903aa0a5c331808f075a1d0c3c38ca71b3e087c186831d06d5023e13c808e92230af41db490b835639b247dc6e30a5d024e13c809291df1c9c27448cf83aa087a465c2652229222e030805d0d761abc29748898d7e210e359852e8e5f1cbc2854019803215a46b14685a3420c42214d2770e31017e22490c880a307bc1898e210b85006600c805100be16620a0c29d122103263738daa80bf018402f80c91086018412c909d08a6427a064c4490896246c864405f80be0504224844b20be1c4c06580c900ba3ffc7c48429063a0c8c1d490e88283018442181410d09210e85e84d788a642ea0a0c141052e2224071806109ae094c81444d782aa114c26b81ab2611135e38980cb0192018486d83a906a6224a0a0c2971112038c38980cb0192018426b88431fea05542298141063a0c8c1d490da90870a5c44588429113018402e8f8508a63e0a26bc29701c61c4c05d84d71196222446748cb8e26032c064806111963fd40aa93090282436c18e83a89197018402e8f5e91130a5c071871301960324030805d075e436c1d4831d085205040ab8f8489af1c3c26b891c80a30064030805d00b623bc0288ee10d0a3b7c73282531d2a07542cc87130e1e09647448eb102a603a444988fb075e222426b88ca91f7016c03080cb01923b2c1a983a880a323bc02d88fb1dda12bc1298e990b32017c02d8ea503aa017473580cb0192014438982591d1e3adc0cf80e9052e222476883a9063a087c653888b24c9222614b819f00a20c8c1d7821f111247ba47dc8ef00b601742238e690b321c4c12c8e8d1d6a054c44980cb0192016c46783af06a60ea476748ef80c2016c75e8ec3088e3b02475c27911dd22fe3228706874b018402e83a491231b646d78e1c910f1a641884019803223ea342c06100be4164805905689c71bac35088648033160c271801900c2016c3428ede8fa31aec357852a8d0b138c00c8ff1019a032c064805f00ba016c6638ea31cd23bb429e85310fa223ac4858ff90bae1b9c77888bf0cee1a247b286851e79138e00c88870896138c4484e6d85464c2248dc259214922467f88922910f3fc4443853d0a6214fc475889102463fe445986e70d9622fc45ec7b91c39221e00c806121fd1f4629e853111d61b8c7fc46b18e223cf232fd19f0625171e018922089c745f43784169888a42d200cc06100b605a400c8ebd08a642f200cc5c708a6404c00c44d588f218ba00cc5c7089e114c0b484d509c610fc4498061004a006487b8ff50d62197c20d46b180ba01847c2805f20b2172481488a10e66489c1c3800b10860a7483b465f80c2017c82c805d1f0a032c0648ff90dce221c1b183a921b9171e0b4806100b6171c2c58e888b8f05a402d80611dc112e62ae8580844f192c05284a882d313840b484471fe2246c37888670e52246a0b4c4e309b6135422384490b8e1c4434484e10e06089c0b484b900be016c75244b989fa152402d865f0aba3bcc25c8ee68cbf032c064806100ba016c77a852f0bae1b9c37183a91da622f225cc3d10972196c233416989c2138c26a84470892171c38187110d12089c62280c90196017c02e805b1cd63a947ea8e7d0dce05a41d48ed084df1b2471a4227819a032402f805d00b6014401285811d4e39b477a82a50bae089c73f8081034a1d543f787d10cbe187424484b91dd1089e06680c90b02016c02f8ea71dea175c030805d044e3b4c137852f0dce1b8c45e426f80c2017c02e86b10d761afc2f883431179089e01080c900b6017c7538ef50bae0a9406680cb00c2017401283a91d560c7437381db044e14bc3c686bb04de18c42448ee88b8f171c02d84410892111c76d503387a2119a698c1a52401171e0128019087e171c305841a8b8f10fc2e386d120661c1a443c05106460a8c4438d30a0670334064805b0dee16043ae4da79b4e) (ReplayFast.packedGroup 6 0x1c3c388870911d2058482e808d16f6063c5f846298d9218a292fcd3d0d921bec3de87af0ff2117c92f926aa4df0234920905ca4d749a4046849707ea165c70b8c58a4d32fec931c1ef0625497e36486fb0f7a1c3c474816120ba023470b831303de2fb269ec6c914c618a452240bf8c1602fa54bc6e31bb118a61fa82a18b3e377a13ec8170b7902fe05f88f504fa167c364887d102e38f4556427d8d92117c5688aa5142602343d787f9092e0fbc3098a9681171b240459062817f23d41b6845f04fa2b4c556808b87ea1b243d7887d23f21fe440b82a1092e3e14046808b03ae02fc69e427d8d92385c83186290df62a945098ac50c9e1e9c046870f04fa0adc3484ced99da1bea92ec9c7137a27844fd8e4783de391a814c30107260e0266cc6e520512b363648a17159a2a9c1fa82df811a3362168c2d105be0ea292dc6fb24b31ef43ed81c324a60edc17582b7248e0c3a92bd2530df5488e16d828a9933167c71e48f59932312c16f82d124ae4394421ce8b108614941d488f485a3031406982d109060a3400f80a885bf1c4416f923d05160a3402380a9018a488a92bc6bf0abe0dfa92ac2db2145494e3bb87db03860dfc1bd8161070606441da8087056e0a32928c7af0f720c44403869f0a1d493e3d78807228949364038510a4933e1416d924783da0a2a922c3e50b71490e0f6830ea4830584622523f8e1e3cf291ec4c50d2145b6282817f0ac53ace26d8eb2a0cf419c2874de99bd238ba8a6c4db0925442637c83011a7543961ee84c109050a1e3058286a14708341454b5187ae428a558c18316a10a1e8a882869087210c5584ab586020e7c1bd428799320a1c068848907c645dc55a8843836606dc421837e956b034424483e322ee2ac61bd837d0d6606c429742878df233ec64c8287229a0df41bf838306020ea4168828b03da439455886cb186a48c46134ab1a18a2ac49188ab4a1cb45b487286c9246244228b6cadd0d9248c4569514d99320a1c8bb818300520c24244837b01a645b2143c6f90e220b7c145828d229a0a1c24486ab005248de1bf923386f633460d9818291af006446b4c9991d205f464c855f2466017403080cb246e0dec66883a8a4770b6c146523791d2018402e855f108548ce23888e902fa05fc23a9224a463167c9384f0185da3c02917c2b30d2148b65d2802d2453028c1465225974a0a2c14680a303fa00b264cc4710df23264355837b072a488e95890b882170f8c085915d091148860638488a433070c0df8990a42b197c3755213a23a14541eb920f822a00b24b0c96113ad481e4b78bc10a8626424b7c53d0a8225ba902c0d10751480607e92010059478e8f18182a40707b48ad520187ae14528ffc6c50d8e2b4267fc6d119fd47f6206851491bb006446e43518dbe0d9c8bb83510a4a14b427f8501091247de068814ca3e700a400f8132a3df469456c51e98a661bc28f2c2ed061d477634f8556a39f00948e74b258d9a1c2c38349a7934e46fc59251db89fe00b28ecc1611389475636c918aa3a30fa478f51cf819a12228e6c6e30be10bbe36582eea393201c41c51c78dc614928dfc1470a592f0e29985371785221e8c6887d10ce460c443918aa37b3dac24451b78d3633228dac1c303292e165c28194a35b16746ef48099012143a423c84710aa19fa6d7c4ef1b5d465e36f8524a25f44bc67951958dbe1b028c3c3e300521b3437c86df0a5e3dac180814c8cbf197c433517d805a0c248bcc5010d8121262cf88491e5545be27789c5230e142a8b6c3a922cb14040a48cd0a2c70fcc8afccd310cd1f5e70e87d7076d363e6c78ec299f71b3467d51518e1e165a8a6c4c51d5545162998510a27b0b741484d138d9a344a424c8490c5544d63288c2ea25f322c2708bda88131024254512d8f7a0c42884cb9518f6316459089ff038614cc6b450e5991a43866318b270a661a161768685223d104620890c7842e172a862c6c50d922ada85cc2df1d5542ce20884a8a1571b2484e50a3841a172a850cb85031d22be00c88aea13b1ee418950938a6214cc5e550878a6214cc5ec507d87e635ca4b0c1c112c1234e00c88d2a0f7070c270858e831f070c0c7507981fa04d26b0c2d90521357e6af85850b16358283bc6c720c541c68c191890a1a419e34f8310a0c7167c664505d8d92340a82dc6d91505416636f8714a07346344338e53a23e2a0a6afcd5f0b12394a809c5310a662a724b1c0e512c52b961078ae490b7068c42d465581ca19521e9c1a707a51e3e072878e9f8703947e1500b89fa32ba759c3f11d6534ce0758d32872303841c8428585460a121e7c0e5079d024e01b80929e671b447994d9f8066367a59ec0df167920d60748834905f039c4174467895a119a25cc1b5097132e60da87868bdb0ac42f6491383760d020c2c6f70df2061c01486f5030a034424481b3011124063629134914f0bec1bd47a58c7632e23d1c70b19ed0d9e1b38db28ab706d42ad427f84fe18e43d1863b120222dc31f88a703de1e9244fc04704351e9603f80832026229a13fc8b70f4609fc44f848b0d961e9481c88b70f46244a25dc5d70975244e82c827e91ff05ec2b248e98ac6229635f837e8f4b09fc365900a84ff227c042807f0106244c452864111fe07bc13f87a50ff2125c1f483f504a223a282cc6cb010a)))) (q (q (ReplayFast.packedGroup 6 0x142a00bc0170116117c13188b50d920ed463d8a7503de21f443b9183103247944e28b2d02c22d2245ac6c91882314c6218a550c5314cc0f791188c131a6418742638d922b0c5718eab10ee0c0440c826285ef121406980d10d92117c17b85f390ee20644e2816116a60df21b6cc7b14ea2c6c60642f797d6310c58d8a5483e323d450d40178116005c0f8828785aa0a1a0f8c6c922ee121c1f181f118f6303443e8817249107c60f88c590c522fca0f8c5331c5e1b542924017802e022c22f89cb15a62b0c5718acb09de14cc0f88aad05ab0b6c73341f187ea142c40587e90fe63e1424b81ed010e0a3a00bc60b002e07c456e86c918ea290453741f18c16022c0c58287002e1b246268c75180e13bc1fa8808817f14cc58840178c1607c40c580bf050e005c16a86c910fa205c9188f2b03de28f43098a7485ab185463d4163a2ca058a0f8c3b5002d058e180837f156a060a05fc08b090a121c262802905aa0344069818b017d005e93e808b08be005c1d681630b3e49fc0f84263a3b20dfa0f8c6c910ee20645618a8309de271436c912b02c20bac1bf41638d9221f44348ad30be6182456c8a9f0a6e469200bc18b0d92022c1b6845f14422f0c143887d102e3cac00b85fd153d005e50d86c920c6098c43b881910fa205c041859f158622d456c84ef138a1b5c93c912b02c648c478f82f703e20fb400b4bc383161214558c48701a6034401480bf830602fa510c60b15a526ce8a88ac4817f2ac41be408b811602fc3218645189626cc5108be313d2292c04686cb0f5e1dd4474816103252b361768a5f8d962742510c9b3011602fc3658641184e26d43228a4e93672ae4045c0bf0c864394320864508be312c045925d0c86190432286c913662b345208a2093672fd49378a5e8117117c4d9808b16362f0a407c80f0a212f0e05f8641189627fc04589b3011a41740b088e88117022c4d980bf0c8619049344ac7a49a20e2507c6c924a126ce05f808b0c86439432286c90f7238744748a230abe3a2a045cac7189602fc322845f06da190432189b31426022c5074ac788be02fc321864111eb2ab458d8ad28d43167436b91288c570bb436d86a08c0f14cc56340bf817e181c62589ec8c0f45445e1860717861b3c35880bf17062f0c05f88f50c12117c3158e209cab0e0c8ce462b8d9630d45278c1d18762eec0e1853d0df61c8443e8e550fb61ef440188690d2a0edc31582732235388605f8ab8978723d405f89b89403388418949b99572280461a40bfa2a202fc30389b88b1f07142c749b9817e312c5e18a0d0be626e25e1d15117853766372833e978702fc36786b1178637643038ba69bb343845e180bf0c121b2489686070df21bec3de8e1d1bb22c52896c6c9248137661808dd8a1c32f0c05f860715c52f0e05f86cf0d622f0c70b8b8e9bb31b3c6ec4bc3817e1b2447a845f21c2385c6f485370c122f0c51b92950df60bac89650e1a1c202fa6ecc4fd1d161b9c6ec8d04a1c31b2443e8869159614cc8d285f315b1402e2af86c09b7b1b9c6ec49e5902e3caa137c6c91b7902fe13780bf11ea43848058c4b138e26f450381ef13ca0fcc30989dca1c309bc05f88f521c2312c4e589c103de1b2491850e1989618544fe4f019e02447a137c0bf22a2312c137853313ed3aae3648a831b862b2a0c8c617153d02fe47a8191017e3aac364900b14821be467d8a6ca0171be467d8c729d573aac8a890e09d57385c6f4853b22a2402c4ca42d585ca3aaa05fc8f5017e0644364928705aa4a2c43e918324c63874511528b85aa1b2443e91831207387459042d58d92117c16a887d230634ac48192630c2a28ba481c301252a185453a42d588e21be49459293253240a41c98cfb02fa240c16a83c4a53318545c952938602117c94992958d921bec3bb887d23060c4c188869d199209dc1398193226e05841c18380a5271854530528b8d921c3c38887091726315c920c6fb0eee49040c7528791ea06441dac6c9110d064656e8191076a1c3c38486c910fa21a45718acb0a66394a0c8c191076949fe6958a8c876b2b4c1da927d8c2a2b8a1dac3b50d9221f440b85fd1e562a7a1dac3b50b222b2a1dac6c910fa21a429991ee83231c4454686c908be2b4c83186fb0fb61ddc474816106020dec1c1870f14362b2c0e1819104ea0ed2711ce2323c949ee0f782ed1cb149e636d92758d8e1bb2754c4971d521702935c7e91e3d391e36b918a9c571b2c4da40bf817e30d430580bf11ea280a69ec047015d280e55c8a018d96293c61389b583de48c205fcc4b11ea02fc4e589b513c226f4723860b13f52796364887d102e17042ce85fb140126d630589b493731b2450189f70dae38aa4dac8f5189602fc4da845f1a7a27924dac6c9137226d4150525f83de479269ec9ff16370fd436487af10fa418c3fc8817092e09dc7c240bf8c1623d405f8d3d21ca117c3648a2124be023437d87af20ba1ef43fc81611c3a125c1fa8b491635497e5fa8a4183de4272510c6c91482297c1fa87b90f5e38744038a210a1e13b47454d3d8d92117c5538a17011a2b343d787f9092e0fbc3048a98817f182c05f88f524be34f436487af100e1fe437d877708be49ac934808d0c52417424a819502c2158c2cb84ed0a1a162c30a8c56a4d31b2437d87bd24d149ae36486fb0eee) (q (ReplayFast.packedGroup 6 0x1b2c37d87771395284e36589b514e9273602280ef014d272e5068c69236a2e9a4e4c1630c1631ea4dfc127005a0f5c4ddc1970951058e00b81630c1626ec56941638322005c0b1822d119b1b4432186b082c706440b1889b845a005a0b1c9bf002e06440b188cd0b3e1b1443e881711361b1443b881908be13b435f837f02c2155c37691770da21be436b86d918922c3c27a8301221245947998127091216cc8ae48cd802e23342fec9030a2a1afc27d85fd19a20dfa466c5bb119926fe00b89bf0c861b4491f49bf8322058c4df80170d8a473c36886f9138621f443484f5023a21ec28a8127240e484c71791a5004e0c1c36a8ed318e1270e2068250937f182c4ff4163802e058c4ddc6c5136721f440b859f09ea226a2fec6bf09f213ec8f1838082c7064400b8163045b121c1eb83e30a29058e8bb80170da2190c1168f3d0e1e17f40b149038c86126c91d48f98d7a0dea0b1c18b18b22e5492c887110f62f3429e911f02c62c822fec64324a908b600b915108be182c116447186023cca116cb9514c6316436286fb0fb621f443491830df2070c1db887b12062f341808f330a7a166c88d82731991064600b86d109ee2d842b18161045a1ac432286410c86064423891ff13922aac3958a1888e3064400b822d0da21ac4320864516c21b2c23889bf13fa07bc43e8e5705da34ac4e644718322005c11686d10d62191453a8017045a064471586cb09ee1b4435886430c82191422f8a6117f2023428a872107d233820c8c01716c217f44e585fd045a005c27b85630da21ac432186410c8a05840c8847091af14541f4836c8323190c556859f0d8a21f440b8f07032111c636284711a0517f611680170bfa1b4435886410c8a2d84466c6c51b8517f611685fd002d225e89386ea8bfb1b1427b85630da21ac432186410c8a058446688d71a56167c362887d102e225c4da8f070bfa28f246bc6d10d621914362887d10d226d47238a68919b2fec3958a62918f0f5c459c04d0831225e5fd8a451606167c0f78e26912b38bc36b8c5e85a31b5c600422d8c16005c5b082d109ee158c11688950d96225c75586cb1c4213dc2b1915102c217ec52d88ad83de2266365909c912f005c5b084f70ac608b444a915117262d844fe86cb09ee158c0b090a118ad22560b0915113922a2c8ff90a1159120e637186c08d1f28046b9422d85a2005c44a868f112e005c5b084f70ac61b1441c887d10d2205c4ff8e470a2a0fa42078d73240207b44dd8307045a16cc0f54897912e2e5436284f71159225e36284f708be21f440b889722a21b1427b856302c21ebc3ba887d2306064c0c783130622295c34e827719911a3e00b8b610d1e1b1443e8817113227fa347c2d1002e13dc2b1816122a21a3c45986c5115922ce3628b79145a1cae3d7808d0eea064a347c6c5002e21f43d788170eea226427b856302c21cac5f6868f14ad2256362801709ee2d8444a89c3115b167c43e8817113732cc2de4895802e2a34362887d102e22544d9889989ee225e8e88514912b1b143d787750e5713dc2b18161031d1a3e046819288e32a940468a1285a31a3c168847108ea191400b86d1247e13dc2b1817d22da2d8439586cb112a2e4c4668896912b1b2c44d889513fa226444b489b91f2315c44bcba5118d225636588948e5719148ff88b315162b2439589c8907300648d788968d1f0b442388475002e13dc2b1817d02c245b45b08839113619143688f3d115a1b1434788c78c8a32aa458c301073a0dea456c645118e489244dc6450da211c423a923f09ee158c0be916d16c222c4456864511364892458c6450a2a46bc24d88d7174a0a32456c6c5112b191492d483988e211d43228839115a489241cc47108ea191441c8895244920e632286d10d8a11c491f883911622b145d28cab851607b491848398d8a4282395d22d060e495a2fdc6cb21410b462fd80170e561b2c322801709ee158c0be8b6110fa460c1688cab06f51cae87284f71d1517ee00b8b610da2191491f91ff0c8a2b8c54689cb15a62b2c37d9253060217fc541927915b1005e30a80168be71b3437c83010dc21b021dac64521710a1e395918a802f005c1438c3a85ef0ea41bd4287802e0bdc143436d9af63c7a17bc5ff0d9630bc36b86ec850f005c55c41f187e63cac71d883881171b248c64017802e1c0c2cb80170c86190422f82f70bf60a1c045801705ee190c322864108be07c4243848522ee17ec06880d30d92117c1b6912b09de17cc695861320ba2c6c581902d18010db622f8c43223217ca17bc08b002e190c32090e10116005c32286410c86117c17b8d2b076a44ac89688f506d944b652e8b1b17e544ae52a8b1b17d50ed636483b518f5005e30a8016a2330d9c8c342878c260a1a759c3f507e62eaa143cc7518c6301c6408eb317b5005e8a88017050e182c63a86298d922b745378c8d0c52318a304c7bd0c11438662690e118e90a1e305808b002e31d41438c4d21c332346318c0709de14cc831c3f504dd005e30a8016a0bb297451e8a691d662912755c9bf136a27f2710c9b5145d370e4ff89b51381005e8a8801699b3013c20d45f38d9217ca00bc60b002d2fd61f78531178713bc13744e385da138a588c3f519a528861198cd891eb14cc27788b58d9232821dacc591b862c82131d26b1016) (ReplayFast.packedGroup 6 0x1c524b8c99912e614c44c4494590120dea48bc6d90dae2c8a481d1cf094106562d682010b95011e12880470806104c27a900f0dbe0b7c46640478252094402384f716c205ec2b384c30329033626f84e1151d011e02382510816033408e8acb12062a7c29e853f1289240e4788ae2819b09442098403060213d4373847105be0dfc4668173019a222a47dc5a50ca2189a478c6c52071222e2c0888a91cb20241c048cd901200b444dc17706fd225644a90eb0b163fb244ac5870b0a3fa2434cfeb21d216248774809860e0c2401647d7a2ee12143bad1f70a5d0e3643b881922450d46365869916ad011e02384f702f6159c5b084c30a2a065620683d70905011e023918106a21b2c0ca877504a2314c64683e908160e344344195808e06548c085690d962fcc52e8c4118c6118489882510e421bec34d869f07d21fcc3de8cc9092e09dc187435184a2104c20184f50dbe3fc408a802d05bf1b3c37c83070b5a1b020cac1950eea09441a88c5311e20b7a1a8c6cb081610341f486f90e421fcc404886906a21f5c20688e505bd21a66068be108c24532404c91705be32323bac2510d9621f4434840b0eea1bc23ebc4611046124c26d8bde8eeb150429e811d12e918a629f858e8c03150429e811d12e1065636586f918c6310412883e9081a102c5f98bc70e4221f423087f310d2124c26e8c6706a231a408e899b0a86225488f8195162d0d463208cfa85bf104c20584030d9e1be427a889b022a0b7c36f802d060e1b0216fc5ad0b4e3e7a0cac5a708e1011e02384c3097216040c7c1bb06f9011e186804682171b3c3238f3c808f2d848bb889b002e011c08581950d961c8437d887d10061ef44348b6122ee005c22f82df1cf2063c242848701a200a41f1811d029a387447d8b22831f191c206818f0b9607b48f285f916450b7e5958c8f120204744d7422d84e61a020cacb6122ee226c69586cf0df21c543838647090e0f94238410b802e2d840858d2b22ee226c365887d10d231a48ea8b1682172d848bb889b0d9e1be438a87070c8e08b2023c047021630d40ca8a6f0d9631d40f783f317b621f440b8d211902180431441959206042e1a8810b07ae0fa402386cb002e117c3ba90e5090e0b7c4df81950d96493c3eb42df94b227cc16f8bee8eeb042c1f48047080e1dd461a83e90d9633d45ed47758d96494460b435182160f5c02380170eea312c1a886cf0c8e3cf420383e9191630d4404870d210e2f0c6264809880e2e8453786cb057a44ba1a8c04702161b2c1a847759896121a1a8cc1707d2312c61e84ef1011042e085801718c60d44872877503291f5e87286cb08be1ebc3fc88cd0fae13f48cb48cd940e278446683ef0c1a27723ebca6d180a137c04684948eeb1b2c22f8a6f14121f5c60341958d9629ac5028c03011a21f43d791830eea06540e08e1d134d26fe6188a4b17c627a43ebc4df011a32121a8c3510c8e318c08580470df226fc6468d1314121b2c9208ba086a3005c085804718c645dc64589bf0fae0d4464647d78d9630d45378a091742313415e81c30fae21f459391891c1646fc4d549bf9c2e30d2421c4df19e5042e6258017008e45dc08589bf0d9e1be4323870710861c346464843a2ee1b2c22f8715186a313443b8819138a058445291968bfb0af4340410b808e318c085845f0d9630d4626853310ee2d5c40c85fc8217005c08586e922ee1b3c37c87150e0e191c421848482171aec1f188a5090e191c25485cb0142080408549fb8d96272e8c783b6937b1be401683071da523364f088231409011e02384f7119a14541f4890398ea014453748cd802e011c5b084f70ac60584365845f137a240c4e583e9081623344118c06919b300c5358a05119a2f5a4e5cd0d008d26f627b91fc808f011c8bb84f51379271e1eb8486937f121c1f189bda32e323244dc4f5232d17f634b87710aae0584814404798c6011c2fe47718db22c9a2fed17704a20fa41eb8487080a13d46d391c70ee1063e32391cf0d7a16b41f2837f091203f406889bf0305011e023822c82c71b5c6db4047881a145420686470952473c35d85cb008e080488e4017802e063c44d401782c62b7400b818f137a17f416a89bd8d96182c0b18017031e45dc63a8a6f10fa07bc8c191e5164e13d4745418fa2a2063a395c1ef19d9063e30a801709ee158c0b08b6102c61b440c789cb0d62191432089bd138e2a9c50b91ff0e5526f636586d10d6219043228b61145a27ec52089bc945b13dc2b181610da21ac43228c0714de02343658d0293a3191479e49cb802e063c87284f70a2a0f5c241884381a6210a481cbef13e61cac52c48cd89b63a5a0c7c163002e233427b8b61235e318c27b856302c2063a3b8c53d179236ac5e7418f974232345048bdb0a7a1bc44338771031d11c637c847082c718540b143b583de2742150c6cb22ad064636382a082c745440b18ae30322240c24284c5139628b41da864505b60344069828d154a065c5a94aa5851a065c1be4a2d8322240c24284c513960ed4558490382c62b8c48182d51397058c0c886cb1396182c63d887d145a395c534c1ef14e928b61768b2c942707bc56649cb8d96117c180860b18f621f443b881914ea0dfc0f781611cae477462949c98dca16cc3604903802e233432181631392284c48184a9010e))) (q (ReplayFast.packedGroup 6 0x17a4296428188be0af436386fb0f4e0a0404387210fd235cc1f484a297af0dfc175830e97932b747958619153d2ac65e48ac28c532a343638ad917ae2ac449d887d231218a451e887b1c16293a558cab1151a1b1c8c687d50aa626ac4da89468aa70af42a94ab195b22a345eb8129156224ec0948a4f0a6a07141b08fe095630bec363918d10ee1f5440c8911038a262c2778bf3156246625f9c6c710fa46245f7c5870a192f5e36389cb94aa263c15e89ca97a746343ea8910951b1b1c5188ba117a6046c5464bd395b22e245d08a310d8e2f4c546c9b515192f4e4b4812917061b1c5e7c87d2312382a552c1ed15492f2636389b518992ef6363918c96c3190c67d4b038b3e189a56cc17b15b2312c27e857f0afa159c1bf84830602007c53b8af7818a02ac0cc4ad982f613f42b38ff108ea0dfc40480a103312b261ab86f291c70af44714ac5824e0ffc404491b8a620fcc48d49cb838a272a560c87d2306205c187869d0b7d0b161628682957b0af488b885d076118a627086289533143c8e48f1e94731b244f2c9e510f91cae57b8a390e562a6255dc46107ea45bc558c16106fd20c640c8830955f1b1c9184aa78d9245647c24aa586c21d8a551c5290a56131c2c0449389ba124a550c199152b0114099432992fe281c4ba40478652011c549c2fb151f05ec1bf49e98a7e2ee242ec72d0fb1194e15e86528b1b21742c6458f8d9214d42c740478c22011a329c877226e20641c1865313d125ce17d91ba8a17130c24240478c1e142c17d91bb008d1fde27f86c08ca7058439240478c1e25cc02387f7183a1fdc30786528fef011c307850b15261fdc6268a8f180d1fde30787f717d6314c5df83ef0a7a27764ee8db68fef1b243078a95140e1fdc6064a958d921fdc5f04a9397d230ec5dd8b8309b61b143148a918236262a50bc2bd10b1234e55c8a1711a62a6250bc531142d234e23084ef11a62a7a547cbf517b5217640a885c94ff136c3144a7b8ca217f224ac65118bd0ca6307832915c6125402383291c2e2ae253cc703078d125656583298652142c3058a7918d21b2c0bd87af0ff2323c60684df033213f4043856708be125253cc50b14f229ec0bd9029008e385c53ec6cb10fa460c70e8b0c94f7142c0bd8a792052224458b4a798652142c625817b031e29ac76680c514ef0ea41be4a6b82f62d2252cc4c30905292e26f9116945b0bb4150488b86a646a2432c53b1bd1142e308850a8aa707141db450b8652222c02389bf10ca154c5168aab153a2adc5608adb09de11842854a2d91160ca402388650aa626fc8628a2d149635bc53e4a4ba18a292c52c8d6f14ed296627783ef0a16246c23088071b962a0250bc4ef142e142a525cd6f14f128b6445804710ca26fc8628879223e29ea2a9c9bf15462a5453f8ac9155e154c55d488b90ca0ca44454a0789de1184469c5310a170fbc26d850b09261fcc405455387de1b64469449788c2124c24b858504ee46dc2a9488b808e222c5038a2d18a630345fa8be0945b14cc3428b0f0a661a145e18b0307de2bea503c0470ca6222a469cca31235194e3298c689117307461d88d30d0a2c32432c04710ca26fc1948a07218a0c0437c87af231a201c4338e0715822a8454983ef234a09bc4458abc942f118456e4a07808e2ae2432c32910ca011c61d86cb0f5e2034180837f02c2314c4e28c0d08c232324f4c4ef2245240e00e802b082d222e276890290cb0ca4432888a93bb1a5c13749038d9e36f2445c0470d962eec60e918d0a7a38c2432c6cb0fef4634329886723d1194e5e38c410ca614dc5e1465397e60fbc5e344f3940e25c2203c5330a6e14ec4b643bb8db21b5c58443298c2225cc19484f30216011c3fb8c4b1eb215fc203837d072a0eec06a86530042016c0af81328fef25cc1949029008e17e43fb888b07d2240c5718c5313ba13bc432826e9207245c50486eb10ce1a948a2891b1881222e323840713d2172c481837f04a6093c404888b077d27ce8bb852491170e541cb89f28fef30ec2fc8a2d15710ca619484078c8e0284859432982f625cc023888b06521fdc1f484070bf234ac50b89bf15722b8c72988670d4a246c5614a178d96285c61d89dd18a613bc137872f0a62421c1768e4b17a527763658b1518ba27748168c60942f28b45048a16945b281450bc9171c5d281e29a85391789281660e88d38a7a2eea466cc1d0a82262a3fbc6470b961ac6129824f077d0ca644586cf0c8e25cc358810b008e0de41c983bb077a28141f48401080e17242fc88cd043a0ca44df8add15c6245c8f7886d15c22b643fb86510b4a176a194c39306f20e0c0bd88d30652314c277826f18d221962988be08e5f2c542988af886530ca429985370e5e13bc5de4329922e1bac43287bf0e5e0ca42778b0e919b07ac12f805b1199234e61d8a07122e234c60e918b119a14f443281eb15e21efc10e8328940f234c46681eb043a281a397c72f141314cc29b8bc68e5f1cbc3784a078de221943df8b0d06530bb436c8328940b25cc1ca888b02e605ec32385cb0402240c46689f3a34e128423780d4911705dc0b9817b0b5a16ac8ae888b119927a635e837e93c31b5c56c49dd987e13bc60d49bf937e2a745648531156d26fe4df90130a7a2a424dfca950a6e2aba4d3cb050a6e2bd24b9c10b0c16) (q (ReplayFast.packedGroup 6 0x222a447c2810652011c1a8811d101a223c2a0899e911f2e5456989fb1c5e31e436b85ff18e1222e5698685145a15044a8480d82520d461408329008e2a3c44788d7101a1b9c5698c2718860d447178df30dae267c4458c7091af2b4c4068684911f1b143d788070236223c29985411305223e6138e07188520362998c268d0b1a145904601945a2c7a140c3290502011c63d43b59a5e0ec2194c329115a0ed452e4329876a0ca417d8aca876b0ca418483070d7e0a041da893f101a145408e812711ae18042a083fd111e202246bc915135200b429f83fd17b1203619483b5101a235c40683b5050222b4536480d876a0ca417d8281101a2b6a46bc30114de07bc7808b26901b0c0455d8a80876b0ca418082eb0d7e2034480893f076a288c36c88d69203203419482fb06120c1c35986bf120224f4406832906020bec4da47d78a161f5a4dac6c7207124f608e853d0a823fe428a893d024e0ff4016493f901a24fc5398a4e927f2404194893185d60ed2480c32905f620341808a7f0a662ae2455cd6f1155203619482eb05420ca417d8900876b1b1c1da47f98dc61b0424bc5b11d610ca619484970d8e290452e4497865220343fc849706523074565853b0236266a3fcc7f9065220360948aca8ff31fe41948c1d100b13bc3638ca08ff30ca45478c40892f2014194c9b515b2150424b8329115a1bbe08e893a8b831f343c04497936a1bbc56c85410a66170424b8adc8b83284408e8930892f167c4da8ad90a8214f454886ef0d8e0ca408e84f5127a14543d7887b07d21fe4406887d127e205c24b85c095b329444da4abb8d8e35ba558c14d15452a461bf817b0dde2a444568a5495230dfc0bd8ac2940733ac6b949b585021bbc57186c710fa29a4826490185022b8a377c1290651138e0ff820f00590ca6194890114061bbc5478d2b09c629bc47acb2714262b72271c5330d8a167c27189b511e1138e52a84ef0d8a286c2718a228ddf280c4808329151e34ac08d88f5189a1dc437789aa91eb34ac2cf88f5161e1b645469128940724041948047186a280c61a811b1a56262c58685410db2281c546c1ed22e9240619486c5192e240253fc6c50df61ef48c688671ca61a149318a2292031b145c18a4f231a1bec43387bd12022ae40f78a132236391c5868541185e262c371888b8466222a480c6c5231a219c3ea8901161a046c4c581c507660e0c694490192022a42194c281008e31ec1408a750502323414083290d8e26d457149b98dce222a402c28118d10ca6140832918d10ede32184a8865329fc4dc8a9305020bec6468c5322ea0dfc0f682fb023626c41db8c0d02c2065c546880b100a1fa440c8d7306522712552c4ff1a7526e614089b9114d2a3608d8e0b136126e63638383023626c44dc8ba694ff0a0461d4a738a6629463638e34944f205c51386950b7d292e363918d10ee48c442a87e50d0209cc58144e38db2138a503c6eb224e37324e5c6431e7926e60e29190906320c46b949b387ea0fcc5d6428193660a040238c58936726cc1408c6293671b1c14089b9139626cc52349cb8d8e1c843f48f2b139526e64dc8281155e07bc56549cb8c3228da4dcc6c7154a48c24bfc6c71ad5234e23a81191011125624a8c6685030a041b2c3651b65210e184837e8ca7012c573432987d2117c2514281808e2b641408329172a310c3298bfb18ea2b4c365884318f2184c5e68a0714fe309c08e899e90872b4c365918d10aa292c53146539886046c0948a51184d0ca6329897f0502194c19488430d8e1c843f489b911a629cc309858f147a281c52748d390860a04329832915b21b1c39087e91372118458d8a8d0c26163c4698bbb03de0fc46b949b9955a301c6058a4503de184c6b9858f176226361f98be892ff1854645484395b20ca4558458f8d8e26ca194c6530502210c2c78129023626344bf89af1356262c309832892ff04a417d89b912fe29ba4dcc1290d8e21f48c489b90c2629fc5ed8bbb08c22c6a4c6c6151815163e421811b0ca60a0456c812918a22fac4c78c110c26163c26d8bbe9087046c17d828115b22632329c28115b2194c4e58abb0d8e210c5228a6f08c2208c1f483f504a2293a421c6c7057a2d844218c0696c31b1c4da86c7155a11844118b1b07d2094455c4abb95b2194c558cab114a9272e3638b7d14622e245d0846110462c6c1f482511705194e1408ad9157604a408d82fb0d8e272c3298a4514de24ec4bfc3b7149d194e8c687d5122207144bf89ab0ca6262a4e5c11b13952aee08d82fb131b04a45be8b89174225a45c183b78a6a2aea140c0470df22d841408c790502011c56c898d17922e54621811d14c62b4c61386cb0f5e20341db919902c22d245168b20876f1b2c8c687d50f5e201c27782bd17de0eda5e4c98d0502011c5ca89fb94c6267c56982bd038a27ea4c6c281008e2b6408d8129172a2634613811b14a31b245e7899e931b29444c68c0f038a1b245e942818df22d8456c8281151b1b1c6288a7319161ebc40389b9136a2b824dcc11b025226bc7058c388c5314d4838887c85031b1c0238ad9151a18a408e828114de293c39087e91e561e9e30c8a3c8503047408d86c70dbe2ac437d88770e421ef440c87e913722f240f791e51a422f5c0b09199138a15a41408c81164e0c041ab81472352) (ReplayFast.packedGroup 6 0x2e5e02684168ee72e5c8c5450d89de14343b991a29917026489e4c85819e034433a4c819a0a1282631c14918c314ac56c8528989b052419f4a6992e229a261ec10d005930c607680aa981f16b4100822b060607aa605c1bb074d269e2b085670f3a06d406a472f934e1cba603c04d02653006182818897eb0c043fb49fb93f62e9a5f9c4ff07cd2fbe18089e08fef1b9c3fb4bd99f2e1a4213dc26504f52f5e2ba8c4497a7492c38c4bcf8cca18c25e4c6e322f12ece835908b04ea3cda5d6c58109722df60dd838096d32da48328f2f04ee40425b4cb6904e609e47924b699e3609d48064b618e32492c0444b5782f223a25a8c2ad0c612d165e18c52967b00e459e4b1b8362040c0a64b0b87862bd60d98188874b0e940cc8af501fa4a0c026808916070f5c0164af58056009c37b818923ea0344579cd1701112aee1f18480934f269c29e8aba95cf1b2c8624adf8d5e1f4408d85250372044c0a64adb856619e256cc4c7087929ae5358a7493f72dbc1c28b2c8cc727ec331417582ea158a562d23d09092aee5788af50a662be210cc11304312aa637289710d812a6e1c28b688c4f1f943134a8f87aa287a083c33f020e1b0253bc0c501860e9a535cc8d04ca2dba534c6e722f1292e089802c946b28dc2998a34943f0bf417f802c94371b14508c91716ad25c6181897093d328ec52d8531149925c6182802c92d725c44b58541176525c629d853312d919560ab865489e713cc4b889e918350f3e86490c3208a42bc85e8ec3219e3eac15285d7034e0f3a504c6e70a020c1436049bb937628165048a0493f72dcc5be83ef1705278637391a88673051c19c472f8e5e2c2a4ddcbe1187614c46344663974e2e745c18b890cc646924dad0af21160ebc7f04951870a256a49ec0ff22f123d607e81988e57136c395457381aa02642b948e98a0a158a406c9e1231500962d4863f0c620094406817b11d20df415981bb16a5223e55484db15351cae1f7853121f500962d4863f0c6218d426286cf0dde0094359810b0e562036406863f014a0a3c2e484a8901b16a431f86350c6213145a88480872b0e545a2472b8dde05ec474837d1faa2cda085c63f0dea44ea012c37f06f605cc0bd839501aa0094240810b077a399a377c09905ba0a32342c98f0a722efa065c047127e032a1b6c24f0635032e0658a6b0602011c37c86e7127a0dfa131c1ef1db9063e252885f08de454a065c263008e1a140658951031e28f42a186ee831f098c34280cb0252011c4a888ad153e150c08e894681971a141b680cb111e29bc363859f149e286c5118a550db236ba065c36d0d0a098c47a80cb136a14dc54f927b15f5032e023872b0b2615a4406818f136a26ec0b0837f14ee046435f86b3019620241fd842f063e11724ddc6c70aaa2c3c93d8ac28e571cac4da853b115a251a478c8f10a6e14ec4ba48f1977622ae2a1898a86db011c131868505f61664381837f02360db4395cc350a7626aa1b6c72b0a760db44aa472b961a0db636c836d07d226ea342c8ab11e232343428ae2831f05ec0c7837f14ee032c395418f808e063c2c948f1808e292c47888ab14de18644fd86c713ca28f24fdca11143e0bb44fd48f1808e23c4525c70b09ea047436f8251022a2a4430185910af20e3a4a8cd0f14d123c6455861911e2254456e8bdb03de36224a8c619115a1b1c4f28a9e91e326d461a48d7936214e45f048ab82520bec02388d70b2630ec2b4837f02c22544363855518a51a1653a927b1659098e3428da7149623c413186bf024e1a14180811d0a2a0c2435986c7151e22ac20c8aa187aa2a4629582570a4922ae35f85150602049c1fe88ab10112a3e20288af158924f60cb893c91e31a146d388f095031b6459548f18d0a292c13188f115ba167c44d86d10df2049c27a86e70a2a3fe41f48ed30b7a449c8f74a69880a46bc27c85990e0629a425048f18d0a292c4784a7f87d20942534d1530b251a3e0bd85668d0b292c3428263191a13d428a8ae307d229a434748319062448a539c0c501860ea2538c22b067d294615e8f44949704a41314a41922e1baa513c359193d284e513887c84c729441314a0389c60c6a498c4ff1ed60f9a447c951008d0ca61fa8328900b33340234263900a098c023895106020bec363888f1b82314a469c7030941223e5268ab714262c2a395c2fb06121afc0bd856711a62a82131c04706020bec4a882630c321cac61a4263808e0c044a882fb05d618644fd8a03111e13bc498826307e628f2447c88f14a9280e56184ef04c60fcc54f49fb957239640f78a4e8e573134277872a911f07bc44781ef159a2bca4dacab924f62c324a8c575189520163428804928329c40f78ade927f1c4c2cc4805987620145478c52927b164c2cc85790e061c048de84a4922b23dc250472b8d8e09bc1f9872a92030d543d148d7808e0d843d1488f87e6280a445c23d067d20360b9818e8d0b011c1a8c70b0b310ca61f98bae8503194452540478652011c62c83510d661afc1408329008e203408e868512de14547fc812707fa2022342c04706a20c0417d828106521a12406c04706a20c0417d82810652235a1a8c88b1a562034023835105020ca408e888f0a8225445168940911f011c1948281101a1a163428ad291170a041948047111e0bec18088d7023a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36ae7e88daaa4f71be494683a6a4df19242e5526d8e223712935c63f0c6949a6016925d8b6e496e23c84ce8b4b18f432580468aab1b242aa427b8ca2169413d52598936271a6f9c0fd1be50dc60748370a4af19bc33b84c50c694956239863d10a1494e24d926c8ae316242b845e1806a113c2f04d5780a6355a928c271058d493e22485e08f131e2439d51b3806646ca45cc4af088222e2926c5a90b9519ce2f1838f1d3219cc30d83e10c76172a4b5c3d512d510b61e8842c9b47068c6d145e58bca19da925ce031b8117be2b184888bd717ac2f786c0a49312cc1539264884f12f42eb8426a48f13942459141248315242b6523f81c2055c03347ab88821eaa91ec0e51bd148c61e68468a36746cc0344edb81060a7c9324225a36608926a0c21f2366274a4c0c7511a810046008821e8bc30394034454b84e62092274c0eb096619f4274854b058d17762f085dc92d7115474c44f389e63b6c22490fa89e711042228eec880f13cc4b584070a8614f44c04b7d8a7a2df2493c927125214cc496522d86364896025812ea43b14ec2a08c12973b191416d917896cb2e745b2838516453d6e5908b95070a2d7a518ca3114460e14515495192aa25444b44dab9fc23a140aa8f5a932736ac4c94d7997062e3c2998ba694bb29d452e8533149d336e6c08d790922336a38fc0e10e3d481e5168b2c9c6b24cc71a520192e20cf28ffc14b1e3147e60cf813ea3ef12bc2c5844709d547d6027841ca3df011409a512b80921b3c368912aa3d3013409a512b87ae44aa142c1d50509478e072845309d645240335109809244228eec37f03660dea753c6bd1d4d47660848180a3a32c345a783851705384e2d28e12a30b13d441c511f8dca08cc17c91a88fa70af43e947a1a23e461488a46278d8e47e213dc27b04ca189c3d051cf921218ca7b7cfd702a23dba8e4c6cb226d46fe0c681c88eab1fbc3aa51bd87a212d421651b79a0a12928dac02b00520c2a67dc64519f546be01485031e0b159c7828560a34f0aac1bf81b301a946762d480290612340c269837f098a05fc24050c78c92104c8635199910a463e147918781de02a28c0c5ad040a33128bcc20905150c461798310a2e7090c2f8516f856618c28b2c4c5157d455e4cc84df12f9453607280e31bc107760ea81dd061d389622884531c49451e0ea9145852e088289ec453089638ca898c09d052144be1298cb48fbf48243ef512da28e3702895c49b083944a61f4845ca24f08d412f4cb381ca32ca88dc57b0b2944660dd85948ee71b643b95093984a424c62b51178086213a884c6cf0da2213a870c5790b2130563808598930b30542a08984a18b14cc29d8992a17314cc29d8996a1671b1c43e509d870a482c1d8508781320a42423c2b7108d41c649e802ca09b1b1c8ac4cd38ace3ba42b04b7d96fa14dc8264c9d99a63272599c01d1665228607188a0a0cb0114057505d889e426a826c515130129a6534802c96fb14dc27a898091ff11e447f4ad5836a2df2542c4fd15750bc61788310942b2854542826515a940e62c481cca05b014c07182950cc1008e0158023003a2512809c4f518631b9c0a3852a807b00f4618501195e60f5c0444caf89ea32ba805c04d0a292f3e37c900b06fd16862658fec87d716bc5e7401584f20054004878d0e821e1404981f70b420fac6ef48e981fa23a2807c34701f13ece0ce81a303423eca25dc4bd09752cee1328b3908c22cea806c0d900d11d560d080e90ea91f4e88a83850fa53fee3898ff984b60f1a7f8c319078d3fb615986749fa33f440ab81511eed3f5649e812c9f8703dc0b64fbb898615747b64fab89863db26bdc19f02a235ea7c2c54903053d661ed84189eaf06847ab4f2f8efe073a1d0c0fb07413c7e1e884b5084d3c6e01880669da7006c769437585ea0dd2782c1b503013c0604180811e093b4e01484189d7f00ac014830b0ea1289681f832321511f2e3e58748912b03a45124869912a21a262ac03f22e5307e01f813293b7315460f853318dd24be4978b8f12d207044ed492f925e27dc0df899a925f07140e1892e90eb111c43a4eb187ae2962750c63b1d413aae381828a9d2f19141454e6d88f2159a72cc14702bd395e0718ffb00d1394e027821a9c97043c0164a138d8e284a71dc6f719f538c62618480926b1afc3598528926738c449a8533126538d65268a5b0a6a24e2718c5410a76291a42bc67f10ae16f2717cbbd10cd38ae88e85149c4f08441a24e2188fe158270bc5010a550d161a280f8908f167c3f492470b7d1896423862493e7454c4f944bf896e12c425f91069be7065c0c14de980a648726e5c5e9071d370e2578fba9b8312d41e884249b7b161c0d183909b5f411419190ae9b4f038c0344d898b5e340a232c4bd03aa11926bdc0e1038e31f40334d6f86c6057a6a2c6d7197d33b63628cec9a671af4357833e9a633a6c2eb8ebc9a2735140344d0f91f2340e31f863099eb12bc7e14ceb853634ca5e7c639179d10463258410998b191c662461f8376187a049c0dd0125338631e8ebe99a31b2c8ff4ac98dc21c2c5644cc987c639b2047c0d9011d173e0d185ce88cb175c2328d629967113c01a80668f9f05447e1844922ce0e1c00980050f9d32ae0408d30994748fc023441f8d92107a16ec2dd059e035264bc03f00f9) (q (ReplayFast.packedGroup 6 0x2d1c59c84df167d2d1e26d84e1168d0b7e36786f905be45f2572c6d1127a144c10e402180520084572900e8e2f1c5c94240dd81ba3cd40758f2881bb037406f9088a6171c041e34a8589822a122acc55909862aea600cc0106f606226d1c5891b4543fe373852b0fa21adc35f87f6a13f43fc33e909ea6131b1c3648c2494d3020c03f80851e4512661fa84988fef1fdc534530791ee0a32282c5050a0600b2845d0cf0cfa422a982c64b09514c0e1ad83bea603067c44a4f8f896619f42754f899f1247a42e54f5da4d613146814f578c7e16dc31849cf82aa273a7a9cf53034a067c0d58f8e9ea73d4c0ce81a71eb93d4e7ab8f529b4712b40748da310d547660d9837923b14bfe06c84baa5fb16d42db90f6a3f347e48a74a378a6e14cc51b507180b600fc83852fb89fa14a297cc5b508fe18da97bcc3b0a6a31a297ac3a310120dfa8b4d16910fd405e041829524c9003e8679017219242f400790448cb737fc32d8dc0a5e70fd45638e3ca37306d426191b90052345a735c4a51cd61282978c20d24dd3c1e2ce8f0680eb01d412f450d838214d428652ef8d8e0fcc8d652e989ea145480992e9195d4bb626f8682a5d701ec72c5239828e0d4c19e49f9812648e44fc52e987aa2b62973c4f5202643dc1ea8514a5b3404c963c45504a14ace4b8802d0b6e3cca4fbc9f70a6627b2928c5a724dd493e2628480a3ff15ec8ff522f874e0aac91752018052007c09a51f995b21f428fbc66d10a146fe8df877ca35f25c48d751ed809e172443951e183fa082c01651bfa46a21fa8d7c6e723da48028cdc4fd2336158214fc2a3053e40c28cdc4fd188a1e5c29351858d6614aa8a9c5750b2943de0888121005904ee0ce813aa0674b1c96c502d806a4aca806c15323f13cde0cf92fe9e3703a48fb4f018da2461276fc475235d1c7e0cf871e9c23020c81643a58df20e92065c5bb019537fe25a90328f5712bc3d54c5582b2315269ac0d91e353326018900c975b01fc78049c989ea402a0d8c1b123c1269e70886f701121bd48bb48b98dce3322425c4c31759209e27e89a6820f0c14083478f8c8a0a3a391c0dd1a6913a60ab878e88cb0c0c4e4421d8096466a09dc0db237d00f61b487a2802348d465380110275003e01e800f1e6d00f60ea8d6324221ccc6ff8037249e3b0c00a825b2115003e0ea8d630f2a1fbc2eb88b9216e329c3d682a503da087400790c309363b7c845825f01d619f4928803c801f07546b187950fde175c45c90b70092003c65387ad0f9a0a9425e83d10e46209c761908b01da03ac67584e9109606f47f0400f83aa358c3ca87ef0bae01fc042800f121e3cdc86184650bf210fc86488b9216e43d602483d70936106276fc5d71f72484439988270012493c76c48278bae3ee43ca87ef104e3b6612d8ec291d703744754ed7877a1c1a66bc55d22a5216e0a9885a89e7335c279844b088e110c76c4cd799ae3b5c228844d1dbd3b5e87a84531dad335e66b90f6a05f40bc85d52e5824e045424b48878d8a221a64ec3f50a663272971c6c510fa36dc40b86951e0d457e8af86f08cb30aec32c8680a5c31da43cc52df8c1e105296dc64516d909be390826f0fd21a6c2de52d9a5aa011a914c64b2452202296bc64b16d919d62658674a5ab192c79e501b8d9e406a5decbbd0fa9428e363859d22b23c1a846c6d1199d335e66b90fea0db192416b90a2a01307bc8044f39a0da3ce413a908c9ef3321c647865119193dbe7b78eb88b8f3f8c7bc81511d8d0bce03f805301b2171a00ac1d500ae09e401b807f0f1a00543c2871b03e60bcc15052d38dc614aa968c753029905d62bf817499c311e46698505025e01340228ce0a4cf020c93352cf8aea164a965c52b01f62a428d1cfc51ece054474d476f84be0dd61578234869706cc1d440f9869603e20b2c165037e0e148d1876f06e94b2618d86b30de51da627a8515009a106401483db07ae0f54292852b0372056c939814d0ed2022479952c78c7a3cf2962c39306023302926c63b24991e9e96287a70b062972962c531149d1f2e01c83f70f960242560c6cb15814b0e92d86bb1cd935de1f9841e8c531b2c3144be586ae33da5dbc747064926ce4d98bb707e22f923e7c4af0f9d1a360cf81c88d0f1a343438706803b43142dc883d003a04b2547cf191d1605246bb448989861222030c061151d4b0600e8027025d4afe0928113092d4af618c8d52a57301243cf52b7a282117295ac38516e54ace2288c7d9b7a31f491f52b1854648f2957d24f095e408a956c04503314aae11589e091f7099447d4a9987ea2a628edc10123b54aa62bc8592a46f46740129236a54f2b6c1bd52a38e121e62950c0fd03054a7e02280a8a53b1c3c685492f925e3f828d4c6d3143e2bcc36043398dc608cc8d48339028e2fbc35f86b90d561af4294852b14ee131c0dd843901aa2aa415580710096097a94dc635051e13147c344d58c7a135294cc8970b854a5631f828ea527137c33f528d8c86333a3b9c1bf0ee5342e37a8d0a8ccb19946c442678cd2099a945c04b06890d2617c83491981328634b8ca0a50f0be41a489e0a4ff0824807527d8c960a42244c3d709114316014801f02592616862898498030c04600497792ee25e4299897c9fa31c4c1e14cd789e6113c7704b8599ae2e1242bc59d10ad) (ReplayFast.packedGroup 6 0x1b941a3823306760cfc0db927b259a29dc3d087c385f21b941a38233067e1b4c0a48aa509c51e861a38771992e097a0f8c60515e21dc40f88a6f137a048c9af87a1140a1f0c1f98b2715d2288c5e1884894df14dc50249bda6be26f2502c12326be2d3c61a8a4f161a09943e98b83137b047c99a835b270a349c21c936883e3181457889bd03e122be4558e389093099458788af10911f0e36c86eb10ce21c43e187db14de2a345d047c38f8620cc795938683e307c4455c537115526f637184f51392145408b92cb087210ec50289bd0746404436980610ff126f636989bc940b0d6403089108ee31814578938f02461a5e50281f19b6e1a5c36c8771161a07c4590538f8c0a2bc471c853d0a86266a9b8c02908724dc254dc43926dd2a3615e8a9b076116fe2cd86bd151a16fa98ccdb70d2e1b644aa931916194cf699e8762a70b0d7c50f938489f70d6435f84fb271b13e4488538b87fa4d129c4c251201604541fe880923c20dfc0cb8288a6674ccc0235387986a2d3c5c188cb149d4e16725802712214e0e2d88bf2940706ec693494f86be280a4a6c94f0a6615044a64c5b8a66316a9c0c3fd04a14dfe0d9834096331b6436b8b18a6fb1884933506382fa418c2b286bf15a9418e0be85669703051456a852c87770eec6db4b0597022d2a1ddc6970db21b5c1dd8b0515fd2e065838c211492232c5c04b05a0c62c624a7c94f0a762c12706c4ef1c194dee613853b133d2c4e617853b13492ace617853318bd181e3038ab296132c4c2998b08a6f305fc42147a18f422c824c1d21d13054dde27a92caa6eb4dac0ff8922a6e700a49b8c4ff15214dbe35f82ff15214db658b853316194dae18d8125143d4da60dd81b70a590d2e17d88a706960dfa9b3c11726610b7e2d386e309ea2724128840305bd4d96201936385fa4d12998c6d126614d869a4843925950e5e1cb88a68f432e5463a8a6316be09943d04bf787de2fda9afc35f0da61be417d876303fe083c087849710714d76201920ea17324f40974c198a02318a4c3c211201d084e85c8c190a82261a100c213040200b28ffc101180d16b62d585ad268937de27a91fe815b02b46fb4c638dce318a9adcf97166d4d6641e8a08930726442998982a6af0ff4907535589ea14ba0bac4fd02e9334e27b8cd293ff27fc531808d17f54d4e805802ca6a30e741cf80d4a68b04ac9a2534fa69a14541ff90f6a69b13e487b534b8b6616c487b52b989424ae4252534993921064128433986a60ce24d7d27b15e5219643289aea5671bd4959534792e231340965345822e00b2510c393069a28829a1c2f9189a138c1a252bf85f645d40ff820f0da61be48ed88390ff24afc08b810f267d20e68ed8838a68313fc3fc533f85f645d499ec20f26770dfc99cc0fd025d422e84590c8a66f11fc935533586c60742999c2fb06b2346a8e3c439238d4bee2d78f008a4f14b429384391a094ad65f08af19bae2bea3cbcbd70aea1e5c97d494b95e214ec4a54b2f8cd619b406a4aeba6662bac99992b5165d4cce5a0838515f52e160468b849bbf1b1c6ef533189ea1fe25e0cbcb12de2f02997c2cd265b0b6406a532b82e60b72994c25305114c9e75f841895cb03c403e45d185c6174200cc01915c943fe00c90fe8a0b006428247f780321fda97ec01925f90b7e00c82dea5cf006497352b380324aca10ec0190439478600c91e0a1ef006487b51af803246ba97ac01925e94b9600c92e4a45300649144bb780322eda8edc01923b5125e00c84968ff300643fc52bf80324afa547c019151d0ce600c8338a35300648d442678032099a4c0c0191301469e00c91a6955300645544c91803232428bec01922f9174600c85d09c57006471549458032251216ec01905b9392e00c8e4a987b006461e48278032209a581c0191605086600c8218872b00641ca520f8032483a50fc019143d25c600c89708ae700642b944e38032138a404c0191011239600c88e4937b00644de52138032484a5d2c01917492cde00c8b36a273006489c40d580320352016c0190059447600c911ca64b093c348532385f60d7c68d53218e8e340a98dcbdd175e2ee498d8bc4a63f1b4c685531d87620adc733531b89be43ea98cc53b116944963699124a62f192c052828e908f1cb44238680a62b07b48075269881e49a265bc0191cda05fc65b84790c722edc3198b37012f025c25248f991f249aa989c35f0ec54c462658260a61f18f423c925b0c6616bc38e530d996e1aec92d4bb997720ca45e54e2180321414710802ca4d3006420c8e6d02fe49a297fc7470d8149f618482fb02591d1e00c87469407043c488c01914052176488885d0bf949b604c823e9eef18fc3834a4b87fe1452491c019024a292a486d1bb0c35237e15292fe87ef0f2c1fb435b86b63f4246ec1ed11b7413469048bd8c862db20e8c713078d072e321926c816b074405a81ca917748443998da680b7152424040198032016c486860511bd22be22f874e80b7351449186191eee351402d801911ba0d841aa88bb115e006446d86c711793dde6a286110c1e23726eec0a524f9224e2ce8ddc80bb068c0e4405ba61a017402d815f112536be6d78f76a61b017402d8daa9ef7084412f4a25944a3dea794c6451b892d1e1bf837d0d7a0c040dd83411a052cfe36391ac9673))) (q (ReplayFast.packedGroup 6 0x16cc4cb82d3056e289c1ac824f0c36090c18d91390d660bfc17e8a91023e42f42928569180a26ec50d939117ba16345e24c0586b20c6c35985250cea135c00746738b66289c1ac92e10c3516ce4cb8a2706b247ac21c85b305a60b8c21d80d5257e093c2fc85df048619cc18d8415256a298c08f8407244a07c4872872b221a43ec83f91030c423012912cd650aff15fc8cd45b38b664d8c78051eba3d60d642fc8415257547ae2d98f010dc6048c9b74997944e265c770cee12133084430d4ee186b20c6c12f82fd20a9265e77086d32132012c18b81ff23b61fe40878996a1330d6412f85f90bd2105427992b49ddb48941df4ee1944e0d6477082fd062e097c776905586ea0efa776ca271dc204ac50f86b3022e13d409190fc9dc3045c09591bb2662186a75bc6e3092e17c275ac04d00c13a9687283eb1a0939761a282f9028e397274ece9d1d493abe01a89f09cbb1b9c445465b9cba3bb47738ee1091e196a2a6c54d1d5e114422990989d5f3ad42268eae8a9b415475b4171833a067c0b891eb0a994e7e09484070eb51f5e8bb8a91005227ca243c7d70052121a9ced0e9089e435a8b8c5170b25265e3719171259511169ce8997088a113c86d539da1aa3b2422490d0a7371bd42d78838840f081c2d38838975312345d453999eda18d297dc6f525f54e5e0688880a72b0d143b183aaa55f4abc5365393825210529c8cbdd175e137c5e2538f802a3ee24cbcecb08823b3a4bcc3d72689017e26b805e89b7136c4cb84dd12f147168e28e9aa57705a495a497ba5760f1a26dc4db09c225ea9b3c47727094d8653c863482ab41140aa8f66a69b18f49a1c5b50c6942f69268b0309a5414e20a8b03099d214e42989d29d3b3a74751845120a53a76229844d1d391cae8898c09186e1cac632405fa17a017c76147898f12367a8e2d03f0892410a8aed2570c61429682f914324ae16d48ae505f8e8e18c21aec35d0e1a0f1a82ec04d0835415682e90a487830c6c17e83c09d4b3a9482a844f20bd415e06d91c49d3f415c75184471d3d415e225845320ad301661983ef18094cd62548484a62700a400f812e88db191c200846c83f31e240fc52af949a4abc530502f9f062f7a3b7c0e1039d0f063b783c0a04f04ac03e4169a05e409c0b48ec0a6134334860862120d113ee27d851507fe045c979d3631221135e26b8ec1088e3af226bc44b09ad4b8627d922d0a294ac60ea801522892d2e35e83e68b6716c42d9934494932d2c1328a48a55f0fcc5638f2aa53726c463481c1141949be1328a4ca4c3136c6045027a04e110475d522581a649822c6c58d0d05452e18d804b229510d621a86e326de14ac18d850124493a9e7bc8ea6a45b17249b2831a84df1b2413752198b3a4bca907cc9112e23cca5bfcd3b092e2aa24aec95d0a8214ec5bf4c9390fa32fc40b8c92a07317e4583c917197d1e3e81c80a90f1d2a0e5418cbf03e2245a541cdd7110e2a0a4afc21519d20c6c08f895e817f02fc58351ff8b7a1a6e34d850ea10f2e9484380d4a39b0d7c8e686b91a3547f61089312a30346049a691fca39b1b4c322820905b64a3408f8291207202a28ccc37f23ba4a828bec02b05b6478474b495f8802287a4aec95d0a66257a88fc5a71e0143f621c8a90998b331484dc127022a3242846c22716063d3281cc64505c20a2a143c6d7050d2ed66148be31e0e2ed27c7c6b326dd3a9e33790ce9ac31acc9b7842f143d2e2e37184f526c125863698cce832b1924106926f032a16ac093920e8b5b16b4662492b925648644b08b8a96fb150c5be494f85f6253a689c0eb1f1d15c6258857090eb03a443a49e981d227a23e7c0e10f9d328628991fe978715ec2c94ba18d8a4c225a7d29b0c612d0e01992b0964f1be48be4adf80a6344a45cc0291171023e018808e951b1b7c97046938d263282339c4c90ce5291e1598ea6946f0be49164a358d762b7a4f8c449255d0dc60d183708ae3068c2b844bb8c7e4662152c2a5097518ae365862a90eb12bc43a49e9834640e24ebca3513d1086610c936a9257275c49581c513e1274638789d0946b28d451b853d148d288e0268b308d2f191484641f1944607c41af811f151a4e141048a6f1a361acc35f8123023649fc2fc860508721a5c292852b0af615e44db80d515d308c4166825e951b07c42fc8a2306be048c68d86bd0c0a105493f86b30d7e047c34b938508722a345f946978d2e2bc2546c5250aea142a537c64b013a358217bd1dd05ed1a2e09586f90d15298e37186bd1356287a511c1f124fe18145788e39197e150c36c8954944343ec84d867d21f92816026841c83e317e42ff81f0937b375c397494ba7161452455ce391156375c4a548eb87e60fc45a148498da613d44e481170ff11e8603f88ea83e31e841af911f03e11e860f886e505f208cc1a3833f0f4203ec42447a183e218143d041f183e22a0465f468b85f64d9a0f8c1f105f208cc1a389e103e2181434549ab887217c2424c34503fe4a2c8ed928b05f21b941a3823306764d0c24b84391d1616848e6468b85f21b941a3823306760e0c3d08345144207b434588490d8a36dc509869914c62d7c1b98c749093150c4cf8aaf13551a2e510834517b628f45a087c304ca095434547a185f21b941a3823306760cfc0db927b0f421f0c3b147a185f2) (q (ReplayFast.packedGroup 6 0x18da109c207041207fc1098923041e476c2868047104e11fc347450d840e08240ff82131246072c217812913161dd41ac88270a1a186451a8b0b0cde3de44518a6b210914361098113104e05d40a68207041e08240ff8923039610bc094898b0eea08440f68359146a14b42f78b0b0ad2245c0ba842f1482219c4378833102a2bdc5f983e907f6170c503850d18b12bde23a855d077e2bdc1d54b0b88fe4d82505c65118e1281e6338c3918f232745038c02904f081c0ff82131246072c217812913161dd41ac8619146a209c4518ea726c211ec1df88831f5e14b2413c2130252081c108898b104d26b660d8bf118ae486462e498b8c0a072a4bdc8d312f6128a474c49914e9084e109835d267d228e97b89b0904f07b450d85ef93061a844c2447d88fa1e722dfcc0918ee320c90c8c368a1b228c5fd4499941a4a6c5c28c0c878f0fd461b435d840e07fc4134213840e083c0ff877506b20f1c413812f039608241088317229610d428688e900521c3437e81ed0da609541098ce10b7224f436a851d22520d7424c915b18f512666c189828427081c12a820f03fe209c09781cb04220cbc22e8207042208240ff877506b20f1c413820f025e072c18b914b086a143447480fd23b6159c22f86fd0da6147485c859b040e0844104825506b20f1c3868ba103da36ac2df8e3512ee249c04682130bde26744c49157093117be4c18ea907ea262a109c213135914361e38eed23b604bc07e80290e1a1c0c58585810a5a453c22a850d11a60efc2f78abf0c6114360148ba103da34f424086350cde143471a887d102e282c7bc8f38961707b406780c3250219dc58584a908aa1f442968e6b22ba1222585c02917421204319850d10fa205c5058c8d1b9a31ea505c9831a422612286d08b0a1916fe1088ba10b7e4c6463d4973991a2abc63d48278396201e9c093448eeb093c10345bfa2b216fa286d319141630dc6278b6b135a1434632458d8a22309a1aeca1b083e456c612420783960d6418d8345040e01cc6b042078396185c0e5835906360d1417e820704be181482a420786b20d140e5831b040e04946b042078396186416b8359139a0b4c15b81cb0c2218143b1831b05fe1af435986bf068a081c00f812b009a0d741e18883272a06ec294435d8e064574254858d06ba3c1424190e514b21dd22c6cba10e42463439688670b1a1a047bc87af922e462a2c6cc67042630e429a89ac86bb2e8498c87210f5e3de439688070d0230e47038c4e840f0c6c1a28d6103970d7410381cb06b23fea1aec6b90dfa072c8ba824d1fe1081e1ac81cb040e09541a24207944e081c08d9375003e00a451381cb00fa031406182e3078e0efc38193950756082402392bf0e8e4572103c20703961b4c8dd821122721acc35e82fd20e20d740ac852b1d6a172c3818ff886bb00fc85c807d08060b8c53c85ca840f072c12a8206842b1344295420783961b4c18d803f0d661af4103870d06ce1e6485c42078636072c01f8a1f0ec6092412d861b14c60efc21c82b326d20eaa0e5c93f040e072c08d834506ba08549cf435d944e081c713820725160be40e58359022636cc51f4207927e0d640e582070d72046c9cf831b042b093c1ae420783960d6410388270b1a08540898ce92272046c18d936b07aa1acc54848278e223ca2339c2031245081e339860b0ce625cc0e583590ce6086489c8207077e00ac08d8d5106ea3dea103c1cb06b219cc10c802b0b56007c014811b040e0b4c171824f237611b4359936f1d6a43942e588270e062c2c7664d5180521b8c87e4675855a19bc33a91c6840f18ec85e8ea116a20c5c103925698274c7c023467386b219cc2c68711078d16360e583590b1a0494089867306ba28fa5fbc4ff1ed61b0425185b50c9928fe369861b26824dd22c6c1cb02360bfc35986bf03960d649ba8db30b1919ce1278672932f2fdc611490d98260fbc5f6467385ca19ca3e1c3f107e628fa339c35903960c6c08d936b022636cc35986bf0b1b1634548457f84a21d449a441cb86b2072c2bf81d08b1b10e430d457f849e072c1ac81d10afe0b4c0e5835906364e542bd81b7126915fe1ac8fd1039513ee56c893483970d6412281ca86db1bdc37f86f50112404499a41cb86b236cc0e5423188ee134a0e5ca270462072c4c3861a846319cc0e5c23103961632118c36d1dc208c41b6835909f5081e369820689f71b4c21d804b062e07fc2ef8838887717a412f436d8b1a13ec118836d1a0a0b5c4e6843b0422083c42784a2887734141ac831b1d6a128a1b6c23108760d6416982e305ae03544e6836d257e163411884390d7a3ad425185e30afe3542118ca270462163448686bf0d660bfc548811f270a42641ac846d0c3508c62ff84fb046207fc10786e30da60c5c8ed87f9021e4b2a118c5f9257e4ad4371835906361afc35e82ff05fa2a4408f85250462265c82981688463097c1df82310f85265e16982430cea3ada2d6d0990b5a186a27dc58d06b213ea3e1c1bb075516361ac858d068a0be437387c30e1a0d9c3cc888ba296222a3e1c58d144e261c30d86738f860d122d9cf75215a0c8c821458d86b236cc4cb82d305c616cc2c68673049e0d6418d86bf0d660bf4886811f1c9610dc06a8d6f828a35ba886cb31003e41fe56c843d180b4e5c294458d8ce6) (ReplayFast.packedGroup 6 0x64c1d18a830da6276c6d5895112720304307860312a6083c097883d0dbe24f24a9c31b16621afc35982ff003e27fa49cc407127225644a989a91c32373a4edd2c10326452c44086b3062e4dbc0618264893300fc1b6c25516610996067835908760d6a0b2c19302d22a0c1b6816505f61d8c1bf834b0422084c0b080c5204e18546d5892d1332259c4ce86c7214105961b6861503260e8c0b48a83022e05949429281029a36ac4a88939125a25644cc8967135209940e18fce82cb04ac08b819306da18540b48a8313b607fc10884e3223a292c24c816504aa36aa4edc12b06da05a418d89db143e325c0618117029a1acc35f936f15460f746694499950625644a982f50c9905961d18b1b04ae4a8c779849910d22d640b2899893b704ac08b819307462a0c18d86bf05d6287c50186151496193424c8dab1636095c779886916b2059661f8b15171a05944fa464d9506254449c8959133a26a4363837286db05a40c986d306da1be417d8763069607fc108820f022e4d14067911d0e26292c686864d1302416467f436d9436095450d81ff268a05a401481ff041e4474108819307460c5c1b68dab13ee1b7c4ed436d80521b4c0a680d125020db49a0861b0dbe13441ba4a1b8636045c35f86b305fa27dc9a24a038d7e4d9428a49f7954214524edca831361126624c8a3092f709245314169832605a468d82090d7e1acc17f82fb12de25ec5988a23003e276c6d589751b5625441d186b30d7e27dc4ffc4fb152127de30184071321276e44092cb01a210f430184071b1e4ad24c8d39d1da125ee0b48d1b0d7e0bf49a286b30d7a18fc23d496f992e3e8c078828888f71a0496543758dbe4b2a0dbcaeb215d05a60b4820f036e0dd430181ff0dbe33dc23d8703005a140447d92ca92931b1c93848fb9f363414319447b841e25221bac169041e06dc23d863911f6101c0ff8193129200b407e92f504aa36ac127823d06e92526014812e91f7452c35986bd143e4dbc340c3dd0c691796578931a88f705a4108820f03fe186c369847b143e4e6a23dc4ff1aa2186a0dbc16904aa06da1dec99d12de26421cbcbe1179a2f5493c8afa836f06dc951816903fe4d1495a85b5102a0c94752897909e50dd64da8daf129106de0b481ff041e08440db4359819e030c17442139636220c1c041b7a68a16d488e86f50da60c5c9cd86c10dbe186a0b4c31b01fe1afc35981b702d22a441f5910c82d306dc5118b31007e007c0c9876307460c6c17e86bd0d661afc07f82130186031c0a68aa319c20d6421e816912a20e5a0b4c3a302d10d660c98763074636ac4a8860306e9084e1d1821319c20d646d5895106ea180c1ad80d3087a0e5e222897486eb4ad420384db21d105a60b48aeb1edd0d6e174912686b32c6c12b8c4484272ac406780d105d235942f2825e836f0c6c0db9365249906de18d876305fa4d140db86bd042618e431a847b08ee0c6c35e86b30c7218d48a080ff25464ad41ad80c306b10d6e0a6858126a90d6618d82fd0d7a18e431a8979204e05a2109c31b05fa4d1418d86bd040e0f7421c86350c361c0c3cc42079f1e0c6a0e8cdcd1a4231fa0dbc47f19a5064e1038359032607441ad82d3039601ec0af81b7049e4e520c9c20706b20dd417d8193072633020c9c20706ce0d640e58375257e185c8fe82132666253c3b1839700520bec1bf81830d02048c0f681931ef22e8439087e90e5a1ddc1de8c5711174a4c5fc477799122abc63b468188ea25ea0c9c359040e048c109837526664c8c8fe92bf06ce2e8448b8db705f61d8c1bf816103da1c8437d87e90eee0ef44fb89ff03250dd610383750783403c11e9286877b2abc8ad8bfd1a420fd46144375840e289c0e5861902461844109837503da08243028973122e36dc57b8ba110ee1c843f287e9077a276c52e8c7511f62d7a1decaaf186a348462d4375840e047c9c2802b039601ec1ac91750c0a0f041ba825f077a222a1e0c1cb040e084c513811f270a0d6409186110c322e8403d8605085e11741df83e9056e0f043408c8f1ef22162340cba115ee1c843f4872d0d022acc815865118e90f063908a1b0e5a323c7bc86808427072c30b83c1040e253c08f92bf140628d4014802b04252bde61c853318cd25ee1fd897a8b1b1bac43388330d4a163251ac3590ec6093c9814a0387820bec103811b129e00a40e5899b885e21be5c0871383060dfa2c6c5c30b190f0610383591cba0f04103811f270a072c1ac842f0e261c0c8e94713840e047c9c281cb00f61c4c9a143c1a2ea081c08f9385039601ec1ac886f0782222e35986bf085e149450183c290df081c08f93850b6a072c03d87030c6a0f74389c3d708b90d764458088840f081c1ac81d1049e081c1ac900f0ec60d721e0d00f03960d6430283c086bb1c4c7e881d12232349a103ca27040d084e97c871d1c41081e0e5820703fe084c43786050dce084418b86d311160d744cd85b9085e1d44503c25508b9266e103886f039607fc10782130c0a222c18b86d30fed0d76103886f039607fc107821306ba044c302888b062e1b4c4c5c7470fed222e37a866f049e02ca437c2130dce081c18b8359104f08f419d481588ee133a1aec213040e0c5c1ac86e706ba222a3bac4c30c65084e51382128c6f14ec4cd45efa6f61a84589450d8b6a)))) (q (q (ReplayFast.packedGroup 6 0x64c30192b500e6048c363811f0636043c35f879710fa462412b89730a6e0ca428784ef18a525ce5868dd718751a0e4fd8537063f375c5864257882a4ad41d1825713f624bc86b416582ca24bc8ad4163863e185418f86190c1e25cc5e68163063e183c341897318f2064c7ad86030cde0e8c4d18c590df61f1c582853121e226665058c7492e71a0c18f81930c32180c33783a30d8e1c84396899915d640bc4de81ed12e526f651e902117be08b483a499982c6064c34186c70df61f1c43e9189102e26644d9c3f323fd268e3648dbf149230824ccd387161925ce5578bda92bb19bc8178a3d204241d413b8f428d272bac7ad8b65209a286a1b6c6bd06d91a0e18f80730c0618546f386df0e061a0c34981ff041e392a349c31b021e047c17e802c8d0700a400f85b509fe45743cb8635019e034c1ee8c2a863f058c0c9831f03da08445d08683150627ec17a887d102e373464646838d0601cc4ae831e85eb2d7458f8c7305ea1a4a341c31f02c61a0c10881ed12e618144cbcba118f621f440b915b1a422ffa4bbcdd7017d25ce3418605160d21a6014847f0a0a3c12341c31f042207b40b192b510d21a0c5d08c8d10fa31ec40b907d1875249e6908d7318fd1a0e341831f041e07fc039897326ce249c192497390d2064c4fd81630d060c7c10781ff074601cc493897290d31a0c2ff816310d125ce10884150bfe4ad41928d0504aa1112341c31f042207b4341897303261a0c4fd831f04224ad40b183a300e6257420a890d8e5643a486a892f21251a0e0c9831f04224ad40f68163074601cc541868312ba10544de90d721d205944cb84e11219257610781ff26ce133c493c5b51c951a0e7ad89bb14250c7e18f8617063e064c1d189270d0627ec302894d9ef219bc4a5ca6b20e91a0e18f807306361afc08f810f0d05249e18f807306361afc08f810f15061a0e3cb807b06360bf435986bf023e064c3028a35270a10bc292431f86360bf435e86b305d61afc039819302c61a0c3058ba1256a249c4fd831f0c9a323434989bb1aed0fbe1f783f317f10c7e0c989fb256a047c08783a3064a0db43cb9141160631ec49790d121ae112c18f8ec8925f0fc41f98be6924f17fc434c917137a36da341c31b05fa1af41758073023e043c0b18193074621a44fd8683191e2f84493846d1c951a0e0c989fb17424ad4341864d10fa205c6468f2b18f5249e0579113203a43a479f907304ee275a341c193256a2e844fd83a306da10540578c7b0e56463480e90e91e7e435442a89d704f21a0c4d9486995060db421a92b5137a095a3cbcf0508fe4e12349cb5d06e62982326ca27149912668899390886b493431d8b030c690db69b384ce84af1b148c6886702ca1bac3498c2682cb4b8c6bb8be882c7048c039408d82c62d92039c36d09320594046861906da095c68d820914462cc402280730c9a26c498284348c9b0594046836d0c32095c1048b3100e6346c0c983a30c9a27ec17f892f1edd19360b2808d06da186412b820914462cc4022930500e6346c21aca830c7e1af435986350f2e4ada12bc1650c2e0db40b2864d041e21a412b8435160e26c2434c36d0c9a084410781ed03260e8c0b28257086a21a412a8f6e90d33d6c4fd86a116c91936326836d02ca18445d08b3100e6276c21a918d10ce26c472389a48c9b05941b6864c8ee718f4254464d966201cc4ed8daa811b059430c808c89f74a244c141c1838206fc5c642579ac2452a046c08d041e08441b681650326181412a84fb03da095c326877311b626144d1477392924c642ce89a28c9b25444934257862e452c6d5408d86da2cc40b2831b2582023403986110326181430c825713621d8c4a88917124e36dc4c292791299095e5d08b31008a1d8c1d1831b05fe36ac12b8289056e193485788690ee644dc5c647738a7625344ae877313cd19364fd864d0a764742493c3a3133119367ad89fb1c5e2902046c073008a18443b1819307461acc17586bf0c0a186430b894b110236ac4a890af1c6a2a8c0468ce10c9902364938977011a3cc251ac94b0b0245ac069835a9297033c061835a86db05941b681ff041e44744a5499992563f5a41ec9990386259a1b6c165063604ac6b0416582ca325c037883d06d928c681790b089f70bec99d416582ca1e8c27d82fb0ec6083c99d8165199a13ec3b181ff041e44749a28a4b04222e2c30d49358e9e1c4a27dc165107a13ec68d82090d7e1acc17f9313125e24d42bd8a91098e2b64574932d0875287e38586f289f720f49898a1f04220c6c30586bf0d6617e44ed84fb2595287e41e931302ca41743d18a1e944f30cc1b98b4c943f064c95a84f3107a0594369913f0b261664263870f13b6186c6d585df0bc6179c49e90b9003e24442ba82eb1aca1932431c6f510c5286e2ce85bd1e0e0fcc4758afd070a2dd2501c9fb1ef242c24ffc70b259127de8748ed10892437241ec11713ee1454916883c93ef1afc9c6483d822e05943d18251107a2e2c666861a925f095c2c9483d87fe4bca0b2c19302ca346c10486b3107a2cc4022892f0de62566381828e907b059468d82090d7e1acc5ce82fd02564d145018a4b107a1bcc4a9c7031273463c145483d8c3605a63598a9a82cb05940b4849985f64cf20b4c16502d212640c9883d0c2a24be203892e907b) (q (ReplayFast.packedGroup 6 0x1342e2890313f6084421a8a8282c7018408d81628877245c94c434b9f1e346a0ebc6c71345058e369862d00c24dd47c7831b07ae058c50392b5036f0954279416387c60f5c0b286df0dea1bdc24340af874606da039c19309e63e8c12d824904aa26d46d78b691439018603082fb0df21b4c039894f015e13441ef81d70052064c1a580cf0e2614742b040af83ae0184039894f00520bec0b180ae872f30e489a8c3486db0db422384531dc50db6778844b2201058e3a7886e815f02bc0308073129e058c03d83fb08b9058e0308073023e253c0eb80af23fa048c991819302c61abc36f8bf307d220544dd8a83083e30ea0ebc0af00c201cc4a7802905f6064c23a834b019e1c4a0b1c2fb0df21b4c7b5875111a60d2c0628707014e190c5fb40af80c201cc4a78163085e01cc057816300c2047c03d894f005200ac17d81d70e261d3c581845c82c702bc0b1806105f601cc4a783dd00522f0c49a431f80521f442968bf319720dfa0b1c073015e058c30a806123fa048c20a876303da1b4c2ff825509e64a7454183bb1795058e05787a300c201cc8fe935f0c3502be0578615015e185c0308073129e0bec9af91fd02461d8c37c86d304aa058c268852302bd058e1cb841509e502be0398061015e18643b191fd129e0bec37c86d304aa058c36f84d082c7048c20a876303da0bec37c86d309e6058c2cd81658dbe24c20b1c949179902be0c9807300c24c8c4a791fd02ca186c3b18255063e152421f824f05f6048c08f80af03da0f2437c814f0da610bc50383e907ae1d4436a81630876193c1b692f91ef110ee1b6843b1af229745288c7a8877456c63b436d9bae4db20b1c58d0cb616fc42987332412058c84f84bd0849058e2df89ad02c6144440587e90e5a170c4454163985a30940b18856863f00a417d899a83af10bc5c0416580e64d7c0304163983630dc26f8be6828310542f2406180e6058c030811f0412257c324893880c301cc0b1812303260e8c08f81410c2a186418f81d706da19bc0b28a310326346c325816504120e8c21d806104b61d9a030c64b00c2135a21dc1930876056412d82491b5e26d4577443b93ee01860308c8086db180c0a041d780e6047c0b1831f270a075c68d431f80e6058c1048141023e254c96442ff9daa436422790ec82cb3d6c8e88aeb25de2d920a0c1631a361ae4039811f0da605940a0928d270a0bfc30d807b07f610bc22e42ff80e6058c10481230da6059468d86b902824a3408f93851dbe0c7c0c98a8313f60bfc17e86bd0d660e8c30292b506da25ec325828b08761284121884f0be110ee8bb8b0308890db632586bf0cea0a2a18fc07302c6346c0a0811f06d9075e35e8814828305940b18073239a058c104827103260e8c039814f061a050421f807b03ae2a0c4fd8605099d075e039814100f6058c68d82fd0d7a1acc35f811f0c7e4e1418f868108ba0f5c9cc862f099614920a0c16502c601cc09181930746105495a83ef08da2a0c13b861b0412047c0a7830d0b9a075c0a0901883af23dc21d414184e2461c79d906f006e075c0f987830f0a484439a814116c6412c1208ec888db064c03981630412048c0b28d1b023e4e1430d863f256a0fbc20a83a308da10ee14887a908761112236c63f0d7a1acc236885107ba45ca236c2d917862cba0b2c163173a058c0b28d1b0d72064c38a912487df3d6c4fd91d10d060fcc8af416580e6058c104812304e2064c1d1811f029e0c340b28a830f1e27ec1f7843f00f611b4267cf790cde408476a803300d61cd43c281f303ae41d2236c07303260e8c0b1820902460594541811f0f1e27ec30283ef882a243495a4277925e0fbc612416582c62e740b1863f1a361ae40c987151b89058e0b286150c1605940b18193074601cc08f86d304ee4a343cb8643270a1bdc0448a8308de217c4fd9285018109de0c98073023e048c0b284cf0c2e4ad420a80af17420e8c4d98a8308da27ec4978f3b0a1224bc18d901905d61934837827713ca29b24d9c16302ca2536369929c899f17fc0b2446d950627ec17a416580e6047c0b284cf042211b49c244cf80e6058c0b287970246133c3d1894c92e72abc8ad894917b60fcc2ce8c28929b064c5418ba11ef229d46478a17174d1e5e08f9367269a4e12267c603032601cc0b284cf1506048c5d089fb0c0a0bd40918ba110fa462440b8a8313f64ad43cb81ed155e3232434c57523351e5e5d0831b05d626cc32644cf823e4d9c2d784ce82cb01cc0c983a3023e059430782110636043c35e82fd086a2a0c4fd85f9129905960b187a302ca31ec12bcdd71641059603981630246059412b82d113fe1864284c1ed07771b1c43e8aaf22b6205c7598bb485a32a0c363887d102e323461d8c991819095e0b280730246095c30c83bb03da0b4218fc86927090b46363887d102e456c4a48d210d2a1a745ff8db705a20c7a1ddc2570c3201cc0b286c7023e048c18d82eb0f2e21f440b9189077625cc8ff82d18a120fd41688e4317fe375c57f42d185a22ffc36d8b0092e718644b943bb877630ec7038c5284af058c3d1861b02cb01cc091819302ca180c30286c7150621f48c4881713f64ad449792030d8e0c6c17591ff0c99059630280730246180c95a816504ad1e5e35f82ff0f2d05960f6816512e614dc194915a84af) (ReplayFast.packedGroup 6 0x1bc03082fb1a36011c9ba85b50df21b4c13081fa8527034c902426189fe46520fdc06f0ec6084437c82fb00c2046c0ff820f26ea346c02385b500e607ec28682fb1526186c2178213109614b20fdc6d3107101ce039806f05f6064c30b860503f60dea039c06f00e618540c98603114e07ee55f82b3240901ce030806f05f6046c09484071a361d8c108937503261b4c12a80730d12304a039c6f90c361c542f185dd20660f64279814080df01849ba807300de018430a85ff0c16098454181fb07d204a45d0826598f646b464341fb80e60a4c3218061173a064c037861704c22a0c0fd860b0c2a4ad42ff83a3025231ec1688c3b07e612841ee90d1088a09942eb824920950b4686c907507e6075a149c06100e601bc30b82610c16185495a85ff150604a45d08c7b125e46b4132c19118fd098600f80290c72417a0fdc1930c16185c30a92b50bfe27ec5b28f5b02521a0c8e89163234901ce03781fb1cfa018403982d107f60ba41ec83d506e901ce17a81fb00c201bc73e82ff05a2064c54183a300e6186473e8f791295075e619926f169901ce030812905ea07ec0378e7d05fe0b440c983a305d2183c0eb807318f231643908bcd0e5a13844cc867e80e70bd40c983a3214e0bd418b806f03f639f4030802b05a204a421b837300e607b44b9407383260e8c030807300de40bc8738421134e0bfc245811b12ba026c7d1819704ca0d6c76a8fef04c20a4c87680531b4643ca1b9ce7d0252064c1d183f3072e42c218bc06103f601bc73e82d105d2046c36f937285eb064c030806f03f639f454189fb0c322bac3078f5b05a204a48e883f305e90bfe104931685eb3d6c36391ad16c90b4621c819300c201bc0fd8e7d1506180c4fd8605256a0e8c16883d902363542168c01f005211141248eb683f707ec217806100de07ec03983d5025210e40c983a305a20ba430782f502360c5c17f811b041225bc3078129179a26446138539133d0bfe0c9806103f604a4037807308720b44174860f05ea046c18b83a3041225bc13892c90e060a2c1218a3107aa0e8c17f8e9d0d8e1c843f4839707e62794837902b10490c5e8e88aeb12a214e41c242f580c201bc0fd807307aa10e416883df03260e8c030806f05d2183c094869303ae0bd40f682550df60eec3e38bcd18b22c14298899085eb0e8c09481d70636046c175831705ea31e462c86fb09c21f1c874853116090c5e1d183e312ba065c2b342f585ea436486a90d721a641bc26d853f0c4214e460b42f587e623ac1f887c306e62f8a168c3e10f4a18bc30d870319ed07ee0c98317150601bc1d181fb0c32181450141fb862e01bc03081fb05d2183c9c9831700c201bc0fd82e90c1e0b44094841d063607b412a84f305e9107635f8b4a87c70e8c81783e321da436483a8bbb179a3acc2468b3b14650ba60c98a83074627ec7bc81290236101c87841fb8c0616c417485f9272507d60fa800703f50f8e575841c85a30f8c168441d874640bc5dd8bcd0c4e43641fa8baa85eb25cc5e642d187ae0f94030806f062e1074308819302520b4468d811b1f1d0b4654189fb17420b4417a441d83262a0c4fd83a305d23de486f90ed21b211049c8431780de143418b83e387c601841bac11b06e90e167ad91d115d62d941f98ac714350c963528f5b23a22c447038bea862f018408d806f062e0f5c17e861b003e281c6b0831a862f0f5c2da860505d34ad437185f1049213ca037c06100de01cc174937507aa0e1420e864309410ba6030937500c201bc03983e102520ba41928615173a064c2178a8313f60f5400f84c90746182c95a827721a641bc21c8f970cf202ac15690d51e76423c247827514850ba6037802b0bda064c1d1806100e6022417483170bc619ba18bc61907c201cc26486d3087205948a186350e06379c36f8c9709a20c5c12f42e980de0ba420ec4390cdd0ba603783d505d20bf6108924c85d301bc2f1842f0c3501ce1ee937480df064c1d1806f00e6022417e864305d10bf6037806105fa0e14301866e870b4dd41a5c5b510290bf60c9807300c201bc369871510c619bc17e811b00c24dd41ec8d5085fb01849c1937480e701bc039861500c2046c030819300de4dd423b8a83025227ec03986170c860e8c2038e1b05d31a246e2407380c24dd423b8a8308ea00a43378c8505d2180c0c983a313f61c540398dc485d3062424e819880e71ae40608255063501be037861500de1864039416396b62e3c1c28b1680e701bc3078061272601bc30181930746058c044807300c1059606280c70ced01ce36980730636083c08982e902ca4dd2174c7470cdd01ce35f86bd00e501be030811b00dd01ce1f3937480df0d2c0c98061074601cc03742078b6a0c92039c1290c2e182c2038415256a13cc64b80c30226053403940af855a0ba2037c16300c201bc057845b04aa0c6c35f86bd05fa0f9c49140af80de18440c980610252181421f816308ba0fa4197804d083a0f641e4820703da093c11e80af15221b5445184fb130902be0f683a3015e437487190e91da24254827829701ca021425a8dc11aae27c43f6819b000e47ec4408daf043d02be7ad843b13f501be0c980610252058c20380af08da095464b831b00de34e408986bf0d7a0bf49ba843520a60f9a236c193074613cc4fb841522f6))) (q (ReplayFast.packedGroup 6 0xb06130801f06be0d840478a83136228340df82091ef22174140c2cd14e909860c9808f1506007c1b08ba6841317e4030408f803e0d841308193011e0e8c03086110bf20bf42d4863b03e6007c12e824704b20d8410489fb174e0a041748a7485030af455e83b1206e3ab484887d901ca112439682a50bf9023e00f8361011e09866478209a0720182047c06105fa084402681930b520bec1b9838507d218442fc801f06c20d7c0478261160600b420183d918764c4c347820884c30fa408b810101fa45ec61d8e6d0413235c5a2408b81161f52047c04d122e462c43688710e5a1f6c0478209160600b43d284010c9e17f451e8e451489082617d811301fa0e041c183b2811f01341f48b7312d2150c047802d0806100498982610cc5023e08b89dd1705018600f836100c22a0c6478193003e0d840308a83050227ec1d182f51ef219bc047843f061a0bfc138820920422e9c12c824704ba425c8288ed5058200cc3c4806885ff2a0c17f42818326007c1b082f500c20a04166c20905f6064c17b837f018a0b343b38289032e4a7a140ca83191e0c943638a83191a321c53a8ba71b7229ea0fdcb9f050228ba030c2f5011e064c00f836103f60f7c18f82ff0c7e082408b806085ff323c4fd8c7b05fe29d2030c3150256201c3a380611ead0ece1d883b3057a24ec0df89c087bf07ec0c9801f06c22e841ef82090c7e0c7c5b78ba7165a46343ea909c87bf007c1b08ba103f6064c18f89fb1b190c7e17a8b0683f70c7c094801f06c20f7c0fd8c3a86eb0bec00f81930632049408989230e8e0dca0fdc193003e0d8418f83df18f62e8417d808f06320494089874706e6248c0fd837487bf0bd448b801f06c22e84376438585f6064c1048885059a0bda1b9c1eb04520bda18fc2fb05ea023c00f835f06c2094c123821306e6045c095874703d64d149c5842f063d0dce17d8ba106e62c1c61d8c7b06eb21f440b9189181a0fd434d8e3c86e74cec02680450ee50d6e5418a7516de323c5d38b2d14d61f4a192ca8318f50c5e5068c6921422e9a17fc97f174d0bd6302808f803e0d84047861a83e734144a1862e811f007c12e808f03e6007c12c86d3062a04a4092811320ba0f5c5b0934085d318fc8bc42d184b245e2047c01f03260b441b0808f062a2a0c36982f507464ad44fd80c105d2111217aca830df20ba42798be085d345c48b042d183e6007c18a8319048e04942d786f50da607ac41c422185260dea0f9c01f048e094c12c808f06be0d840c9831503e608841d192fb150627ec06088488443064c00f836106be023c12c8253048e0c540f9812b022e0ba20f9c3150b9a1b4c5d092c1031208841d192b507de030422285df0bc6179c85c804505a207cc13b901921b2412c847938f1e7507ce95a8ba103e631ec64689e5187507ce1d192b507de03040c484450bbe18f40f942d1915e4ad2110c18925820c5436986f911564ad4168822104ee062474e854d09e60a5c2ef85e30bce439485c86c1008a13b417f82f5135226744c48a9912f90bfe87d90251e8e288439190f885a34ad40c482d085eb14e461d42d18df213cc2ef85e703e642e449e8703008a16441bf8cb9094508862d786f909e6178c2f386c1150a18bc38185170b2107ce25480451071023e00f8361011e186a0a0c83d1259023e00f825d0b9a007c1b081930e2a0d7c369825904a6091c0a082d1011e4b5438a86d30b9a0b4404782fb10c61c54819840715060dfc99c804516d24abc51d408f880e1d6c38a86d3061a0e8c95a81f3031637144318a8313f6413c84a901f1da2023c7a0849f132107ce1d18ba107de413c84a8feb203e3b4414b81d5006608843c69211002a1e143998f4103e622841388151250222047c042d18d161c5427a83a30da60c5408b812b10c62a0c4fd80c10ff1050600f836106be0b442038415028238e4395827721f50b46168801e85d31be499842d18dc61da2103cd05040e23ea0b4d1d11eb60fcc0b44189a62641720b4cb6513f625447ad902b122e150c44b4073808601f2037ca8314ea2a0c6468b6f174e232c5964061a4ae08a40f5401f80de333400f876304220184094806f02d201cc17d811b0426346c9ba842f0a5a4aa41bf819715aa095430c81ed1b5606241bd82ab136224ec2f78bb28313035412780f282d3007c3b1807300de08443d1861a803f01bc3d18073003e19bc0c98a830746280a00fc06f0f4601849ba819300c2007c09481130636083c10881ff02361bd403786d309fe16d436086d505a20ba421f842f03f605a450383d700c201bc00f8d1b0636046c089820f0c3a064c1d18073049e095411e818911ee18ba0c4c16501560bd42968f6f0af625540c480651f4a28946e087eb0fde459c39e887f10a6398a17acb1b033105a64fd91d112a214ec0b442e980c2007c18d820f02261bd41088a3e85a315d4710401f80c2046c030806f0d7e1acc3d180730d7a4dd400f8d610c3618ec23d41fb87f618f423b84a082d31bac192886680e7018436980730df20bec3b19375041e044c9a0407380c201cc089831b041e07fc2fc806f0f46064c302825507461b4c9cd8a3f150627ec060407380c2046c030816926e901be03782fb00c24dd408d82131a36011c2da807303f618e4317826110960f74296426182f6140c23f856683f7) (q (ReplayFast.packedGroup 6 0x4a407cc06101f204ac18b860b04420c7c03083470dce047a095c061201e07fc174801e81f3018493f810701f219bc7bc812b03ae08840f6821110fa205c0e88c7a8257007c43d85ac81f3018417c834703260b341308221041e4b0498982c1025d01be7b584a6803f03e403786d3062e007c17c8987201e04940f681ff02563cb430c93930dfa1fdc9ba83e1036e2f6c5578bcc846f08ec1ad807c825701bc00f80f9201e07b44c38129020e265a07cc06f0da603e437c82fb0ec607fc108820f046e141400f86e70fee0a041bf85b909a20ca4095428181f201bc00f83150ec509de3d38a5a846f0a0407c411f847a0d7a089c22b045e047a07cc06f01f2044c975801e822701bc00f86e706520bfc1af40f980de007c0898317064a0c5c13b806f003e044c19486e705f21b4c1af80f9146e452c11d823726b22f4c19e435f803e0be48a5833e84ef041c089832904ee0c5c037801f262a0d7a0ebc6c903ae3742194c06f0652094400f938b03fe403a194c4f500de007c17c83290c1e1e6437e900b1e663d64128432986ea01bc00f8123032649fc17c81070da641944c3861b065223a21bac06f003e1b9c17c86d30dea261c2bf427784ee2ee21afc35f18f50dce363886086db0f1c604435f8d8e4564493435d87ea20c217acc250a6a315a0fdcba3172607ec5cd4107820e49fc0304213805a476c07d8528820f041c089c98700c1041e08385ff00c21b9c03781130ec60be418b837f01fa07fc36986f9020e20144c0825100c2044c03786e70df21d8c17c837f01fa083c0ff802d0da613448ed812b98624ce2089c061020e01bc17a8113022e04ac09486e705f2064c10983ff076e403c053823d06b729dc19d421385f22442089c06f020e018417a81130dce190c17c81930e1e0c6c4b08189a64a46c4413411380c21b9c08382f50c860be403786e90da6062408d81130636244430b834904aa4e7a0c4c10705ea190c030806f0426185c17c819326264b040c482c10952011409743499ed64ae2192c31f201d0bd603082f9020e01bc0c986d3064a1b9c27a8117122209441ea83d70ea23a2c37f86fd05ea0222194c6e70e1e454c1288df70c2e271c2bf927b01110c960308317044207b4083831f0c2e38e41dd937a863f07fc3698349250e08bc11b823b17a64d6408fc6e705f2064c369811f0692051c60587f723b600b41f0852e862f0884030806f062b0bfc10781ff0dea0be436986e70fee0cfc2da814909c50bfe11e822085fb099c31842cd821e0b3217ac1bb245d0b3608f86f505f21b4c943822b13150826016847f176d01d603a80d4820f018417c810704120184083900f03fe045c37382f90da609444bc835d1301098608b812b05f21bd43a38f3283e3116c28a410780c20be403786d304c21b9411981f10dea16bc0838aa51221098671c82cd00c20be403786d30236047c13086f90ec6253c0ff91990a0a1b9c168c4d118610986030811f04c219bc17c81930da61b9c1a49287028e043c53b856b045643fc01680b309a1098671c8261059b351458942c1803604040a48c63151e0cf48d78c0a84c31bd403082f90da6047c11081ff021e262a110d00f00c1084e1e08060841307c437a85af1e65081e43d861a83c32c6465f416987963aba046ccbf0dae1b64584406f868e0186030860b0326007c104806f06c227ec7ad80610bfe084a037c08d032608241d18061003e01bc32281e080df05a4030808d0e1e064c10483a3003e0d845b78c7b14ea078498f864314d601bc6468c0d0f8a200c4ea8df508be1d3c62941e183c225820b4c061011a2534541408d8326007c1b08209011a2a0c4fd806106be081c6348169173a29aa103c193003e0d840468a83174d05a65b789b1165a07143e09114811b0234030801f06c20d7c0b481290c2e101a0b4c0610c2e018404685ff0c72081c09481688383428c643408d80c2185c046408f838209840e289f4811b064c10483a3003e0d7c1b0808d13f6018431c808f040e4ad437a8c870442101c5b68689048e09741b68e9f0bae436c2298eca8443064c104801f06c24ad4046808f13f6018431c82070581084e48b927482d3064c104801f06c24ad41d1835f02d20882046c1930412007c1b092b5011e0d7c109808d16fa14f42a183e91325023603086390412023c1038193011a0b060c982090746007c110c25d13ed084e49582f51eb62c846b48b94841308245ce806084130184305821300c220141044213841204a436982090df2018431c8ccf1526007c1af82fb04260d8416085b50442101c217852d15aa212c947862e84430b4411042c186ea0822110c2cd003e0d841048221187631ec194841e84430b0411042cd803e0d8404782cc8583064c17d80610cd20bda110ce7d06e90826047819304120b0417d8221254d0bd65e0854307790ba627a8a4b26890b4630b8060859b2e8450842c18412018436986891a1508260308ccd003e0d840c9835f00c2023c30b860b04122a0c17d837f02c231ec363831685030bec8cc42098da64a7431c82fb0412045c095905e84c3259c0e089d88413084c98991f90c5e341429684b906fd023e2ff8061803e0d840478a83191e064c00f8361011e0824030835b0c920b42104c2c1025209840478a83003e0d841048f7905022a0c61d86c9142d) (ReplayFast.packedGroup 6 0x440c583ad038e0fe40cb82f3054e3f9c7f28fe91e1e255c1e88f1f091e197423442f39ffa3c5c0188d5920050a9e02982a705e6255c78943f9829e062c1d6836305a619b417180d50996131c008841104860fe2336c06306c618260dc815e88231044282c0e101ca3f7a208c9d30e722f443bf81c71fae0a8c4858f610c723d7a008c363098617440dc801100c6057a1fcc3f901c203947e543f980a6274c39c8bd10efe071c7e38fcb1f1614147e6401184b60042142cb2906b62c72008c3ad03160d8c26185d1033606ec0da81b90486053c1fc84111cc20a147378e771ce647c4008877c850b46fc8f88e87050a3a0a208cea31d9e39a41428e7a87f30d8c26185d103720eb40dd81b50486053c760818b049e3a4c7488e5f1ce20fe474040758ba201d21dec02d12e229c21ddc6c50df6182465f42318b52104436783171a0649ac1188945101245941bf83bd23ba0eec89083748cc7180c56c41b78c9216a4012924d169e496c0db465b89ea1b7c128840320fe4b2a32bd18b0dae2f52326c217040a00b2095c12b114518e602c8085096a499231bc297119d18b607d87510439181e762854f1ce917f681d8eb921523cc446f90b08bdf145c42245ed86fe179635e926a84fb167c891827d1035177e355837e8b87194442345bf874602222dcc4ad091a20da2d8c5f915b116b601a8067196603847e545919d96111c76744819ed612022c6c8f5183d15fe86293468ad703ec6d54505810249220efc63b0a09076e26581de80af015c0ed41918d8e06422a6c4c30b01076e0ed829d24cd14f628a840321ed14ce35d90c722390e7e1cf80c88a47455449c450fa3c20a22271c6e709c5143687080d48a131b8450f45058b52457227dc6d109f30e7c974420187aa0802276cb51214911962da933723310e7e27a846525cd0e7624a899485fb0c0416d8645047e0dec1bf8099073e13b417e42cd86020dec1bf839d09da0b3416c926c89db16d40bb874723c2027c94a44e3860a313223dc12708f511de16b80aa87cf18f4340847707cd12f618280fb0979136e2da91f887eb30341fa8c3a89af0b044c640af82ca02ba26ace871e1e3f1c7f288df1fdd126624c8c6524c22f72268d17d005906460c8915b235a2b740f78a64899f1b1c26791ad14cd133e3638051235a2b5a25ec2331bb112ee18192aa87ef1f7c1fb43758dea0dd2253c87b25d1127e37a8f76893b1afc8054487955e2b7223dd3571c5511b68a489d2888b106c640441f814a107c0cc440981421022203c47700590fc620386bb07e111065ab8e20825704ac466443b8c7a11cc250443585ae2e1a20fc0fd180d0fe607483f885a30b4411f441d980e12a210dc04b0435101e23c868e87e31bd423c84d511fe05ec831931087df1bbc1ca4315910a4a541a580a310122514149831487c70d2c37a8d0f06f61a1c91443dfa4d245fa046c6e924ea1b6471c808d0c0a1cba1e3c2d705150f063ee886a862f11e493588f90d760c5a1dec37b1eba34dc1ca43bb9b1219b417b4361803e221c13d836115a50ece1fa850e86c3007c1b0888715590e161bd8e5511090d8600f888706c10dd62d78aa886c31b148c6835f10ce0fc44068605153d0d6e443835a86bf1b14649435b803e416c93a43498b3a07bc4a443478c0a181a191c029183100461918010867b13e452543298dee1bd48bb808903761be41558c0b07721ae428f86ad252e0eaa192c6f524f6034437c83a304662b6c8f3824123ae091218fc4f527110c6e00f89a0862f32dc987930c80230a8c008431581de469a17fc0fd15e90ba64bb8e3885bb18fc44292951916027c16883951eba1af444d874682171b4408542d191f20df468784c526550b3631f8d0323ba2cbc8ae41758c7e05d2160c3f507e22eea140c7111a1503ce3aa842480ef01dc079427b8bf2007c3628887231a219c4064261872e14dc817423b860248e2110c4f50806318c108c4130806483a107c93d1f11081e41c802d0d7e10e42974203939213d48628c63025907fe1a6825e83f7431c9ae41d785ae02ca0bac17508fa0b7414541d181e20a420dbc4bb00924a520c9c1d5002a358a0c4d2a9273104ae2998636823f1b9c360852b0662022208dc6f525fd045e3a881068227177c3e8410f8a3e1172083d1550cad03e63229086811b023471c40cb88be134a030c31b04064d12010cc5713fa070c5c9401f80c2007c17c86d303261b8c1a38233067637640a5927b154a0524488401f80420d84065801f26ea04a436f860f0da6018417c8f2d0c321c0c37e83488197008436f83610da603e437c82fb0ec607fc10791db00c2032c168894e81f3008403080cb1bce4a1c08786fd0225032e110806105f2032c01086df06c2047a065c02106c2007c27a811714962442010c01f020e1b4c07c86f905f6018493f8987201e07fc10787f7023600843a380cb18f5046e07c8061201e083c0ff86d305f61be43fb83470dce261c00f831726b216e4922898111a61c1c321811b047a2fba08dc207262503e600f81930da603e40958061068e0be408d8987201e1b9c09281ff036e190c0c489230c2e08dc9cf83488313007c321900f05f20d1c0c989610e1e06220dbc193020e04ac18b8061201e07b493f8987174207ec43e8777102e07445ae8c6f14c231cc15e827a8257))))) (q (q (q (ReplayFast.packedGroup 6 0x410c06b80c301da3c747e2858b01ee40f424880bd031606347cc84e7254241042a484ad0782119a05ec0ed1e3a410c07b903d092202f481f90451f8a162c001851b01ae2cf43a287490efe1f3427280bb112a054c28f8f6681ef02f481f8003018e36546cb83d508ae17ba05ec0ed1e3a01fc7e280f1206a4114001904301ae3654275903d00861744245848f20820f5c2ac8eb11f56071c2a48f99031a067405e816d01ea03dc08d85211ecd02f625780590b161db490d80bd0f9a19843bc8f1b057607322e8d043095e3f1482280030a3621d43ff87fd1c0610cc3a08a5300f303b478e8fc501ae030c0488079031606342a485c9a5423e62275cfc501da3c74821849110ea120e3ff8e031b850a567cc82699f76410203cc0d7018602446ff85d280cf03b474d903f0a36035c01a80670e66410c90487aa8007410c82380030b0a4112001d047000640fc03c8f1d1f8a01fc02c90430962146c06b80c7034609a41b8926525ba1fec05c890709ca3a6c245848f092203c4820903d206a010c22d848284d309a40d190430962146c06b80c701721ffc41084e50916123c2489041207a49047b640b98062146c5e8829480f3000c81f90471f8a068c077903500b2410c25880d700f22f4480b903080f33f140d180ef206a016482184b101ae40c480b80b91c0601e205ccfc501da3a6c28d8009052901e628d904309621092001c00300f23c7407780b880f3411c001807904d33a6c07880b984d240d203cc079208202e482184b10a36035c27587330e7a207c3e692468b2306347cc44eb9f8a00c428d829480f3410c258851b00f21ffc5e88269206a03bc0788f1d1f8a3a6c0188295a47e4112134c295206101e628d904301ae1394247848d1e3a40f40779035053609a2001d043208e12c403c8f1d01da03bc81a84d51d363f14821851b01ae127402987ff0ff62f441b8800300cd135628d904301ae13ac689867b09aa412203cc0791f8909a64b5904880f3411c0d1807f208612c428d80d700f21fc413487fb0a921394245848f0b2101e628d80531d3601e42c988d48a37410c0638d951b2e10fc8228453089a111c74d903d207e03c407683d512d640d478e8fc5209219f42c5829b0baa411c2e881a3108a172428d80551ecd1756821904508a63a6c0789035088e40fc226903d12d6412414d84b31f8a162c0768f1d00fe19f406b80c30a3e3d9c02a8153033e23bc3e4848f0ba7139c82045d1a0864114226903d08a63a6c0218447207e0f544b888091f8a162c078859307560efc0b1903a8b93410c258807f01ae23bc134848b091e15242c8d14120810eae06180c5101225c41d5448387ae120c20c90310c3a172413590068a0b25ac81f44e7831606347cc80fd0f0d13562f18164893b055c82243f99102468a1f8c4791e990c960bd83f885230fc402341a78342069c7c6424188a6258a106c9710ea5075e32486b70dea1ab435a86b90dee17e4305820d0cde09040eb808924b20a4412d82590489075e35c86ad0df2075c059927b07460c9412c85d482e305c42e94469841a0a3a007c2590486003a213c587092908c6012823088230cf41c0849d11c90fe65a38c4a8787117c41142f385f6226a172c321233e1f5498e42b1841a4c5a104c17f04110a9e1a68d1e854b1b2c6e9869d0541090636785cb0dfe1b02114c9fb06b63d6a0f3c66f0562457205ac9f7016a16420e3c55d1c6106a611481e705ed02de05b81a91d1a111c74741a98892112c7ff40b79fe63a242298ff48023096c0e3801106c6017a05ac4530896436a008c011016e0d8c12d8e84802302dc1b1801104b6071c75e4011816e00441b182e305a60b9415280b504b63b1c2eb82431d3502d617282d305c60d8c00881a9054a02dc0a7818b075a3c7c3f587ed0efe47ec05a82410b163b62120cec1219a090412690431f724052152cb3709960f0c3818908838f0d8c26386090ba106a605b801106c606a205bc01106c6053c0c583ad0a0a274c39c877f054a02d405b90c10b16430a05bc14f06c614144e987390efe0eb40c582a5016a071c0ce87350e821ccc90480b71b820d8c28f90bb031635742c58f4b032e3ed2152c66d054a0a9c26585d0854f0d8c7f142a586c619b428282a51fb6131c2e842a586c60a941218fc4816f19b400882d705c6046415380b701c203640728ff71e2a02ac2e8848b098e132c7f9900307a20bcc3f3843308d218847e942f3884e090c7e542a786c619b4008814f03160b8c4e987350e820a9c1fc8411032e174459b82f3098e3f7426a8d5d1fbd135678882a504863c22208c19907f20a9c0a789d30e66489c336801105c6174459b84ab098e10447c8887f1ec1104616b836302320b8c055814f13a61cf43e687330fba48247ed8fe309160f4478f84690ca218842738fd287f3053c4e987390efe0d8c0c583ad038e1c7c0ce8f55029e274c39c877f03160eb438f82a70e6a1d041b1866d00220b8c0cb85d1166e131c7b983f91e063bfc15282431df10fe60188091091e3dd2153c14f13a61ce43bf87350e8219b4008818b05c60b4c1d680d5098e132c1538f53032e0fe438f81a11dfa3df46ae8f7e87f30fe40d58f611ec6357477b43f980c6090c26a42a785a619b417180d50996131c255814f13a61ce43bf87350e821ccc3ee920900a6) (q (ReplayFast.packedGroup 6 0x3e2205ec077208641140818153207e02f47b380eb02aa05a40af896c82d3410c082904482ab410c822810302a640fc05e8f6701d601547e280e90b16067c46c8169207a05541ee833d175241020b4d043208a040c0a9903f017a3d9c0758fc50b1623640cf80e900aa0f540aac25b1d3240d48248d1309660a6c39340eb80aa00042268453207a3a6c12a825b12d6325c8039035209204747e280eb09660a6c33e858b033e1e8478e8e510916126c4778085208102f608190452086000405e8453188e3a6a05ed0452086040c0a9903f0a3e411c2c2807712da056474d90452086114c0a9903f0a0e01dc28f90470b0a15143d980bd1f89054e8229043088e040c0a6cfc50b162f1a081c43f208a410c283807700024b1c81f8103023a0944732814c82074b1c81f887b087e4114821850700ee000494f8f1d020640f422d814d9d3633d43d98545020b162c7e241038f5600e424883f681e71c5c25140f190fe3e6206bc44b07a212d48118d3480ef01dc7e240b9891e44b204ac453208901e63d5903e80ef05a424e8e9b029e000403b81031cca01e203bc49d1d36053c000803f01f6007c03e8c1f00ee14640f84077829e127474d8001007e01f400f80fb183e04b403b9047012a101465090430b261624745852511061acc81d838102c60efc23b8198812b03ec0a7849d1d3601e600f8251183d01de22b825080cf007c0984037891e1392001c01f0265000606180030d66000478e80ed006e062c033814f07f20be4022857e80cf000478e80ed1d3603bc81a8067208e3f14821851b01ae40c402981a30962405c5e88d7c806f000478e80ef206a03b474d8067208e3f140d19043096200dc3bf8e11206100de0008f1d00ee03bc81a80ed00ce411c7e281a32086162400180d7018627a40e483af029e40ec19983f88003019c8238fc520861624258851b01ae01fc05c84e50ffa1fec40087410efe01e44f48091000200dc0188371200e3a6c12690350572025203ccfc500f2030c0c5818d0b9102e68218491207a01e482180c70916123c7b6904080f3019c00186bf0a92158c03c818b2086019c82384b10006030c08491d9030240ec18081af206202e478e80ed01de3a6c81a8fc51c2216241d7877f0ede053c1fc40b9800601e40c591d9207640c40339047035e410c25880d701e640d40788fc51d36014c05c8eda81e7000c03c818b0212030c0c090310106476481d829f00ce411c0d7904301ae041474d8fc50b1203cc1d781cf029e00fc93e4105a086019c82384b10a3600c491e40799f8a410c03390470962000c06b80c30b12068c082903b00f23d9c2b687e30f0207240a99044820b019c823904301e627a41d7903501e23a6c6de904481e7019c82381a3208616242588779103e15b203cc10503460ccc0a6856d029e1f8c3c081c880ef410c03390471f8a162407680d71ece468c346877d17a203ca033c003208601dc81e815500f23a6c65987330e721cf490492270efe1f343d5903f0a3e41147b3806710fe40ec7cc81ab02123f142c583910b72062c65c904080f3055403b903d0006146c82180d7018603c40768079206a3c747e2903f0a3e41147b3858b007e071c3a18745246a204c3bf887f0a8a1a347cc850703161e2c83c41c7a086188c13a903082ab05547e28079207e147c0b4d04502a63d9a03cc077207a03b478e8039208612443d587e708661d0403c415580ee40f48218e9b02aa05a481f41558a3e055203bd04300ee12cc2578505209103ce74d851b1af901de8228077038e3a6c07981571f89071e00186b30d7e010c0e3852b07aa0eaa0e3c0030d661afc19981050a3e056454840f380ee000c28d90431d363f142c580f31ece0ccc082851f207e013467a877f0f66151428381c7033a3e641bc91c0838f22540c580f7803e04d2079cfc50a36019c8b380bd8e7235f2033cfc5033e000c28d904301ae3cdc1c3887f063a00147cc8d4d075a019a03bcfc5207603dc74d80f100860efc82280f71d3603c481a83af0532068405e8f1d00fe000c28d90430186162c03b814f02a63d9c28f8881207e25c402c83c901e501de03f9057118a01dc44640f7834202f478e807f0a36035c0298031208a48fc399829f0fe102f682180ed01de3a6c81a8fc5075e0684274904480cf162c0ab884d247d000e28d904301ae000c82280bd1d3603dc78e80ef206a3f142c5815700ce40f413481c7039a48fc81d8739075e068479742699b2a365c25984af095a412481f90410a2e147424d8f4e839b03dc78e8067207a012482280bd1d363f140ab90430b1603bc81a80030a36035c6ca8d97038e48fc8f1873d0cf619f43e6904909ca1c7424585f70bb9071e033903d1f8a02f474d8003208636546cb80050066401c0e3903f0f9e3d9c29085190c59071e7e280bd1d364114001851b01ae147c7b3819f139d019e82280bd1d3603dc78e8fc502ae410c2c580ef206a000c28d80670b5a1ce439e877f0f9a135405d876f075a0ebc81d8f6514e505b6256904081ef3f1405e8e9b00624114001851b2086162c91f81570e6a1ce439e87410efe1f3409d8f9901ee40f40b6848b091e09a20b6c51b2086035c061809109ca12b42e940f7817a3a6c82280310a3648fc39e87cd0e6a1d04821858b0006030c59e85b90ba502f682280030a36) (ReplayFast.packedGroup 6 0x3d9c821859301d615144088bc30aea489c95080f08177410c06d8f1d012a0f540268039000a02ec245848f20821304581914108aa0e3c0aa8b3305be21a205dc077208a114c69a873d0f9a1ce43bf80d9007200142c184e5096212b48239041197202ec7cc40dba08a01dc82180db1d360394229846d010d036e01c904307aa013404a8001208a00146ca8d9708ae01f40aa81590b260d442898f6715b203ac24b8aa9256902561ea804d007200142c180770002009c07a80fb01fa3d9c7cc81a500f23c7494f9043012a04f43b087cd010e3a6c03e934f0b2616c420d40878072410c000929f208a00142c180e508a6021a04ac077087e115c74d80e5035501e607d8f6701fa3e640d280f5000a160c03b813d246a1df405d405d807200142c1807701ae32cc8a488368073411400280391e3a025403b805d207a410c7e281971f3206742c1818b01d207243be8bd119663a6c3c087cd1c061de42268593020601e406d914109ca1234820410380ee017481e904300723c747e281971f3206740028583031603a40e4877d17a232cc74d877b241a15246868fc300063d9a06dc4b3095a4124820861f21ca40ec818861d02d5025603b805d207a410c01c8f1d1f8a065c7cc819d000a160c0c580e903921df45e88cb31d361e043e6877b241a1de424590450b262454226887509ca40fc25990490c3e40ec818816b06de18740b7854922ed017601c8f1d1f8a065c7cc819d031600142c18077208603a40e4877d17a2017404a8e9b238a35f204ad04300ba40fc25780391e3a3f140cb8f99033a00142c18077031603a40e4877d1026411422381051ece000c283854480bb00e478e8045000a00041ea805d1d36115c2c9807d15b204742fc884e80bb00e478e8fc5032e3e640ce80050b0601dc0c5904301d207243be8bd100ba35f2043c48b093605b4272405d812a410a01cc0050316160c01c903d010e3a6c7e29043012a036403b8d35031a1ce4823877f00b9021e7e29043000a00e481e80db00024114043818b0b0601dc0cc8103207e111c25781051ece05647324105833e1a3400987788207013422b8103023a01f201cc03901b7036c7e24039a08a0fa40878f670072054c0828e9a82a73e64002858300ee114469a87390efe02ee09d8fc48073043c7b3818b017640fc22183cb02a600e2082c251000500e601c8077020a1f2c74d8507000502ee7e2810f1ece00e40c580050b0601dc05d848b01221d143bf81c9034602f205dcfc50072062c002858300ee00040a980910e7e1d143ee877f039202ec0d181a1208e40ec7b48b372082396c91841538922410a087c18b021e1d1459e9042821f062c002858300ee1dfc3468fc4820b34d406c8550817b147c823403781f6007c8f740099d3601dc0354005a08641140828009017a3f14002800302d23d9a009d209244e1094009813c800b410c7e280e9000a411c087903d009a002421f80771d3606040e38f1d02a634d40c6815f0e7a06e43e684e7208212b401b41c781d201dc000929f0357122c24d9041095a09b20c0ce9b20863f140029047021e40f4004843f031606340c08f1c831b03a403b80311a6a1cd439c87410efe02446ae813b09160a520c0c18b1d36411482181971f3205360ce8654800b411482180bd029a062c0028f6700063a6c7e281a30ca900160a6818b20864114004843f00ee06b40c68e9b0302489c09e8fc5000a31f20c6c1390ad2043c81e800908ae14b20c0c43f00ee039439989d2829b002405e814d1c82019a0a9c0bd00ee4ce42c88928829b043c81e80bd01f60552087d0452086002421f80bd00ee043c823858509623f140a68f6700063a6c659902d0e7a062c3e680d7106d053625885850ae203a403b87b70fc620043c084e5029a1a32087cfc507d2002405e81531ece043c001c0fb007e056400141538012054c74d816980f6067c8229043017a01dc00f8131183e062c07e8895237e3e620a9c139208641142c580e9017a01dc0318cb302be1ce43bf868d0316019a0a6c18b01ad04d68b487aa81af00042458491253e3c72004d045001240f4821844d029901562c387e1247d002602a903f208a04d474d80d70916410c7e284af089621d43ff8e0317a21094004923e81af015481f844b017a01dc0008b9707ae410406b8dc11e3a1fac72881970efe3f140c58f99033a22548214135a08a054c02a903f009a02f403b800100fa05647e2801f1ece067c09a818b02d22e5c1eb90432082111c44a92171b8105a602680bd02a6007c09a818b033e411402a903f00ee122c82188750b8222520a9c055017a040407d90450a561b7c4dd4055809a02f46ca8d97109e0f5420b848b02a63e6402a815501fe03ec7b381690b4e2f220b4c3d500ee341421e8ad912864104255904710fe153c3ac84331cb611aa0aac01f23d1015602a80bd009a213c2e2804d109e0f5420b86471b2a365c49e85e712d607cc82486df208a182c1308f7880ab02f4026884f07aa086420b82b102a63e64040848b00ee04cc822896b209205540ac825b1f8a183c2d88f67206a275c82380550536173c8214155840225ac803904507aa122c74d80330bf216c46829047208612fc2c2824082a702f4081c04d109e03f464883d5082e191c08181970bf246da081c04d109e0f5420b8647003e))) (q (ReplayFast.packedGroup 6 0x1b443b489c708aa047a0a6c35500121b9c36882510ea23ccc27a900b003e003c08a83650f3200b438181e503d20834145828f1a660aac02a814b16a5003e00d812c801309444e48303060a05ac01683fd07aa404c7d183ff0d72084417c818d0dce13d400782db0a561da419a8008801f27241818305005a0f5480982f9025a27241818305005a0f54368800f029643fa007c16b13920c0c182802d07aa404c17c805503162724181830502d600b41fe83ff07aa404c7d186b904220be40c686e709ea14942958769066a002402f8283265e2f7c0af84cb1f06003c7d68fe3219a0534763416b8dce13d44e48303060a00b41ea852b065a0cd40c682f907fa06e40b5800904aa0a22004c05f04be2f340f6800882d71b9c27a89c906060c1401683d50a560cb41998335029606b40c683fd0a4a404c0dc8b0307d20adc00083050dce0b64997807d095615f40af84cb00be05ac600902f14d22f7c5e681a7219a3b1c5a18f448373192423441ad8c8a48ea0d5c4551d15063627a801f031a0c0c18289c903562c0c01683dd20263e9a0d5c5e5031906962ba8572834718c49278634833b3e8c0e8807c831b1bd4799818713921d1a0c3c4f5022a006c28a414188ae385a00dc01b02921b9c0c6408f811e050200dc1870a02052418280290036009c373801f02621b4470b82130406131c11984bd06860d340dd89af22c1063622a8e16830f0d4c0a484e30052006c01386e71c2e084c2638dca8303221c71c89470a822b2a0bfc395070102a60c0817e814f029c3b380a883034314098843d15b213d4602417fa6ee04c20bec5af0bc64504317416f8ca22b820b6c3fb07cd05ae04385fc82d32cfc643405da302047419e840d0c8e0484686805c82c70c845ad415f892e076a0aaccd104c9054e00f836a81f307b407c413f8c1a0944082865a81c71c2c071413d8b5e136a09dc353097504e61a792c4826b19ac92a412f87ba130468b8840821f1b8c1034041808208da082c40b0441040e31f8b4e820313fc10a40ffa43a0bd207bc6fd09f103ce0798bcc81eb00cc45d863681e7183c3658be10bf221e432b40f1a6a234a2077c2f7074503ae3138de3091a377a074c2d707260d341df406180c206da071c70d02c5037e88d850c81b728b458a40979d7e22ca043d0af2152112c75c407b8b56172a024c01f009201ec02283b680f701248bf864301b61282024c04907fe4de420788090dee4cc4043870f00920ffc27b840d080a0f7c00f807b05220fa43848097094e080a04bca8301c5012604b864301be0124043807b0c161c2400f83e90e021bdc2ff861708360f6c0718bf51505038e2678c7a8093012425240df803e021c305870915ce0fa423a801719ae0dfc1808a830bfe099206dc01708f211d466b80bd90120dfa05cc6cf152d021e04b808681470e541bd40978c8611e4961925d0c6608240be809704cd021e2ff808700f6190c25280a31cd63cf4354868e814703bc5ec4095867a4d4a043c6430dee371400b855d0bbe272a03dc01f00f6021c83180b9174a1d9c05280a3012a05fc05e91e081af4d3c86240bd8c8612841ff907881772e9c63481c3141902e603d879c812b22942b3407b80f6190c37b855d0bbe1c1c16d809508ea4784755409580f61574421407b80f645b42b08503010e028c26840878c86129203dc317003e005a03ccb2f1b1101de7d1858c80c7157c89040618b5249ac1028217233a11fc016405d8952029c91084a080ab011407e8197025900e6071826b00661e4a01bc09f0519004e6988ec680132b04243400593f63f5a000c039002640f401b903f00023d9c8218251136e3a6c02e84b101790006009903d00ee015407e8f9900c2000474d80350eca0022000c0550026040428a803900ce01ec01b903f0002001400980390b2603f407f80290036009c6ca807915b23c749cd8bd7253e45dc0794061802640f4822844d20850156009903d208a00e402a845100c5015609c8013007201547cc806100c702ec74d40619f8a004c81e9045007200142c180770002018c043815f0e721dfc09d8f1d008a472c94f812f025a0cf49b1806080ab02e482381ad208a04e4009903d007200142c180771f8a02ec74d815f006a021c02a87330e72489c3d9813f0a8a0c742838a83012a061c6708360817700fc12880f6817304e400980390ab63ba428a809502be00fc07b4095826204bc0258762810f00d491f4037806e004c12840378072021c78e8095006e3d9a04ac139010e3c742108013207a001403b852d0aea15ec6f98f99026a410a043d043208a004c81e8443007200142c184af01ae037c24184e48027410c04a903f208a00e403b8001095e111c05c80870ffe1fec5e880bb2082036478e8d351d36000c7b38fc5033e004a06cc49b253d021e04a903f208a111c25780050b0601dc06c8e9b01ca021c2728f1d091634d439c87b306c2151a06cc095207e02e406c90450072019c7e28875091601ec5cb40d98072007c90040bba08a111c92540b9a07e411422384af007200142c1800101760f5c19e90411ca23c7406f80b88177141c81f9045088e12bc002858300ee1514408881324121ffc6e090410b2615d42618e311f0e122c78e80df09c902560269045007200142c180770002025405d8e9b08ae01f40aa81590a0e) (q (ReplayFast.packedGroup 6 0x8405680b900be013c95a405f8e9e017c5f040b9a6d23524983405f80be164c2bd81830e4a0dfc62a9184809f0e8c4fd804e816f0024368869713a216fa056d26b1505013e85490af088e42b2010c01d11660f6c4638005001213d4368804f015a02dc0108a830c7e127c31786890e29008601081c1016502de04392d302b2017a059c9e316f6070c5f840ad979a0d6c5e289df03862dc203ec07d003a231c128407d80323c3400e80091fba3f7c247807d015a3f6c2238fe0815b3f7c0438fd9089a3f82043c3d5116501f65e6835b175d006600287a9003a002494f80c3003201f44408251116636ac1ea805f12e901f600c80050f520074004812304a222cc1ea805f179a0d6c57c8a2d15390066128800902a6048c002815b0f52007427a83e9116643d41ed83d525a600642cc87030c6a2a0c0aa4019800a0074004926b15062f8405d80b6800b049c08a81070c7e1d1c00281fd242618d2002c0ad0da2041c24f8009003a047404b812909ea049c03e85150166040c08a8747000a00641258175003607ec30d40198012040c368801d023a02b404b8129017213d4093807d0a2a02cc083849f022a1d1c00286e3010e3afc00c8174810f002427a86d10dc64bec047830a800b1c545eb8005010e09ec11440878746054c75c90af010e055c7eb4087928e22444aa40058746054c31f89fb000a25d44a3896712b6021c172817d03e5041e081801d023a02b4093807d012e00240838153150626c4002c3a313f642bc75c81570009041e08180b309ea145400e80b90252025c00486d1020e3afc201891c820f13d40568127022a00b428a801d049641b459941038166025c0568127003a002405e84f50a2a047408a840307aa247454840b389ea145400e811d015a049c03e80b9012e002430580b3020504168578eb908a642b2081c153256a040c12588b282070f5402f40df80123c0418581e3051501f603e80ed033102e608e801d001213d437b86ad0dea4b2c3eb80892386220c64b852906522cdc2144097823a007400484f50da21b7c1b292cb012e1be435c83a3025e022204bc251023a002427a86df25960f5408a8129015a049c00e86d1017a087498b80970bea04fa056c11d001213d43688b1b022a065c05686df04a214ac1d283d5008208744ac40ad8252065c08a8127023a007400486d101be02b4371849701722b941228f01020e0c2c0f19317051e19249938250817300240cb80df024e045405684970172040c541810502161be44fd8dec8217049c08a84970252065c0048f01020e0c2c0f18288820f049c371811d26e22022082d28307460de4780410394f20a32056c0ad003a040c0ca861a820702b400e861b01be0454093811d00122c6c00e8649080619340ce827b1b5626c206fc11d0012054c0cb82d7265102e605c811d00122c6c954810b022a049c3a3863f032e007427a823f0c6a417c5a892130a4e4dfc011857b034902e608a81270e8e1b4424f863f0dea02b40cb811d00122c6c27a8715047e18d4147905f059e12e492b86e322aa043a056c2db0c8a065c146408fa2aa16dc081404f811e0d6c4954041a5ae007480d8a8c803b181430c8009003a0d6c020400587460012020c25107d205a200ec61904a2102c00f800903c21804568401b805618fc2db81a28013006c00e800904a2013c00f81fd08f6003a004c0b9020a02b400480410c3602ce38892da80831bf415340098036094c36884f50dce063400480b9003602b400e8041022e45540258e2a80831be40208244815b006c105801b015a08cc05940ad815a002499840b384a6138a056c01b04aa094c122401d8012404c65784c7003a4ba421c814d202613d436885eb137100766579013098e051c00d80b90012063437384f50da215bc217814d020d006e00e825125b2006c00e80b916664b9a00dc01d028e21ec128840f003500760a480ad04a20ff40938115005a08ac27a814904a206ac0a482510dce13d400e84550a5500760a480ad04a213d409383fd02d600740a5811f02be083412c84f502920074056814b031a041405c812904a20ff40b58115023e057c1f4850f1d2e3aac04c866f056a037c059415f86624b340f8825e823f052c12881290172041418f932f0af20fa4059c18102a902b627a85152016057a00ec18d015a0524004816b01723ccc1a2801d08f607a4128845b05ae07fa056c16b068a052443d8009031a1b9c27a86d10dfe1bf435a86f70a2a402c4e3800f0112322c1cd839901aa14342188aa30a4a047c19b935b015a02ca0b5c605029305ac05c81490c9613d400486ff0da234ec9a4416b8172052408286450c3505260a48045051d05260a482510037002437384f50a563c641ea84c715b2006c0a6c6fd0dee2bcc2cc8fae803713d43688f3316fe4b9400d4149817200240c686e709ea1b440a48251009a06740a6875108324c5c0afc01f001d053637b814d07ae27ca0a6c24524e6022205cc6111392002427a81d701723ccc2d58323241d0416004818d09ea1b44128814d081a100c20581050dfa1ad437b87990bea271c044811f066220b2082c14d04a2002427a80b90209053600486e709ea1b440a6814717ca0d5c19f86fd23564b9a0a6c4f520160944004818d003e003c0a686fd0d6a1bdc3cc815f014a0e920afc6e709ea) (ReplayFast.packedGroup 6 0x96c12c8cb50c2e37ec079815588a638020a6cdfb089237c2079c15f01e62f520a4c6cb0162393a079c01f153e03cc00f8a9f0d9605345ed816b02c6052439086150b862f7a0a6c16b02aa2f340a68b7302ea05e4180817d177a0e120bec15511ba2f320bcc01f153e0bbc5a0417595f6007c5168a9e82d705545e6816b069228f20b5c01f153d058e00f8a9f02c605ac4568a3c82d716ec3258bb10e060524546816a81d7167c075416b97760b0450741698e062a320b1c1551799057e301814882ab183c0a4414d86ca0522058c0b1159505265f08af1021e2f8209fc205127102a605485af1eb904be183837e82530234174412790f2042a091c2ff033101be3a8806e823f042c3d7411985c244c208bc2a10d3e22d203dc40300f5043e899810b84f6042c12883e923161a6434a801f0542377c569410ba3161a6408582a1021d042e08586f10c0a0ce4478410f803e2032085c93f0de2462c36b86e913761814559410789fe0f7461841058da2455410d41038d9e083a061c0c31051002e005837081bf002c56f40cd801637a2061c00b0e3502ee00587f08173002c16440b78016477a05acb3916b502c6066888e815b14cc29e40a183de388a04bc7bb0fd234843028c868083028462980410c322efa020c0b918a601043078c428083025c020801f016a2b0a04bc0bb18a2010405c8c53003e2b0c36580b701862e2405680b1182200f404b8c4120f627ba061c0b918a60d9c02040bb8172185462940418082314c05cc0b71c71010600f8ac3016e183c62180b90e161e8c796860304ba2c3c624875b05da02b48048c110082295205cc98f0c1e310c00f8ac3016e310405c83651712185462884e104a20fa466a882b192902e63078c43016e30441f985110c06202c4498c48816f02dc62180b90c1e314a05cc0b704f6310a05bc43f0b7602dc4c786850a8614fc6088c5318821c2c30186df04a22a3479693770b2a0ffc56c40b7817202dc58740b986a602e462986cd15921b8462086f30a621bf41cf8c10817314dc608813b25cd02de18e80b7003e2b0c30180ad1892304405c8a7f205502e641d87bd1c3902c6561831d016e29540f7925f0f761fa469080b0816f0d6c62940b5815a304458780b518a6098c0048a54816b10fc0568c110da203dc5f240b18c063122050c6e9003e0282056c01f01421864056801f158502b65df83f3141d0286561888718a5020638083c5119101fe95e83190ca5002e005808110ce462c36b890f0bf20284005890504c601fa050c8a90016020443380a123161b5c48786f1001223b429b860511c102860408867001647544604085836e07b4189406180c248da041c1310da23f52040c729001701fc05088d10106020400585fb11f9002e1868925001602dc05a40838016227203fc01f116d002e49280a10172007c468800b0c2a01fc04188a9116e247c36588e280170214081807f015a020c0588bad19c6002c06188f30176037c1588b67120902c605680b1036a0662058c0c3015a1534534400b818602b4082810b0162153400540b182e6092a005c10504960414056818b0162002c03f8083021e399c7938d49020e3c8473f8f0b1df6216c792410f804605dc0828227009a4232085c5a50949041e03f808306ae3c82082c6f9018633ec08240c381860ac41f880850106241483b8918818702b40cc80850186040e056807f01063c8a061c4b901861e6c23f847d09fa02b431f8179012e040c083828e8207158423f863f0dee33ec366811908820a347ab914302060a3a083c6731aa5040e36e821c815b065c91581030e12191496d8e3b0102021447980ad11d9041648f8081010a23f447988e716aa025c3fa8b7711d9040e0cb88fd123e029408184df11cd040e04080831f41037e193881901020214041855706ee230a06dc74724d5030e87284b90abe465a05dc1b122821b3436f88890a5e12040688e948037026404f80a5064a05cc0bb888500f2006c3a384ec81731c2c0428083017248ac6e491b90b2d02e600f80b4816f061491540b584fe2c92056cce7138902a631f83ee81430d94492409d8c7e23e42f6937f0c65023e31e84a109520284203407d84c60d7c1f48251003e1ba465f8e390dae0d1c4df405f928e0c844ad404f82c62b2a00ec01d000a09444e4804f0c92270c201805f0b5201f48ce8869031101f6324864d1271017e2c9804f0012270c128801d259e182c20183e9139200142bd92a10b622a0c02f80b911ca27ec5f0807d0e421fcc6068c53191e3234230849280fb386470a84471c1d017e54187a925ea23944fd80b517c1013e12886d1259e013c8a8929d091202da027c019259e192c128801d009e43d402f818f0b25017e00c833d259e2724128800909ea1b4437a805f0dc616bc97d808f127a2c9c9b1830a80bf007430d404f8032192c002801d0012017c04e85930af215ec06a804f0c6a47dc35792fd003e02a2027c009003a001400c92cf00be164c2bd92a113920cf497a8411256a15e404e804f0c962a0c4fd861b00fa4d2c0a98c97020901f637189c909ea1b4449e91a9265e037a02fcf490031013e37c85be80330064128402181b62b2a00cc0210012054c0ad8019003a13d404392d30c36191416d92a480430064002801d001213d403e82511da622cc04388c707b6)))) (q (q (ReplayFast.packedGroup 6 0xb0c13886531aa500be01c807501160244003801104be03cc3028035229a1b44369806913a600bc2b58132806b00448a6814f13a64c2c39d87b103da00448a680350d9e1b343698001052e0b0c03f809315161a8454340938d9e1b341dd88ad172501fe36786cd0da6321c5448edd172100d6029803185760af439d87b10e6637ec6a7867d00161d5c7048e050e3a37aa003c0110122453404580f300ea00e436786cd0da62b84003825f03da18140008297012600449858d4f019a1b4c3668ae10da22e8c5c18965173214ec36b9214800f1b343698ae1002202448a6808b00ea00e436787010da200c414b80bf075a0d341b183c505960a141c187ad05da2f44653806d00d2001c01a914523ca1b6c3da87bf065635fc69f8d5523e604c403f841f23e902fe03a80390116024401886cd0da62b8405f88c9063a03d408f80cd1746197c085411f84a634fa066c6d315c21b440668865187103363668701136207142cc8c64817f0044048914d00ea00e40458031052e053c4e9873b0f620b1c1a980bf0d9a1b4c57086cf1652098c58e40bf802202448a680750072022c0188297029e274c39d87b1058e09c436686d30d9e02fc3698ae1002202448a680750072022c0188297029e274c39d87b1058e1b3c06681ef18f103363698ced15c100c6008914d1b52350c08f80cd006a00c40778d9d19be053c89589d31b5a369439e858b095a118a066c0690e661cec39e92270f621f3441788351b3236c40938353122636d414d84b31a2633ac0de80cc824f232418e83311e6e340208fcd4301e6004438083ad06c60f1407780690e761cf43d887cd19d620d46da8db10c0a1c72077c6cf0da21b4c0178035006200cc6ce8cdf1ace04cc098805500fe092c19740bf98ee250436686d315c21b3c63b80ef023e369c05f8733014248442d19144823f00d402840ef8d9e1b3463b86d315c228046904093829e274c399873b24221ec41638271012631dc64381550b3a074c0508d40812733b410f811f23420772048c07500221c0436686d10e0a32b48978ca5051609cc04980911995024e0088039225e097c1a98075195a3294139870505161b3c38086cd0da2332c3d3859904ee0d6c52b40918b3238d2045c07500721b3c36686c3087e022c6638ca9012232ec0498ca50c3607542e6914525621e5464d87ef221244ac65e8cc3095e10b2049c08b225d02460458cc7089a332a045c08b012238947244091811610fc04882531bf5024636786cd0c3617340488e33007236a403a86c31b02451c958879519de1fbc89591bd1c7d024636786d1082a00e46d480750d861c141ea910919b246dc6778d810b9a4ac2045c43f00ea00e436786d1089e11240458d9d1b42105488491ed12d6122c66f8d671b6a0a6c33e89f881171124227808b04a637bc36891ed1be1022e03a8453087e1b3c366861b1b0a17342248453089e10fc8a3878d0e8238a436786d1082a122c0498e37221233c203ac0111bc232c48a680ef0e721dfc39992110072364436680910116062c6ea8127136204ac6b681d51bca01d449f88c9063a088c77a828712d104ae00882531ba9049e008815b1bca341c9808d4a811700446f08cb1007236448a680910da21b4c09880111bc245343808dd502b637946838d4b0b32242c0cf84e90b160ec40458c1c812303bc39a8741029e004436786d10da647cc098818b024e33940188b3d0122376c2458a04824f053c36886d300222a5407d8d4b02a2341a077c0110d9e1b4436985e11bb603bc0368cc913a635b4672814f1baa01fc8f98131014a2812077c01108a6379206fc0390022331c6d48de11b0245348d99146807300e41238dfa8073091c11e801101de04ac36786cd0c3610fc06f8dd51ae236ec0a680391c12187433740df8d86049c11786a70e0a457406f40e58d9e1b3436980e51725055636686cf18ee1b4438286d31ca6227c6f784a906d9037e36680de825703bc2f4812a829b00cc36686d30cfa2b8414d86cf0da2395c6d381ef0e7a31dc61187cd150238b4689412b8c0a091c0a680f281ff362c6ba871d1b0d03be1238cb481cb07bc54540bf852e08946d3406b80161cca008c0110c0a03cc12d82591bf6055465a40118d561b3412c824304b601ac00889e1196a26c46a781571c0100460af82590486004403580bf0d5603bc366806b0022096407289fb1bd50396355837a81bf19bc7bc8e08817f1a9c35186ab0d9a1c141558b51055a0cec1bd89fb1ef2387a035c15f049e096c1218259182a1b34367861b0d5601ac4f080751c0101ae368843f0d9e0d6c6b88001196a047c01981d510ce467c700921d017e01ac70e81f880eb1b44366812a8023096416b80df0022380460a86cf0da2260c03e89328023037c36686cf02be0b8c16b82d304b6090c12c824f0c361a8c38286a91ade01d421885250022130c735836081bf1b3c0af86cd0c360adc12782590486096c16982d701be35bc35386a30e0a1b4c354807508621494261845d0c6a0fa40c88c7a81bf1b3c3668c870c361b4436989b11ae2000465a81d5182a037c5688c2501fe045a06fc6d30d9a25043688c150066037c0f78a4d1c6a045a06fc6d10da61b3455b89b1087e1b0c60a8acb19e62cfc29a80e507da22d427880de82d731d43288c7882c731ac5058c6c82bf) (q (ReplayFast.packedGroup 6 0x158c02041ad8ace01020d5c47f008106a623a8040834f15dc020417b8aea01020b6c17b008105562818040827f13f402041198dee0102007c04d001d028e06280a2820f371c2c040f5845606a206bc5b502d90236083808c815b22b402a4075803e0532035c8a7009301ac056804880d70124006806b0c160062035c00d07d6068c43d806b03da182c46d805480931914911804900ea182c1f581a300aa16740f6819f06e501d607a800d03da007c024838302a6182c02a8075023205840bd804102d6035c0bc411986fe0bac085ca5f0299035e277835c81670c2444d407580aa2b9c03a8aa70165012600f82d50c2e01243058054809303cc024804101ea0034085815307d6035c0d1406b8c8a0464035831481af0e0c2ce85bb15ce21f46ef918907e6035c60e410b95ce03d41c1800d147202ce0598c1c81af334402a891b01672e0c8c9815480eb02cc8c88188801b1c4432280d7001a01d206bc6170396042c06b813082171c4421a40d7821602b630581530b1e0152015c02b01ad0176324805d015a402c09f405580aa31ea095c0550255069602a89b08167015405941a380aa321a0cfc05507e9067602a8498832b01547bc418f80aa24820c6c0551669062e02a8aaa831301545bd418580aa30220c1c055156d060602a8ba682fb0154647417980aa30320bac05516dd05c602a8c6882d7015461d416380aa28a20afc05516d5056e02a8a0c82af015450c415580aa27aa0a9c0551919054602a8b2c829f015453a414d80aa2b8a09cc43708de2fca099c16b02c5048e27b8040821f1be4180806c80ab043c02a411b85fa0b32051c0d3014502ee37a806d1eba49ac55d80bb24d503c62b2804080ff1bd403f811a80d7192c33280f100d60d2c47d84730cce1332060c177083902e62b08040816f366c881400d801a1bfc1e3400d84aa09141d680b70182022416b845f001a016437b86f504e21c6414c921f1cce1214285874d0956131421580b90cfa1d7a05bc6f70dfa1bfc37a86f904e20eb409183b904721dac0b88099014a1c64154929124ee487c59b875d016e19ec56280b9096e1cda05bc2a90dea0eb47f684ab016d00c61f98030825704ac09c92068257007c571407d89e61174079406f80fa22ca001c00300dd04a60019326824f000c29140f7800603da08fc00307c5046e00183748217000c14041018006046a07fc003020103ee001916081eb000c4e840ef80061d2a072c003117d037e00190fe819b000c81940bf80063b5a05dc003179d025e0018ca28127000c3cf409180062822046c0031171022e001913a8103000c8d5407f800634ea03ec0030ea101d6001870680db000c360406b8c7e34a40788b370ee90186180806080ab09ec02a406989ae03ca02ac35b04ad00e6001804b063500d629f80f280671374079400b87e6002a017c3f301e5009e00192d4804316dc0138307025e496c9194007803e2b4a001c0070da2000c0038033005e37ec0798035088e11346f880211bdd00d6003825d1c0100ce35186a908b214aa017c25d000d008600386cf0da2445a008c44d01e5001e0088617000d0046008802101e644f40174011804203cc017800700221c04382869112d63892017c02101e6001c00887010e0a1a446638447089a32f44b58cba8043332c36786d1004200bc71483d520b900be079844f1c91008671b80f308923922005c61701e5001e04580910022453401a814f13a61cec3d8802f06c60d4c00380f300ea00e460a8605001601a4019867d0d9a1b4436786d300aa0b0c14b82991b6a366409480210e3a357a02ac6cf01ca01f45ca40338072022c079802f006a0d4c1b18c15001601a4008806b012245340a789d30e761ec403a8da901be0a5c07a82c30db632fc072400b811603cc008803900d6181401a8091229a053c4e987350f0a1ccc003805300ea0af400580331b5203d45168d9e806701d4003808b01e600d460a802f06a60244008914d029e274c39a87850d9a014c399806b0c0a002c019806d06b60aec3698055004213640de80ba80ab1b3404580f3002200e40358605006a00bc1a98075000e02448a6814f13a61cd43c280530e66002c019806d06b6321c6a1805501e901b615e81f503ee0764150400b857634fc6c083af0cfa002c07f406b84a600ba034c6cf0d9a1b4c0348b9315162bb404b91e480d31b44367808d1729015604580350d86001c03a887d103a1b6c33e8091002245340a789d30e6648242ce8b3f0f56176201ac02f04a600bc00380110122453404580f300ea00e436686d10da6181401a8d4301de359c03481310e661cd40c592270e820b9c66f8a9500aa03ec6928d01071605446eb89b0806b1b443698131052e00d433e8011229a03cc36786a30d561c0436686d10e0a1b4c0368d3f1b1601ac1e280811aea0d0c0d083af01f613a454a8133180e102466d807f16f239345bd406b9a7e014c3b5871d19fa361c0358d7e80db062c14b805300221b3403680f50e661ce439d831d0efe1ec40a98081075a1dac161827301261c7c6a3409399f23474005871d1a3100d600886cd0da21b4c6d48d5b1b0204c401980f503160c740a98081075a1dac6bd8d1480631814079402f805e1cec3d8803900ea022c04880070022097c0798605006a000414b914d00a61b3c36886d30062) (ReplayFast.packedGroup 6 0x1844007c01f002e003c37e8f2c801f005c128801d001e13d4004804d022a0064012802700520d943738039006e18641aa86030cde04cc867804907fe02544b883bd0456052c9688a77074e0aac3b84049810e43340e690be806f184c38488bd151900a637380290b3616742cf801704a201341f480091e5a180c37e80c90106009c56e805114c900a600b8251009a0fa400484f50032185430c83550c060324191800f004a009c33785bd10761ef4027805f006a41ac867802915ba05bc50a402980a20c845154027822a013437a92b30e8e0d2c04683fd02d218d2012c5f30e8e011a00ecbe52026115407b40199202005e0048019002e0072011c34d193d00760ab82ef02c5006600d801904a213d4087800f028e044c97440198036094496c800e802f02b40a6401382a611840c184ef15ce21dc43e87e5231239e40d185f907660152006c01b0c7600160098005001a05ac36481510df61ef400f8e1d0299004e305801a800b00340b586c9060200141c08383002e40a40c08d6b02f900160b0800d02d6001400d86f9002605743058d2b0e2a15542b4859280270584002800d02d61b2400d801301963372009c1610006025c37c80470116054c002800d02d613bc3648017071a06240098184801b006c84d8471003600340f6807b0006426c2e584131012331400286f9003a0e0408a8019008e022c97a401d8df2000c00d800d03da01ec84d85cb0826331400281770032011c045802d101203d40f5400d803e006c00186f9003a022c02385a90c1600340bb80231ea20c1c1bc86b12179008e37c808b008e028c305911f03bd007600d860b002e05340c0817d0d962b3437d815106020af43ed83b48037007c0a68055115a005a00cd05f0c6a131402d40178006053a009c3010d9234bc6b5400582da0012006d0290006011c006812f0df20064063801b03324ab47668135046a005c1c080ef23b6004c0868c3d0e8e035c09c84010c35004e00986af0c69004e0d2888323b604d40d180d1003a01b401481150b52291c0118013094205047d140238862111200ec02d02020f6421d401b818e000c02384731d9900660018047000a066495680190036026c076805b07ba0f5c03e40138b8e000400985d71f923dc200dc12f24a602ac0bf8309011d00660018047001a473a00bc6bd0c690016002801702f6008a00bc0050df2022c00188a500820664956837f03c6202406281a9015500361bf837d0d7a45ba002c003008e001495680bc800b05540d581ac8007001449f800d02e605dc00b800302a6046c31f8d49068200da001c00d000a24fc00b816d02e60584012805500063524733801d0031000e006801706f205dc37c86e70036192c05293170006478200dc005127e00740128055001a05b40b08018802f001449f801d06f600340b68125004a0154859802505f6053400682eb02da058402a86c72306005c0a9830f071a07b498b8178802f460c00282fb029a0bac006893f0df20394921863f00364a52006c37d04964ab437c800501ca24fc00b8b470376168400680bd16920dfc1d486b30d7a0bec157814d1356009c0a940178b260012006c19906fa001449f809f002e069c04c800d26a2076c97a40178082055405e400d800a24fc01281dd0df2039402a86c7168e069c52c85a10376054c87283e501aa0dfc15786b302fa05e42f8819501d5001601280550d8e003400b817900f20124332806b06fa05840a98005024a0e32035c07902da01aa03cc01702f205c401280550d8e05f403c80a9027e00140d6819f078502a600b817d02e202a40a9817908c2009402a81790d8e208c002819e815301e4006863f06fe0df417582fb070602a4085814d030207b490591c880f300340b980b30b5e01e47ae8099265e08fa059c16d02c2005c012805502a6001400cc17902d6067c0e74017819a005c38a801f04960014052864b02560302006c00d02da00641258178803300340b681a3004a0154245806b02fa047c00c8153032a078442b845f0246067a035c04906f900360068153003201ac024837b1a1e0df417586670cd205cc07c810a8033009402a801902f218fc0d1859d02e21be40be811f0166215441985bd1a42067c0f68b6d05ba1c52059c0b30c7e19fc976864f056e00de01b9320803318fc37c80a5019a005c7338715017e0b42006c1a302e2009402a800d02f2192c06680170e2a05f42e1880b000a05ac0958e0b034900360128055091611840f0800d009200640b881a30b3a05ac277801f029a18a468881a50c5608ec0a841e18c3a01540d1859d02fa047c0ca8624804b17e40f0860b003e053401281530562009e0d18195004e05e20f1c37f06fa06ec69641e182da4ab4059837f19221afc18381ad16064bc20e8c5f903290496277816a823f05f426f817081e3074486040278e62384a011c16d01e1005e01387090092008c00b82f3024a423200bc0270e12012408f8f4d002e12e412541dd82da092a0edc1550359076670e81508363130c0d841d79e6a422413c901483a3432c2a78fa88247048c0d6410f8dce043a05cc13f0171073e277827c81e7108c07941cd888e03ca0e5c44b01e5072622780f2838f114407941c58a7203ca0e0c4e101e506f622180f28373114c07941b78a6203ca0dac5490b0106c62a484848083))) (q (q (ReplayFast.packedGroup 6 0x560018cf70e063e140cb84a525bd003600180011a0a001c0138cf70c2a1c0c038860f002a21cc01190b5219a00343178747028604f2011c4c90ced00560018d05004e034c21e89370c1e379c1f090b50e0618d433790cd001b04cc01783968003000c86490bb039606f476090b504b6422400a860f0492095487a8001202a430400680230c6e00a485682b3219a41a498485d70a95008e00190bb2192072c760860f0492095480a81bd216a43d4860800d01a6033c076825b008637f400f831d06a2001c36f809308361afc8da8525036a041c0b680a6801b0034015831d096a43240e58ec104b642240008297004e008c7ef80e702b23dd42d98cab075206cc7d4402b801a43240e58ec104b642240008297004e18dc3c88ca722ce00a48568fdf01ce403431c8f75033619c45f783a680530a5c01480e71fbd00a6653863903423f7a00ac0032192072c760861504b6037479a908900b237e412a901503ae0924000829703aa4ac400a88cf1ac603cc866866f0c3a00a41599069215a015c1c482be8053003418e8001052e19dc6848293219642b40d78167075e3f7a013c0031bf2432400480272176072c0de8ec1216a3e8c039825b1e6a1854124825502ca4224000901503264332013c027003e001c01480771d8100a600180091a0a001c8648023038e42d449b83d512d6131c3d18615219a432c7ef905d0b0e134c1ce4027803e001c09840258f46000a011c0030026001c3d190c9038a00d460e4021800e000c3078c1d18b200bc0018603167e317a00dc01b002e309a00dc01f0006006c60e87a306aa29f455c401d86aa000a00dc00d0006006c5c181c3003e2ae40338de70c3207041628ac1056e0af40f68eab149d006e001861518710066017880e802f183c00140138c32000a006c3650005002e07f80fb18c100263018002800b1854001c00700ea0bbc0ba86cb0df61ef4001800501d20762001c16b000601d436486fb0f7a0c840ba40038012000c002400982d6007c0a68a0f02d6182c00580548007000c004801d06020dfc006929501fa012c009400d80120074001800c80270c041bf88b1156a18fc3a380db22ba018c03f400d86020dfc458863f01fa1194022802d0e8e00848ae86e501750026003817d0012054c02a86c7001a068c3908b3f0b86192c0cf400d803e002402a86c710fa46248c1814d02d600c4833400980ea0024305800d02a6005c0b586cb231a21dc3f2817d10fa460c42a883f063a0a848558a0f06220bc434e869903da00ec1f492510302063c0d181951cf2176c32c83cd01850036186860b0462018400c4009803e0534004800302b6060418686cb00320c04607853306f60e0c8c8805d037e0692004c6cb0f720212002c009001a011c00280250036190432380070046007c0c5801315c1009609f817b02da0102011c009001a011c3658153003600143238703000e05ac0bc859510ee15a40bd88191c1900260a7800900ea05f430580ac8013002403a8899029e00743738075061a1be400381ef00aa18ec2d481028013053c33d80750d96054c43e918324c601540e886cb1132463442a822d0549001e0038009003b007c00cc14d002f28b40a840078c1e1b7c0048619000e4ddc128808709ea145400486df000e4ddc30c80170a5222040688603126d005e19e80090dbe001c9bb86190cc5001e01e86150c0600641388111024213d408e8619003e1b7c1b28009000e00ac128864b18c20e840a28159012a33dc0e981fd0dfa29bc147828b010203649978d490956251409b81ad003a147c4b580170046009c0128fbd1f623e547e0858901c5009e03280b7092a442a012c0530a9e401488890ef210641847d980e105464df2011c6071dcd005e01180171cee39ec737858b01c5005e02981b9002e3e747d08fb71f7e3ecc070829d26f9008e01180530372005c07080250a9e443c87590810c420f4a012c065220a109c88340238046181c0328d93092a3baa011cee50a9e3bba00ec6190dbe13d42928d23079e007485d81b91d79001e00c8121023a379c381800703da24e200ec1cd03963b02003c0090c1e13d408e86df1bce09441f4801906ca048430c86fd003e04a40888703024e2c0c04e806f05d6456c337813302921bec3de830f000d006609084f50c32007c30786df1bce0da430a803d0c061c0c37e810504a20fa400e8023010e106403788c70a560f6c175815904be079c3178019032204cc0a48de3038200cc5f64023803a13d400f860f0dbe379c37e81050c060da4088811d0c3200ac630809502b2020412f401d9bce09441f487030c06185408e801f06ca044409086190c1e00241ac89cd1a9202bc00e802b236e417c4a281911eb604cc86f90ed039a43c200ec60306ca1b7c30a80af056e379c12883e90dfa1c0c01e801f02421864307841900de231c1ed82eb0c5e00640c881330292216200cc19105422b3a007c0b505de02c2004c00f0c1e003c128840d0816002449f834d004606746fe82110b8a0242004c9c90011005e8008ff70a9e3e4a004c187002e003c00f812d09ea002484d810e8013003c305800904a2100c89f920e8013002400b81a5003e053436582ef0df6058c5ad818d02be1f6c2a9401789ea003c8098caf098e270c00b86f5023206c428a808907aa06ec4d7401789f6) (ReplayFast.packedGroup 3 0x4c0058017128e2b4c55c81c5005e001c1378ab880030964000400f84a60002005c00b0001003600e80008007006c4f640018002004c0128003004100160178b3e800700140018013000e005c00f81c118f22cac61c8ae105da06dc00c4003802600241918007003e000c6038c1f0021000e0018007002600241918017000a0034381801f1cb204ec0a3803f0492037c7cf8bef07ba213c250800e8023005400881b91d75005685b81c91d85000e2848002801b3cb4001400b86d2000a000c0030c32000c30180032192009c6fe8001000e34140068ec1038e42d449b80d1098e1b7c05c80f1002a14040a181090015)) (q (ReplayFast.packedGroup 2 0x2c8c00189a4800b001c6174003838a0bb400c4001802a003c00080130022000c0038011002e045c6134003801a0014003859d0036000a00ac013002200540e28005002e002c4cf4015800e005c0068c270b3a005400dc0a1161900560038017184e003c00080130007001c0018a4f1bba01a459f4011800e) (ReplayFast.packedGroup 0 0x26007c00b8009000600040024003801a002c008800118e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42043 : (runProg 6 (evenMask 217) (s42043,get4 s42043 0) p42043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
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
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h63 h64 h69 h74 h80 h84 h85 h94 h104 h107 h108 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s42043 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3692,(R (R Z7480 u80 80) u104 104),(R u1 Z3 1)⟩,⟨(R u84 Z894 84),Z5047,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1744,(R (R Z5746 u63 63) u127 127),Z1744,Z1744⟩,⟨(R u116 Z2700 116),(R (R Z6554 u28 28) u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3878,(R (R Z7679 u85 85) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5323,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1919 u69 69),(R (R Z5865 u63 63) u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6779 u80 80),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4683,(R Z7826 u104 104),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u121 Z1274 121),Z5462,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6182,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3200 126),Z6911,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z646 u69 69),Z4861,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1499 u85 85),Z5611,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2451 u127 127),(R Z6382 u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3475,(R Z7261 u108 108),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3753,Z7538,(R u65 Z25 65)⟩,⟨(R Z940 u20 20),Z5218,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1765,Z5775,Z1765,Z1765⟩,⟨Z2735,Z6600,Z2735,Z2735⟩⟩,⟨⟨Z291,Z4221,(R Z7719 u108 108),Z291⟩,⟨(R u7 Z1145 7),Z5365,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5968,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6812,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u74 Z481 74),(R (R Z4729 u63 63) u127 127),(R u74 Z481 74),(R u74 Z481 74)⟩,⟨Z1355,(R (R Z5498 u63 63) u127 127),Z1355,Z1355⟩,⟨(R u107 Z2234 107),(R Z6236 u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3323,(R (R Z6972 u28 28) u85 85),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z713 7),Z4895,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1600,(R (R Z5649 u63 63) u127 127),Z1600,Z1600⟩,⟨(R u57 Z2515 57),Z6422,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3527,(R (R Z7338 u85 85) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3787,(R Z7591 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z1002 84),Z5264,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1819,(R (R Z5822 u63 63) u127 127),Z1819,Z1819⟩,⟨(R u126 Z2809 126),(R Z6656 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4367 u63 63) u127 127),(R (R Z7754 u28 28) u104 104),(R u71 Z319 71)⟩,⟨Z1202,Z5395,Z1202,Z1202⟩,⟨(R u71 Z2016 71),Z6005,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2964 121),(R (R Z6843 u28 28) u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4793,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1392,(R (R Z5531 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2261,(R Z6296 u80 80),Z2261,Z2261⟩,⟨Z3373,(R Z7005 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z771,(R (R Z4936 u63 63) u127 127),Z771,Z771⟩,⟨(R Z1654 u94 94),Z5687,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2585 u54 54),(R Z6460 u85 85),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3589,(R Z7392 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,(R Z7627 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1025,Z5301,Z1025,Z1025⟩,⟨Z1879,Z5848,Z1879,Z1879⟩,⟨(R Z2849 u63 63),(R Z6754 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4511 u63 63) u127 127),(R Z7782 u104 104),(R u7 Z339 7)⟩,⟨Z1224,(R (R Z5416 u63 63) u127 127),Z1224,Z1224⟩,⟨Z2047,Z6052,Z2047,Z2047⟩,⟨(R u121 Z3048 121),(R Z6865 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z599,Z4832,Z599,Z599⟩,⟨(R u84 Z1435 84),Z5577,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2342 u110 110),(R Z6338 u80 80),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3430,(R Z7196 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z840 65),Z5008,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),(R (R Z5707 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2644 116),(R Z6514 u104 104),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3633,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3710,Z7495,(R u1 Z7 1)⟩,⟨(R u84 Z901 84),(R (R Z5053 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1751,Z5750,Z1751,Z1751⟩,⟨(R u116 Z2704 116),(R Z6566 u28 28),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z259,Z3923,(R (R Z7692 u28 28) u104 104),Z259⟩,⟨(R (R Z1123 u85 85) u94 94),Z5347,(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R Z1923 u69 69),Z5869,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u116 Z2909 116),(R Z6786 u80 80),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4695,(R Z7837 u108 108),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z5468,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2138,Z6192,Z2138,Z2138⟩,⟨(R u126 Z3301 126),(R Z6933 u80 80),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z651 u69 69),Z4866,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1559,(R (R Z5631 u63 63) u127 127),Z1559,Z1559⟩,⟨Z2463,Z6392,Z2463,Z2463⟩,⟨Z3495,(R (R Z7283 u104 104) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R Z7548 u108 108),(R u65 Z32 65)⟩,⟨(R u84 Z944 84),Z5233,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1789 u43 43),Z5779,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6614 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4251 u63 63) u127 127),(R Z7734 u28 28),(R Z295 u69 69)⟩,⟨(R u71 Z1161 71),Z5370,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5978,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u121 Z2952 121),(R Z6823 u85 85),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u74 Z485 74),Z4744,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R Z1363 u28 28),Z5506,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6248 u85 85),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3331,(R Z6982 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z720 7),Z4899,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1604 u127 127),Z5656,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2538 121),(R Z6430 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3545,(R (R Z7357 u28 28) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3805,(R Z7596 u28 28),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5271,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1825,(R (R Z5831 u63 63) u127 127),Z1825,Z1825⟩,⟨(R u126 Z2816 126),(R (R Z6674 u104 104) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4453,(R (R (R Z7759 u28 28) u104 104) u108 108),(R u71 Z327 71)⟩,⟨Z1206,Z5401,Z1206,Z1206⟩,⟨(R u71 Z2022 71),(R Z6012 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6848,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u107 Z535 107),Z4800,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1423,(R (R Z5541 u63 63) u127 127),Z1423,Z1423⟩,⟨Z2295,(R (R Z6304 u80 80) u85 85),Z2295,Z2295⟩,⟨Z3380,Z7016,Z3380,Z3380⟩⟩,⟨⟨Z780,Z4950,Z780,Z780⟩,⟨Z1659,Z5694,Z1659,Z1659⟩,⟨(R u116 Z2602 116),(R Z6472 u85 85),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3608,(R Z7417 u80 80),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3860,(R (R (R Z7647 u28 28) u85 85) u104 104),(R Z164 u20 20)⟩,⟨Z1044,(R (R Z5306 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1894,(R (R Z5852 u63 63) u127 127),Z1894,Z1894⟩,⟨Z2855,(R Z6759 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z343 7),Z4575,(R (R Z7787 u104 104) u108 108),(R u7 Z343 7)⟩,⟨Z1232,(R (R Z5430 u63 63) u127 127),Z1232,Z1232⟩,⟨Z2054,Z6068,Z2054,Z2054⟩,⟨Z3071,Z6871,Z3071,Z3071⟩⟩,⟨⟨Z618,(R (R Z4837 u63 63) u127 127),Z618,Z618⟩,⟨(R u84 Z1440 84),(R (R Z5583 u63 63) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2401,Z6352,Z2401,Z2401⟩,⟨Z3446,Z7221,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z853 65),Z5017,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,(R (R Z5716 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u116 Z2649 116),Z6532,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3645,(R (R Z7456 u80 80) u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3725,(R Z7518 u108 108),(R u1 Z15 1)⟩,⟨(R u84 Z905 84),Z5198,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1757,(R (R Z5767 u63 63) u127 127),Z1757,Z1757⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6576,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z269,Z4042,Z7698,Z269⟩,⟨(R Z1128 u94 94),Z5353,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1937,Z5890,Z1937,Z1937⟩,⟨(R Z2928 u104 104),Z6793,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u74 Z470 74),Z4709,(R Z7850 u108 108),(R u74 Z470 74)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),Z5488,(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨(R (R Z2162 u10 10) u46 46),Z6208,(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,⟨(R u126 Z3305 126),(R Z6939 u80 80),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4883,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1579 u63 63),Z5638,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),Z6406,(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,⟨Z3503,(R Z7301 u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,(R (R Z7568 u28 28) u85 85),(R u1 Z36 1)⟩,⟨(R u84 Z950 84),(R (R Z5246 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u107 Z1796 107),Z5783,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R Z2767 u85 85),Z6632,(R Z2767 u85 85),(R Z2767 u85 85)⟩⟩,⟨⟨(R u7 Z302 7),Z4286,(R Z7740 u28 28),(R u7 Z302 7)⟩,⟨(R u71 Z1174 71),Z5376,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1986 7),Z5986,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z6832,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u74 Z489 74),Z4768,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1373,Z5513,Z1373,Z1373⟩,⟨Z2253,Z6264,Z2253,Z2253⟩,⟨Z3341,(R Z6992 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4903 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5662 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6438,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,(R Z7366 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z3824,Z7604,Z88⟩,⟨(R u84 Z1010 84),Z5286,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1833,(R (R Z5836 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2826,(R Z6688 u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4467 u63 63) u127 127),Z7769,(R u71 Z331 71)⟩,⟨Z1212,Z5406,Z1212,Z1212⟩,⟨Z2032,Z6028,Z2032,Z2032⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6852 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z551,Z4807,Z551,Z551⟩,⟨Z1427,Z5559,Z1427,Z1427⟩,⟨Z2313,(R (R Z6312 u28 28) u80 80),Z2313,Z2313⟩,⟨Z3386,Z7026,Z3386,Z3386⟩⟩,⟨⟨Z784,Z4971,Z784,Z784⟩,⟨(R u1 Z1672 1),Z5699,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2626,(R Z6489 u85 85),Z2626,Z2626⟩,⟨Z3613,(R (R Z7428 u80 80) u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3864,(R Z7654 u85 85),(R u84 Z181 84)⟩,⟨Z1076,Z5310,Z1076,Z1076⟩,⟨Z1899,(R (R Z5856 u63 63) u127 127),Z1899,Z1899⟩,⟨(R Z2873 u127 127),Z6765,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4646 u63 63) u127 127),(R Z7793 u108 108),(R u71 Z366 71)⟩,⟨(R u57 Z1244 57),Z5444,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2093 57),(R Z6086 u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6877 u104 104),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z625,Z4845,Z625,Z625⟩,⟨Z1464,Z5596,Z1464,Z1464⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6362 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3452,(R Z7250 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z883,Z5036,Z883,Z883⟩,⟨Z1724,Z5736,Z1724,Z1724⟩,⟨Z2665,(R Z6542 u28 28),Z2665,Z2665⟩,⟨Z3661,(R Z7468 u80 80),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,Z7531,(R u65 Z19 65)⟩,⟨Z910,Z5206,Z910,Z910⟩,⟨Z1761,Z5771,Z1761,Z1761⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6585 u108 108),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z287,Z4114,(R Z7707 u104 104),Z287⟩,⟨(R u7 Z1137 7),Z5359,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5942,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),(R Z6802 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u74 Z477 74),(R (R Z4719 u63 63) u127 127),(R u74 Z477 74),(R u74 Z477 74)⟩,⟨(R u74 Z1328 74),Z5494,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u107 Z2228 107),Z6222,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3318,Z6953,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z4887,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1584,Z5644,Z1584,Z1584⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u108 108) u110 110),Z6414,(R (R (R (R Z2506 u80 80) u104 104) u108 108) u110 110),(R (R (R (R Z2506 u80 80) u104 104) u108 108) u110 110)⟩,⟨Z3519,(R Z7322 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3782,Z7582,(R u1 Z42 1)⟩,⟨(R u84 Z998 84),Z5254,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u107 Z1805 107),(R (R Z5787 u63 63) u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2800 126),(R Z6640 u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4313,(R Z7748 u28 28),(R u7 Z314 7)⟩,⟨Z1184,(R (R Z5381 u63 63) u127 127),Z1184,Z1184⟩,⟨(R u7 Z1993 7),Z5996,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),(R Z6839 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z493,Z4782,Z493,Z493⟩,⟨Z1388,Z5521,Z1388,Z1388⟩,⟨Z2257,(R Z6280 u108 108),Z2257,Z2257⟩,⟨Z3355,(R Z7000 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z749 71),Z4931,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1637,Z5670,Z1637,Z1637⟩,⟨Z2556,(R Z6452 u85 85),Z2556,Z2556⟩,⟨Z3566,(R Z7384 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3829,(R Z7614 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5294,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u116 Z1854 116),(R (R Z5842 u63 63) u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2832,Z6708,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z335 7),Z4487,Z7775,(R u7 Z335 7)⟩,⟨(R u84 Z1220 84),(R (R Z5411 u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2038,(R Z6044 u80 80),Z2038,Z2038⟩,⟨(R u57 Z3022 57),(R Z6858 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u74 Z574 74),Z4824,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u84 Z1431 84),Z5570,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2332,(R Z6328 u80 80),Z2332,Z2332⟩,⟨Z3424,Z7182,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z819 1),Z4989,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1694 65),Z5703,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2634 u52 52),Z6500,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3617,(R (R Z7445 u28 28) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3874,(R (R Z7673 u85 85) u104 104),(R u84 Z186 84)⟩,⟨Z1088,Z5316,Z1088,Z1088⟩,⟨Z1905,(R (R Z5861 u63 63) u127 127),Z1905,Z1905⟩,⟨(R Z2877 u127 127),Z6773,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u1 Z405 1),Z4666,(R Z7804 u108 108),(R u1 Z405 1)⟩,⟨(R u121 Z1265 121),Z5452,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2117 121),(R Z6174 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6904,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z632,Z4852,Z632,Z632⟩,⟨Z1485,Z5602,Z1485,Z1485⟩,⟨(R u107 Z2432 107),Z6370,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3469,(R Z7256 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z888 u20 20),Z5042,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1735,Z5741,Z1735,Z1735⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z6549 u28 28) u104 104),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3677,(R (R Z7475 u80 80) u108 108),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,(R (R Z7482 u80 80) u104 104),(R u1 Z4 1)⟩,⟨Z895,(R (R Z5050 u63 63) u127 127),Z895,Z895⟩,⟨Z1746,Z5747,Z1746,Z1746⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z6556 u28 28) u108 108),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3879,(R (R Z7682 u85 85) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R Z5326 u63 63) u127 127),Z1114,Z1114⟩,⟨(R Z1920 u69 69),Z5866,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6780 u80 80),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4686,(R (R Z7833 u104 104) u108 108),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R (R Z5463 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z6184,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3201 126),Z6916,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z647 u69 69),Z4862,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1553,(R (R Z5616 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2454,(R Z6384 u104 104),Z2454,Z2454⟩,⟨Z3488,(R Z7273 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3754,Z7540,(R u65 Z26 65)⟩,⟨(R Z941 u20 20),(R (R Z5221 u63 63) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1771,Z5776,Z1771,Z1771⟩,⟨Z2738,Z6604,Z2738,Z2738⟩⟩,⟨⟨Z292,Z4227,Z7720,Z292⟩,⟨(R u7 Z1146 7),Z5366,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5972 u80 80),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u121 Z2949 121),(R Z6813 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u74 Z482 74),(R (R Z4730 u63 63) u127 127),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1358,(R (R Z5502 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u107 Z2235 107),Z6240,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3324,(R Z6976 u85 85),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z714 7),Z4896,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1601 u127 127),Z5650,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u57 Z2516 57),Z6424,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3531,Z7347,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,(R (R Z7592 u28 28) u104 104),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5266,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1820,(R (R Z5827 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u126 Z2812 126),(R Z6660 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4419 u63 63) u127 127),(R (R Z7755 u28 28) u108 108),(R u71 Z320 71)⟩,⟨(R Z1203 u20 20),(R (R Z5396 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2018 71),Z6006,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2965,(R (R Z6844 u28 28) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u107 Z523 107),Z4795,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1393,Z5532,Z1393,Z1393⟩,⟨Z2262,(R Z6298 u80 80),Z2262,Z2262⟩,⟨Z3375,Z7008,Z3375,Z3375⟩⟩,⟨⟨Z774,Z4946,Z774,Z774⟩,⟨(R (R Z1655 u80 80) u94 94),Z5689,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6464 u85 85),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3591,(R Z7405 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3854,(R Z7637 u85 85),Z141⟩,⟨Z1030,(R (R Z5302 u63 63) u127 127),Z1030,Z1030⟩,⟨Z1885,(R (R Z5849 u63 63) u127 127),Z1885,Z1885⟩,⟨(R Z2851 u63 63),Z6755,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4539,(R Z7783 u108 108),(R u7 Z340 7)⟩,⟨(R u84 Z1225 84),(R (R Z5417 u63 63) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2048,(R Z6056 u85 85),Z2048,Z2048⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6868,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z606,Z4834,Z606,Z606⟩,⟨(R u84 Z1437 84),Z5578,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2344 u110 110),(R Z6340 u80 80),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3441,(R (R Z7197 u80 80) u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z845 65),Z5010,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z5713,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2645 116),(R Z6516 u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3641,(R (R Z7452 u28 28) u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3712,(R Z7506 u85 85),(R u1 Z12 1)⟩,⟨(R u84 Z902 84),Z5054,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1752,(R (R Z5751 u63 63) u127 127),Z1752,Z1752⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6568 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z265,(R (R Z3971 u63 63) u127 127),(R (R Z7693 u28 28) u108 108),Z265⟩,⟨(R (R Z1124 u85 85) u94 94),Z5350,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨Z1924,(R (R Z5870 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u116 Z2911 116),(R Z6787 u80 80),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4702,(R Z7839 u108 108),(R u65 Z431 65)⟩,⟨Z1282,Z5471,Z1282,Z1282⟩,⟨(R Z2157 u46 46),(R Z6196 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u126 Z3302 126),(R (R Z6934 u80 80) u85 85),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z652,(R (R Z4867 u63 63) u127 127),Z652,Z652⟩,⟨Z1574,Z5632,Z1574,Z1574⟩,⟨Z2472,Z6398,Z2472,Z2472⟩,⟨Z3498,(R Z7294 u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R Z7552 u104 104),(R u65 Z33 65)⟩,⟨(R u84 Z945 84),(R (R Z5234 u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1790 u43 43),Z5780,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6616 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z296 u69 69),Z4254,(R Z7735 u28 28),(R Z296 u69 69)⟩,⟨(R u71 Z1163 71),Z5371,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1977,Z5980,Z1977,Z1977⟩,⟨(R u121 Z2953 121),(R Z6826 u85 85),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u74 Z486 74),Z4745,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1364 u28 28),(R (R Z5507 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6252,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3333,Z6986,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4900 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1605 u127 127),Z5659,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2541 121),(R Z6432 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3546,(R (R Z7358 u28 28) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3806,Z7597,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z1007 84),Z5273,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1827,Z5832,Z1827,Z1827⟩,⟨(R u126 Z2818 126),(R (R Z6676 u104 104) u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4458,(R (R Z7760 u28 28) u104 104),(R u71 Z328 71)⟩,⟨(R Z1207 u20 20),(R (R Z5402 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2023 71),(R Z6014 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6849,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u107 Z538 107),Z4801,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1424,Z5545,Z1424,Z1424⟩,⟨Z2306,(R Z6306 u80 80),Z2306,Z2306⟩,⟨Z3382,(R Z7018 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z781,(R (R Z4951 u63 63) u127 127),Z781,Z781⟩,⟨(R u1 Z1663 1),Z5696,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,(R (R Z6476 u85 85) u104 104),Z2611,Z2611⟩,⟨Z3609,(R (R Z7418 u80 80) u104 104),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3861,(R (R (R Z7648 u28 28) u85 85) u108 108),(R Z165 u20 20)⟩,⟨Z1046,Z5307,Z1046,Z1046⟩,⟨Z1895,Z5853,Z1895,Z1895⟩,⟨Z2863,(R Z6760 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z344 7),Z4582,(R Z7788 u104 104),(R u7 Z344 7)⟩,⟨Z1235,Z5431,Z1235,Z1235⟩,⟨Z2055,Z6076,Z2055,Z2055⟩,⟨(R (R Z3092 u52 52) u64 64),Z6873,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z620,Z4839,Z620,Z620⟩,⟨Z1443,Z5584,Z1443,Z1443⟩,⟨Z2403,(R Z6356 u85 85),Z2403,Z2403⟩,⟨Z3447,(R Z7232 u85 85),Z3447,Z3447⟩⟩,⟨⟨(R Z859 u85 85),Z5019,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1718,(R (R Z5731 u63 63) u127 127),Z1718,Z1718⟩,⟨Z2655,(R Z6534 u28 28),Z2655,Z2655⟩,⟨Z3647,(R (R Z7457 u80 80) u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3727,(R Z7525 u28 28),(R u1 Z16 1)⟩,⟨(R u84 Z906 84),Z5202,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1758,Z5768,Z1758,Z1758⟩,⟨(R u116 Z2709 116),Z6580,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨Z270,(R (R Z4046 u63 63) u127 127),Z7699,Z270⟩,⟨Z1129,Z5355,Z1129,Z1129⟩,⟨(R (R Z1945 u46 46) u54 54),Z5902,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2933 57),Z6797,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u74 Z472 74),Z4711,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),Z5489,(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,⟨(R u74 Z2171 74),Z6212,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u126 Z3306 126),(R Z6940 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z4884,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨Z1580,Z5641,Z1580,Z1580⟩,⟨(R (R (R (R Z2502 u80 80) u104 104) u108 108) u110 110),Z6408,(R (R (R (R Z2502 u80 80) u104 104) u108 108) u110 110),(R (R (R (R Z2502 u80 80) u104 104) u108 108) u110 110)⟩,⟨Z3505,(R (R Z7302 u80 80) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3776,(R Z7572 u85 85),(R u1 Z38 1)⟩,⟨(R u84 Z952 84),Z5247,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1797,Z5784,Z1797,Z1797⟩,⟨(R Z2769 u85 85),(R Z6634 u104 104),(R Z2769 u85 85),(R Z2769 u85 85)⟩⟩,⟨⟨(R u7 Z303 7),Z4306,(R Z7741 u28 28),(R u7 Z303 7)⟩,⟨(R u71 Z1175 71),Z5377,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1987 7),Z5988,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z6833,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u74 Z490 74),Z4774,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨Z1379,Z5517,Z1379,Z1379⟩,⟨Z2254,Z6268,Z2254,Z2254⟩,⟨Z3351,(R Z6995 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z745 71),Z4921,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5665,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6440,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3559,Z7367,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,(R Z7607 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5288,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1836,(R (R Z5837 u63 63) u127 127),Z1836,Z1836⟩,⟨Z2828,(R Z6690 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z332 71),Z4474,Z7770,(R u71 Z332 71)⟩,⟨(R u84 Z1213 84),(R (R Z5407 u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2033,Z6036,Z2033,Z2033⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6853,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z553,Z4811,Z553,Z553⟩,⟨(R u84 Z1428 84),Z5562,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6316 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3388,(R Z7173 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z811,(R (R Z4978 u63 63) u127 127),Z811,Z811⟩,⟨(R u1 Z1674 1),Z5700,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2630,(R Z6492 u85 85),Z2630,Z2630⟩,⟨Z3614,(R (R (R Z7429 u80 80) u85 85) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3866,(R (R Z7655 u85 85) u104 104),(R u84 Z183 84)⟩,⟨Z1077,(R (R Z5311 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1900,Z5858,Z1900,Z1900⟩,⟨Z2874,Z6766,Z2874,Z2874⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4647 u63 63) u127 127),Z7795,(R (R Z386 u80 80) u104 104)⟩,⟨(R u57 Z1245 57),Z5446,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2102 57),Z6092,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3120 u108 108),(R Z6880 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z628,Z4847,Z628,Z628⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5597 u63 63) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6364 u28 28),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3454,(R Z7251 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R Z885 u20 20),Z5038,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1726,(R (R Z5737 u63 63) u127 127),Z1726,Z1726⟩,⟨(R u116 Z2693 116),(R Z6544 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3663,(R (R Z7469 u80 80) u104 104),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,Z7533,(R u65 Z21 65)⟩,⟨Z915,(R (R Z5207 u63 63) u127 127),Z915,Z915⟩,⟨Z1762,Z5772,Z1762,Z1762⟩,⟨(R u116 Z2713 116),(R Z6588 u108 108),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z288,(R (R Z4118 u63 63) u127 127),(R Z7708 u108 108),Z288⟩,⟨(R u7 Z1139 7),Z5360,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,Z5954,Z1957,Z1957⟩,⟨(R u57 Z2945 57),(R Z6808 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u74 Z478 74),Z4722,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R Z1336 u94 94),Z5495,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u107 Z2230 107),Z6224,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3319,(R Z6955 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z705,(R (R Z4888 u63 63) u127 127),Z705,Z705⟩,⟨Z1585,Z5645,Z1585,Z1585⟩,⟨Z2507,Z6416,Z2507,Z2507⟩,⟨Z3521,Z7326,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3783,(R Z7588 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z999 84),Z5256,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u107 Z1808 107),(R (R Z5788 u63 63) u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 Z2803 126),Z6644,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4322,(R (R Z7749 u28 28) u104 104),(R u7 Z315 7)⟩,⟨Z1191,Z5390,Z1191,Z1191⟩,⟨(R u7 Z1995 7),Z5998,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),(R Z6840 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z514,(R (R Z4783 u63 63) u127 127),Z514,Z514⟩,⟨Z1389,Z5524,Z1389,Z1389⟩,⟨Z2258,Z6284,Z2258,Z2258⟩,⟨Z3357,Z7001,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z751 71),Z4932,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1639,(R (R Z5671 u63 63) u127 127),Z1639,Z1639⟩,⟨Z2560,(R (R Z6454 u28 28) u85 85),Z2560,Z2560⟩,⟨Z3568,Z7385,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3830,(R Z7618 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5296,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 Z1860 116),Z5843,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2837,Z6725,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z336 7),Z4490,(R Z7777 u104 104),(R u7 Z336 7)⟩,⟨(R u84 Z1221 84),Z5413,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2041,Z6046,Z2041,Z2041⟩,⟨(R u57 Z3033 57),(R Z6859 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u74 Z575 74),(R (R Z4825 u63 63) u127 127),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1432,(R (R Z5571 u63 63) u127 127),Z1432,Z1432⟩,⟨Z2334,(R (R Z6330 u80 80) u104 104),Z2334,Z2334⟩,⟨Z3425,(R (R Z7192 u28 28) u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4990 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R (R Z5704 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2635 u52 52),Z6502,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3619,(R (R Z7446 u28 28) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3875,(R (R Z7674 u85 85) u108 108),(R u84 Z187 84)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5317,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1909,(R (R Z5862 u63 63) u127 127),Z1909,Z1909⟩,⟨Z2878,(R Z6774 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z4670 u63 63) u127 127),(R (R Z7808 u104 104) u108 108),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u121 Z1268 121),(R (R Z5453 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),(R Z6176 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6905 u85 85),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z635,Z4856,Z635,Z635⟩,⟨(R (R Z1495 u85 85) u94 94),Z5606,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u107 Z2434 107),Z6372,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3470,Z7258,Z3470,Z3470⟩⟩,⟨⟨(R Z890 u20 20),Z5043,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1739,(R (R Z5742 u63 63) u127 127),Z1739,Z1739⟩,⟨(R u116 Z2697 116),(R (R Z6550 u28 28) u104 104),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3689,(R Z7476 u80 80),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,(R (R Z7483 u80 80) u108 108),(R u1 Z5 1)⟩,⟨Z897,Z5051,Z897,Z897⟩,⟨Z1749,Z5748,Z1749,Z1749⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6558 u28 28),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,(R (R Z7684 u85 85) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,Z5335,Z1118,Z1118⟩,⟨(R Z1921 u69 69),(R (R Z5867 u63 63) u127 127),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u116 Z2905 116),(R (R Z6783 u28 28) u80 80),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4691 u63 63) u127 127),(R Z7834 u104 104),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z5466,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),(R Z6188 u85 85),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3204 126),(R Z6920 u85 85),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z649 u69 69),Z4863,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1554,Z5625,Z1554,Z1554⟩,⟨Z2459,(R Z6386 u108 108),Z2459,Z2459⟩,⟨Z3489,(R Z7274 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R Z7542 u108 108),(R u65 Z27 65)⟩,⟨(R Z942 u20 20),Z5222,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1787 u43 43),Z5777,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6610 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z293,Z4239,(R (R Z7723 u104 104) u108 108),Z293⟩,⟨(R u7 Z1148 7),Z5367,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5974,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 Z2950 121),(R Z6814 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u74 Z483 74),(R (R Z4731 u63 63) u127 127),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1359,Z5503,Z1359,Z1359⟩,⟨(R (R u107 Z2236 107) u108 108),Z6242,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3326,(R (R Z6978 u85 85) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4897 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1602 u127 127),(R (R Z5651 u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z2518 57),Z6426,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3533,(R Z7353 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3801,(R (R Z7593 u28 28) u108 108),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z1004 84),(R (R Z5267 u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1822,Z5828,Z1822,Z1822⟩,⟨(R u126 Z2813 126),Z6664,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4421,(R Z7756 u28 28),(R u71 Z321 71)⟩,⟨(R Z1204 u20 20),Z5397,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u71 Z2019 71),Z6008,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6845 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u107 Z526 107),Z4797,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1421,Z5534,Z1421,Z1421⟩,⟨(R Z2264 u43 43),(R Z6300 u80 80),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3376,Z7010,Z3376,Z3376⟩⟩,⟨⟨Z777,Z4947,Z777,Z777⟩,⟨(R (R Z1656 u80 80) u94 94),Z5691,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u116 Z2589 116),(R Z6468 u85 85),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3594,(R (R Z7413 u28 28) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3858,(R (R Z7639 u85 85) u108 108),(R Z162 u20 20)⟩,⟨Z1032,Z5303,Z1032,Z1032⟩,⟨Z1888,Z5850,Z1888,Z1888⟩,⟨Z2852,Z6757,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4550 u63 63) u127 127),Z7784,(R u7 Z341 7)⟩,⟨(R u84 Z1226 84),Z5423,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2052,Z6058,Z2052,Z2052⟩,⟨(R u121 Z3059 121),(R Z6869 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z609,Z4835,Z609,Z609⟩,⟨(R u84 Z1438 84),(R (R Z5580 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2345 u110 110),(R Z6348 u80 80),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3443,Z7209,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5011 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),Z5714,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2646 116),(R Z6518 u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3642,(R Z7454 u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3713,(R (R Z7508 u85 85) u108 108),(R u1 Z13 1)⟩,⟨(R u84 Z903 84),(R (R Z5056 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1755,(R (R Z5752 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u116 Z2706 116),Z6572,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z267,Z3997,(R Z7696 u28 28),Z267⟩,⟨(R (R Z1126 u85 85) u94 94),(R (R Z5351 u63 63) u127 127),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨Z1925,(R (R Z5871 u63 63) u127 127),Z1925,Z1925⟩,⟨Z2913,(R (R Z6788 u80 80) u104 104),Z2913,Z2913⟩⟩,⟨⟨(R u74 Z467 74),(R (R Z4706 u63 63) u127 127),(R (R Z7845 u104 104) u108 108),(R u74 Z467 74)⟩,⟨Z1288,(R (R Z5472 u63 63) u127 127),Z1288,Z1288⟩,⟨(R (R Z2159 u10 10) u46 46),Z6200,(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨(R u126 Z3303 126),(R (R Z6936 u28 28) u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z654,Z4877,Z654,Z654⟩,⟨(R Z1577 u63 63),Z5636,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6400,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3500,(R (R Z7297 u28 28) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3762,(R Z7553 u108 108),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z947 84),Z5241,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1791 u43 43),Z5781,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2757,Z6620,Z2757,Z2757⟩⟩,⟨⟨(R Z297 u69 69),Z4262,(R (R Z7736 u28 28) u104 104),(R Z297 u69 69)⟩,⟨(R u71 Z1165 71),(R (R Z5372 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1981 7),(R Z5982 u85 85),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2954 121),Z6830,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u74 Z487 74),Z4749,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨Z1370,(R (R Z5508 u63 63) u127 127),Z1370,Z1370⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6256 u28 28),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3335,(R Z6987 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z723 7),Z4901,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,Z5660,Z1606,Z1606⟩,⟨(R u121 Z2542 121),(R Z6434 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3547,(R Z7361 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3821,Z7599,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u84 Z1008 84),Z5275,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1829,(R (R Z5834 u63 63) u127 127),Z1829,Z1829⟩,⟨Z2821,(R Z6680 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R u71 Z329 71),Z4462,(R (R Z7762 u28 28) u104 104),(R u71 Z329 71)⟩,⟨(R u84 Z1209 84),Z5404,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2024 u104 104),(R Z6016 u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6850,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z540,Z4803,Z540,Z540⟩,⟨(R u84 Z1425 84),Z5549,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2308,(R Z6308 u80 80),Z2308,Z2308⟩,⟨Z3384,(R Z7022 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z782,Z4964,Z782,Z782⟩,⟨(R u1 Z1666 1),(R (R Z5697 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R (R Z6480 u85 85) u108 108),Z2613,Z2613⟩,⟨Z3610,(R Z7422 u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3862,(R (R Z7651 u28 28) u85 85),(R Z166 u20 20)⟩,⟨Z1047,Z5308,Z1047,Z1047⟩,⟨Z1897,Z5854,Z1897,Z1897⟩,⟨Z2864,Z6761,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4587 u63 63) u127 127),(R Z7790 u104 104),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),Z5441,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z6874 u104 104) u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z621,Z4842,Z621,Z621⟩,⟨Z1447,(R (R Z5585 u63 63) u127 127),Z1447,Z1447⟩,⟨(R Z2423 u43 43),Z6358,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3449,Z7242,Z3449,Z3449⟩⟩,⟨⟨Z864,(R (R Z5020 u63 63) u127 127),Z864,Z864⟩,⟨Z1720,Z5732,Z1720,Z1720⟩,⟨Z2658,(R Z6536 u28 28),Z2658,Z2658⟩,⟨Z3649,(R Z7458 u80 80),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3729,(R (R Z7526 u28 28) u104 104),(R u1 Z17 1)⟩,⟨Z908,Z5203,Z908,Z908⟩,⟨Z1759,Z5769,Z1759,Z1759⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6581 u104 104),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z271,Z4058,(R Z7701 u108 108),Z271⟩,⟨(R u7 Z1132 7),Z5356,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5926,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z6799,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u74 Z473 74),Z4714,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u74 Z1317 74),Z5492,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6214 u104 104),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R Z3315 u127 127),(R (R Z6941 u80 80) u104 104),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),Z4885,(R (R (R Z678 u10 10) u30 30) u46 46),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1581,(R (R Z5642 u63 63) u127 127),Z1581,Z1581⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),(R Z6410 u28 28),(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3506,(R (R Z7303 u80 80) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3778,(R Z7578 u28 28),(R u1 Z39 1)⟩,⟨Z969,Z5248,Z969,Z969⟩,⟨(R u107 Z1799 107),(R (R Z5785 u63 63) u127 127),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2770 u85 85),(R Z6636 u104 104),(R Z2770 u85 85),(R Z2770 u85 85)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4309 u63 63) u127 127),(R (R Z7743 u28 28) u104 104),(R u7 Z304 7)⟩,⟨(R Z1177 u85 85),Z5378,(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u7 Z1990 7),(R Z5990 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),(R Z6834 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u74 Z491 74),Z4777,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1381,Z5519,Z1381,Z1381⟩,⟨Z2255,Z6272,Z2255,Z2255⟩,⟨Z3352,(R (R Z6996 u28 28) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z746 71),Z4926,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5668,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z6446,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3563,(R Z7379 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3827,(R Z7608 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5291 u63 63) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u116 Z1847 116),Z5838,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2829,(R Z6692 u108 108),Z2829,Z2829⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4485,(R Z7771 u104 104),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1217,Z5408,Z1217,Z1217⟩,⟨Z2035,Z6040,Z2035,Z2035⟩,⟨Z3018,Z6855,Z3018,Z3018⟩⟩,⟨⟨Z555,(R (R Z4812 u63 63) u127 127),Z555,Z555⟩,⟨(R u84 Z1429 84),Z5563,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6318 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3390,(R Z7178 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z814 1),Z4983,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R (R Z5701 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2631,(R Z6494 u28 28),Z2631,Z2631⟩,⟨Z3615,(R Z7438 u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3868,(R Z7659 u85 85),(R u84 Z184 84)⟩,⟨Z1079,(R (R Z5312 u63 63) u127 127),Z1079,Z1079⟩,⟨Z1902,(R (R Z5859 u63 63) u127 127),Z1902,Z1902⟩,⟨(R Z2875 u127 127),(R Z6769 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z387,Z4651,(R Z7798 u104 104),Z387⟩,⟨(R u57 Z1248 57),Z5447,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6100,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6882,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z629,(R (R Z4848 u63 63) u127 127),Z629,Z629⟩,⟨(R (R Z1470 u30 30) u61 61),Z5598,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u107 Z2428 107),Z6366,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3456,(R (R Z7252 u28 28) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R Z886 u20 20),Z5040,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1729,Z5739,Z1729,Z1729⟩,⟨(R u116 Z2694 116),(R Z6545 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3671,(R (R Z7470 u80 80) u108 108),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R Z7534 u104 104),(R u65 Z22 65)⟩,⟨Z917,Z5209,Z917,Z917⟩,⟨Z1763,(R (R Z5773 u63 63) u127 127),Z1763,Z1763⟩,⟨Z2719,Z6592,Z2719,Z2719⟩⟩,⟨⟨Z289,(R (R Z4119 u63 63) u127 127),(R Z7713 u104 104),Z289⟩,⟨(R u7 Z1141 7),Z5361,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1960,Z5956,Z1960,Z1960⟩,⟨(R u57 Z2946 57),Z6810,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u74 Z479 74),(R (R Z4726 u63 63) u127 127),(R u74 Z479 74),(R u74 Z479 74)⟩,⟨Z1341,Z5496,Z1341,Z1341⟩,⟨(R u107 Z2232 107),Z6230,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3320,(R Z6961 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z707 7),Z4892,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1590,(R (R Z5646 u63 63) u127 127),Z1590,Z1590⟩,⟨(R u57 Z2509 57),Z6418,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3522,(R Z7327 u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3784,(R Z7589 u28 28),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5257 u63 63) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1814,Z5819,Z1814,Z1814⟩,⟨(R u126 Z2806 126),Z6652,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4350,(R (R Z7750 u28 28) u108 108),(R u7 Z316 7)⟩,⟨Z1197,Z5392,Z1197,Z1197⟩,⟨(R u7 Z1996 7),Z6002,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),(R Z6841 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4787,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1390,Z5527,Z1390,Z1390⟩,⟨Z2259,Z6292,Z2259,Z2259⟩,⟨Z3359,Z7003,Z3359,Z3359⟩⟩,⟨⟨Z768,Z4933,Z768,Z768⟩,⟨Z1641,Z5680,Z1641,Z1641⟩,⟨(R (R Z2581 u52 52) u54 54),(R (R Z6456 u28 28) u85 85),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3570,(R (R Z7388 u104 104) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3831,(R Z7619 u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5297 u63 63) u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5845,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2838,(R Z6727 u108 108),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z337 7),Z4506,(R Z7778 u108 108),(R u7 Z337 7)⟩,⟨Z1222,(R (R Z5414 u63 63) u127 127),Z1222,Z1222⟩,⟨Z2042,Z6048,Z2042,Z2042⟩,⟨(R u121 Z3046 121),Z6863,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z580,Z4828,Z580,Z580⟩,⟨Z1433,Z5575,Z1433,Z1433⟩,⟨Z2336,(R (R Z6332 u80 80) u104 104),Z2336,Z2336⟩,⟨Z3427,(R Z7193 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z825 1),Z4998,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1698 65),Z5705,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2640 116),Z6508,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3620,(R (R Z7447 u28 28) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z189,Z3876,(R Z7675 u85 85),Z189⟩,⟨(R (R Z1100 u30 30) u54 54),Z5319,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1911,Z5863,Z1911,Z1911⟩,⟨Z2888,(R Z6775 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z4671 u63 63) u127 127),(R Z7814 u108 108),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u121 Z1270 121),Z5454,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6178,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3195 126),Z6908,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z641,Z4857,Z641,Z641⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R Z5607 u63 63) u127 127),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u107 Z2438 107),Z6376,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3471,Z7259,Z3471,Z3471⟩⟩,⟨⟨(R u84 Z891 84),Z5045,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1740,Z5743,Z1740,Z1740⟩,⟨(R u116 Z2698 116),(R (R Z6552 u28 28) u104 104),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3690,(R Z7478 u80 80),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,(R Z7491 u28 28),(R u1 Z6 1)⟩,⟨Z899,Z5052,Z899,Z899⟩,⟨Z1750,(R (R Z5749 u63 63) u127 127),Z1750,Z1750⟩,⟨(R u116 Z2703 116),(R Z6560 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z247,Z3915,(R Z7691 u28 28),Z247⟩,⟨Z1121,Z5346,Z1121,Z1121⟩,⟨(R Z1922 u69 69),(R (R Z5868 u63 63) u127 127),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2908,(R Z6784 u80 80),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z428 65),Z4693,(R Z7836 u104 104),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z5467,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,Z6190,Z2136,Z2136⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z6926,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z650 u69 69),Z4865,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1555,Z5628,Z1555,Z1555⟩,⟨Z2461,Z6390,Z2461,Z2461⟩,⟨Z3491,(R Z7278 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,Z7546,(R u65 Z31 65)⟩,⟨Z943,Z5227,Z943,Z943⟩,⟨Z1788,(R (R Z5778 u63 63) u127 127),Z1788,Z1788⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6612 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z294 u69 69),Z4243,(R Z7733 u28 28),(R Z294 u69 69)⟩,⟨(R u7 Z1149 7),Z5369,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1975 u110 110),Z5976,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2951 121),Z6815,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u74 Z484 74),Z4741,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1361,(R (R Z5505 u63 63) u127 127),Z1361,Z1361⟩,⟨(R (R u107 Z2237 107) u108 108),Z6244,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3328,(R Z6979 u85 85),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z719 7),Z4898,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1603 u127 127),(R (R Z5652 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2535 121),Z6428,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3534,(R Z7356 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3803,(R Z7594 u28 28),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5270,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1823,Z5829,Z1823,Z1823⟩,⟨(R u126 Z2815 126),Z6672,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4446,(R Z7758 u28 28),(R u71 Z322 71)⟩,⟨(R Z1205 u20 20),Z5398,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2021 71),(R Z6010 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6847 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4798 u63 63) u127 127),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u84 Z1422 84),Z5539,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2267 u43 43),(R (R Z6302 u80 80) u85 85),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3378,(R Z7012 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z779,Z4948,Z779,Z779⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5692 u63 63) u127 127),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u116 Z2598 116),(R Z6469 u85 85),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3596,(R Z7414 u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z163,Z3859,(R (R Z7646 u28 28) u85 85),Z163⟩,⟨Z1038,Z5305,Z1038,Z1038⟩,⟨Z1893,(R (R Z5851 u63 63) u127 127),Z1893,Z1893⟩,⟨Z2854,Z6758,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4551 u63 63) u127 127),Z7786,(R u7 Z342 7)⟩,⟨Z1228,Z5427,Z1228,Z1228⟩,⟨Z2053,Z6060,Z2053,Z2053⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6870 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z615,Z4836,Z615,Z615⟩,⟨Z1439,Z5581,Z1439,Z1439⟩,⟨(R Z2346 u110 110),Z6350,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3445,(R Z7217 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z851 65),Z5014,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,Z5715,Z1706,Z1706⟩,⟨(R u116 Z2647 116),Z6524,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3644,(R Z7455 u80 80),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3715,Z7516,(R u1 Z14 1)⟩,⟨(R u84 Z904 84),Z5197,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1756,Z5762,Z1756,Z1756⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6573,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z268,Z4034,Z7697,Z268⟩,⟨(R (R Z1127 u85 85) u94 94),Z5352,(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨Z1928,(R (R Z5872 u63 63) u127 127),Z1928,Z1928⟩,⟨(R u116 Z2922 116),(R (R Z6789 u80 80) u108 108),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u74 Z469 74),(R (R Z4707 u63 63) u127 127),(R Z7847 u104 104),(R u74 Z469 74)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5487 u63 63) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2161 u10 10) u46 46),Z6204,(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨(R u126 Z3304 126),(R Z6937 u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R (R Z4882 u63 63) u127 127),(R (R (R Z675 u10 10) u30 30) u46 46),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R Z1578 u63 63),(R (R Z5637 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6404 u85 85),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3501,(R Z7298 u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z7554,Z35⟩,⟨(R u84 Z948 84),Z5245,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u107 Z1793 107),(R (R Z5782 u63 63) u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2766,Z6628,Z2766,Z2766⟩⟩,⟨⟨(R Z298 u69 69),Z4266,(R (R Z7737 u28 28) u108 108),(R Z298 u69 69)⟩,⟨(R u71 Z1172 71),Z5375,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1984 7),(R Z5984 u85 85),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),Z6831,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u74 Z488 74),(R (R Z4750 u63 63) u127 127),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1372,Z5509,Z1372,Z1372⟩,⟨(R u107 Z2241 107),Z6260,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3337,(R Z6988 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4902 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1614,Z5661,Z1614,Z1614⟩,⟨(R u121 Z2544 121),(R Z6436 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3548,Z7364,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R Z7601 u108 108),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5276 u63 63) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1831,Z5835,Z1831,Z1831⟩,⟨Z2825,(R Z6685 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4466 u63 63) u127 127),(R (R Z7765 u28 28) u108 108),(R u71 Z330 71)⟩,⟨Z1210,Z5405,Z1210,Z1210⟩,⟨Z2031,Z6020,Z2031,Z2031⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6851 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z546,Z4806,Z546,Z546⟩,⟨Z1426,(R (R Z5550 u63 63) u127 127),Z1426,Z1426⟩,⟨Z2310,(R (R Z6310 u28 28) u80 80),Z2310,Z2310⟩,⟨Z3385,(R Z7023 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z783,Z4968,Z783,Z783⟩,⟨(R u1 Z1668 1),Z5698,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2625,(R Z6484 u85 85),Z2625,Z2625⟩,⟨Z3611,(R (R Z7425 u80 80) u85 85),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3863,(R Z7652 u85 85),(R u84 Z179 84)⟩,⟨Z1049,(R (R Z5309 u63 63) u127 127),Z1049,Z1049⟩,⟨Z1898,Z5855,Z1898,Z1898⟩,⟨(R Z2872 u127 127),(R Z6764 u80 80),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4633,(R Z7791 u108 108),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R (R Z5442 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),(R Z6082 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6875 u104 104),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z623,Z4843,Z623,Z623⟩,⟨Z1461,(R (R Z5586 u63 63) u127 127),Z1461,Z1461⟩,⟨(R Z2425 u63 63),Z6360,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3451,(R Z7248 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z882,(R (R Z5035 u63 63) u127 127),Z882,Z882⟩,⟨Z1723,Z5734,Z1723,Z1723⟩,⟨Z2659,(R Z6538 u28 28),Z2659,Z2659⟩,⟨Z3651,(R Z7460 u80 80),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,(R (R Z7527 u28 28) u108 108),(R u1 Z18 1)⟩,⟨Z909,Z5204,Z909,Z909⟩,⟨Z1760,Z5770,Z1760,Z1760⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6584 u104 104),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z286,Z4074,Z7704,Z286⟩,⟨(R u7 Z1135 7),Z5357,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5930,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z6800,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u74 Z476 74),(R (R Z4718 u63 63) u127 127),(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u74 Z1322 74),(R (R Z5493 u63 63) u127 127),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u107 Z2226 107),(R Z6216 u104 104),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3317,(R Z6945 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u74 Z683 74),Z4886,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1582,Z5643,Z1582,Z1582⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),(R Z6412 u28 28),(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,⟨Z3517,Z7314,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3780,Z7579,(R u1 Z41 1)⟩,⟨(R u84 Z997 84),Z5251,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u107 Z1802 107),Z5786,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R Z2771 u85 85),(R Z6638 u108 108),(R Z2771 u85 85),(R Z2771 u85 85)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4311 u63 63) u127 127),(R (R Z7744 u28 28) u108 108),(R u7 Z306 7)⟩,⟨Z1182,Z5380,Z1182,Z1182⟩,⟨(R u7 Z1992 7),(R Z5992 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),(R Z6835 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u74 Z492 74),Z4780,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1384,(R (R Z5520 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2256,(R Z6276 u104 104),Z2256,Z2256⟩,⟨Z3353,(R (R Z6997 u28 28) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z748 71),Z4927,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5669,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),Z6448,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3564,(R Z7383 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3828,(R Z7613 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1013 84),Z5292,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1848,Z5841,Z1848,Z1848⟩,⟨Z2831,(R Z6700 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z334,Z4486,(R Z7772 u108 108),Z334⟩,⟨(R u84 Z1219 84),Z5410,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2036,(R Z6041 u80 80),Z2036,Z2036⟩,⟨(R u57 Z3020 57),Z6856,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z564,Z4822,Z564,Z564⟩,⟨Z1430,(R (R Z5565 u63 63) u127 127),Z1430,Z1430⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6324 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3422,Z7179,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z817 1),Z4985,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z5702,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,(R Z6496 u28 28),Z2632,Z2632⟩,⟨Z3616,(R (R Z7444 u28 28) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z185,Z3873,(R (R Z7669 u85 85) u108 108),Z185⟩,⟨Z1082,Z5315,Z1082,Z1082⟩,⟨Z1903,Z5860,Z1903,Z1903⟩,⟨(R Z2876 u127 127),Z6770,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4659,(R Z7799 u108 108),(R u1 Z398 1)⟩,⟨Z1256,Z5450,Z1256,Z1256⟩,⟨(R u121 Z2115 121),Z6172,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6902 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z631,Z4849,Z631,Z631⟩,⟨(R (R Z1472 u30 30) u61 61),Z5601,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2429,Z6368,Z2429,Z2429⟩,⟨Z3458,(R (R Z7253 u28 28) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5041 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1734,Z5740,Z1734,Z1734⟩,⟨(R u116 Z2695 116),(R Z6548 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3675,(R (R Z7474 u80 80) u104 104),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3750,(R Z7535 u108 108),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),Z5212,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1764,Z5774,Z1764,Z1764⟩,⟨Z2732,Z6598,Z2732,Z2732⟩⟩,⟨⟨Z290,Z4211,(R Z7714 u108 108),Z290⟩,⟨(R u7 Z1143 7),(R (R Z5362 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1969,Z5964,Z1969,Z1969⟩,⟨(R u57 Z2947 57),Z6811,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z480 74),(R (R Z4727 u63 63) u127 127),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨Z1352,Z5497,Z1352,Z1352⟩,⟨(R u107 Z2233 107),Z6232,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3322,Z6965,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4893 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1591,Z5648,Z1591,Z1591⟩,⟨(R u57 Z2512 57),Z6420,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,(R Z7337 u85 85),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3786,(R Z7590 u28 28),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z1001 84),Z5258,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1818,Z5821,Z1818,Z1818⟩,⟨(R u126 Z2807 126),(R Z6654 u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4362,(R Z7753 u28 28),(R u7 Z317 7)⟩,⟨Z1198,Z5393,Z1198,Z1198⟩,⟨(R u7 Z1997 7),Z6004,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),(R Z6842 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4788,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1391,Z5529,Z1391,Z1391⟩,⟨Z2260,(R Z6294 u80 80),Z2260,Z2260⟩,⟨Z3372,(R Z7004 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z770,Z4935,Z770,Z770⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5686 u63 63) u127 127),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6457 u85 85),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3572,(R Z7391 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3832,(R (R Z7623 u104 104) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1017 84),Z5299,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1871,(R (R Z5846 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2848,Z6750,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4510 u63 63) u127 127),Z7781,(R u7 Z338 7)⟩,⟨Z1223,Z5415,Z1223,Z1223⟩,⟨Z2044,Z6050,Z2044,Z2044⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6864 u104 104),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4831,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u84 Z1434 84),(R (R Z5576 u63 63) u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2339,(R (R Z6334 u80 80) u108 108),Z2339,Z2339⟩,⟨Z3428,(R Z7195 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z827 1),Z5000,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1700 65),(R (R Z5706 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2642 116),Z6512,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3632,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3877,(R (R (R Z7678 u85 85) u104 104) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5320,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1914,Z5864,Z1914,Z1914⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6776,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4679,(R (R Z7823 u104 104) u108 108),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u121 Z1271 121),Z5459,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6180,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3197 126),Z6910,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z644,(R (R Z4858 u63 63) u127 127),Z644,Z644⟩,⟨(R (R Z1498 u85 85) u94 94),Z5610,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u107 Z2440 107),Z6380,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3472,(R Z7260 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z5046 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1743,Z5745,Z1743,Z1743⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z6553 u28 28) u108 108),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3691,(R (R (R Z7479 u80 80) u104 104) u108 108),Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42043 ok42043)
