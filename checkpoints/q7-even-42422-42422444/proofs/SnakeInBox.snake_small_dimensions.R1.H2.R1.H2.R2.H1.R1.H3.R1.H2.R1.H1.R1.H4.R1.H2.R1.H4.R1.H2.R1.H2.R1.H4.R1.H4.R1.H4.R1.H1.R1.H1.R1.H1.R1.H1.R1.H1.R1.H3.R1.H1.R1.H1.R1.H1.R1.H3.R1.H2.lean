import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s17249 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 105558888251456) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040452263) (lf 8560027921910960783380) (lf 16040452263) (lf 16040452263)) (lf 108203214782563847118798886) (lf 1026906486276390940)) (node (node (lf 1302673) (lf 125351439925324) (lf 1302673) (lf 1302673)) (node (lf 14161584323) (lf 1044949469739221024) (lf 14161584323) (lf 14161584323)) (lf 2023543) (lf 119852807929867)) (node (node (lf 118759605043336) (lf 1035947769519194202) (lf 118759605043336) (lf 118759605043336)) (node (lf 14966972619) (lf 118759067680816) (lf 14966972619) (lf 14966972619)) (lf 3227927) (lf 10469605404)) (node (node (lf 125905692565667) (lf 96766150443016) (lf 125905692565667) (lf 125905692565667)) (lf 1794261) (lf 3408225) (lf 7084387488397454164012))) (node (node (node (lf 872488965) (lf 8486511185782886891584) (lf 872488965) (lf 872488965)) (node (lf 102266595197074) (lf 10066591766) (lf 102266595197074) (lf 102266595197074)) (lf 66527500738601) (lf 9060728872)) (node (node (lf 3288473613) (lf 116556688965716) (lf 3288473613) (lf 3288473613)) (node (lf 954873085387358340) (lf 972878685588357156) (lf 954873085387358340) (lf 954873085387358340)) (lf 206716307161176) (lf 15033491552)) (node (node (lf 15944730714125) (lf 1035953267077333092) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295916691) (lf 15570763880) (lf 14295916691) (lf 14295916691)) (lf 3309863) (lf 8486511165991677591580)) (node (node (lf 22542605918217) (lf 8191291192222633558024) (lf 22542605918217) (lf 22542605918217)) (lf 123160269373598) (lf 3309935) (lf 8043735273822407524396))) (node (node (node (lf 13221798021) (lf 954873077937373256) (lf 13221798021) (lf 13221798021)) (node (lf 105015911211163) (lf 8781695096670051434518) (lf 105015911211163) (lf 105015911211163)) (lf 109412288176132714901618730) (lf 105562176995392)) (node (node (lf 1812127763) (lf 116556689129556) (lf 1812127763) (lf 1812127763)) (node (lf 12101532535098593320968) (lf 1044936279760633894) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 14093884496544902529118) (lf 126452897923174)) (node (node (lf 12819095707) (lf 118759604838488) (lf 12819095707) (lf 12819095707)) (node (lf 52232775720983) (lf 114362363281476) (lf 52232775720983) (lf 52232775720983)) (lf 3424567) (lf 864793387331960872)) (node (node (lf 783720904639398026) (lf 855760899175350284) (lf 783720904639398026) (lf 783720904639398026)) (lf 6913040483) (lf 3187075) (lf 1008900881645305900))) (node (node (node (lf 614411) (lf 136352864600136) (lf 614411) (lf 614411)) (node (lf 105565935583406) (lf 999889283538255904) (lf 105565935583406) (lf 105565935583406)) (lf 131407076245678) (lf 1105996)) (node (node (lf 10537312389) (lf 125352782102614) (lf 10537312389) (lf 10537312389)) (node (lf 119860593516682) (lf 96768432144426) (lf 119860593516682) (lf 119860593516682)) (lf 3293449) (lf 85767678656540)) (node (node (lf 12013838499) (lf 9127067656) (lf 12013838499) (lf 12013838499)) (node (lf 14564368585) (lf 130857453863016) (lf 14564368585) (lf 14564368585)) (lf 3375445) (lf 123151745466408)) (node (node (lf 96768634421388) (lf 8781695091172493295628) (lf 96768634421388) (lf 96768634421388)) (lf 13134568226422340206660) (lf 9060024331) (lf 8486367067296275890234)))) (node (node (node (node (lf 1335429) (lf 105561572606016) (lf 1335429) (lf 1335429)) (node (lf 35737416605737) (lf 96766955749396) (lf 35737416605737) (lf 35737416605737)) (lf 1071984270166999206) (lf 1116978478555529244)) (node (node (lf 1433739) (lf 868428) (lf 1433739) (lf 1433739)) (node (lf 46734143692867) (lf 6494001601647080685604) (lf 46734143692867) (lf 46734143692867)) (lf 991351) (lf 1106006)) (node (node (lf 85232590831888008332066826) (lf 136354072559706) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12396576851988690042896) (lf 8191291214212866113584) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3244315) (lf 8486457122796149047324)) (node (node (lf 125355399856260) (lf 972878683709308936) (lf 125355399856260) (lf 125355399856260)) (lf 1745053) (lf 3391845) (lf 8412580083304722071596))) (node (node (node (lf 1409392645) (lf 1026926275271098432) (lf 1409392645) (lf 1409392645)) (node (lf 20669825044) (lf 7674638250666331865110) (lf 20669825044) (lf 20669825044)) (lf 128108608659657) (lf 1116987274916986924)) (node (node (lf 5435957257) (lf 119860995244116) (lf 5435957257) (lf 5435957257)) (node (lf 1026937276696404100) (lf 114360215797796) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 136904835801273) (lf 1117015861950873696)) (node (node (lf 10537361549) (lf 136354743648356) (lf 10537361549) (lf 10537361549)) (node (lf 1531272257522516036) (lf 107764890763326) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3244331) (lf 125354795368476)) (node (node (lf 57727112241161) (lf 6272559594774731063308) (lf 57727112241161) (lf 57727112241161)) (lf 53332690018385) (lf 3391859) (lf 981879282807259180))) (node (node (node (lf 319495) (lf 109958277021768) (lf 319495) (lf 319495)) (node (lf 102816283967642) (lf 10335027226) (lf 102816283967642) (lf 102816283967642)) (lf 7315693645) (lf 981894675969933323)) (node (node (lf 14161191059) (lf 1026940568519524438) (lf 14161191059) (lf 14161191059)) (node (lf 128107668906181) (lf 107763280150566) (lf 128107668906181) (lf 128107668906181)) (lf 3187075) (lf 136348502524010)) (node (node (lf 14966841503) (lf 630578716770140168) (lf 14966841503) (lf 14966841503)) (node (lf 53332287348821) (lf 118760812511306) (lf 53332287348821) (lf 53332287348821)) (lf 3391803) (lf 105560230330408)) (node (node (lf 26941055131661) (lf 90169349013516) (lf 26941055131661) (lf 26941055131661)) (lf 7181459491) (lf 3416479) (lf 125355869110316))) (node (node (node (lf 1663115) (lf 116555346772044) (lf 1663115) (lf 1663115)) (node (lf 1581121) (lf 11811553312) (lf 1581121) (lf 1581121)) (lf 974931) (lf 116554004594699)) (node (node (lf 5838725143) (lf 136347495776342) (lf 5838725143) (lf 5838725143)) (node (lf 42336231399437) (lf 127554758180906) (lf 42336231399437) (lf 42336231399437)) (lf 3260685) (lf 10469310492)) (node (node (lf 15235080355) (lf 7010501413119470108680) (lf 15235080355) (lf 15235080355)) (node (lf 16711950553) (lf 8560262142076933308496) (lf 16711950553) (lf 16711950553)) (lf 3539285) (lf 14630469672)) (node (node (lf 7449485359) (lf 6272586620770541846548) (lf 7449485359) (lf 7449485359)) (lf 128108474425541) (lf 136348502523915) (lf 116560715481146)))) (node (node (node (node (lf 1335431) (lf 954868682575216704) (lf 1335431) (lf 1335431)) (node (lf 106114751766673) (lf 107762072190996) (lf 106114751766673) (lf 106114751766673)) (lf 1908841) (lf 9060319272)) (node (node (lf 1695879) (lf 1032268) (lf 1695879) (lf 1695879)) (node (lf 55531042086981) (lf 8781397866791225835556) (lf 55531042086981) (lf 55531042086981)) (lf 7986798679) (lf 119853881704459)) (node (node (lf 120409073885339) (lf 1035951066711900256) (lf 120409073885339) (lf 120409073885339)) (node (lf 114912791167120) (lf 13154844740) (lf 114912791167120) (lf 114912791167120)) (lf 3522845) (lf 1008892084881113116)) (node (node (lf 6912548903) (lf 8560145008904202862600) (lf 6912548903) (lf 6912548903)) (lf 53332690001999) (lf 3359079) (lf 900814490588217388))) (node (node (node (lf 10000343173) (lf 1035933475868033088) (lf 10000343173) (lf 10000343173)) (node (lf 170432221659158) (lf 8191210135125922136086) (lf 170432221659158) (lf 170432221659158)) (lf 136355080093896) (lf 12483387450)) (node (node (lf 9731940489) (lf 9150593983432754987092) (lf 9731940489) (lf 9731940489)) (node (lf 44535120437257) (lf 8191327236412815376420) (lf 44535120437257) (lf 44535120437257)) (lf 1121531562716496056) (lf 15301640199)) (node (node (lf 2214846487) (lf 15436071014) (lf 2214846487) (lf 2214846487)) (node (lf 14295916741) (lf 127556100358206) (lf 14295916741) (lf 14295916741)) (lf 3375413) (lf 85770363551772)) (node (node (lf 57727649128457) (lf 5682272791614206427148) (lf 57727649128457) (lf 57727649128457)) (lf 1585320401457315920) (lf 3252619) (lf 11543429164))) (node (node (node (lf 40134925950981) (lf 119860189937736) (lf 40134925950981) (lf 40134925950981)) (node (lf 69823350956091) (lf 6125057707475405668378) (lf 69823350956091) (lf 69823350956091)) (lf 69826438324327) (lf 13422878792)) (node (node (lf 7748434236364146507923) (lf 119855223881814) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 128107132035209) (lf 122056931524646) (lf 128107132035209) (lf 128107132035209)) (lf 3318163) (lf 16643981323)) (node (node (lf 10625756950164884652048) (lf 81372987424776) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 66526963769431) (lf 122059750096976) (lf 66526963769431) (lf 66526963769431)) (lf 3440961) (lf 622632)) (node (node (lf 97318390292645) (lf 12349177868) (lf 97318390292645) (lf 97318390292645)) (lf 15504007363) (lf 3539325) (lf 1116987273641803820))) (node (node (node (lf 81000834017446539126980612) (lf 7114244172) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 175926222913568) (lf 936853181466918944) (lf 175926222913568) (lf 175926222913568)) (lf 1666398940256026706) (lf 116555346771979)) (node (node (lf 14563860617) (lf 136347898544214) (lf 14563860617) (lf 14563860617)) (node (lf 12249124497688531337228) (lf 972878686393663536) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3244303) (lf 774704904928591900)) (node (node (lf 2751766563) (lf 828753600028393480) (lf 2751766563) (lf 2751766563)) (node (lf 52232909840411) (lf 8781695136252470034526) (lf 52232909840411) (lf 52232909840411)) (lf 3490135) (lf 125351439925288)) (node (node (lf 7449600047) (lf 7969687075554907602964) (lf 7449600047) (lf 7449600047)) (lf 127558718603460) (lf 954848891969896476) (lf 1008908579568877626)))) (node (node (node (node (lf 1335443) (lf 8486484164185122619456) (lf 1335443) (lf 1335443)) (node (lf 105564995960976) (lf 122055723565076) (lf 105564995960976) (lf 105564995960976)) (lf 66527500755017) (lf 126453166161960)) (node (node (lf 7600842271574581133446) (lf 1026937269984608340) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 117111478853765) (lf 96768029491236) (lf 117111478853765) (lf 117111478853765)) (lf 16645021926) (lf 1117012563415990362)) (node (node (lf 8043618172539877081226) (lf 1117015860944126048) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5839167571) (lf 13557497930) (lf 5839167571) (lf 5839167571)) (lf 3277089) (lf 8265123215508996046876)) (node (node (lf 126455045701766) (lf 118756383326216) (lf 126455045701766) (lf 126455045701766)) (lf 69825364418591) (lf 3359083) (lf 94565114150956))) (node (node (node (lf 11074117765) (lf 12885934144) (lf 11074117765) (lf 11074117765)) (node (lf 1531963) (lf 122055857782806) (lf 1531963) (lf 1531963)) (lf 61030076604459) (lf 12885426187)) (node (node (lf 14026940553) (lf 126458065109076) (lf 14026940553) (lf 14026940553)) (node (lf 57730333810761) (lf 7969786164642314584102) (lf 57730333810761) (lf 57730333810761)) (lf 1007707) (lf 15436144742)) (node (node (lf 6375596059) (lf 16644030584) (lf 6375596059) (lf 6375596059)) (node (lf 119311307415701) (lf 8191291221909447508030) (lf 119311307415701) (lf 119311307415701)) (lf 3506485) (lf 1008900880973791272)) (node (node (lf 90067113590792198824411146) (lf 84671790792716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 15101321425) (lf 3449251) (lf 981879283881033772))) (node (node (node (lf 900799099506311300) (lf 126457259802696) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 69823350956079) (lf 7674755346455666966554) (lf 69823350956079) (lf 69823350956079)) (lf 16040902862) (lf 5771984907)) (node (node (lf 5704425477) (lf 15033172054) (lf 5704425477) (lf 5704425477)) (node (lf 1044953874296242312) (lf 8560262118987189125158) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 3178761) (lf 1138814)) (node (node (lf 2885984291) (lf 6051225685288554807304) (lf 2885984291) (lf 2885984291)) (node (lf 66526426865737) (lf 127557845188696) (lf 66526426865737) (lf 66526426865737)) (lf 3391821) (lf 116555346772008)) (node (node (lf 96768634470564) (lf 107761535320076) (lf 96768634470564) (lf 96768634470564)) (lf 57731139264581) (lf 3441023) (lf 864793388137316410))) (node (node (node (lf 774698310208405636) (lf 14630469708) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953567408) (lf 13959299104) (lf 12953567408) (lf 12953567408)) (lf 1859795) (lf 1117009264881107028)) (node (node (lf 101165137297544) (lf 1026940568922259546) (lf 101165137297544) (lf 101165137297544)) (node (lf 7449862223) (lf 8560145030894435418160) (lf 7449862223) (lf 7449862223)) (lf 3195157) (lf 864776897476165660)) (node (node (lf 6778331173) (lf 8560036922513145774088) (lf 6778331173) (lf 6778331173)) (lf 12765696389844702937114) (lf 3473755) (lf 868392)) (node (node (lf 16040468655) (lf 9932374036) (lf 16040468655) (lf 16040468655)) (lf 127558718357668) (lf 85771235803164) (lf 12483117114))))) (node (node (node (node (node (lf 1106053) (lf 1035933474257207360) (lf 1106053) (lf 1106053)) (node (lf 16040583343) (lf 91269397528596) (lf 16040583343) (lf 16040583343)) (lf 13208400238713586335782) (lf 1035913685531148316)) (node (node (lf 1433745) (lf 15301640268) (lf 1433745) (lf 1433745)) (node (lf 15235326147) (lf 1044953867785797664) (lf 15235326147) (lf 15235326147)) (lf 8523817079) (lf 123154362794070)) (node (node (lf 1269787) (lf 14630600794) (lf 1269787) (lf 1269787)) (node (lf 1712209) (lf 122057602613296) (lf 1712209) (lf 1712209)) (lf 3277079) (lf 954848888681562140)) (node (node (lf 125905692565637) (lf 8560081958509419560968) (lf 125905692565637) (lf 125905692565637)) (lf 1794205) (lf 3440993) (lf 837764095804915756))) (node (node (node (lf 1409359877) (lf 1008911876761583680) (lf 1409359877) (lf 1409359877)) (node (lf 2523172) (lf 91269531746326) (lf 2523172) (lf 2523172)) (lf 57731139051561) (lf 9329164328)) (node (node (lf 5435957261) (lf 8265123246295321624660) (lf 5435957261) (lf 5435957261)) (node (lf 1026930679425286276) (lf 1044936279626416164) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 206716307046488) (lf 15033171979)) (node (node (lf 18143888187405) (lf 15301689444) (lf 18143888187405) (lf 18143888187405)) (node (lf 1744981) (lf 15973417070) (lf 1744981) (lf 1744981)) (lf 3457321) (lf 1008892085552283676)) (node (node (lf 57727112241189) (lf 8560226073697495678984) (lf 57727112241189) (lf 57727112241189)) (lf 123160269275294) (lf 3342703) (lf 954857686116761644))) (node (node (node (lf 1105927) (lf 8265096218100487585864) (lf 1105927) (lf 1105927)) (node (lf 104466155454634) (lf 747682203089240090) (lf 104466155454634) (lf 104466155454634)) (lf 7315742821) (lf 105561572507659)) (node (node (lf 5570224147) (lf 136353669906516) (lf 5570224147) (lf 5570224147)) (node (lf 99135754527527676485861384) (lf 1071957877524906022) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 14093884496544902529086) (lf 868359)) (node (node (lf 14966579355) (lf 972891876976427088) (lf 14966579355) (lf 14966579355)) (node (lf 52232641470487) (lf 118760409858116) (lf 52232641470487) (lf 52232641470487)) (lf 3473719) (lf 102261695397928)) (node (node (lf 837765199679471754) (lf 9395503116) (lf 837765199679471754) (lf 837765199679471754)) (lf 7181475939) (lf 3219847) (lf 123156845821996))) (node (node (node (lf 1155211) (lf 13422805064) (lf 1155211) (lf 1155211)) (node (lf 105565935583390) (lf 11140382752) (lf 105565935583390) (lf 105565935583390)) (lf 131407076245678) (lf 622603)) (node (node (lf 14295474325) (lf 15435874390) (lf 14295474325) (lf 14295474325)) (node (lf 981897982089117834) (lf 7969849217236121141290) (lf 981897982089117834) (lf 981897982089117834)) (lf 3178765) (lf 1008892084880736284)) (node (node (lf 15235063971) (lf 6125057697579801018376) (lf 15235063971) (lf 15235063971)) (node (lf 16711885013) (lf 8781650089261079969866) (lf 16711885013) (lf 16711885013)) (lf 3391829) (lf 704552)) (node (node (lf 1433647) (lf 5682272796012252938260) (lf 1433647) (lf 1433647)) (lf 13134568226422340206628) (lf 9060319243) (lf 105565599039546)))) (node (node (node (node (lf 1597573) (lf 8043735284817523802176) (lf 1597573) (lf 1597573)) (node (lf 35737416572945) (lf 8560081965106489327636) (lf 35737416572945) (lf 35737416572945)) (lf 1108013067185963174) (lf 85770967695388)) (node (node (lf 1695883) (lf 136347495776332) (lf 1695883) (lf 1695883)) (node (lf 55530505150531) (lf 828753601907441700) (lf 55530505150531) (lf 55530505150531)) (lf 8523800679) (lf 136348502523990)) (node (node (lf 102815008792731) (lf 14630764634) (lf 102815008792731) (lf 102815008792731)) (node (lf 12396644407632502259728) (lf 8191327243009885143088) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3277083) (lf 954848890023739420)) (node (node (lf 1026915284114751620) (lf 1044936277747367944) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1826911) (lf 3424613) (lf 864785693569187884))) (node (node (node (lf 2483200005) (lf 125357211287616) (lf 2483200005) (lf 2483200005)) (node (lf 4228177943) (lf 12349259798) (lf 4228177943) (lf 4228177943)) (lf 136904835915977) (lf 94567329153068)) (node (node (lf 3288604689) (lf 981901275455766612) (lf 3288604689) (lf 3288604689)) (node (lf 1646665) (lf 118758262374436) (lf 1646665) (lf 1646665)) (lf 136905708339416) (lf 1117015860944044043)) (node (node (lf 10537312397) (lf 15301853284) (lf 10537312397) (lf 10537312397)) (node (lf 1531272257522515988) (lf 114361960628286) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3309867) (lf 126454307012636)) (node (node (lf 26940786647049) (lf 7010429357724455305228) (lf 26940786647049) (lf 26940786647049)) (lf 53332690018337) (lf 3424627) (lf 1008900880974135340))) (node (node (node (lf 1122439) (lf 13422477384) (lf 1122439) (lf 1122439)) (node (lf 855786745484361882) (lf 909811792090497050) (lf 855786745484361882) (lf 855786745484361882)) (lf 7315693613) (lf 1008916276754251848)) (node (node (lf 10403111059) (lf 1035947767908483158) (lf 10403111059) (lf 10403111059)) (node (lf 119310502109321) (lf 111061815083046) (lf 119310502109321) (lf 119310502109321)) (lf 3195139) (lf 136348770959466)) (node (node (lf 53330676293661) (lf 76974940848136) (lf 53330676293661) (lf 53330676293661)) (node (lf 48934106603593) (lf 127556905664586) (lf 48934106603593) (lf 48934106603593)) (lf 3350935) (lf 12885426216)) (node (node (lf 24741897609229) (lf 93467883945996) (lf 24741897609229) (lf 24741897609229)) (lf 15504023779) (lf 3441021) (lf 1026915281496997932))) (node (node (node (lf 42334217805837) (lf 14227767372) (lf 42334217805837) (lf 42334217805837)) (node (lf 35738356162593) (lf 1507360) (lf 35738356162593) (lf 35738356162593)) (lf 1007715) (lf 981901276059746388)) (node (node (lf 10256777031044682629126) (lf 8456585302) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 59928820162629) (lf 7969930282029413957674) (lf 59928820162629) (lf 59928820162629)) (lf 3293453) (lf 774704902915325980)) (node (node (lf 12013887651) (lf 90169080578056) (lf 12013887651) (lf 12013887651)) (node (lf 16711885001) (lf 8560289163674697580624) (lf 16711885001) (lf 16711885001)) (lf 3359063) (lf 119855223881768)) (node (node (lf 3154468903) (lf 7010456383720266088468) (lf 3154468903) (lf 3154468903)) (lf 128108474425509) (lf 85771235426332) (lf 954865384040333370)))) (node (node (node (node (lf 1597575) (lf 981890277923536960) (lf 1597575) (lf 1597575)) (node (lf 864788446912544912) (lf 8191237155624174780436) (lf 864788446912544912) (lf 864788446912544912)) (lf 66527500755045) (lf 5771689991)) (node (node (lf 1433759) (lf 136347898544204) (lf 1433759) (lf 1433759)) (node (lf 125907571876035) (lf 93469494558756) (lf 125907571876035) (lf 125907571876035)) (lf 974951) (lf 14630838362)) (node (node (lf 120409073868947) (lf 126458870415456) (lf 120409073868947) (lf 120409073868947)) (node (lf 123159329751184) (lf 909834889216999492) (lf 123159329751184) (lf 123159329751184)) (lf 3178785) (lf 1026906483659030556)) (node (node (lf 88859811084653856798556166) (lf 107761266884616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69825498701911) (lf 3408231) (lf 109962706092076))) (node (node (node (lf 11074084997) (lf 12885770304) (lf 11074084997) (lf 11074084997)) (node (lf 170432221462550) (lf 107762206408726) (lf 170432221462550) (lf 170432221462550)) (lf 136355080077512) (lf 1116994971498381370)) (node (node (lf 11879456909) (lf 1026937270387376212) (lf 11879456909) (lf 11879456909)) (node (lf 57730333745221) (lf 8560289139485441769508) (lf 57730333745221) (lf 57730333745221)) (lf 136904768684216) (lf 15301927012)) (node (node (lf 4228128799) (lf 16643981418) (lf 4228128799) (lf 4228128799)) (node (lf 14295916693) (lf 130854635290686) (lf 14295916693) (lf 14295916693)) (lf 3391797) (lf 136349911810076)) (node (node (lf 10920940892388331929636) (lf 6125012663782550487052) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1585320401457315872) (lf 3375481) (lf 94566456410156))) (node (node (node (lf 9740061023700435124228) (lf 123158724870216) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4362592303) (lf 6493992588950267789338) (lf 4362592303) (lf 4362592303)) (lf 69826438291535) (lf 1117002667811340360)) (node (node (lf 1220629) (lf 1026943867054456918) (lf 1220629) (lf 1220629)) (node (lf 128107668906121) (lf 127554489745446) (lf 128107668906121) (lf 128107668906121)) (lf 3449251) (lf 16644137080)) (node (node (lf 10625756967207516225552) (lf 8191020976244990836744) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 66526426882121) (lf 127557308317776) (lf 66526426882121) (lf 66526426882121)) (lf 3522881) (lf 136347495530536)) (node (node (lf 97318390292621) (lf 909828289194442764) (lf 97318390292621) (lf 97318390292621)) (lf 15504007331) (lf 3359103) (lf 94566456573996))) (node (node (node (lf 95118293049477) (lf 704588) (lf 95118293049477) (lf 95118293049477)) (node (lf 106115691389105) (lf 972881979022753824) (lf 106115691389105) (lf 106115691389105)) (lf 2023651) (lf 14228185172)) (node (node (lf 12416360585) (lf 8486511200076538052698) (lf 12416360585) (lf 12416360585)) (node (lf 6376005711) (lf 1044936280431722544) (lf 6376005711) (lf 6376005711)) (lf 3260687) (lf 7084387479601361141788)) (node (node (lf 3020202019) (lf 7010510420318724866056) (lf 3020202019) (lf 3020202019)) (lf 50033349713947) (lf 3359067) (lf 15301640232)) (node (node (lf 11879702699) (lf 765693303332274196) (lf 11879702699) (lf 11879702699)) (lf 127558718603428) (lf 954848888546885643) (lf 1026922976736215098)))) (node (node (node (node (lf 1597587) (lf 981890278997311552) (lf 1597587) (lf 1597587)) (node (lf 105564995944592) (lf 127553281785876) (lf 105564995944592) (lf 105564995944592)) (lf 66527500754985) (lf 1105960)) (node (node (lf 1187857) (lf 116555346788436) (lf 1187857) (lf 1187857)) (node (lf 125907571875973) (lf 8560081973902582349860) (lf 125907571875973) (lf 125907571875973)) (lf 2039929) (lf 119855828156506)) (node (node (lf 1286173) (lf 136354475212896) (lf 1286173) (lf 1286173)) (node (lf 6107603027) (lf 13960151120) (lf 6107603027) (lf 6107603027)) (lf 3309861) (lf 981870487788011548)) (node (node (lf 126455515504774) (lf 122054918258696) (lf 126455515504774) (lf 126455515504774)) (lf 123710025195727) (lf 3457387) (lf 11543347244))) (node (node (node (lf 13221601413) (lf 109956934762568) (lf 13221601413) (lf 13221601413)) (node (lf 34638576050203) (lf 127553416003606) (lf 34638576050203) (lf 34638576050203)) (lf 109412288176133265261609034) (lf 12886040640)) (node (node (lf 14027202705) (lf 1035944470984310868) (lf 14027202705) (lf 14027202705)) (node (lf 48933703852041) (lf 8560081975002093977638) (lf 48933703852041) (lf 48933703852041)) (lf 1007675) (lf 15435874315)) (node (node (lf 4228112407) (lf 101164197568520) (lf 4228112407) (lf 4228112407)) (node (lf 14295802005) (lf 8191327250706466537534) (lf 14295802005) (lf 14295802005)) (lf 3522869) (lf 94565113888808)) (node (node (lf 90068884478223274941366282) (lf 7674539165976971395084) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 123710025179345) (lf 3473785) (lf 119858310889516))) (node (node (node (lf 106507) (lf 1035937873914544200) (lf 106507) (lf 106507)) (node (lf 69823350956063) (lf 7969903251635556663322) (lf 69823350956063) (lf 69823350956063)) (lf 16040902830) (lf 119852807847947)) (node (node (lf 10182981046450943836164) (lf 1117015860944044118) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1044953874766045320) (lf 8781623047872106397734) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 3211529) (lf 136348502573176)) (node (node (lf 2886000675) (lf 6125012661583527231496) (lf 2886000675) (lf 2886000675)) (node (lf 66526963769417) (lf 130856380121176) (lf 66526963769417) (lf 66526963769417)) (lf 3490125) (lf 14227767336)) (node (node (lf 792728653582860428) (lf 114358605185036) (lf 792728653582860428) (lf 792728653582860428)) (lf 59930162520133) (lf 3506559) (lf 7822284280641524072506))) (node (node (node (lf 81605370723245044590002182) (lf 123152416637004) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106115624272048) (lf 14496235552) (lf 106115624272048) (lf 106115624272048)) (lf 1859763) (lf 116557293273172)) (node (node (lf 118757323341960) (lf 125358956118106) (lf 118757323341960) (lf 118757323341960)) (node (lf 14027448523) (lf 107763951239216) (lf 14027448523) (lf 14027448523)) (lf 3227925) (lf 105563585773596)) (node (node (lf 3020201989) (lf 93467615510536) (lf 3020201989) (lf 3020201989)) (lf 12765696388194831515674) (lf 3490139) (lf 8456585256)) (node (node (lf 11745452199) (lf 936830091722489876) (lf 11745452199) (lf 11745452199)) (lf 1892455) (lf 981870490002604060) (lf 12483280954))))) (node (node (node (node (node (lf 1138821) (lf 105560230428736) (lf 1138821) (lf 1138821)) (node (lf 1450033) (lf 8191102047635353419796) (lf 1450033) (lf 1450033)) (lf 128108608643239) (lf 10469212171)) (node (node (lf 1695889) (lf 125352782102604) (lf 1695889) (lf 1695889)) (node (lf 1613893) (lf 1044957166320730144) (lf 1613893) (lf 1613893)) (lf 8121147495) (lf 123151745466379)) (node (node (lf 50031738724379) (lf 1117012562409242714) (lf 50031738724379) (lf 50031738724379)) (node (lf 53331750395977) (lf 127555160834096) (lf 53331750395977) (lf 53331750395977)) (lf 3162395) (lf 8265096193911231774748)) (node (node (lf 94569074278532) (lf 855785093397463048) (lf 94569074278532) (lf 94569074278532)) (lf 1843413) (lf 3490145) (lf 837764097147093036))) (node (node (node (lf 2483101701) (lf 123158187999296) (lf 2483101701) (lf 2483101701)) (node (lf 2523156) (lf 7969741119849947774998) (lf 2523156) (lf 2523156)) (lf 66527500509225) (lf 11543085063)) (node (node (lf 2214731785) (lf 8486484175180238897236) (lf 2214731785) (lf 2214731785)) (node (lf 8412670170696942895236) (lf 104464611000356) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 136905775456473) (lf 15033524320)) (node (node (lf 1279039888305635340) (lf 1117018059967381604) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 46734814781461) (lf 936859785516154954) (lf 46734814781461) (lf 46734814781461)) (lf 3162411) (lf 123155772080156)) (node (node (lf 26940786663433) (lf 8191327221019652587528) (lf 26940786663433) (lf 26940786663433)) (lf 122610177917086) (lf 3482023) (lf 116559775957036))) (node (node (node (lf 73735) (lf 116561655005256) (lf 73735) (lf 73735)) (node (lf 104466155454618) (lf 765696601867157530) (lf 104466155454618) (lf 104466155454618)) (lf 7315742797) (lf 109960223178824)) (node (node (lf 10134659219) (lf 14228111444) (lf 10134659219) (lf 10134659219)) (node (lf 128107132035269) (lf 104464745218086) (lf 128107132035269) (lf 128107132035269)) (lf 14093884496544902398014) (lf 868363)) (node (node (lf 12819095703) (lf 5460866824533992112136) (lf 12819095703) (lf 12819095703)) (node (lf 12618104422856315822162) (lf 127556503011396) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3522871) (lf 102263037575208)) (node (node (lf 1417261) (lf 936825693675978764) (lf 1417261) (lf 1417261)) (lf 7181492323) (lf 3375485) (lf 9150593961442522431532))) (node (node (node (lf 1269899) (lf 116554004594764) (lf 1269899) (lf 1269899)) (node (lf 105565935485086) (lf 972868784883023904) (lf 105565935485086) (lf 105565935485086)) (lf 1007735) (lf 1138764)) (node (node (lf 14295408773) (lf 126452293746774) (lf 14295408773) (lf 14295408773)) (node (lf 44535388921925) (lf 114360618450986) (lf 44535388921925) (lf 44535388921925)) (lf 3195149) (lf 1026906483658653724)) (node (node (lf 11476983971) (lf 6493992579054663139336) (lf 11476983971) (lf 11476983971)) (node (lf 136904298930377) (lf 8781695125257353756746) (lf 136904298930377) (lf 136904298930377)) (lf 3424597) (lf 8456421416)) (node (node (lf 3288719403) (lf 82473304375316) (lf 3288719403) (lf 3288719403)) (lf 13134550210374361710628) (lf 9060401163) (lf 12482871354)))) (node (node (node (node (lf 1138823) (lf 954868681233039424) (lf 1138823) (lf 1138823)) (node (lf 11215841098488869093392) (lf 972878684514615316) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1108016365787996326) (lf 85770362912779)) (node (node (lf 1302663) (lf 8456585292) (lf 1302663) (lf 1302663)) (node (lf 46734412161093) (lf 91270471270436) (lf 46734412161093) (lf 46734412161093)) (lf 8523800663) (lf 9060728918)) (node (node (lf 120407194837147) (lf 1026943867457142880) (lf 120407194837147) (lf 120407194837147)) (node (lf 123159329751240) (lf 12752191550) (lf 123159329751240) (lf 123159329751240)) (lf 3375389) (lf 116558702215196)) (node (node (lf 125355869642884) (lf 1071957875511640072) (lf 125355869642884) (lf 125355869642884)) (lf 53332690034775) (lf 3457381) (lf 105564659515436))) (node (node (node (lf 4630683653) (lf 1026926276613275712) (lf 4630683653) (lf 4630683653)) (node (lf 170428463366166) (lf 104463671476246) (lf 170428463366166) (lf 170428463366166)) (lf 136904835899593) (lf 954865384644313146)) (node (node (lf 5436088337) (lf 1008922871877861460) (lf 5436088337) (lf 5436088337)) (node (lf 48933703852101) (lf 7969930278730879074340) (lf 48933703852101) (lf 48933703852101)) (lf 136905708339384) (lf 123154363039840)) (node (node (lf 86321998758028) (lf 15435907174) (lf 86321998758028) (lf 86321998758028)) (node (lf 1531270608053633044) (lf 118760007204926) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178801) (lf 1035913684658733084)) (node (node (lf 57727649128485) (lf 81373255860236) (lf 57727649128485) (lf 57727649128485)) (lf 53332689952801) (lf 3506547) (lf 1026915279752052780))) (node (node (node (lf 1237127) (lf 1117002666804428872) (lf 1237127) (lf 1237127)) (node (lf 1564735) (lf 936833390257373210) (lf 1564735) (lf 1564735)) (lf 7315497005) (lf 1008916274136809483)) (node (node (lf 12013723795) (lf 119853881704534) (lf 12013723795) (lf 12013723795)) (node (lf 128106595131529) (lf 114360350015526) (lf 128106595131529) (lf 128106595131529)) (lf 3227907) (lf 9329164394)) (node (node (lf 53330676293649) (lf 5682263782215928414216) (lf 53330676293649) (lf 53330676293649)) (node (lf 66526426882133) (lf 130855440597066) (lf 66526426882133) (lf 66526426882133)) (lf 3375425) (lf 105561572507688)) (node (node (lf 26941055082509) (lf 96766418878476) (lf 26941055082509) (lf 26941055082509)) (lf 15369789635) (lf 3473789) (lf 126455380754476))) (node (node (node (lf 80999653353768227677749252) (lf 1117009263874179148) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 175926223028272) (lf 118759604551712) (lf 175926223028272) (lf 175926223028272)) (lf 1007699) (lf 981901273039798283)) (node (node (lf 86871553228934) (lf 16643981398) (lf 86871553228934) (lf 86871553228934)) (node (lf 44535388872717) (lf 855785096081817648) (lf 44535388872717) (lf 44535388872717)) (lf 3162383) (lf 8412490002516081475612)) (node (node (lf 15235113123) (lf 8560027915313891016712) (lf 15235113123) (lf 15235113123)) (node (lf 1117015867454554312) (lf 8560289168072744091736) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3408215) (lf 1026943867054456872)) (node (node (lf 4228243499) (lf 84672327663636) (lf 4228243499) (lf 4228243499)) (lf 125909316706469) (lf 900805692213133323) (lf 12482953274)))) (node (node (node (node (lf 1204363) (lf 12885606464) (lf 1204363) (lf 1204363)) (node (lf 105564995961004) (lf 114359142055956) (lf 105564995961004) (lf 105564995961004)) (lf 57731273498697) (lf 9060401192)) (node (node (lf 1695903) (lf 981901273039814740) (lf 1695903) (lf 1695903)) (node (lf 125908377182403) (lf 828759099465662500) (lf 125908377182403) (lf 125908377182403)) (lf 974935) (lf 14630469643)) (node (node (lf 6862900449933387776138) (lf 1035951068054077536) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1008921229322158224) (lf 936856486981271620) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3211553) (lf 85769021210652)) (node (node (lf 95668720124038) (lf 111059801817096) (lf 95668720124038) (lf 95668720124038)) (lf 69825498701855) (lf 3424615) (lf 94563771973676))) (node (node (node (lf 13221568645) (lf 105561572851776) (lf 13221568645) (lf 13221568645)) (node (lf 16711688377) (lf 114359276273686) (lf 16711688377) (lf 16711688377)) (lf 59930565173323) (lf 105562176667712)) (node (node (lf 14026940557) (lf 125358553464916) (lf 14026940557) (lf 14026940557)) (node (lf 48933166948361) (lf 828759099599880230) (lf 48933166948361) (lf 48933166948361)) (lf 1040507) (lf 15301640203)) (node (node (lf 6375612447) (lf 1032298) (lf 6375612447) (lf 6375612447)) (node (lf 14564368581) (lf 7969903271426765963326) (lf 14564368581) (lf 14564368581)) (lf 3424565) (lf 10470015004)) (node (node (lf 1400875) (lf 6272586616372495335436) (lf 1400875) (lf 1400875)) (lf 1585320401054597152) (lf 3408249) (lf 8265123224305089069100))) (node (node (node (lf 9740205138888510980100) (lf 9150593976835685220424) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4362592287) (lf 8560036932408750424090) (lf 4362592287) (lf 4362592287)) (lf 69826438291503) (lf 109960223506504)) (node (node (lf 1946329107) (lf 1035951066443415638) (lf 1946329107) (lf 1946329107)) (node (lf 1044953874766045380) (lf 7969930279830390702118) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 3547567) (lf 1106046)) (node (node (lf 1335331) (lf 82472499068936) (lf 1335331) (lf 1335331)) (node (lf 53332287332425) (lf 130855843250256) (lf 53332287332425) (lf 53332287332425)) (lf 3547567) (lf 116554004594728)) (node (node (lf 95119232770189) (lf 936849886958714892) (lf 95119232770189) (lf 95119232770189)) (lf 1035953273856082082) (lf 3383707) (lf 136350985551916))) (node (node (node (lf 6346382602072256233604) (lf 8456421452) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106115624272048) (lf 999903577189629984) (lf 106115624272048) (lf 106115624272048)) (lf 2023635) (lf 14227767307)) (node (node (lf 14563844233) (lf 1008926170412744794) (lf 14563844233) (lf 14563844233)) (node (lf 7449747535) (lf 1071957878195994672) (lf 7449747535) (lf 7449747535)) (lf 3293455) (lf 837755301054070812)) (node (node (lf 6778298403) (lf 91268592222216) (lf 6778298403) (lf 6778298403)) (lf 12765696389844703002698) (lf 3391835) (lf 125352782102568)) (node (node (lf 11879702695) (lf 101165002129428) (lf 11879702695) (lf 11879702695)) (lf 1044961022799544484) (lf 85770967367708) (lf 1026922978078392378)))) (node (node (node (node (lf 1597603) (lf 119859653066816) (lf 1597603) (lf 1597603)) (node (lf 12550824099) (lf 8781695095570539806740) (lf 12550824099) (lf 12550824099)) (lf 57731273269289) (lf 1138728)) (node (node (lf 1140957193) (lf 14227783764) (lf 1140957193) (lf 1140957193)) (node (lf 125908377182341) (lf 855785095276511268) (lf 125908377182341) (lf 125908377182341)) (lf 1693419988264484952) (lf 119855223881739)) (node (node (lf 18143888236565) (lf 15033417824) (lf 18143888236565) (lf 18143888236565)) (node (lf 6107619411) (lf 14497022040) (lf 6107619411) (lf 6107619411)) (lf 3162407) (lf 119857237147676)) (node (node (lf 1035923583015338118) (lf 127552476479496) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 123160269373646) (lf 3506539) (lf 1116987273641558060))) (node (node (node (lf 11074183301) (lf 1008916274136842312) (lf 11074183301) (lf 11074183301)) (node (lf 1414197357364863018) (lf 7969930271034297679894) (lf 1414197357364863018) (lf 1414197357364863018)) (lf 109412288176133265261609002) (lf 1116998269764829248)) (node (node (lf 1543675923) (lf 14227947604) (lf 1543675923) (lf 1543675923)) (node (lf 57729796874249) (lf 855785095410728998) (lf 57729796874249) (lf 57729796874249)) (lf 1007725) (lf 15436177510)) (node (node (lf 6375596055) (lf 101166210834470) (lf 6375596055) (lf 6375596055)) (node (lf 972894631594852500) (lf 8781623061066245931070) (lf 972894631594852500) (lf 972894631594852500)) (lf 3359031) (lf 11543085096)) (node (node (lf 102816082665643) (lf 7969687071156861091852) (lf 102816082665643) (lf 102816082665643)) (lf 123709958062288) (lf 3506553) (lf 981879285223211052))) (node (node (node (lf 221195) (lf 13422641224) (lf 221195) (lf 221195)) (node (lf 8523341883) (lf 7969930273233320935450) (lf 8523341883) (lf 8523341883)) (lf 131407076245678) (lf 123151745384459)) (node (node (lf 10537312403) (lf 125351439925334) (lf 10537312403) (lf 10537312403)) (node (lf 58829979623499) (lf 8781695105466144456742) (lf 58829979623499) (lf 58829979623499)) (lf 3227913) (lf 136348771008632)) (node (node (lf 11208532131) (lf 6493947543058389352456) (lf 11208532131) (lf 11208532131)) (node (lf 15101272277) (lf 127558247841886) (lf 15101272277) (lf 15101272277)) (lf 3178833) (lf 116556688949288)) (node (node (lf 96768634470540) (lf 118756651761676) (lf 96768634470540) (lf 96768634470540)) (lf 59930430971941) (lf 3539327) (lf 8265006138411358617658))) (node (node (node (lf 1187979) (lf 15033172044) (lf 1187979) (lf 1187979)) (node (lf 12953518256) (lf 14898937888) (lf 12953518256) (lf 12953518256)) (lf 1728691) (lf 116556688949259)) (node (node (lf 118759605059732) (lf 1026940570264436826) (lf 118759605059732) (lf 118759605059732)) (node (lf 14966989007) (lf 7674728336952530599984) (lf 14966989007) (lf 14966989007)) (lf 3162391) (lf 864776898818342940)) (node (node (lf 6778363941) (lf 828759097586614280) (lf 6778363941) (lf 6778363941)) (lf 999919527894007962) (lf 3539291) (lf 16643981352)) (node (node (lf 12819226795) (lf 972858889278324756) (lf 12819226795) (lf 12819226795)) (lf 61029942616103) (lf 1008892087498440732) (lf 109964048269376))))) (node (node (node (node (node (lf 1204357) (lf 12885524544) (lf 1204357) (lf 1204357)) (node (lf 35737416622121) (lf 8560036929110215540756) (lf 35737416622121) (lf 35737416622121)) (lf 1108016365787996386) (lf 10470121500)) (node (node (lf 1302667) (lf 15435874380) (lf 1302667) (lf 1302667)) (node (lf 42336097181763) (lf 1071984262045827104) (lf 42336097181763) (lf 42336097181763)) (lf 8121147479) (lf 126452897726550)) (node (node (lf 85231410240267290920763402) (lf 119855224012890) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 53331750395921) (lf 7969930285327948841008) (lf 53331750395921) (lf 53331750395921)) (lf 3195163) (lf 8412670146501176623132)) (node (node (lf 125355869642914) (lf 12349145096) (lf 125355869642914) (lf 125355869642914)) (lf 1843357) (lf 3514795) (lf 864785691555921964))) (node (node (node (lf 4630585349) (lf 1008911878103760960) (lf 4630585349) (lf 4630585349)) (node (lf 20669825044) (lf 96767089967126) (lf 20669825044) (lf 20669825044)) (lf 136904835916005) (lf 11543863340)) (node (node (lf 3288473609) (lf 981901274113589332) (lf 3288473609) (lf 3288473609)) (node (lf 1026937276495052932) (lf 8560145024297365651492) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 136905775456441) (lf 1117015860944044039)) (node (node (lf 1279038238836817932) (lf 125352782151780) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 48933972254741) (lf 999917876880851032) (lf 48933972254741) (lf 48933972254741)) (lf 3195179) (lf 1026906484061798428)) (node (node (lf 57727649128487) (lf 8560262102494514708488) (lf 57727649128487) (lf 57727649128487)) (lf 1843297) (lf 3359091) (lf 954857687458938924))) (node (node (node (lf 188423) (lf 9150539933640156676168) (lf 188423) (lf 188423)) (node (lf 104466155389082) (lf 855768595756744730) (lf 104466155389082) (lf 104466155389082)) (lf 7315742765) (lf 981894678989979720)) (node (node (lf 12013707411) (lf 1008926169741606998) (lf 12013707411) (lf 12013707411)) (node (lf 114912455598217) (lf 8560145025396877279270) (lf 114912455598217) (lf 114912455598217)) (lf 3162371) (lf 1138794)) (node (node (lf 14966579351) (lf 5682227753418909384712) (lf 14966579351) (lf 14966579351)) (node (lf 1777753) (lf 8781695121958818873412) (lf 1777753) (lf 1777753)) (lf 3359035) (lf 1026926274868150312)) (node (node (lf 26941055131685) (lf 972854491231813644) (lf 26941055131685) (lf 26941055131685)) (lf 7181459523) (lf 3391869) (lf 1026915280154820652))) (node (node (node (lf 1400971) (lf 1008922871206674508) (lf 1400971) (lf 1400971)) (node (lf 105015844126878) (lf 11408850976) (lf 105015844126878) (lf 105015844126878)) (lf 974947) (lf 116557292945492)) (node (node (lf 954848892909928580) (lf 868438) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 44535388921869) (lf 118758665027626) (lf 44535388921869) (lf 44535388921869)) (lf 3244301) (lf 85769020833820)) (node (node (lf 12013854883) (lf 828752500516749320) (lf 12013854883) (lf 12013854883)) (node (lf 15101272265) (lf 8191327260602071187536) (lf 15101272265) (lf 15101272265)) (lf 3490133) (lf 119853881704488)) (node (node (lf 3288719399) (lf 6125012668180596998164) (lf 3288719399) (lf 3288719399)) (lf 13134568226422339960868) (lf 123154362793995) (lf 102263037722682)))) (node (node (node (node (lf 1204359) (lf 116561118134336) (lf 1204359) (lf 1204359)) (node (lf 106114751783085) (lf 104463537258516) (lf 106114751783085) (lf 106114751783085)) (lf 1108016365720846502) (lf 105562444922920)) (node (node (lf 1433735) (lf 16643981388) (lf 1433735) (lf 1433735)) (node (lf 55531042054213) (lf 8560036937906308562980) (lf 55531042054213) (lf 55531042054213)) (lf 1040503) (lf 8456421387)) (node (node (lf 102814874558611) (lf 125359358771296) (lf 102814874558611) (lf 102814874558611)) (node (lf 1008921229322158224) (lf 972881985465417790) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3440925) (lf 954848891365916700)) (node (node (lf 3154452519) (lf 104462731952136) (lf 3154452519) (lf 3154452519)) (lf 69825498701915) (lf 3506533) (lf 864785694911365164))) (node (node (node (lf 9463472261) (lf 126456722931776) (lf 9463472261) (lf 9463472261)) (node (lf 170432221659174) (lf 7969849206241004863510) (lf 170432221659174) (lf 170432221659174)) (lf 128108541542600) (lf 102263641784378)) (node (node (lf 5436219409) (lf 123159530176596) (lf 5436219409) (lf 5436219409)) (node (lf 57729796874309) (lf 8191291207615796346916) (lf 57729796874309) (lf 57729796874309)) (lf 136905708208312) (lf 123153758814219)) (node (node (lf 2214846491) (lf 136354877866086) (lf 2214846491) (lf 2214846491)) (node (lf 1531272257522401300) (lf 122058542137406) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3309873) (lf 10469851164)) (node (node (lf 57727112224777) (lf 7969660049559096819724) (lf 57727112224777) (lf 57727112224777)) (lf 53332287299617) (lf 3539315) (lf 94565114232876))) (node (node (node (lf 1368199) (lf 981894677043822664) (lf 1368199) (lf 1368199)) (node (lf 4362592315) (lf 972862187813208090) (lf 4362592315) (lf 4362592315)) (lf 1957999) (lf 1035937874518523976)) (node (node (lf 14161207443) (lf 14630469718) (lf 14161207443) (lf 14161207443)) (node (lf 128107668971721) (lf 118758396592166) (lf 128107668971721) (lf 128107668971721)) (lf 3260675) (lf 16644104312)) (node (node (lf 10625612834976808796176) (lf 666607513789169672) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 53332287348809) (lf 118761215164496) (lf 53332287348809) (lf 53332287348809)) (lf 3408193) (lf 13422362664)) (node (node (lf 59926672416805) (lf 882806691430170636) (lf 59926672416805) (lf 59926672416805)) (lf 15369789603) (lf 3506557) (lf 11543593004))) (node (node (node (lf 81000833945388945089052676) (lf 123151745466444) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 175926223028256) (lf 12751192096) (lf 175926223028256) (lf 175926223028256)) (lf 811091) (lf 1008922873824018516)) (node (node (lf 12416376969) (lf 1032278) (lf 12416376969) (lf 12416376969)) (node (lf 12249124497688531386436) (lf 12349472816) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 3211535) (lf 8486276978811053899804)) (node (node (lf 1351717) (lf 6494001586253917896712) (lf 1351717) (lf 1351717)) (node (lf 1794139) (lf 8781695132953935151192) (lf 1794139) (lf 1794139)) (lf 3424599) (lf 15033172008)) (node (node (lf 4228243495) (lf 7674539170375017906196) (lf 4228243495) (lf 4228243495)) (lf 128108474179749) (lf 85767007469579) (lf 123157785346106)))) (node (node (node (node (lf 1335435) (lf 105561572687936) (lf 1335435) (lf 1335435)) (node (lf 97318457409680) (lf 118757188632596) (lf 97318457409680) (lf 97318457409680)) (lf 57731273498665) (lf 123154362794024)) (node (node (lf 1695919) (lf 1008922871206690900) (lf 1695919) (lf 1695919)) (node (lf 125908377215173) (lf 7010555471708161441828) (lf 125908377215173) (lf 125908377215173)) (lf 16712130791) (lf 14630871130)) (node (node (lf 8043492070650799079562) (lf 15033253984) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 123159329702032) (lf 999906881764573252) (lf 123159329702032) (lf 123159329702032)) (lf 3244321) (lf 10469687324)) (node (node (lf 1035923583015338118) (lf 114358336749576) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 69825364451415) (lf 3457383) (lf 1026915279751970860))) (node (node (node (lf 10000375941) (lf 136352327729216) (lf 10000375941) (lf 10000375941)) (node (lf 16644571321) (lf 118757322850326) (lf 16644571321) (lf 16644571321)) (lf 61030076801099) (lf 12886007872)) (node (node (lf 11879456905) (lf 1026937271729553492) (lf 11879456905) (lf 11879456905)) (node (lf 57729259970569) (lf 96768163708966) (lf 57729259970569) (lf 57729259970569)) (lf 1007723) (lf 15301959780)) (node (node (lf 2080595991) (lf 136347898544234) (lf 2080595991) (lf 2080595991)) (node (lf 14564368533) (lf 7969930293024530235454) (lf 14564368533) (lf 14564368533)) (lf 3473717) (lf 864785690750451752)) (node (node (lf 58827831877675) (lf 7010456379322219577356) (lf 58827831877675) (lf 58827831877675)) (lf 15101321433) (lf 3424633) (lf 8412697176895033917484))) (node (node (node (lf 79791760605864921497911300) (lf 125357748158536) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8523358271) (lf 114359544709146) (lf 8523358271) (lf 8523358271)) (lf 13503516619794991923246) (lf 116553870311435)) (node (node (lf 5704491029) (lf 123152416637014) (lf 5704491029) (lf 5704491029)) (node (lf 972891882211803272) (lf 8191327237512327004198) (lf 972891882211803272) (lf 972891882211803272)) (lf 3383707) (lf 1032203)) (node (node (lf 2617548835) (lf 693629111553441800) (lf 2617548835) (lf 2617548835)) (node (lf 66526963769429) (lf 122060286967896) (lf 66526963769429) (lf 66526963769429)) (lf 3457353) (lf 1008922871206674472)) (node (node (lf 97318390243469) (lf 8560145011103226118156) (lf 97318390243469) (lf 97318390243469)) (lf 1876069) (lf 3408255) (lf 11543756844))) (node (node (node (lf 702640716170477700) (lf 119853881704524) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12953567416) (lf 13153894432) (lf 12953567416) (lf 12953567416)) (lf 2023603) (lf 14228217940)) (node (node (lf 14564139157) (lf 123159932829786) (lf 14564139157) (lf 14564139157)) (node (lf 6375989323) (lf 104465416306736) (lf 6375989323) (lf 6375989323)) (lf 3326223) (lf 8486367050803601473564)) (node (node (lf 3020234789) (lf 8191102041038283653128) (lf 3020234789) (lf 3020234789)) (lf 12765696389844703002650) (lf 3440987) (lf 15435874344)) (node (node (lf 12819243183) (lf 855765297221861396) (lf 12819243183) (lf 12819243183)) (lf 125909249589412) (lf 85767678558219) (lf 1035930177333149754)))) (node (node (node (node (lf 7158066364012550996100) (lf 981890280339488832) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550824083) (lf 693636808134836246) (lf 12550824083) (lf 12550824083)) (lf 66527500738633) (lf 136348770959400)) (node (node (lf 2214731789) (lf 1117009263874195540) (lf 2214731789) (lf 2214731789)) (node (lf 1026937276696404162) (lf 12349374500) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 206716307161192) (lf 15033171975)) (node (node (lf 18143888236557) (lf 126459138850916) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295916739) (lf 14899675230) (lf 14295916739) (lf 14295916739)) (lf 3211559) (lf 8412724189696705167388)) (node (node (lf 26940786663461) (lf 130851011411976) (lf 26940786663461) (lf 26940786663461)) (lf 1008928926708908190) (lf 3285391) (lf 94566456328236))) (node (node (node (lf 13221666949) (lf 13422395464) (lf 13221666949) (lf 13221666949)) (node (lf 105015911276715) (lf 8191327228716233981974) (lf 105015911276715) (lf 105015911276715)) (lf 109412288167125515646877738) (lf 1116998270033264704)) (node (node (lf 1812111379) (lf 1117009263874359380) (lf 1812111379) (lf 1812111379)) (node (lf 57730333745161) (lf 12349390886) (lf 57730333745161) (lf 57730333745161)) (lf 25502367852) (lf 1117019160754192486)) (node (node (lf 10671579287) (lf 114361558327376) (lf 10671579287) (lf 10671579287)) (node (lf 65427317923927) (lf 8781695118660283990078) (lf 65427317923927) (lf 65427317923927)) (lf 3408183) (lf 94566456066088)) (node (node (lf 102815948431523) (lf 765688905285763084) (lf 102815948431523) (lf 102815948431523)) (lf 1859683) (lf 3539321) (lf 8412724198492798189612))) (node (node (node (lf 352267) (lf 109959619362888) (lf 352267) (lf 352267)) (node (lf 864796144299262110) (lf 11006148640) (lf 864796144299262110) (lf 864796144299262110)) (lf 16040706222) (lf 125351037075467)) (node (node (lf 14295408787) (lf 15301640278) (lf 14295408787) (lf 14295408787)) (node (lf 113263322349706) (lf 7010555475006696325162) (lf 113263322349706) (lf 113263322349706)) (lf 3260681) (lf 774704900767809564)) (node (node (lf 11476967587) (lf 84671522357256) (lf 11476967587) (lf 11476967587)) (node (lf 136903762026697) (lf 130856782774366) (lf 136903762026697) (lf 136903762026697)) (lf 3342673) (lf 119852807929896)) (node (node (lf 95119165653132) (lf 127552744914956) (lf 95119165653132) (lf 95119165653132)) (lf 57731139018789) (lf 85770966892555) (lf 8412580091001303466042))) (node (node (node (lf 1187975) (lf 1117015860944044108) (lf 1187975) (lf 1187975)) (node (lf 13624713411) (lf 15570108448) (lf 13624713411) (lf 13624713411)) (lf 135255098540210) (lf 119855827861590)) (node (node (lf 118759605059720) (lf 126458467762266) (lf 118759605059720) (lf 118759605059720)) (node (lf 16040730831) (lf 114361021104176) (lf 16040730831) (lf 16040730831)) (lf 3211543) (lf 85769021128732)) (node (node (lf 88255274378863047984037892) (lf 7010555456314998652936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1843419) (lf 3318163) (lf 1032232)) (node (node (lf 12819226791) (lf 90169885884436) (lf 12819226791) (lf 12819226791)) (lf 13208400242012188368994) (lf 1008892084880637963) (lf 954868679756578880))))))
set_option maxRecDepth 524288 in
private def p17249 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7dc10c4c29818a03b2606c15100de302e272851497a313e406d4bbd97be05422a3c2230a8e08f25cec2ed00dd2e6e289814f0bab088c269854f04d9140e07585030001174600e82a28b9f15545e54203840611822e6c0110309172626785308b8f00bc03b45c387de0a9201cc03909d302d403b4283818204bc27184e90a0a1464083814f047209a412f428185060a0423f45c1845e16e629e8530831b01240c644d7896a135a2d8c13117a106e602f81b88b5710445ce45a582623032038c05b00e1168e25a8bbc8b430aec5cd4057808a015a029c04500a501560228054888312dc220443f896e10fa21ec4b7087910ee25b843a86f312e41bc437589720dd2083c05d020d042602e810880db016c03641938092064a075c04701d501be02d806e898312d4260423d897608f21bdc4b906f50dde25c8376898712d4261459f8b7216aa2cac5b90b2915be2dc856e8a8316e42a045878b92171a2acc5c90ab113362d884cc89f716c427d45558b82302a263c5c1098d154e2aa85528a77155429d45118aaa14422c2c5870b0915ee2c3857a8ae3161c2b845678b0e159a2adc5870ab5166e2d2859a8b2f16942cb45578b4a155a2c6c5a50b19133e2ea84ce8b3317542cc45918baa16422a5c54b0b45157e2a5855e8aff15fc2d0451b8afe146a28cc59f0a31132e2e184ca897f174425f45cb8b9e12fa2e3c5c7097d16be2e684be8b5b172c25f44718b5e11c22d3c5ad08e1133e2d384708003133c00044cd899a0002265c4cb0001131e263800097fb02940228bfc984f04bc6134bfb89722fea262c4b5098901e6031807885bf01a416f4199809e06620cbc04f032d066e027819a8387019c0e141c180ce0702076c04d01d901d6031807480b3012c02c411780ca045a08ac06502292e3e0198b8e972f02e45cb419d809e06725fecbfd00a5309e02e80bf023a041a5ecc0a717b130961f782a29847138c282c5c10a09308600d82a69783013c5e04c1f82ba08040ca4c1d82ba062260dc081010a0e9260cc48f17051f8e025803300b113ce3f1825d10710c2e155830a86e70dcc5c1407b89e601ea60bc019002203b2379c2570de530560fb8266841b071410644ed84d6053a184c07b061213b2609c06703e60262278c07b09e203aa171c06905c501c601080709823021410c4c0f89ba14a227bc4f700f5303602280ea981713b403d418d831a064a2d4c5c90b5211c2604c045034200940294c07812a024c22f4c05838a084a601c5010a112f36000807b179a132a295c57f0a55300604b831497ff057c0ee41d5807207540af818489df13bc03d4bfd97be053a0dcc23b03712fee18e838d06ed2f960278be497e7024c5f94bf980be06e25fbc20904e115262e4854897eb140428b4bf3810208625f8c52b0afe13aa5ebc0630166075c5eb4bef8b6e15425f6c49f17d712fc2da85c90b8d148e29b85a50a452fa611a827697cf034c1124be583ea2f025f1c483093d2f862eb85758b9215d22dbc5b90b6d13d627a807a8ac717242b144c5891a0e4c2624bd58282099a5c4cb89097d174e2ea85d30ab9149e0588bd4837706ec03d8bcd0a4d14962e0852497bf145c26ec5b109b92f6602481a517b10b8603482e097bb088c5edc533093d2f66011805289cb170c272452d8a5a08325c1c471097e2e0c2d344d789ae13125ebc03900e9147e28f85c30a4d2f4e0248bd297ab018c017807497a7056c0c94b9780662e5a297c06905f60262280c5b10a0113c628085b109e11346268852e89fb170427e4bd1808e00940528bc780a601ec5e384d8832b013c0ca450b8b3e142a03bc06300ed2f3e21481888a0f170c2834bcd8b8613ba5e5c51302a12f2603d8bc70a25148613381f704f913e62e184f8831b148403d84d109e9061e0c38009031914b603d852d178f17042764bc58102020c1334bc3809e07fc5e0c15d03292ed6005801d03090b1e01a82c68b8b122c2a2c4c309af174c26b82638b8a12fa08cc06502310986131809304c1135626a85448a8f2ed42a3416982ce05a423f4a25832228922aec483177114ce2da84d38b9214ca264c5b709a615441364309899215741844bbf89220d125dec48f098915362a6853d8baa14f25ddc14b04dd2ee625a84c48a6b14d413784d30aa12ede2e98bb58baa14c25d9c225173312fc5cc85349763064411745ab8b5611c25d7c50f0acb16e42b245738ae6175428645618ac22eb62ea85728ad717542b54bab848a091c10e81c0975316e429a43d58032006c1ea4ba787620c5e2db85b90b050c361868085062d2e962478257045d2e8e1a58ba186320ca20b0c16102be09225cfc2450492019c0af81fd03812e764cc8b9b132d1476106851d0b8214b25cdc2b91339140e2cf85028b1712fc2c58b998b72172a0b1c16102c611fa258c49709612e5e02582d100b12e561b284b2972710cc2178b91892e12ba5c7c04b016e01625c6c04b059a01621d0c1f908c10e761d0809507390b1e02580b9058e01625c5c4bf04da171c2e4854e9713172c269853504452e1e25c82dd088a0dd45c2c4bf0ae62e0e2ea85c48b1317242c44b8189720b741bd4b7f8b662df62ea85d296f72dec457834d11b12dee1a8835711392de6212835b09452dde24484a096eb12ec127823c833b05940fd819c96e712e41c6831d06e9) (ReplayFast.packedGroup 6 0x2c5a4a6c94d0d41331e2da8cc589a60892660c22b16552aae6608cc7155532ee0278acf19762b32555caab05762aa25afcb5f05760af45ac4b5f969e0afc5a94a19929a0aac027804b0026000c5018951198a28545af82bd1436286415183ef198e27fa50cc04b12a2331450a82bb142e0edc50c4cbf8096254415d8cbf142d332e009800306ba0a82662c04b143201346628cc985560632663c1a10c2d33161dd80fa9987024403f8310997f2d7c1ae82ab1493004c00182a0929b0e9c4a649838786110c1f1497987960fca219c98312f110c6219843107960fda4a6ccbf129a03dc5244cc187de30f24a6c64b129a32d4155809100fe0c545a7440d89a608a2204c40d08e6102265fccb50556024403f831514292926048807f055632d418a8b1a8b87004c00185c2937301fc001807692af255c52481211385255e091811d1371253e24184c0929b0d6c1a7868a9293192c1b6494782f2088a4a2c947129e251408f894c928f251c4a4812112ad251e091811d128d32de3278986960732d4350464b9606192c1b586a10ca232d61828660973b0c645df4b5f95620ac45084ab180962542327c2b11621192e5af864b009e012c0018011134a2b5c30d81a103522ac45b68cbf0311192e30d864b046a32d2325cb030606012c325864f05b610ac65b464f8c962c0c047807f0096000c008864f0312194415d896b033e08644c0464f809632fc2d081910c9e125c5ce4cbf884e32da325cb030606023c03f804b0006004432582db085a062410c8cbd809e012c4ba8a8d951a06ac55b464b960632ec027864b075e298a65dc04f00960aec4ba4b0396be2c0a65cc65106aa1a822e4c5c9044532de0c886b896a327cc1114b03996a08d45a88cb70c36013c568808f034a30bc5814cb78096266a5afc091011a0e8a5aecad116ba0ff45af4cb5811a02441d18b1e9967117c2064cb184d2329a657c2570b4632b61368cab8aa617724c1c19f130532a61c482a0994f023c03f8218984706940d08a94973b013c1b8c3cb08150636048807f062904260f3818c8147028c09c812106e22e746118108994b02140418462994709fc1714109817e04840844bf182d206520f2c1e517e113d6023813d09e9033e06780ec994302c402c45798b3615e21ecc5310a76133c2df83d9093915ce026804b01f504962b98124993f0f0c1f04c9d88d227a2525c3cb1495326e1c7837499330a4c14d801e9843001c6104c9784ae09ba642c4970959318e1b184ae94b7018c032812c94b30a5c16c4a4b88520fc2523c493078a2e0a4dac1051369291600b819486fb022c043806900ca11d41d1837c948732141d949b58112021c13382768b4f169c33bc5670651181e16e8b72820b005411a86d3136a18c40828626866f089429d85bf0941041650f8089002e0654139806300ce122452186c703be05bc11181050a76181c1c483870b7e19dc63186a4820b022c03e811b192e0e0434b8105066e0e1418986a50cca0b745234a4380c601940968607136326a44d5823b1361287e031806703b927ce2c68536936b02240e2807d042e26d24d8c06300ca26c44d549b58112021c4da49bf8b6a134c11149b584ce09e24d4c067136a26a408f812113e526a64da806300ce26a408e89be93d30cac4f3c22513c714ec2b449b3800a005c0c249b1936608ac4f18a1f024626c200ac087002a03b24d9c06300ca290c4f38123136526d6031806700ca26d4522812313d1291e034806514b6292c1d78a5893ef07744dbc08900fa08624d5c06300ca26ac4db49c1891232624d5c9ab13ee04844e049b7936e291a64cc231094213542df4c97802a00140734c67871e0dda4ddc123023a26ea4f5c59f0bb1271e6338328936f27ac09189b69357047408f89aa8b8b04844e3416d896a111c22885c482d705ac0b6847e992b017c0f284f499270e8c648c0810625131e0248157098d26861d583af1341323e05981d300f132360a082410229322e24584c28ba7174c2d94c8997d62dda5f0cbe106ed2fc60e48bf0990f056c5f8c06d17e22fe209bc1370182041a642c5850b9513c602384f0980704dc0838c0301d5303e6078bf899070724640c15b17f105660ac81cb17f1086e042808308bd04fe09f80cb01d9085610d8083042931fe5d4855098fb0b941d84c7b86d212ca55ec191157931e6126827698ef0f041f14c7586320d241954c71863231c2639c5850bb531c61a484c5065615942ec4c6f83fa0992636c0b506250aa611a84ae853f0a7c00582a898d712ac23983f298d314ec1114c678ace172a622c443188931962b1858907c211bc1944c6386ae1282630c2570461317e1a68c5706553176126824498b7158c1c985810761316614b83f086f30e3c1bc4c578ace31562de84a098a7120c2504c518b6a1282627c3cf079a007a093c0d7024d31361a68c4888cb12fc23284a098972fac24e4c4580c2017c6224c4997d61282623c05d00b6052c0924c45878610fa621c31b06f52f560fe824117a9310600381849817053c605806c987f00ec03b4c3d807a0622271c4fd09c5117617f845c98770d9c1de4c39816e2e3601a8b8c986f025c1884c358102085a1cfc36f073d30ce0fb8273185d0a0614082a09863025c1894c2f81760862616c54d04d92f2e27e8bca8a2b141c28a814e9857)) (q (ReplayFast.packedGroup 6 0xc44027813714d6298c03a8a6900261a1c0eb8a5f034201fc0018077055602443088387061e185c1828a788027013451080bd009e298c01182ab0086004c00189c300b60274038805309ce01b403781c5076e297c604815709b6132c27c828701b629dc19182a080a701c44e1809d009a288405e804f14c6008c15584dd09f6014c60480db045606a452f832314de29fc2e18c3314ee0ac453c40719386013451080bd009e298c011811b12ae01c41158a6e80e3003c04681150472023c03f8273191a299c602804f14c6056c0f5809d00b60aac021801300062fe4294852b09ba13342758053181201c40d48a5f050e29fc6128a7680eb0c4402681371442013c531802d011a003c5ec81e709b214941158a6f02a2046c03a89c312ae323408a8a670472320a03ac311005a04dc0a8811b009e298c5ec84e109a2079c0d280a700fe000c106807482a3013451080bd009e298c5ec84d909b613e427280a700460aac02180db0646292453b828d051201bc16089c314ce075452f85e3098d04de01682ab009a33342fa813702a204c40998a2b146a0ac415d82bd196a28cc51b8a3b095229244e0835d0d5105460168311014a008c155804f009a05445668a3515fe02f45ec81a503ce136419c84fd074e16942f38b4f0bc2137a0a8c02d0622029401182ab009e013415882bd196a054428b84dd09f6014c4a681ef17b2288c564818f15a507be0268afb160a289c0c7c5c3017a0c8c06d4137932a063c65a802d05760ac409b85f50622029401182ab0026000c10980bd026207bc13981510a2e13ec06d8323054208dc5a183690d4107be1558311005a17d40c782b1057a04dc19a8213017a32c40f743358556013c009800319522b22109c04d0026000c6548a3283df02940118131029e2ff4115851703422ca459884fb154a036c19185c2831f3334027804d16362b3451a8213194d04de10285f5199a00b418880d30556013c026804b0bbe03e407d8949031e2b3451a8a57066a04dc11c81ef042709cc66041ef809a28d40278acd0046023c046821309be07bc4a84213809a28d40278acd014a023c046807f18122aa410981d7038a276c036822b05062caa19ac131014a142428284dd181208ac5cd418f8bbe00b418880a500460aac02182b10bfa0e9c2f8813505e6054428b851309ba1554029818f066925262ef802d06220294155804312920ac419a89b90bfa0e9c2f8813505e6173a19ac04f066a2b224dcc1ef19920cd45944949801e023408a82390bbe013c566894903de07ac5958c8d15c925260268a35009e2b3405280230006004426f8c09155206140e281d703a2276c6438ae489bf04c405e80a50046010c26c84db09be13f42aa84f90a32169406d815106460e9c1c889488beb33340168311014a023403f804f001e000c08d8123023a26e456689db14ae01d408a81c5047217d45eb81d315522b94604815703d6303a2fac00f011a045411c804d146a013c5668aff0bea2f6411584d9165614946468c8115c926e6188811b005a0ac415d8123055626e44ec833513b917d600781e703de07ac57b8c8d15c117c61a3835d06d217c42fa86090632121c4f2c3450ae231522feccb50bf9265618880d31431254612f8b2a929b334465e85cd83422a621dbc0030b99028e09180a28583017c0ad84ca8147027c037402d8622034c2b9804b0582265c4a6831105560244046807f0026003c001835d076e0dfc1c3899b022e0a84171807712be264c4ca894b005a028a181c12318190b064a6831101a60b042b983690096267436784250c350b06188804b009a034c07d841100960c0c4c3834709520b042ab85bb09461b3a4a6c2ab012201fc18a804b1606265a2f3c341069e0d4c32586a88b63012c4c98997055e2672188c3110096261c188894d009603dc4a84339977a014a188c33905620aac1888cb919862852188c33905620aac048807f06222c6a19cc3391622253407b8a1087770f2c1f8433986720eec5588cbb142a16c41d689f88b63012c4a882bd14362824179804d13ca013c50182ab0026000c4fc82a3197e0fbc2f389ff034216c2504c04f1406079c0f78a09141e33261398ca699770ce465cc0f712992ac64a682ab1996332219cc2ab0026000c19c82a0955714ec1144339929a0ce450cc04d009603e219ac01300060cd41504955930e0ad4588494d8556004c0078003129a0e1c1c282a112aa039c50b49a1890e12824aac00f0006039c0258951056a28424a6ccc907760e2c0088955077a253465d8b5f13422d3c53d82b1075a2aac5a149a18556013465c82b505762d0451a833b0682199a4b0c2b3132525565588a170576285215fc95516860afc5a24955856a0adc5ac494d871601340258961133226844aa83410d0505660f5815887cf27cc1f343bb94320eec66782ab199a334c15a82bb129a2d02669c2ab169e0ac44a68b4297a707ac5e94cd1840a069465e4ccf87762864155804b199a26644cb82ad129a264a666c2ab19852f6e12f898e8213067c08441538262054a58bcbdb04492536009800306760a82343c08f00fe085a1ddc3bb1432012c07b89868c9f103c34343bb929a286432782b1162e0eec6664b1781ee2c6a327c94d14320aac58b83bb01ee0d74524864f1629333607b8b1e962f0aac1ae8a4901ee) (ReplayFast.packedGroup 6 0x172c2bd811b047221fc35586a70f8a2e1c111817b02e62ecc46d833f00010f26272891885bf03044828b030b96098c5be857b05be246c5f785e105ba0adc47842df941e24142e58585123224dc44585c7071e31f2060c389120a2c0c2e5857b116222fc43682dd14cd02fe05f8aff01820f241ab82df096e322216fcaff0f720b7c29d822302ee1d9a1e4c389115103065b4838911461e9c46340bf817e03041ab84b90a15030648b859b097221f43d384890f5612e43d385cb0af60c6c5c0805d0b5a2ea4131853d023608e40608b8304462ecc11983c902f6012400047a7890e31323aec34d10dd0f1e25c85ad1752088c01585cb0af62e0c1e48000817f02fc5fe8389112e12e41e382dd05721e9c2d68ba9044605dc3ae43c789721e8c2d68ba91386088a09ccbfb113502fe1c4886a800312e45c3859f170204e41e380bf00012ff61c488ae8a17122428541078912041a1cac39500d9224e1aa8bfc8bc3222c44982b9091e0e3c1b984370981142e18d84a10b6a134c2b185a9044604241df85e0820f315c0844001820e142c0004ba7974e12825fec28d141d2fe618d837697df227c621889305ba24da5f5c31b17012db6004801d05412da625c84b711e92bde25b8af6950731a416f489f8636319a2cdc59b10f611343e04897917a111c3d24847891208ba294c47b079e070226dc20904d90d661ac84db0a52211a42acb6915060eb45b64843843e090a1acc84306b22152421c89711620d4c421485590aa0d2c46d4847913e0d3c4234be387260e3c4674b63871e114416e8b6297b309141238067043d2ce64828bb294eb019403382468ca3004c3284a7194e22ce41d78a7494e30eac1d48a7094e729cc59b83ad1675087e10e821f003d241625c84b7120911961c68b8685bf16fc232427f84fe0b7a5ebc2dd05712ef61b18b9b846a12ca5c2c935088e1f5a5bfc16f044d1f3e3e78445088e1e6a5afc30510a12c0e5818445088e1e72581c7d1089a222a57fc7cf088a21e22d7ccad0985166e22387c2887f177c12b8cac857312dc1318bad0b5e166c1c783791936040c2378469087e135c0da82b88d0f0c743434af7896a12e44834ae586d612c2569c1770445283e25c8a0e8f9f222422687ce9593121c6244ab193e631da424c35106b62122329c38f0ca52aae12b84c48e7305f40bc873891e32dcc4784aa9871e28620e0c249048a07f40e04aa5860a0ec2548c103057309341234271829609c2159c2b905662d023b6c1770ed92a36055807094df052c64b4a698aba040c62e44c98992127a533cb73113d175612b85d48cef327c2c7c6770b1d297e1c3811704911cde0be81790e6d295e09481de949f112c515c17d1711289e2248291138d286e1aa828f06512866228848b0981283e18d89c6941316a462849ff852231924f3c191152127664f3832e8e7f05e439f49c382ee1d622f1c34b0632178a4e0c493099d26fe1e2845107fd26f62b8848d06320e4c1a249b993ce31d24d3c31913d1268e0be8995937e2dda4a8c17d0445253655584be92930d341ab88d28f2f110c3cb48e991d2112c224879891d31f1c22688808f2f111c222879691ab0d5c44cc0d711291c0e1a8870290cb0d444324895993a0cda299c5330939213629e822e908305bc11147ed81ae08923bdc31d17051cce12b88aa8e230d34388448586361212376c23701f11b9625b83c30886162c1f1440f892e103a36fc8f506a22332343c39706e91a0e246839709ad19be04a82648ca70e4c46446178026194a308c6d50d420e4c344443188620fe22fec3190b3d17d61a888988be310843bd45df891e095c2614485896e0f1424285a90bbd179e2b3858e86b30d6442945e393c60caa2f0c16f050a0fda273c4b509cd177e2da849e8b8f24dc48284b50b8d174e2da84a28b8b109c1e585c48b9b035c39543bb884e0eea2e3cb85056d171624b84068b8714c411145ab88a221622d2c36b05a9168622889128ac3114445c452b871e0e4c44a452986a20d6c42042b78636326a133c2b704cd149618d8c430ac20ca2289c39711a909c61388bef093d13ee18c84fa8a130ce407f45058ba61282220c3c508a2110227ec2510fd9036e1a480d70296036c63a44fb81ae121c62f44f9998e2dda275c73301ae230a273c5870b6a2f8a272c34911d1137e2da849c89bb016407c44db86aa0d5c1a4884c89a312d42418c48899b2fac25144cb8632291a263c351189100b6055802c80eb027c03a41e5814207920f6c2fd192503060608c02837307b40dc416782ce0662051c0290145116e11a8c6288b3095c2d143d3805e32820fac1f503350ede00c800703110e9e0ae819886bb11ec20543399852040219ac03d01cd0c46181892308922222181c4450886220a029c0530b8a293a160c0bb07790ade5af85aa851302dc10c426796be268c2d089a68427035c638420d8162171a0f7c3d3003d07ae124826683af2a340d285cc83ab07540bb81790dd9075636f817d0dc9063e0a2826482a3116404b845a826f11241f04115822a19bc1a88666822b0d5c1a68682805b048c016410986360ca206dc5630b020ed204ec4c116fe128203ac029060501c60ab810880df04c405584f080db027c6054053824604744de402d839a01b2011c02305620adc5a9402396820af45a24013805a))) (q (q (ReplayFast.packedGroup 6 0xc1444840c98a821762063c0c7019211fa295c52b156a06a44be446588ca177a2bcc1911749156e12787fa8a57069c0d88970898f22f41a688e687cf0f9c11144358106020413243d1883e10843a742b9896a12dc46042b7885612aa081c5390ace2e82000c2b90a560ae4081800107a2249415b835111b90ade000810305720f4449287c7056e26521e8c38900020ae42ad83d1096e070464443e3886a14a21e8c9490be90ae626382b9122d0f0e5a883e285730f0c25b8383098e0ae20f7c3d103dd0f6624483d88a2b0e5c1bb44c78a2a156c2bc8351098e12e452787ae8a2b156c2bc84c70a2a1664221835117ae1e522ccc443097228aa2bcc579098e156c00084b913461ebc0e08ac88af3131c2ad8443097232221bbc5b50b6615d45be8a6906ed14162418504898f156c1c18aff091215e421e84c70f5115e64d186df096e28aa2adc103000224a408187d50206156c0bd8a2a8ab7112c22187d08a57000448743df86ae2a0c2c38a0f07be174a1ecc4cf0b4e0f642d9822307be1272294c48914110dce4f1832c851f0a44147883e85730ae43e1410382060004487810306e6245a24ac48d063a0e5c5f08bb888b70b74343437382060e0c3e183c3096e0ae647b88d902fa0c7424a85c88543168448e412f82fa1cfa081c2a10002046c11c8529070604bc15c88f911ba23a408142b980020a8429483830472046c097848f15ee1e5c329845b0572161c2eb84c1086e0dcc46f445b8f6e111c2ad412f95ee09a447088fd124e1f2c18e838d088e098c5238bad12422fec24b812f08b622da294c001054214541c183890a5623a429584b50b0e16b42eb8ba90b320e3c29485a2820712d42c385d7071e168c1268263175a2fec2bc810300ce2eac0f9823504e916664a887b88a5712d422185ad078614ac15c8373113a0c6c60c452b97520f0c29584b50b3222a228ac2a100020e0c1c4823915ee09a408d81c104c62eb428a890711d623045fd838d025d14561318bad0b5a09a408d83c30bce171c2cf831b17f22e1c43a812f8b5a15942c38581069231d452183b1184e04bc05685148b3f228418e84950b3d179e1e185ad0b8e17861c688ee8b8f23444558599892a17f22adc4d70a5309345f442a18706000429481c115ee20ac2ad82a10ca6171a150c885124e0a84470455b91fa2324329848d04ae135a294c001070614a40e08af70ab616642f0838f0b8d178657b8263175a17843e986070f65178657b8a2a8b3307042ad8599071e2bdc0e085c78b0e175c22c437384c62eb4246837317f5166657b84bf0a7625443cf455b95ee156c2cc8a2b17ae1e2a2ccc80510020f0c246877a8a530e0c40e8529121515e65fd8a910989156e4048817103e0a8441a452997c61eec0be84cb88b211965db8222887b12e425b87b8887712e425b88f886ab0644200430f8af210ea16fc32d0bce327a15bc1770ee10a8618e846483831e5c474416d812a0c3a05fc35518b62e8a000c389000205b426580bf022204e428581c0827311dc27240bf887a0e24000816d099602fc15b850b15ee04e408187cf054104e657b82df112e229c1318bad02710b7e57b82df0a5211345c28791113e0a341aa85770aca0422294c263175a227c449885e85bf2bdc483884f15fe0d542e589bd11990ade57b843d0712000405f844504c612fc5be8bad0a7614a416f82dd16e60adc3d98ad30ec90b7e29582df091a0e4c2608a19089e171447f452b8f522b4c3af443d871200040b684cb017e2bdc21e888d10d221dc24787cf06362e0c1df83c68a170dac5cd443d8f9e2bdc1318b7d087a125c272c2350959132e00080bf07060e2421684270f9e2bdc2c385d709961394294850b10a22f5c431450b86aa142a294c8c517ae22a2285c305097e14ec2c385810762142c1468a0f0ab61eea285c52b1189139645e885d1126240a265c889087b224443c8aa9110d0c9e1aa834910950bbe1828844854312fc29d8529064d05b61c182ef054205b216fc7bd044605dc3b542a187962bdc3e783c682db0b7c57b80bf071205b4462890b0f9e0c6c5238930838314a40e08b9f0012007415083f482db2bdc3e7838904c616642c385d7099623fc2458451078a130c21e824d036a091c081816c89970ae41c782dd14321164401416d8b9615ec2c385d709ca05b428588190996204a285c2570bbe131422888ca82db1e84452880b0e6605b2272c2b9113e0e3c16e84590ffd0f1e25f853b064f21041f942ef870600043e782ef096e109c05f8389023608e425f853b064e01741e387d715a61dfa1e3c4b70f9e161c2eb850b096e12fc29d8bb309ca1e6c3dd8625091e0c6c1e344e58446156c0bb831b071e2e1c3a84327896e1f3c2e5857b064e13944624327896e172c2bd84bf0a76161c2eb84270a160c9c44f855b95a61da2285c5610bbe203a272c89117d6242a1e4c24918de091219fc6110c950c9e44f87ba85df0e0c16fc7cf017e2bdc2c389350bae0b7c22c883285bf0e3c48140bf8b36245c25b84bf0a7602fc3e1417b896a12dc49b4001870600020b9c28d174502fe05f822281830efc1f940bf82ee1dba000c0bf1212241458185cb0ab6030418d82df079200040b982dd170e0ea41778327167105ce58185ad17521e7456987528003241406082df07920c6c58185ad1752) (ReplayFast.packedGroup 6 0x14209806712f6068c0ac851f17a50566033897b02b601944af80631296022404381cb02b206e411c8bda886710cc35b84170c3910de4cf83fd12e910ce30c8089000a005c0cb89750346104e0c4896a880312dc2228586868b10841a24113803e044c5ec40b383be02cc03b40d581aa08921d0c48917b9064e39c876d0f7d045622581148277079c0c940eb827603aa1aac49306a906ce29181b286ef124c0c88ad308021644298411582fa04521b6cc6509bd0d9600485d0868b05e408a4117822e10cc4b64117822e06940d08a9a822f2a3c0d58aba8023007400b80110012210a03cc37f070e045a017c02f00f1041e1ab8106847b097411e40a1839a028428e433f906209743f04339892606443bd43139956325a184c81509fa23ba175cb4b15960ff45a642a3854626b2164c9af13e2047c4fe42a393f2047c4f6425b8546096c3be42a385461dcc20987768547106c210891e84b724a420b892e84b3108c4944233948a0262109c36f022d051e07f8147067107ee00381fa81c7010400f829501c507ee00d82a283f300cc1f8818883e329c4539418d8796109c1f9416582ca07ec0ca418b83f230441d0414f808e0124119414d8402066a08acbdd08ce0f0a07bc38d0765038e020818a814b27ac5dc409d86ca12aa048c34d0ed6314a03fc48f0b7101ee3bc84450ea1010e0b4819880470a5c52540138046010c34483470d4226842d98b7d012202341d1804d00260e4c262807b045628e203dc04f15a1004e01180430d120d1c009865506c21a844d085b50ac619ec63a80d70c16121c1c185d30f51010e021833f0d15010e0118091011a0e8c350807f0086192c07b80d300f61b6c638809d04561e42021c0230d42010c3ce407f8046024404683a30d42004c03f864b06d60c4a03fc08f011a1b6c3ce861706c219e453e807f0c7a095c1328b2e80ff0274009804f009609a4074807f045625dc0a78a0480ff084c63880d900fd02760268a3880ff03a4052899a80f70ddc33c404386d61eba011c5730daa034c048808d07461a8401186890726192c35487b30726141463886788047008c1c085d30c96010c345807b01a6157466285d680f7120c069808d009e003c126825d0c5e038c08b8615044a0914298853b08f62df42df894f093e113c20d864e80870e042e9864b012202341d180430d320c74350848d0c9612d406982250a622df45d684cf09822dcc21b86c880871a841a88b5680471a84011864b00860d1c026804b01fe129c009807f0625008e0118043068e0134025823701fd010e0c6802300f6027408a864b0bd21a8424080430db612d40f882c90cf20db418c82ab068a15b42b8856f0ac6161c2ed858317422ee426083b307620bac12c825b05ea0534184437786c2185a164c02300f60454325818d0c2e0d840f8c091011a0e8c32586db0d420274027804d09322b5c51f867903e2176c2c2874d071218220c6c07b022a192c3454115804601ec04e86a1011e023408a868b04ca1a3412b801306260dac5964115822a01ec3ce86a0822b1a8424b801306260dac1c986c1009e01343d087aa813b1a8431e864b0c820e4c31a407b8902126c011804d00960cdc06986ec80471d4c08a8091011a0e8c30886a10046126c13484810096010c00780030ad618841b684a10b6616f45be85850f52141404e818d04ba0b241bb85e500f6199a1bbc48108ee19fc335862d063a0dda310c04b134a013c56b87b3164e141459d82730d3618822b5c091011a0e8c322856b06c22d5a2b5c4810026128432385b3063a15aa322c68d0f6e0d8400986448f6f1ecc282475380461a841a88688822b008c3a9838102291d4e1c087528f67013c0268ad7045628fa3a9c611004619cc34484810ea519fe18c867e8f531a3433d87538632279233fc5b30ad715ac1a245b1818602f4195451997ce0cf2284c0d301f1053e06b80d9014b02940a78bdf00a9008e3d480230d9d1266027804d15ae28fc0f889bd0bb507c6240822b177101ee0f883b107660bd4056813300f6155428c84d9029e046c06b80e712a61d4c509418d8902013c260844f08121262011c64b0a1212941b586a10626063452480230b61174e35085d307260e3c33f47af80260c4a284c08d009608d428447ab944a18823d4c6a1009e013400986cf0c96125c189835f0d120e4c3d086c10c42064451147a1809e0e4c1a086c10c42064456743138c8a0e4c32a407f812201fc025831305b51e7636d83930d15162e2c581368f2f177c0648ba48f23013c55f477b849e08ba3b5c5b50ac62e82354c1150cf20d24354402d805200b23b2c4b7148d1d7e09880ea8ea70ac401380548e9b052c1d94745926611144474741857e2662068c47508ee034203cc0b100f11cfe18d832c8e670f3c0c083f2821f007c0878bd88dbf071c13646ad889a111c402416d810205b2355c14102311a9e00c8c408d37069458540eb817a03aa329c47907ed14d629a82228c4b123c63045b9844616e463046078e8a093c3a645a18b42259c6118a8a836705dc0d945e7857a261a2d0c5e70b4117f612b825d0e810276241809c8beb0c141da45e78356067c4b845d38d5a1a6c1c6868c8b93262c57981a51581037606e812c8b8f03d409645a7961e2bc41358a6c8b432ad4611897c8b3f09743ed459990c6)) (q (ReplayFast.packedGroup 6 0x1f5c104883883c70d344714153965e0d0459640ad874e054c05640e581ca0cf20a9c3a70066054a056c0ad02ba00cc0c483cb03f1054e0ae8bce815b02b41d340d1869a0d5c3b040cb8e5e111438040ad82ba183c13c82cb02ba0b3402581950402078c04b809317ca05941fd8153000a0fb464c827f080e032c05685c5052e0b1c30440ad94f62d6c51b82f5015a011c0988b0116922b9c64a8439099d032e13c80cb01e61742065c2cd0196034213cc2cd05960b1c0ae8033178603bc13c8be5032a09ec0498097183a0a5c30885a70c13182461d83a586fe0e92308c285052e20dc40a880f012220e213cc4b1074d032e0ae80330312032c16582788ba30b1c58d427997862f941d384e504f21742065c153000a0574019804b019618420a9c153147603bc590415394fe0b2c30a815d02ca2f940ca8bc303c608045828b59015a04c402383af15d22cc45b0805f04d60bd45e481528c2b0b1c5a9461199320622307c03303110c5661780970629182e19a819707ed18265bd891b11da0d244614603921e237c1c9892a8c03021404083a28b730a8448b45918b72164437a43a98c022a041d4885482ff05fc02c4601875621522fdc035054d17e609683830d550c5605d83148bd70d0451645e982f2251c20b8ab0890f121c1374339849e30b419c45e581f6016405b80b9160d10a621489788ba722f4222886a8ba308dc07e45c9893608da2dcc6f30b23093c12e86fc8b0705e437244fd89fa11622b8c935088624aa119c729116a22644944203840608ca10bc47708fa085a2b5c0cd0151039606f80e5003d157622489fe89b70d8426d42fb85f631b22a6c0b5187d14ae25a8b8887bf12e41ef4523888619da28fc37f14bd14760c38bff03110d761ae851d056a0ab44cb451d96820aec4c9435d86ba2d0a28dccb7163507fe0ff819a86db0a441ab836c8a2b150411745058726138227ecc730e9913a62498bb089cb125c2e28371183e25e2270c14b00c9136e072829906790aa624b82a8899f15fc22b44c183222b0a1aec35d169d12862158ae485ff0bfc18a40a1833e02820ddc05f037512660b28491833607fc12144878a9a08ba240c48917d911ee0bc8b8888e30d444d0446b878212442384463812a32421f0c5ad08d60f8216fc29105bd113e01b84e8886f2d7c43c4415882a10743b9443382f20f94114441386ae312a1f2c9f307c9102e43c844911f50df6465839311e50dd647b8be312150d761588998867f0c7428a431397322b4a187c34d06320a441944141828204b20bfc0830329015e0d08157004a015c0bf851b09c107460f981d085c70dbc17142c986de0e920e1c2450385085e0b581c283a3074410b40a9828a03b204cc04b016e026202bc0a900ad0a8e26d8c7f15a509ce1d783a914c1091e22584490f3d08ee19f824f0fed08ce416824f0fe9080e12b825d0fbd06e612b833e836f06dc3c0825d0f1d06de12b824f0f09068e12e87dc832f00fc0734185830a2a8c56081a1131506160c281a90346259a0c2ca8b035e25c208bc3690955041612481410485027629585c8802b045c0828015013a045c082801512c905663f5824f102104e639b8746820b045c0d681af034625ba04ec1a712c5022e05b8089806a0162043c2af169d01f6004801d054900162088105000a187420d86bc80d3035c5d9405380a60b22032c31308b1003616e8445061e0dd2002c0050da60194044808700d2183c03e85eb001a09943118257135501f652d800d81a6183c0068087011601f40448233082208942988b7d0a7a188c2ef8ba5089e0ff4204861880d306c40d4800d010e022c03e8089046601944db8ab680cb26d404380890822019c0328a75027207aa00ac1a9036206bc54440058822041400a800500ce01942088069136a29d41248273036e11dc25686be80d326dc00a4005811201f400280590432104428586d2802b104400a806902b202720adc9570545056650f8089010e01f4002805904ca005c00281850112065c045850b04061b2c31486dd0d7e187c0bb845113cd027603480150112021c0338065082209940f581b708ee139435f4069802a022400b8411032a0224043806700ca02740f54015802a01a4033806502b2091c319406980d200540ad86bd036f02240458463002e065c21b415b8116022422f85c482b3019c032897b02b2257a00ac1b9047610441ae81b704a200540458089010e003403e8063000a019402c823306d60df4259815b01e604b44d885f90bf60e5c59741b780c6019c0db81dd0c5506de12786cd00ce06dc56f82090c450d7653a8630847708ec31d41b9847606e431f423b94ea26d20dcca750c66093c13482371619041603e800d010e022c044823308be1022034c10500d21b4a04ec47706b901a60458089010e003403e8063000a019c00b806508220164119836b0a16099410c837d00d211dc24b840b049603cc0968189037226a43018601082e17aa034c41102b601f40028059013a08ec034437d89560dfc1be440b882212ca034c1510d7a199403486d90d4a1b1c5b186968477022c0448cb28373018c03381db0c4e1b1c0db8630820b10cc08286d282b7022c04383a482b308ec4c741058822125c256849707f60224033801700ca10440ca840b08f60564124810482b3022400b819512ea) (ReplayFast.packedGroup 6 0x237426483110f4d0c3e46b830f121913261c1843a898f08fc1c488bc87c708fc419410786ae0c6c08383558a520a141df83f684b30f142288354847f09642448023093e16d4269823f04aa11142e987ed0e010956011835e847f008c12a823f04b20e14244849f0b6a134c11280d3074205bc1f181e308021fb4432886687c70d1c1f1835309070a5c329833c87c712dc222848086a70f8c1ad835310dd0f8e41d83511079096611f838704b108fe1f1823f0912120a1f1c387047e12241f18483896e312422285d311321c02234c3d31872078211fc385047e0f8c0118489093e16f42c284b7189211142b9870110fa1d341c6838110f1106e18e89c087c71224011849f0b6a15d425b8c49088a15cc43e838310f20c741f18b7284ab122401184b706222fb2118c1c1090103a612a80e9046108fe0118489096e08fc5f6435f891212dc5f642b98446008c1af841b15a60ae21afc73b06be1d0a221c77115a61f1a20dc489044613240cf884687b308243d842e58f8217d43cc424b92a20b92047c08f0e4d04de01188f511f204dc43b423f888a201a0e1c1c3049504de1ab8136824310b409041fd847e07f2050c1e701410f1e0228bc6814b12d40524337888614aa16fc44905bd0c0e21384e4822729d408942e586be1fca15cc24f0f05078e23483570e05024638a873115561c8a047c0230dfe023c38540238046078c28940238122008c2e482b881230244011838903c6104420d85c28573161c2da8b7703c6008c12cc38916f5024601183890121078e1c3802281ff1b1462286b4818b03fc06280a88047008c1c282590b1e0b9406b81e309f1096e43c84451205096612d83cb0822096426f8303069a0ae438b43038ba60f1a15cc34d0ae601a212cc2590572096a119c34d06320f62011c23304b20c0c14b80230b16104419b402384b208cc011830288432e8438b441b8ba60d5c48b844510f90c0e5bd84fb0ba208ca15cc99502de10a2119c233099e0c0c15c8419191108ce119842109050cde1c08af7066d094625b84c704a10cde25f853b0a5e088a181c33706050b96374841b0e55096e18882e519121344210825a8a27144c267c33708421dbc1a88762860712241818922866f243c1a888de83c7134420d81e31171096e45a834d11bd094625b83371179024624d841104b609440b7809107f109462c584df17110246142858b0122133a0acc7e902b209442cf457390e6111447340c58202031407f451389120c441728c4885730f744ca423b896a12dc15c87ed0e6106e60dc823a86fb0df41c78512884b202412787e688330e0457b42e5896a12dc2f882e484b3096420c435980263222165c49b06b10966165825908220f2c1f9816f0026088c29d8573097d0966165849b04b1107e1a8884a8597109420f84110b860b2a20fc3530ec50b2e20f82ca8bcf179c58d45d18822170a2e4c38315ed170e4ca816f12f10c1e1948306866f12246448337096e035c39745a780262e62223c85d088e1e4a236c5310a7a2e92194c46d06510c0e25b8303189112ee25d84b70f0513ee241841b11c622e427d872a8b1f1d6c20d88b88b17157420d807a8ae72174222883e8abb24b422288868a5f05bc1fc4509900e11343c644df896a12dc49a44cf899e13463ad834d0ec5133e268877e8123106c49888b90122238a241c75b0ede23543744467810630c220cc4190e9e106c42c4419884a10643bb40d181a2119a17fc21b05fd11c61ab875c88d31c4438244678eaa0d443ab4073800e01cc2fc43f589060e3c5d342e5896a12dc4934233916a243c24d83570465096612c82e50b6a134c42b822302f21d3a1bdc38f00c90bb606b8b1685cb122424f4125824a0dea072c0e505da0b9c17289ce85db2c4c17689d281cb275459282e91629000e00180e483df000c0f743ed800614ba089c00302250f460018c4e81c7000c071410f8006043a10fc003043d0d9e0018c12803f000c00f4307938e11a4624413785220db423384690b1e04da047c55d09bd01360bc83c11382170a009c4b510c5000e0268003046a000c04780128007186c00186508097035c4dc400f860e2f32001c01306ce15cc06980030d9e331c244849f0822108402586b280070d9c2b98003001e0e1c073408f86d2023a1afc24f0dbe2dd2026c04d0ca1013e25c85ac809b0d7c339804d009e0f44025415382a628c2025c04b06c229621e8c42d046d013602785c906be0fb402686b30702186c3308693089212e423d404d809a012c007800307a219e21afc35f07db0e1c009435f86be0fb21e8c36b07a10fb61f68323009a012c007800307a10fb61b586ce87a3039c07d436d88920db21afc5c9009d023622483c10b15013e046804f06be0f44350866708e216d4269804d00962f9c07c43d18ca20134025836101fd0d7e3288367011d0236026804b0a120232027c04f0d9d02360278651011a023e026804b01fd02361a388950d160d9c4dc86a0809f1944047835f085618dc0468265009e1b5435c861b04ae2af21afc651172a004a10bc153145d07f60fe8216868310b41af84aa85eb10b4255847307e904862398c58823f00c402c411d823a048408f89fa823b26b408e89c484b309641e88857059710943b9425990c209643be4279950a0ebc5b540ad82ba00cc056817e83f3)))) (q (q (q (ReplayFast.packedGroup 6 0x19c0288b7b04e1014603380510f9e122401184bb0f4a104c3e14067870e000a028c003009f0e1c00040038006008c02788bd0ba60d7a027c4890046013c24f85b509a61fb4065404f80a2008c027405184aa1cba027c48905d9004e06b83730fd9000e00183470026008c244849f0b6a134c14b83f708f21462001c013052e013c1fb8479079a0f3c26d82bf0005013e0118489093a16d402784d30f9e2b4c1c0843d0999000e1b08002809f12243e78bed097212dc048401380260e141a980230912127c2da8013070a0c3c1ad841e8027013c00980510046128c2da85b316fa152424d8431053a02cc03381b5052a224411e87e5043e06fc43984c5067e0934089887880a3013c1c2887c809f008c24d801308620a14027800f038a09a4172831706b2128c2de85850b76155c2da855900560c1455282c305e204d402882d300d90c5e1c28023094616d4187c401122d0b9601184a30b7a16141c28445122e2174552838101a9013e03d804f0ea10b4e244849f0b7a16142da84d3044a0b9409185f4809f008c244849f0b6a16dc200804f012109c6244853315a5004e138838500460c3c3e7831705a60ca41ad801309010ca624084b907021ed218bc30d094616d42698ad30f861e4c3cd84cd060a250a187c27100460d1c25185b50b7a134c2c28347070a0c3c56987930f362a943d883930fad0c3e56987c284e3008c13884e70efd0c1e550898903562bc2172c01309990b4e0bb83a0859f0ca42c342bf80ce02ca15cc467185d0ace0eb8975033e260213ac2750ee50a2e224886a811b0a44046427588921d42138c73d089a1d42132c10910d50976487844910f908ce22484be834708cc12b81a284a71124225878684a3090c0828264849f112c3e1424b84ba095c3ec423f812e19ba11dc8c50ac222f211bc3fd158908ce3f8824f104d078e24784c30a2a17620e7c1e3039d021e04382b304662d12043cb59010e2d0a119c2ad16a502ce05981d884632cd457184391679078e1be8901071a23920e7c37d122904de3a082bf12c204da00dc01b054903de07b885c82eb255458e40c5818a09da0a7cbe5178609d209bc2bf133903a62f38b2081ab03540744115884e321207bc5ab10c503a646c891d072e0dd206acbe30bc20dd2047c31911dd018e13e8277182a07dc61a404383560f1a015c35b0bea0c5c5bc400f80561f3c11f80230742003c0bb8489162e010c24084190dce035c3ac400f847e008c244802b162e010c00786f101ae018a021c387001f003c11f802b0912008c24f85b509a616fc2a985b30a7a152415c878b15a61d22007c23f0056003c2448023093e16dc58b80d30b6a134c111816f0002010c2de8585011e035422681cf0046166c13886fe81ab1f0437888d502961e8c06a844706b60b92047c23f00561224011849f0b6a134c0008481011e2b4c07480f7047e00ac2448023093e16d42698481011e2b4c37340f78fda1d62074c489047e008c24f85b509a600ac0008481011e2b4c25c809187021d9a047c7c10de210f446a83810f45010e3c588230df2235440686ad009e0e0440d400f8912008c24f85b509a600ac11f800f0086023c39387ed11660e0421d8230811f008c244849f0b6a134c08a86f10fda018e1c287a28087008c244849f0b6a134c2db83830886008c08a87b90382013a007c23f0056010c0e080630002003a031c1c100460e84244849f0b7e154c2da854909a6092c01184bb0901010e11f804280af019c03189f6808720a42448023093e16d426989470e9100ae2448023093e16d426980430056015c3f685d30912008c24f85b509a608ec2404057847e010c397402b870a008c244849f0b6a134c047809100561fb42e9402b811e08fc02184890046127c2da8091097a00ac1d0816f0ac61c8c385835700ae1c52048c02b09120f8c011849f0b6a134c11f822501a60e840b7804301aa222439789170912008c24f85bd0b0a052c42485f510b9023e0218023011e0944240408f847e22241f18023047e0e840b78489093e16d4269822501a600ac06a80430b7a16142d98b7d0122120448b814b011d03561b08482811f21242fa80128057010c11f83e30622003e2448023093e16d42698225074200ac2d9853d029e16fc2a985bd0b0a16242db80f7011e03543f68671115a22cc44d814b17760f840ba835101d20ecc1da82530722003c434408f83c6023a07bc4890046127c2de8585026e1bfc43d887102960d4407b838110ed04de2448023093e16dc027813707021224011849f0b6a134c06a84810b6e013c11283a1005616cc29e814f0b7e154c2de85850b1223345b488f90d220d44074814b17761d341f08175076a094c1c8800f8516003a09bc3810e35041e237832c80870e1c11f84c7026e010c43d810709720e0c43b4043826e131c11f8043097a245c083c4890046127c2da856306ae0e840b7810700ae0e0c466405786320d545d04043898e04dc11f804311ae0d34644838316d1010e1eb84890046127c2da8563038a126c1ab83a119120c1c0b78285051a0fdc1fc801308f211cc1e58043046e24f44a082cf05a624fc02b893a826f131c2448023093e16d42b1823f061e22044388471174204dc25e83db046504de43d888107be0e0c09b430f898e1224011849f0b6a158c11f830f06da) (ReplayFast.packedGroup 6 0x46008800080d708d4035419d84ce008a048c30d012105d61f4847e826f04dc011416782ca07d40ec41478972106a08fc19d02ce124206ec179042d03160f080330a3901ae13a806a81330d2c011406b972201ac48984b3172203740358099018a10b4498814711c60e4c1a78a0d164e180408f8174828f12cc5c880dd013203142168931095e11cc4258c79098a175c2698b7f07ed031600180c502f2037411385370b1a12cc208817913062e4449640c59722247a04cc4b304f60312035c385172222e41c38b91096601ac35e8887054209dc13e80c502920ee41078c390132083418080e480d70e1c06e84b317221cac3e682a1028e149c443806b135a00c444388e30632104449682df06fe247c60d842d00b10aa647288bb10b60c641a589e8854312bc2398b9109660ef406282d104f62e5c08342918e5a035c45d41cf86aa1c8206ec0d301ba09d45c885cd172209d445c827517220e141c081cf0522221c47f831d170e24b2148c2751722238a13dcc3904f909e60c8800284eb2e440018191157e07de0ff81f504f50376257847717d209f407e827503ee04fc0a2800701ba323c0f5427584f209da074c0e90045085e0bb87ac834b06944ae819f12b5041e1fb842e8193132c12b8caf033e0322068c2a1122103062e08224814b125c15b408d81ae01ee0bc82290866041c29c40678b42000e001838900ce044c3be406780ce000c3b1836305520e043bb8769063a01ec3b2877880cf1ba4195876f00061d2c1c087690ec60e34270877e80070cac3ad808d0efa03445bb89950b6a05bc3a880030ee609d41488066811b0cac3ad876f06b61dfc25a808d091e142c10b842d0ec61ddc3b9831906920e4c1e085a90ada2e72046c35b011a1ddc215849706d612aa046c74b06561dfc1ad875b0ede122c0468773085a1d8c18c839304ae132c052816f018102363ad877f07ae1d2c3a8827501190d6e3ad876300460cac3b7877f017e1d42195c77f06561d2c1bf87690ec6095c03d8682865304cc19441db874e076a05fc28d017d010e24589be804b00940214359859a11a2195c32b070a1d6a195c76306c21df41ad8319070e1ba406b87ed046a0da415485390a7631ec3bb856708d60cac3b9834b06b10d863b1807b06b61e9a1afc28d00450d6e25a877e86b310b4011408d87f6095c24784b5011a2e2c2c3854505a614fc1174357922a095c41041f983f21dfa1aac0d7115d0d4e28d802285cb109c1724351851a212a097c12f0eea05dc3e5434d83aa064c0a58138868b064455f4279815203f20d2c95914a206945294109821209e442a42e9943a2d945208b4716e22a1c4f08b6f027a0eac1748074856b0ad40114341860a008a19fc2e700e90ca605584ec863711b411242bd857a008a18bc0cd01d90c3e1b78ca285e3048c5e5875e85df0964399842d16d90bb60c3821515350b9624b84aa84b714ec4a341078ace041a10bc2350941054e1f7829e829f054c10b40f786de0e72048c35d004703dc430809102de0e8407b802310c103de41f80f710ae11243a785a7128d03de12d80f7022a081417287fd10b2053c425886307260e5c429837f10a1053e4318257029d0b9612d827c829f0b9406440f784b60bbc08a82f1029e1d3c07b815104b617141768ac285e3096c0c6885901ee054457a81f509821d3a177c863091e1ff412b85d50b5e05bc0c680f685db064442c40c9891e08bc06485a285cb06443a7425b8606216443182350e9e1ff42bc825709aa177407b8c8a836706440c1cad3041206ca0c0c4351855055e12d882a8277060c0c0801e8143055c050819f02750b4e1fe81a70eed04e639b813902ee1e22167c1df03c207cc14442cb90561ca40a5890e834306840cf898718722bba161c4170782100a0a9c5eb02a506c62fe8606835f06bc5538af9035626420d7c1b112fe06bc54b42bf8ec60ace1ec8814836306b40d88968854b30bc05d8c36812f025c608427383221bba0edc16503ea076a00dc007003509c613884150846247a138c4150eed09a60418c00808b01144c3426585f22c7a12dc77304121f2208ec11d149a04744dd89ee84b30f3c0c083f682d7058c0b541cb83962b8212ac393091a31e426b41d782fa05e439e40bf860a02fa0b5c16b016506fe1398aae802306fc00841c5806a0a92089c023022504862908276822702440b783a0801b0e5c006410f82420d02084c38b0751032e0c88912801b0c7400640918046032c04880d9068a1dfa06cc4491121032e048800312550246001831109cd01b60ff801480cf158c167405183ae0acc4b5402b818e182a007c29b0526043a001c00300ce12240118af700f62fb2001c00f0712000a007c06715ee003c0018023070e0b2c214802b0ba61202015c357122e23dc2428912801f000c007805100ce0e1c134811b15ee008c244849d0b6a07140488023091212742da8563005601b2048c28507ee0efc1e585a90046122424e85bb0b2e024418d88c5019621aa048c90b1206096447f406d84ca21e2015c023091212742da856300da02442de85850b76165c2ac80cb065e042406c88f71206096447f842910a210dc552802b072a0bc2065c023091212742dd8597117a22bc454825907ea22e421482ee8123174c084825a80db242c08488c480cf0e0c00140518046)) (q (ReplayFast.packedGroup 6 0x5bc3f1820d01de02146528435061e0b7c029803d06ae0a1c1548b5d13be0bac53f8135067d014e07b8109050e15741b740418226129c0ba403782260e1419e838900d600dc227803b0572089c61e81e08077044c087830c806f044c13d84b9070a0cf41c4803702de00ec020810f06220d3a020c113095e11dc13d80f702de01ac02e87e30602020421a80df036a084c1228185007f044c03581f10612072c58e403b80760cf201ec4b90452253429885730aba051c1e28916807703cc02e4037871200dc106805c806f044c1c48031016601ac0f081f305120172018c11300d600ec14c833d006200f401b81e103be07cc617805c80770e1401d833d006200fa01dc385061a044c020803b03c200d419d829d04f60e241c2800700d62fcc04b8213073e014c39a84b902f60974371847b0e3d05ee1c78b57039606fc37081790e2500fe01f809082930524164411386b605ec1b08263175a0d741b9811308b60db20c9c0d7065905861af873e82270b740bd835b04f6044c5d94139891e121a082c019043a05840af8105042504be09c8193025e0d341bd411d8576261a029c053128a0aec08e4375900e1114419436f89722e221a7c0d312990b761918361096e0d6c1b682dd0b9615ec1ae868706e50cb618c832c8557002400c80e6852f0a5c186428785e2000a02ac2ab00a9008e143802285630ac401142f1883a008a170c42300450abe157802285770aec01141cb869e008a08cc36f05c104361b7811880d3043403441c9873601a2088c11100d1071e1bf8068813f027c178405b808e016a012c0a7004903460e480d11396071c4e640d181a2072a150c14b05410b5653584a914f5021e16a808700450b6616c813683932a4c4e481c91531031610680c48227044c275417b822605ea1b9c11311d90db6089888e86c3044c499435d822624e21adc1130e890c8e1c180688187030c48f41cd815607a40e640bf87a62e3c05f43058f9a0824417428d88421c3213dc38100d1092e125842484e7008c146889084ab09cc10486fa8373098416f8309034606e41c68b5c830b068c0c2422d84f607e20e6c2f904e106a605581cc81ab2c840d4898680d3035412a822d000621e41ad8023051a0c8c12a823506ba0a7c034887906b6008c1868b15060a23da1aec255022a07dc55f819111fd035606a881c86b7035412a80ff10390356485806901a90d46064800280d30e1c03442a384ae14d2092c2a3000501a648584b5024a1c7403488a9070a0d42092c1131212102c1a88369024a0e1417288a912161c7400188ff01ae0d560c8831a824b049440e43519216049440e80d5800603540644125824a09560898908824b01ac1b48125045a233c025871c845b05f4454412582fa03fc0118719115e0494463420f8a9615fc1078255009208b21a5c0ab026a0732197c55f041d028e3af84e301450ab6156802284eb22d406b87288187248c228892a80e3161c25f85d700e101be0bc848b0656064412b832f00fe175413a848708aa114c061806e865f095c24583c1191611942ec83dd0b2a0ffa195c04d097a17a218ec3ef00cd0aa61548b5286030f4c5c781dc80570fac01542df829e238c11bc23716650ade1c980c885532d541fe8acc847704f411d40718bbe116417c82570aa614ec26a826d04de088c5d280ab026a01c2150cad318fe2fda148c291055108de11b8b3084f70e5c15f4275819201fc1a1804c80b7016c281402580b60092138c05b0b9d099e02d8a8c80e3016c038406f80b601ba12ac05b09e908ee02d84f0841f016c27b41eb80b613ba0e8c05b0aa9073602d852c830b151c3f74167874e059a0bec36300d5049e225817d078504963f680d70bc5030606b80c081ff0dac03540d18392073454940bf844e183a030c4ad190a11cc590827d0422018428587e307e609c4011406184ee093413e820f042232140fa8b21095a11dc63d8bbd0006061403081d101a603e409f814503d5018655f81a902a226341fe823b01a2238c638893080bf0614001405d86ba0b5c011405b8226099c12a805d00c2016c02f869d0c1a02fc33e8c430afa144409340bf817e017c1c286ae80bf02fc35182670d2a017c2ce857b00ba018462183850ce9017e07f86c50da2018402f84410d76125c2138116817f09ec05f826700ba018402d82750d3a190c0a58125063a1a3a13ac05d00c209d4623850d175a0de434a826784ce1b5a13dc2550c09099e13a86c504ce0dfc351426784aa12d41338605188e144425f4275817e18e212ac0bf070e0e0c02e80610d4618e436b869506f20e3c2bd85db08b102fe05f86d102e70da403540bf8d460954368817300d60d8c336836b0c921a0434e80bf0cb505ce035836306d60d1c02e806102e619a413a852482e708d4035836300ba05cc33e8c79092905ce1c6831d00d60dac1b1827b0aee15bc2b2834700ba0184292828502e62efc35d41738776008c50d81730cbd09ee02e806118862dcc334425580ba016c368806b04aa0dac1b186850c9a22bc1c185ff0cba049c5d7817284ab01ac12a838304f618342f7836b0bee02fc2f6427b87060e042f94255870209ec33e8657046a19a412a84450ce109ee035834700ba016c06b81270a1e15941978c7506d609d61a8865884cf1114331422797fe078210bc1d70f91) (ReplayFast.packedGroup 6 0xe1c1d1803e80fb00c401e80b916da021a028c18101ae060a01fcbc5007e053a01ec03100fa01442178019002e00241e88b6d07ee024400e8009002e00f410f815f0032020428f409196da024203ec13700bb00c45b6403d807a01741b2813680bb01f401ec03100ba02040418163017609245b6803d036205640db824b06be2bec104825080bb2db402e407d885e014612f814500a200c403e405180ba02ec05a822700ba02d405d816904be051404181dd007a06fc0d881b701a2061c02840d182ca2f0406841bf88fa005c00c800903de020c10d81bf02ca08420b4c017003200240f78185010a020c0b4845f037d097e0c28017003200240f780850106117c20341f78b3224720bdc1b11619053e0bd81a3029e236201cc159051e07da000c00100710976000837482270b54089425580020952129c0010609092e000824a84a30004279424f80020afa052c0a5022507e600081f8822f045c089424985de044a0abc00102ad091e00082ca847f0004176423580020a9204bc001012d08b600082b2836300040d8422980022fca110c0010629045608a8112843b0004284421980020ae210ac001047d068e00081a284230004128420385ea044a0fec0010b2107ee181811283ef000410141b7800206da0f9c001051105660008158831700040c5418d831a044a0efc00106110776000843483a700041e441bf881e044a0c7c001031d06e66358112836b12c408941ab86d6044a0cec369022506562598112831312940894185892e044a0c1c0010ded0606000880e82ff0004403417d80021bea0bdc00104c105ce000882a82d7000410c41638002097a0aec0011065051e000882e828b109c089413b8856044a097c001042904ae2168112825312a40894121895a044a088c4af0225043e000878c821300044124105800220e2080c001030100d60898b8d010600d40bf819b084e01f207fc5a5022503ee039870c80e312d4131853d04ae13a403840e380e61c1a070c0011029031e08984a507d2031a06dc001068e24742cc88c511de20e406d82730e6a2e842b1858107620e3419140bf85e224c2046c363022501ce44e806b118a00044078505115d01ae462889d0006000440780c900c30e5c0e34001822608d40018113011a000405f817300c201ac1a3834511c601cc4d388ae811b01840fb40738002023429c856718ea01ca046c22500030234030800103ee037e1a2872a811b035c039c061017e07dc1a288b880c3044c00080bf094204546428411000601840b988af0e4a243c147808c80c3044c0308c85082204542508073000626e446f807b851e01ea039c113017e000c08a88c5116a018e25a807280c3044c6428411022a128405f80010006018c25a8061116a01ce0bc828b17110186089806100d60d1c06b83190e520a3c291872e80c7000405f88c501ae1cd2030c0bf0e2e035c44e405f851e2762000c0df00be0c34000405f82e6044a000c11300be037c05f8063053e0fbc030800080c709f402f80df171e0d4a02fc063000209f413b805f03a604a409580f9028a15ac124812080bf00040ef8113017e01ac13b806301c2037c1c3830d02ca07f402f84a505020d4a031c11304fa000410880df04ee01ac07a805901c601cc1208a568003044c0b9800100c50386003827701c202a407c40f782f2030a071c3d30b8d037e07f811281ab066c55f40bf82fa044a059c0b3057a0abc4c940b3933a0ac45a240ad8222091203bc113092e109c1b84057833606640498c1680a7044c0ca811500f901061c988e2807b2ca44c782b5165900ee4c28a9d03562bb201bc0d5157d00c60898037096609ec1c280f70956125c2398475071201ac018803d021e0fc401d8c6b033a1a9c4d987e301c602b40778ca5020a06e201ec4b9025e07045c44039842a2a6c1168ab2806f044c01e810f006e01ac1c481c104f612e41c28038806f044c01e810f04f612e41c4838500d600dc018832106620ccc020820d059e05bc1888b88808303ec076846305ad00de089803d095e11d401b833b059a040201ec113007a0e241c2806b061a015c01883310082014a02bc0411725014e02e820d017e0b3a020c113007a01ac02b8389008200dc018833b07de0d64080404188f20c8418f833102760fda01ec113082209ec1c2806b007a03dc0298825022601ac40a827b070a0e340e5811300d60c340208b6680a7044c13d838501ee0e240358077061a0854029834101662d9c58481cb057d02ce1c785e080ef0e140898003121e1f0c17280cb0305014e001870105421e6a020c341100d00f6089827b07120e14035803d0896093c123825308921e54375838f039613f201ec11304f60e141eb838900d612e401cc12f171100c6018803704f60e1401e8041022601ac1db818902c60d940ae815f020a125c25380f7007207745f9818b01da06e201cc039041a0b6a020c113006200dc19d803d008201dc61f820d0a9a020402980fa80ef044c0188037070a0cec01e804100d60b3c0f080fb05722fcc029c0ed03f6029416d84a707aa11fa020c11300d611dc0b584ab03120d6407d80cd01da02045f9807703c100f60898031006e01ac02b833b052a00f423b821f02d612ac11083ef019a0d6407d403d822600dc1728167021e0e1414b806b04f60104635819d01ee))) (q (q (ReplayFast.packedGroup 6 0x6ac011800700ee00642048c0705fe03b458d801b016500660088007033a06ac011801901da05b401480110356001c00c80ed004608a4046802702a6019a00cc023005600440468027035601dc0ce8007027e0064066801b076e00a41348221038616840bd402b804e00440d58077033a023401180070152006c0158269005100ae0c78006805300440d58352804f00440ce808d0356008c0038027030a00a4202802b019e024c0b6805306a500ae5f8847f01260c5a014c027030a0482013c057000d008e00380f1002100861a0817e802f00440ce80070452088407680cf019a03a41a9818902e9002e0b9872911be14144954007802206ac00b80070042000c08a8011011a22bc1a3890f0016236200bc003004e001c010830d0022023458d834100220d1c439886b00160454441400b851e040c4a34007802206ac0038021061a2c6c0058abf03fe07d41d3811f000600ec00b81a2800f00440108023035603d400380830172066c58d8abf0017002c0018191110d002e1a080cb0005001e1e9812d011201640058007012a05b40a0810b00d20b8c0728032800f016400387e307a604b4014802b025900ce1258b0c80570c8c0f0804f021900a604b812f06ce295a011c011011a008c08a80fb00220084001802b157e032c01480f501be035c4fa814b13720382014c02b0042008c001802701f2004401b8033018e0d4c110802880670cd40cb85a104420d4a015c02703320aac0194029802202742d081890055008e0108023004e00d40018029030201cc07187090e1e17a425a806e805300441a3803f1372017c014403f91c600fc178807b11c100fe070835511c500d601380230042034c0198003157e064447181cf05220e4c06480508067066c0cc808300121372013c1ab0021008e0c2802100220d1c09084110276008c001802701c600a44dc88de8053269c469402780f603ea011c003030a048409d827500220d1c07d828f01ae0a3412d856880430674008c02300220654095818700062a7c00fc177042d004602e8011004604bc00f824f15dd007e58f8061004d00461dc803f0006008402e8b1b0042008c01480350fc626cc5da86a70066004400f4035963a2c6c0108a9f055a2c440ca8021163600a40d08385006a2afa010c023004e04bc01081950256061c001805b00c201140eb8a9504a607042f4405b8046061c09780dd049e2a52010c023025e0082022c157195e05ca011c195004604ac01383110089008e01f802307a6016c02e8195038e07843f18b970102021416483bc80b72e3c0458111032a11cc083402380522c6c11a803f00522c6c011805b032a10bc1c3854d07de078203ac12b07a5011600184b508f601c40b9402380462c72013c045004e01e400181f5157e01560c88930808b2c740138045046a2c6a022c027055a00a40458b10804f009c01fc1850221009e4988195007e2bbc0138199074e080400181f903b601140958b23018615c42f440458012020c001842f00ba016412c8387060e04742a68b1a804f066c01f402180ba01e45778075163607b42338463163e1174591826503d2009c58c82fb07da274404d80b9008a261c5358021026a0152013c07908ce1174591802716420b4c06a402783da2c7c03c846708ba2c8c0f4802680f304ec0da402785ee0b441628045130e2c440538027026a29aa013c02700ab074426c805480eb2c7403a83af14d501d602e800315de02bc48e88d902121a7c103807505e60e64197830a80eb04241a8891c80bb2c7402d83d3061a2c6c02e8089010a29ac4e883af10fa0b9c13f8b1880bb2c741868b1b055a2c4202dcb1d023a0c3458d403f868a000a01ec91d064e231201cc257021100b610a81488053047458e4023930e0ad458840178682092a008c03d0172016c53c803d017200c401c801100b6285402e80290012020c0408c170032007400b821f00f208e404d81550046048c01f8b370bca28f40f28aeb02be2f545568a5d050600b201fc05d007a02e401880390022016c50a8123005200240408c170032007400b821f00f200fc51a8131017a1d7c04f84ff064e2f4202ec03d0172016c05889da80b7020460b805a80230064040801d0012005c10f807901ce0774008405b80b600f405c805d03ba024202dc03d00fa00c403a8a7b055a29dc01a805a80eb00640188009007a00e41268081003a005c10f80790022039c03e80b1016e01d405b80b113ba285c580812304d605f203ac2ad075e01d203cc07903a501d61268019001200fc457801101ce01d405a80a3006a284205ac8af00ea028c1158a02814704cc04f80d701d627345fa832880eb2db4519405b944208ac5314023807a02e450a8023169e00fe04c81cb115d008e0148123026600f405b80b902aa00fc5b68a3501d602f402d85010046145c1948afc807f04cc0518075147a28a4193826b030100e6040808302c601f4018803d0172007401f8145038a02440ac8039168602640ef409181762cb201fc03d001200fc077807d003200c407980810106058c05880b9010a007400b8461085e0f44048838716da01e40e383f702b60b8c0af81fd016a02ee59582ad165102d6118872e8123020c042808102c60e8c0a781f102b20c9c5a78b57075a044a01fc03d001200c405c80850102006407680fd01ce) (ReplayFast.packedGroup 6 0x5c084400f801e000c004801500620044000801b000a06440c083fb0032047c0a8801315b500660188191092606040be8251018100560048104801f002c0b98009801e000c00a80090e69003e018800d0006003c0048001003600141fd816703220e1c18681f7007a2b5200bc32715a90056001803100e6035c0c887ed063614c449a84df078a023c4e0400f801e002c495401381320382006c00d0006000420883fb00ad0036001801103221e5c0008411001a0ddc1e2815c801b00440c88797021d002e018800b03020034007c00900050036023800b80060f0420b817900520cac0c8817909260c9420685930585002600881910f2d0016095800180620004001800f00c600140008003001e12d40128109022e03840c28319009a051a002c00f0002000c25a802501c20c641a48a2702fd0006018800102de003c004811b000a05cc35888b50446175403f82a30996005c29c84d3009e0eac2b385b0800b07ec000816f001e12d411185310a7614f425f800504b900260048185022e07ec000816f001e05cc12382a2801300c4000816f044614c429e80fb000a05f406b800102de088c298853d000a003c25a825d12990016001800f00e215e42ae4001800a00040048003082e003c012814680130014000800305c2001e0d580a4800b00144bc8005030a045c001800f02e6180c06440058062000c002800f096a001c0c0814702ba123c27483c5004e14fa003c00f000600040388007087e06b42324007801e00442ae40058002001c004824d007e05cc002818d028d0016018815d030200140078011050e0f140d5820305360a4c070828502fe087c18c8013001a0112004c007001e12d400189470a7608cc0bf400784ae003a000c003000200fc000824d006e002c08b8477030a067400382450486047c0de83870012006400a82c102d5006610681f303c10026018819d02860e940e482fd042630840434007806e002c08b8185033a04bc0048387000d002601880150332002400e82a705b1001e01b800b022e11dc0c28023093200c40978117030a001c03580d7140e28040cf8a0a800f006401a8255151d000601b800b0006045c0c28001000e2a9c0bc802b158e067c57c818b003d00ae0a6801f81862cfa003c117030a040401583870189000608b8185025e00ac01781510066001c011819d038e007c10a802d0232000407b82e8803f007c553403380620a7c2fd82c7038e007461d8199005a08dc0194037801606740dc402b80da06ba005c00b023600dc01c8043001e000c06483930055010e001800f096a05cc01d847a8073000c00784b50072010c0c68733028e05440cc819100222b72021c21d0626043a01cc00b023600dc001800f01920e3c19140378006003c01c8109002e05e4487818d0b72032c0f1400b8062003c00588af0006042439280d706360124065818d121d002e0058003001e00dc02182b70e2d010e537800e801700c407d800f0a9e15442698595001606343f6872b00861cba005c003128e002a007c4df001e000c495817901b22e22007c03100a2003c08b81b908e605bc1c383f100d60a1411185390ace23bc0c98734801f2474082800f008e23bc0258734801f000c02981fb00aa011c05f8005123a1ccc0cc805111de24c41a48191001e06b4111853114ca14f413584e8801f1ccc0cc800312620644028833915721fec0808219001e03fa02ac03100a6247439981fb03320144462800311de0d2402a8ad880a7014c0014057820a24c40d987d680a72e1418987d680a300c40d5819d01b5013e05582570a7e175c3128ba50bbe116409881e705f208ec26282708093095c112831b0a62134c5be853d0a9e177c22c862504da09bc00882f903d204f40558267041e0cdc22b404780622312022c0ad02f900fe12882570ab500ee0bf844902e500de01880fb01c2012c0be403583aa08fa018c08d00610086010810880672be45538ac70142275a015c00311be00960bc846504ae00444a38179019214c415185d505f214f409a81e901562e9410781a70b06115a008c011004900a61f28222804f00ec2d4401180520644024803700220f042298455091612d412b802b0c4a00d4019854f0b520d0c0134029802212d40128ba5005214fc2a084d304460f742d6403b8632038201bc011096a293a008c011004b11440ae401184ae0494228845308aa0fec001819102ba095c0648579027214fc2a0813509a615242a8822304da05bc0b88025035a030c10582050192095c09c81350636004401b8239023e1b0c0ec81e103d6141c613803b0482069403a8a54807725cc03a8ac6806f1b0c3fc81bb047900ce137803304d900d60328033195d009e070825708a611542458027006a105c1fe822f0c2600aa01ac0e104f200a2019c131035100ae26a85410bba15445dc826f069609b2014c3c104ae122c11785430b2e100a013c3c112a2049c29883fd1099001e0778006804703cc003401b8252001a00cc1790e51005e15184cb00fe11942ea8135008e0732008c011002e1f0c06480610459005e0648393045900461048002800f008c00881ab004e006400d842f002e001c18e8028800f00440d580230032006c21780170312001c013819d02da033c07680cd08fe0fac033401b804e008c01b80028033009c008819d011a)) (q (ReplayFast.packedGroup 2 0x40a28003001201040644011801600040a2800f801224c2005c4df0006002c007892b062201c2007c003062211ea006c0311171002e004800b000204ec0a3400b806205cc0c0828f000200ec208800302f20f9a004c00b001205cc018800d001e00240c0800307f60004002801b02ce06441c38021061a) (q (ReplayFast.packedGroup 1 0x247a002c005000300240058001028a004400683870e56035c3f685390ace071c0b088868023002c000814500120044489800b0002051400481470016) (ReplayFast.packedGroup 0 0x4003800f0012051c0028003004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17249 : (runProg 6 (evenMask 217) (s17249,get4 s17249 0) p17249).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h27 h28 h30 h35 h56 h64 h76 h80 h84 h90 h91 h99 h102 h107 h110 h117 h120 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s17249 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5599 u102 102) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1174 71),Z7093,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2635,Z4100⟩,⟨⟨(R u71 Z320 71),(R (R Z5739 u102 102) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u65 Z1694 65),(R Z7481 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3018,(R Z4591 u107 107)⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5831 u127 127),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u71 Z2018 71),(R (R Z7714 u35 35) u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3425,(R (R (R Z5009 u56 56) u102 102) u120 120)⟩,⟨⟨Z897,(R (R Z6832 u35 35) u99 99),Z897,Z897⟩,(R u126 (R u110 Z2380 110) 126),Z3759,Z5222⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5633,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z7195 u35 35) u80 80) u99 99),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,Z2681,(R (R Z4186 u84 84) u127 127)⟩,⟨⟨(R u7 Z337 7),(R (R Z5760 u107 107) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1760 u102 102),(R Z7527 u28 28),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4662 u56 56) u120 120)⟩,⟨⟨Z657,(R Z5856 u127 127),Z657,Z657⟩,⟨(R u121 Z2119 121),(R (R (R Z7752 u28 28) u35 35) u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3505,Z5037⟩,⟨⟨Z973,Z6875,Z973,Z973⟩,(R (R Z2450 u107 107) u127 127),Z3824,Z5269⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5663 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1487,Z7292,Z1487,Z1487⟩,Z2745,(R Z4466 u127 127)⟩,⟨⟨(R u1 Z398 1),(R (R Z5785 u117 117) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1843 u35 35),(R Z7595 u28 28),(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R Z3232 u64 64),(R Z4706 u127 127)⟩,⟨⟨(R u71 Z745 71),(R Z6555 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2196,(R (R Z7798 u35 35) u99 99),Z2196,Z2196⟩,Z3575,(R Z5102 u84 84)⟩,⟨⟨(R Z1072 u117 117),(R Z6937 u80 80),(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u57 Z2509 57),Z3866,(R Z5294 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5705 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z7408 u80 80),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,(R (R Z2876 u120 120) u127 127),(R (R (R Z4542 u56 56) u102 102) u120 120)⟩,⟨⟨(R u76 Z477 76),(R (R Z5806 u107 107) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1921 u102 102) u117 117),(R (R Z7636 u35 35) u99 99),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,Z3357,(R (R Z4912 u84 84) u107 107)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z6786 u35 35) u80 80) u99 99),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u76 Z2283 76),(R (R Z7832 u35 35) u99 99),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3707,(R (R Z5158 u84 84) u107 107)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),Z7036,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R Z2581 u58 58),(R Z3903 u84 84),Z5516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5607 u102 102) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1193,(R (R Z7121 u35 35) u99 99),Z1193,Z1193⟩,(R Z2662 u99 99),Z4114⟩,⟨⟨(R u71 Z325 71),(R (R (R (R Z5747 u56 56) u102 102) u117 117) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1714,Z7490,Z1714,Z1714⟩,(R u57 (R u27 Z3022 27) 57),(R (R (R Z4610 u56 56) u107 107) u120 120)⟩,⟨⟨Z621,(R (R Z5835 u56 56) u120 120),Z621,Z621⟩,⟨(R Z2053 u56 56),Z7724,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3445,Z5016⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6844 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u126 (R u110 Z2393 110) 126),Z3776,Z5241⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5639 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z7243,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2695,Z4248⟩,⟨⟨(R u7 Z341 7),(R (R Z5765 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1764 u102 102),(R (R Z7547 u35 35) u99 99),(R Z1764 u102 102),(R Z1764 u102 102)⟩,Z3117,Z4666⟩,⟨⟨(R u110 Z687 110),(R (R Z5860 u56 56) u120 120),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7769 u35 35) u99 99),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3521,(R (R Z5044 u56 56) u120 120)⟩,⟨⟨Z980,Z6889,Z980,Z980⟩,Z2459,Z3835,(R Z5277 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5676 u107 107) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z7300 u35 35) u80 80) u99 99),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u62 Z2789 62),Z4483⟩,⟨⟨(R u65 Z422 65),(R Z5790 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1858,(R (R Z7605 u35 35) u99 99),Z1858,Z1858⟩,Z3318,(R Z4714 u117 117)⟩,⟨⟨(R u71 Z751 71),(R Z6716 u80 80),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2243,(R (R Z7819 u35 35) u99 99),Z2243,Z2243⟩,Z3591,(R (R Z5123 u84 84) u117 117)⟩,⟨⟨Z1079,(R (R Z6952 u35 35) u99 99),Z1079,Z1079⟩,(R u57 Z2525 57),Z3875,(R (R Z5300 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5713 u102 102) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1606,(R (R (R Z7437 u35 35) u80 80) u99 99),Z1606,Z1606⟩,(R u57 Z2940 57),(R Z4555 u107 107)⟩,⟨⟨(R u27 Z512 27),(R (R Z5812 u107 107) u117 117),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1931,(R (R Z7671 u35 35) u99 99),Z1931,Z1931⟩,Z3376,(R (R (R Z4918 u56 56) u84 84) u120 120)⟩,⟨⟨(R u65 Z853 65),Z6797,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u76 Z2287 76),Z7844,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3715,(R (R (R Z5169 u56 56) u84 84) u120 120)⟩,⟨⟨(R u7 Z1139 7),Z7056,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2589,Z3967,(R (R Z5548 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5616 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1222,(R (R Z7145 u35 35) u99 99),Z1222,Z1222⟩,Z2666,(R (R Z4146 u84 84) u102 102)⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z5751 u56 56) u102 102) u120 120) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1729,Z7500,Z1729,Z1729⟩,(R u57 Z3032 57),(R Z4635 u117 117)⟩,⟨⟨Z635,(R Z5843 u117 117),Z635,Z635⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R (R Z7741 u28 28) u35 35) u99 99),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,Z3458,(R Z5022 u107 107)⟩,⟨⟨(R u27 Z926 27),Z6854,(R u27 Z926 27),(R u27 Z926 27)⟩,Z2406,Z3784,(R Z5254 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5646 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),Z7262,(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩,(R (R Z2717 u84 84) u120 120),(R (R Z4412 u56 56) u120 120)⟩,⟨⟨(R u71 Z361 71),Z5772,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1831,Z7561,Z1831,Z1831⟩,(R Z3121 u122 122),(R (R Z4681 u56 56) u120 120)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u110 Z2167 110),(R (R Z7780 u35 35) u99 99),(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3563,(R (R Z5053 u117 117) u127 127)⟩,⟨⟨Z989,Z6901,Z989,Z989⟩,(R (R Z2475 u46 46) u64 64),Z3854,(R (R (R Z5282 u56 56) u107 107) u120 120)⟩⟩,⟨⟨⟨Z157,(R (R Z5684 u56 56) u120 120),Z157,Z157⟩,⟨Z1557,Z7307,Z1557,Z1557⟩,Z2836,(R (R Z4502 u56 56) u120 120)⟩,⟨⟨Z436,(R (R Z5795 u107 107) u127 127),Z436,Z436⟩,⟨Z1863,(R (R Z7615 u35 35) u99 99),Z1863,Z1863⟩,Z3326,(R (R Z4723 u56 56) u120 120)⟩,⟨⟨(R Z780 u12 12),(R (R Z6741 u35 35) u99 99),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z2248,(R (R Z7824 u35 35) u99 99),Z2248,Z2248⟩,Z3616,(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120)⟩,⟨⟨Z1103,(R (R (R Z6994 u28 28) u35 35) u99 99),Z1103,Z1103⟩,(R u121 Z2547 121),Z3879,(R Z5308 u117 117)⟩⟩,⟨⟨⟨Z270,(R (R (R Z5721 u102 102) u107 107) u117 117),Z270,Z270⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7456 u80 80),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R u57 (R Z2948 u25 25) 57) u58 58),(R Z4575 u117 117)⟩,⟨⟨(R u76 Z581 76),(R (R Z5816 u107 107) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1950 u46 46),(R Z7693 u28 28),(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3385,(R Z4933 u117 117)⟩,⟨⟨(R u26 Z866 26),(R Z6808 u28 28),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z2310,Z7852,Z2310,Z2310⟩,Z3722,(R (R Z5179 u84 84) u117 117)⟩,⟨⟨(R u7 Z1149 7),Z7064,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2607 u118 118) u122 122),Z4082,(R Z5571 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5627,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z7155 u35 35) u99 99),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2674,(R Z4172 u84 84)⟩,⟨⟨(R u71 Z333 71),(R Z5755 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1753,(R (R Z7515 u35 35) u99 99),Z1753,Z1753⟩,(R (R (R Z3069 u91 91) u107 107) u127 127),Z4642⟩,⟨⟨Z651,(R Z5848 u117 117),Z651,Z651⟩,⟨(R u57 Z2086 57),(R (R (R Z7748 u28 28) u35 35) u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3472,Z5029⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z6865 u35 35) u99 99),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,Z2420,Z3801,(R (R Z5264 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1447,(R (R Z7275 u35 35) u99 99),Z1447,Z1447⟩,Z2735,(R (R Z4459 u56 56) u120 120)⟩,⟨⟨(R u71 Z367 71),(R (R Z5780 u56 56) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1835,Z7584,Z1835,Z1835⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4698 u56 56) u120 120)⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2177,Z7788,Z2177,Z2177⟩,Z3569,(R Z5066 u84 84)⟩,⟨⟨Z1044,(R (R Z6925 u35 35) u99 99),Z1044,Z1044⟩,(R u110 Z2482 110),Z3861,(R Z5288 u117 117)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5699 u56 56) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1562,Z7383,Z1562,Z1562⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z4519 u102 102) u107 107)⟩,⟨⟨(R u26 Z460 26),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R Z1868 u99 99),Z7628,(R Z1868 u99 99),(R Z1868 u99 99)⟩,Z3351,(R (R (R Z4728 u56 56) u120 120) u127 127)⟩,⟨⟨(R u1 Z817 1),Z6765,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2256,(R (R Z7828 u35 35) u99 99),Z2256,Z2256⟩,Z3672,(R (R Z5153 u84 84) u117 117)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),(R (R Z7009 u35 35) u99 99),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2563,Z3883,(R Z5510 u102 102)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R (R Z5729 u56 56) u102 102) u120 120),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z7469 u35 35) u80 80) u99 99),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R u121 Z2961 121),Z4582⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5824 u117 117),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u7 Z1997 7),Z7703,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3413,(R Z4987 u117 117)⟩,⟨⟨(R u26 Z879 26),Z6816,(R u26 Z879 26),(R u26 Z879 26)⟩,(R Z2319 u46 46),Z3738,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120)⟩,⟨⟨(R u71 Z1165 71),(R (R (R Z7075 u35 35) u80 80) u99 99),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2612 u118 118) u122 122),(R Z4088 u107 107),(R (R (R Z5581 u56 56) u117 117) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5603 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1175 71),(R (R Z7100 u35 35) u99 99),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2637 u35 35),Z4104⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5740 u56 56) u102 102) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u65 Z1695 65),(R Z7484 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3019 57),(R Z4594 u107 107)⟩,⟨⟨Z599,(R (R (R Z5832 u56 56) u117 117) u120 120),Z599,Z599⟩,⟨Z2030,(R (R Z7715 u35 35) u99 99),Z2030,Z2030⟩,Z3427,(R Z5012 u107 107)⟩,⟨⟨Z909,Z6837,Z909,Z909⟩,(R u126 (R u110 Z2384 110) 126),Z3760,(R Z5231 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5634 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z7220 u35 35) u99 99),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,Z2682,(R (R Z4188 u84 84) u127 127)⟩,⟨⟨(R u7 Z338 7),Z5761,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1761 u102 102),(R Z7529 u28 28),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z4663 u56 56) u120 120)⟩,⟨⟨Z663,(R (R (R Z5857 u56 56) u117 117) u120 120),Z663,Z663⟩,⟨Z2136,(R (R (R Z7753 u28 28) u35 35) u99 99),Z2136,Z2136⟩,Z3512,(R Z5038 u117 117)⟩,⟨⟨Z974,Z6876,Z974,Z974⟩,(R (R Z2452 u107 107) u127 127),Z3825,(R Z5273 u117 117)⟩⟩,⟨⟨⟨Z88,Z5665,Z88,Z88⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7294 u80 80),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u62 Z2777 62),(R Z4467 u127 127)⟩,⟨⟨(R u1 Z402 1),(R (R Z5786 u56 56) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1844,(R Z7596 u28 28),Z1844,Z1844⟩,(R Z3233 u64 64),(R (R (R Z4709 u56 56) u117 117) u120 120)⟩,⟨⟨(R u71 Z746 71),Z6675,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2202,(R (R Z7799 u35 35) u99 99),Z2202,Z2202⟩,Z3577,(R (R Z5111 u84 84) u117 117)⟩,⟨⟨(R Z1075 u117 117),(R (R (R Z6939 u35 35) u80 80) u99 99),(R Z1075 u117 117),(R Z1075 u117 117)⟩,(R u57 Z2512 57),Z3868,(R (R Z5295 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R (R Z7416 u35 35) u80 80) u99 99),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,(R (R Z2877 u117 117) u127 127),(R (R (R Z4543 u56 56) u102 102) u120 120)⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1923 u117 117),Z7656,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3372,(R Z4914 u84 84)⟩,⟨⟨(R u65 Z847 65),Z6793,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u76 Z2284 76),Z7841,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3708,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120)⟩,⟨⟨Z1129,Z7037,Z1129,Z1129⟩,(R Z2582 u58 58),(R Z3931 u102 102),(R (R Z5518 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5609,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1199,Z7126,Z1199,Z1199⟩,(R Z2663 u99 99),(R Z4118 u127 127)⟩,⟨⟨(R u71 Z326 71),(R (R Z5748 u102 102) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1718,(R Z7491 u28 28),Z1718,Z1718⟩,(R u57 Z3029 57),(R Z4614 u107 107)⟩,⟨⟨Z628,(R (R (R Z5836 u56 56) u120 120) u127 127),Z628,Z628⟩,⟨(R Z2055 u56 56),Z7727,(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3446,(R Z5017 u117 117)⟩,⟨⟨(R Z915 u90 90),(R Z6846 u28 28),(R Z915 u90 90),(R Z915 u90 90)⟩,Z2401,Z3778,(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5640 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 Z1358 27),(R (R (R Z7250 u28 28) u35 35) u99 99),(R u27 Z1358 27),(R u27 Z1358 27)⟩,Z2700,(R Z4252 u127 127)⟩,⟨⟨(R u7 Z342 7),(R Z5767 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1818,(R (R Z7548 u35 35) u99 99),Z1818,Z1818⟩,(R (R Z3118 u122 122) u128 128),Z4667⟩,⟨⟨(R u110 Z696 110),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z7777 u35 35) u99 99),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3524,(R (R Z5048 u56 56) u120 120)⟩,⟨⟨Z982,Z6892,Z982,Z982⟩,Z2461,Z3837,(R Z5278 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1499 u125 125),(R Z7301 u80 80),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u62 Z2790 62),Z4486⟩,⟨⟨(R u65 Z424 65),(R Z5791 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1859,(R (R Z7612 u35 35) u99 99),Z1859,Z1859⟩,Z3319,(R Z4716 u117 117)⟩,⟨⟨Z774,(R (R Z6724 u35 35) u99 99),Z774,Z774⟩,⟨Z2244,(R (R Z7821 u35 35) u99 99),Z2244,Z2244⟩,Z3613,(R (R (R Z5124 u56 56) u84 84) u120 120)⟩,⟨⟨Z1082,(R (R Z6975 u35 35) u99 99),Z1082,Z1082⟩,(R u121 Z2535 121),Z3876,(R Z5302 u127 127)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5714 u56 56) u102 102) u120 120),Z267,Z267⟩,⟨Z1614,(R (R (R (R Z7446 u28 28) u35 35) u80 80) u99 99),Z1614,Z1614⟩,(R u57 Z2942 57),Z4558⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5813 u107 107) u117 117) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1936,Z7678,Z1936,Z1936⟩,Z3378,(R Z4926 u102 102)⟩,⟨⟨(R u65 Z854 65),(R (R Z6799 u35 35) u99 99),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u76 Z2288 76),Z7846,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3716,(R (R Z5171 u84 84) u127 127)⟩,⟨⟨(R u7 Z1141 7),Z7059,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2590,(R Z4052 u84 84),(R Z5550 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5617 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1229 u84 84),Z7149,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2668,(R (R Z4153 u84 84) u107 107)⟩,⟨⟨(R u71 Z330 71),(R (R Z5752 u102 102) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1741,(R (R Z7505 u35 35) u99 99),Z1741,Z1741⟩,(R u57 (R u27 Z3033 27) 57),(R (R Z4638 u56 56) u120 120)⟩,⟨⟨Z644,(R (R Z5844 u56 56) u120 120),Z644,Z644⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z7742 u28 28),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,Z3469,(R Z5023 u107 107)⟩,⟨⟨Z940,(R (R Z6856 u35 35) u99 99),Z940,Z940⟩,Z2407,Z3786,(R (R Z5255 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R Z7265 u35 35) u99 99),(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩,(R (R Z2718 u84 84) u120 120),Z4416⟩,⟨⟨(R u71 Z363 71),(R Z5775 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1832,Z7564,Z1832,Z1832⟩,(R (R Z3123 u122 122) u128 128),(R (R Z4682 u56 56) u120 120)⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u110 Z2169 110),(R (R Z7781 u35 35) u99 99),(R u110 Z2169 110),(R u110 Z2169 110)⟩,Z3564,(R (R Z5054 u56 56) u120 120)⟩,⟨⟨(R Z992 u28 28),Z6919,(R Z992 u28 28),(R Z992 u28 28)⟩,(R (R Z2477 u46 46) u64 64),Z3858,(R (R Z5284 u107 107) u127 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5690 u56 56) u120 120),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u27 Z1558 27),Z7309,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2842,Z4506⟩,⟨⟨Z440,(R Z5796 u107 107),Z440,Z440⟩,⟨Z1864,(R (R Z7616 u35 35) u99 99),Z1864,Z1864⟩,Z3333,(R (R Z4724 u56 56) u120 120)⟩,⟨⟨(R Z783 u12 12),Z6745,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z2250,(R (R Z7825 u35 35) u99 99),Z2250,Z2250⟩,Z3619,(R (R Z5146 u84 84) u102 102)⟩,⟨⟨Z1105,(R Z6995 u28 28),Z1105,Z1105⟩,(R u121 Z2548 121),Z3880,(R (R Z5309 u117 117) u127 127)⟩⟩,⟨⟨⟨Z290,(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),Z290,Z290⟩,⟨Z1637,(R Z7457 u80 80),Z1637,Z1637⟩,(R u121 Z2955 121),(R (R Z4578 u56 56) u120 120)⟩,⟨⟨(R u76 Z586 76),Z5818,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u7 Z1986 7),(R Z7695 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3386,Z4966⟩,⟨⟨(R u26 Z869 26),Z6809,(R u26 Z869 26),(R u26 Z869 26)⟩,Z2313,Z3733,(R (R (R Z5180 u56 56) u84 84) u120 120)⟩,⟨⟨(R u71 Z1158 71),(R Z7070 u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2608 u118 118) u122 122),Z4083,(R Z5573 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5628 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z7156 u35 35) u99 99),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2675,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩,⟨⟨Z334,(R (R Z5757 u107 107) u117 117),Z334,Z334⟩,⟨Z1754,Z7520,Z1754,Z1754⟩,Z3071,(R Z4646 u127 127)⟩,⟨⟨Z652,(R (R Z5850 u56 56) u120 120),Z652,Z652⟩,⟨(R u57 Z2089 57),(R (R (R Z7749 u28 28) u35 35) u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3495,(R Z5032 u117 117)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z6866 u35 35) u99 99),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,Z2429,Z3806,(R (R (R Z5265 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5654 u102 102) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1461,(R (R Z7276 u35 35) u99 99),Z1461,Z1461⟩,Z2740,(R (R Z4460 u56 56) u120 120)⟩,⟨⟨(R u71 Z370 71),(R Z5782 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1836,Z7586,Z1836,Z1836⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4699 u56 56) u120 120)⟩,⟨⟨(R u7 Z722 7),(R Z5991 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u110 Z2180 110),Z7791,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3570,(R (R Z5069 u84 84) u117 117)⟩,⟨⟨Z1046,Z6927,Z1046,Z1046⟩,Z2485,Z3862,(R (R Z5289 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5701 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1563,Z7384,Z1563,Z1563⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4523 u102 102)⟩,⟨⟨(R Z462 u12 12),(R Z5800 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1869 u99 99),Z7629,(R Z1869 u99 99),(R Z1869 u99 99)⟩,Z3352,(R Z4730 u127 127)⟩,⟨⟨(R u1 Z823 1),Z6766,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2259,(R (R Z7829 u35 35) u99 99),Z2259,Z2259⟩,Z3677,(R (R (R Z5154 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z1125 u118 118),(R (R Z7017 u35 35) u99 99),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2566,Z3885,Z5511⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5734 u102 102) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R (R Z7470 u35 35) u80 80) u99 99),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u121 Z2962 121),(R Z4586 u127 127)⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5825 u56 56) u120 120),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u71 Z2007 71),(R (R Z7705 u35 35) u99 99),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3415,(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R u26 Z881 26),(R (R Z6822 u35 35) u99 99),(R u26 Z881 26),(R u26 Z881 26)⟩,(R Z2320 u46 46),Z3739,(R (R (R Z5189 u84 84) u117 117) u127 127)⟩,⟨⟨(R u71 Z1167 71),(R Z7077 u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2613,Z4092,(R (R (R Z5585 u56 56) u120 120) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5604 u102 102) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1182,Z7104,Z1182,Z1182⟩,Z2643,(R (R Z4111 u56 56) u120 120)⟩,⟨⟨(R u71 Z322 71),(R (R Z5742 u102 102) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1712,(R Z7486 u80 80),Z1712,Z1712⟩,(R u57 Z3020 57),(R Z4595 u107 107)⟩,⟨⟨Z609,(R Z5833 u117 117),Z609,Z609⟩,⟨Z2041,(R (R Z7716 u35 35) u99 99),Z2041,Z2041⟩,Z3441,Z5014⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6839 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u126 (R u110 Z2386 110) 126),Z3762,(R Z5234 u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5635 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z7223,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,Z2686,(R (R Z4241 u56 56) u120 120)⟩,⟨⟨(R u7 Z339 7),Z5763,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1762,(R (R Z7532 u35 35) u99 99),Z1762,Z1762⟩,Z3105,(R (R Z4664 u56 56) u120 120)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5858 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z2145,(R Z7754 u28 28),Z2145,Z2145⟩,Z3517,(R (R Z5039 u56 56) u120 120)⟩,⟨⟨Z976,Z6878,Z976,Z976⟩,(R (R Z2453 u107 107) u127 127),Z3830,(R (R Z5274 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5669 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7295 u80 80),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u62 Z2780 62),(R Z4478 u107 107)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1856,(R (R Z7598 u35 35) u99 99),Z1856,Z1856⟩,(R Z3234 u64 64),(R (R (R Z4711 u56 56) u117 117) u120 120)⟩,⟨⟨(R u71 Z748 71),Z6713,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z2210 u35 35),(R (R Z7801 u35 35) u99 99),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3579,(R (R Z5114 u84 84) u127 127)⟩,⟨⟨Z1076,(R Z6941 u80 80),Z1076,Z1076⟩,(R u57 Z2518 57),Z3873,Z5296⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5708 u102 102) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z7419 u80 80),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R u57 Z2938 57),(R (R (R Z4544 u56 56) u102 102) u120 120)⟩,⟨⟨(R u76 Z481 76),(R (R Z5810 u107 107) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1925,(R (R Z7668 u35 35) u99 99),Z1925,Z1925⟩,Z3373,(R Z4915 u84 84)⟩,⟨⟨(R u65 Z849 65),Z6795,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2285,Z7842,Z2285,Z2285⟩,Z3710,(R (R (R Z5164 u84 84) u107 107) u127 127)⟩,⟨⟨(R u7 Z1132 7),(R (R Z7046 u35 35) u99 99),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2584 u58 58),(R Z3939 u107 107),(R (R (R Z5539 u56 56) u102 102) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5613 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1205 u56 56),(R Z7133 u28 28),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R Z2664 u99 99),(R Z4119 u127 127)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5749 u102 102) u117 117) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1723,(R (R Z7494 u35 35) u99 99),Z1723,Z1723⟩,(R u57 Z3030 57),(R (R Z4618 u107 107) u127 127)⟩,⟨⟨Z629,(R Z5839 u117 117),Z629,Z629⟩,⟨(R (R Z2077 u102 102) u120 120),(R (R (R Z7734 u28 28) u35 35) u99 99),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,Z3451,(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6847 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2402,Z3780,(R (R Z5244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5642 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R Z7258 u35 35) u99 99),(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R u27 (R Z1362 u25 25) 27) u28 28)⟩,Z2706,Z4382⟩,⟨⟨(R u7 Z343 7),(R Z5770 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1829,Z7557,Z1829,Z1829⟩,(R (R Z3119 u122 122) u128 128),(R Z4670 u127 127)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z5863 u56 56) u117 117) u120 120),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z7778 u35 35) u99 99),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3545,(R Z5050 u127 127)⟩,⟨⟨Z983,(R (R Z6894 u35 35) u99 99),Z983,Z983⟩,Z2463,Z3840,(R Z5279 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5678 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1553,(R Z7302 u80 80),Z1553,Z1553⟩,(R u62 Z2792 62),Z4487⟩,⟨⟨(R u65 Z427 65),(R (R Z5792 u107 107) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1860,(R (R Z7613 u35 35) u99 99),Z1860,Z1860⟩,Z3321,(R (R Z4720 u117 117) u127 127)⟩,⟨⟨Z778,Z6732,Z778,Z778⟩,⟨Z2245,(R (R Z7822 u35 35) u99 99),Z2245,Z2245⟩,Z3614,(R (R Z5126 u84 84) u127 127)⟩,⟨⟨Z1088,(R (R Z6985 u35 35) u99 99),Z1088,Z1088⟩,(R u121 Z2541 121),Z3877,(R (R Z5304 u56 56) u120 120)⟩⟩,⟨⟨⟨Z268,(R Z5715 u102 102),Z268,Z268⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7449 u28 28) u80 80),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 Z2943 57),Z4559⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R (R Z5814 u56 56) u107 107) u120 120),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1937,(R Z7688 u28 28),Z1937,Z1937⟩,Z3382,Z4931⟩,⟨⟨(R u65 Z856 65),Z6804,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2289 u107 107),Z7849,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3718,(R Z5172 u84 84)⟩,⟨⟨(R u7 Z1143 7),(R (R Z7061 u35 35) u99 99),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2596,Z4075,(R (R (R Z5556 u56 56) u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z7153 u35 35) u99 99),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2669,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u71 Z331 71),(R Z5753 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1746,(R Z7512 u28 28),Z1746,Z1746⟩,(R u57 (R u27 Z3034 27) 57),(R (R Z4639 u56 56) u120 120)⟩,⟨⟨Z646,(R Z5846 u127 127),Z646,Z646⟩,⟨(R Z2081 u120 120),(R Z7743 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3470,(R (R Z5025 u107 107) u117 117)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z6863 u35 35) u99 99),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,Z2411,Z3787,(R (R Z5259 u102 102) u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5649 u117 117) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u76 Z1439 76),(R (R Z7273 u35 35) u99 99),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2725,(R Z4434 u107 107)⟩,⟨⟨(R u71 Z364 71),(R (R Z5776 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1833,(R Z7578 u28 28),Z1833,Z1833⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4683 u56 56) u120 120)⟩,⟨⟨(R u7 Z714 7),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u110 Z2173 110),Z7783,(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3566,(R (R (R Z5055 u56 56) u120 120) u127 127)⟩,⟨⟨Z1023,Z6920,Z1023,Z1023⟩,(R (R Z2480 u46 46) u64 64),Z3859,Z5285⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5691,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u27 Z1559 27),Z7330,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2843,(R Z4510 u127 127)⟩,⟨⟨(R u26 Z446 26),(R Z5797 u107 107),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R Z1865 u99 99),Z7623,(R Z1865 u99 99),(R Z1865 u99 99)⟩,Z3339,(R (R (R Z4726 u56 56) u120 120) u127 127)⟩,⟨⟨Z811,(R (R Z6757 u35 35) u99 99),Z811,Z811⟩,⟨Z2253,(R (R Z7826 u35 35) u99 99),Z2253,Z2253⟩,Z3620,(R (R Z5148 u84 84) u107 107)⟩,⟨⟨Z1108,(R Z6996 u28 28),Z1108,Z1108⟩,(R Z2556 u117 117),Z3881,(R (R Z5310 u56 56) u120 120)⟩⟩,⟨⟨⟨Z294,(R (R (R Z5724 u102 102) u107 107) u127 127),Z294,Z294⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z7458 u80 80),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u121 Z2956 121),(R (R Z4579 u56 56) u120 120)⟩,⟨⟨(R u76 Z587 76),(R Z5819 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u7 Z1987 7),(R Z7696 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3388,(R Z4978 u127 127)⟩,⟨⟨(R u26 Z873 26),(R (R Z6811 u35 35) u99 99),(R u26 Z873 26),(R u26 Z873 26)⟩,(R Z2316 u46 46),Z3735,(R (R Z5182 u84 84) u127 127)⟩,⟨⟨(R u71 Z1161 71),(R (R Z7072 u28 28) u80 80),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2610 u122 122),(R Z4086 u107 107),(R Z5576 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5629 u56 56) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1279 121),Z7172,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2676,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1758,(R Z7522 u28 28),Z1758,Z1758⟩,(R (R Z3092 u58 58) u64 64),(R Z4647 u127 127)⟩,⟨⟨Z653,(R (R (R Z5851 u56 56) u120 120) u127 127),Z653,Z653⟩,⟨(R u57 Z2095 57),(R (R (R Z7750 u28 28) u35 35) u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3498,(R (R Z5033 u56 56) u120 120)⟩,⟨⟨(R Z969 u91 91),(R (R Z6867 u35 35) u99 99),(R Z969 u91 91),(R Z969 u91 91)⟩,(R (R Z2448 u107 107) u127 127),Z3808,(R Z5266 u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5656 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1469 u25 25) u30 30),Z7283,(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,Z2741,Z4462⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1837,(R Z7588 u28 28),Z1837,Z1837⟩,(R u62 Z3181 62),(R (R Z4700 u56 56) u120 120)⟩,⟨⟨(R u7 Z723 7),(R Z6411 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z2186 u122 122),Z7793,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3572,(R (R (R Z5070 u56 56) u84 84) u120 120)⟩,⟨⟨Z1051,Z6928,Z1051,Z1051⟩,(R (R Z2505 u80 80) u128 128),Z3863,(R Z5291 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u27 Z1566 27),Z7388,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R Z2874 u117 117) u120 120),(R Z4527 u102 102)⟩,⟨⟨(R u76 Z467 76),(R (R Z5803 u107 107) u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1879,Z7632,Z1879,Z1879⟩,Z3353,(R Z4732 u127 127)⟩,⟨⟨(R u65 Z840 65),Z6768,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u76 Z2281 76),(R (R Z7830 u35 35) u99 99),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3689,(R (R Z5156 u84 84) u127 127)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R (R Z7018 u35 35) u99 99),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2573,Z3886,Z5514⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R (R Z5735 u56 56) u102 102) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z7471 u35 35) u80 80) u99 99),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,(R u121 Z2963 121),(R Z4587 u127 127)⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5827 u127 127),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u71 Z2012 71),Z7707,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3422,(R Z4990 u127 127)⟩,⟨⟨(R u26 Z882 26),(R Z6829 u28 28),(R u26 Z882 26),(R u26 Z882 26)⟩,(R Z2347 u125 125),Z3741,(R (R (R Z5190 u56 56) u84 84) u120 120)⟩,⟨⟨(R u71 Z1169 71),(R Z7078 u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2620,Z4094,(R (R Z5595 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5605 u56 56) u102 102) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1187,Z7105,Z1187,Z1187⟩,(R Z2660 u99 99),(R (R Z4112 u56 56) u120 120)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5744 u56 56) u102 102) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1713,(R Z7488 u80 80),Z1713,Z1713⟩,(R u57 Z3021 57),(R Z4602 u107 107)⟩,⟨⟨Z620,(R (R Z5834 u117 117) u127 127),Z620,Z620⟩,⟨Z2045,Z7723,Z2045,Z2045⟩,Z3443,Z5015⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z6841 u28 28) u35 35) u99 99),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u126 (R u110 Z2390 110) 126),Z3763,(R Z5236 u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5637 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R Z7241 u35 35) u99 99),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,Z2694,(R (R Z4244 u56 56) u120 120)⟩,⟨⟨(R u7 Z340 7),(R Z5764 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1763 u102 102),Z7537,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z3106,Z4665⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5859 u117 117) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z2151,(R Z7763 u28 28),Z2151,Z2151⟩,Z3519,(R Z5043 u117 117)⟩,⟨⟨Z977,Z6879,Z977,Z977⟩,Z2454,Z3833,(R Z5276 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5670,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7298 u80 80),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u62 Z2781 62),Z4482⟩,⟨⟨(R u65 Z421 65),(R Z5789 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1857,Z7603,Z1857,Z1857⟩,Z3317,(R (R (R Z4712 u56 56) u117 117) u120 120)⟩,⟨⟨(R u71 Z749 71),Z6715,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2242,Z7817,Z2242,Z2242⟩,Z3589,(R Z5121 u84 84)⟩,⟨⟨Z1077,(R Z6942 u80 80),Z1077,Z1077⟩,(R u57 Z2524 57),Z3874,(R Z5299 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5710 u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z7427 u35 35) u80 80) u99 99),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R u57 Z2939 57),(R Z4554 u107 107)⟩,⟨⟨(R Z491 u90 90),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1928,(R (R Z7669 u35 35) u99 99),Z1928,Z1928⟩,Z3375,(R (R Z4917 u84 84) u117 117)⟩,⟨⟨(R u65 Z851 65),(R Z6796 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u76 Z2286 76),Z7843,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3713,(R (R Z5168 u84 84) u117 117)⟩,⟨⟨(R u7 Z1135 7),Z7055,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2586 u58 58),Z3947,(R (R Z5541 u102 102) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5614 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1210,(R (R Z7138 u35 35) u99 99),Z1210,Z1210⟩,(R Z2665 u99 99),(R Z4140 u84 84)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5750 u56 56) u102 102) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1726,Z7499,Z1726,Z1726⟩,(R u57 (R u27 Z3031 27) 57),(R (R Z4619 u107 107) u127 127)⟩,⟨⟨Z631,(R (R Z5840 u56 56) u120 120),Z631,Z631⟩,⟨(R Z2078 u102 102),(R Z7737 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3454,(R Z5020 u127 127)⟩,⟨⟨(R u27 Z922 27),(R (R Z6849 u35 35) u99 99),(R u27 Z922 27),(R u27 Z922 27)⟩,Z2404,Z3782,(R Z5246 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5644 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),Z7261,(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩,(R (R Z2715 u84 84) u120 120),(R Z4386 u107 107)⟩,⟨⟨(R u7 Z344 7),(R (R Z5771 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1830,Z7558,Z1830,Z1830⟩,(R (R Z3120 u122 122) u128 128),(R Z4671 u127 127)⟩,⟨⟨(R u7 Z707 7),(R (R Z5866 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z7779 u35 35) u99 99),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3550,(R (R (R Z5051 u56 56) u117 117) u120 120)⟩,⟨⟨Z986,Z6897,Z986,Z986⟩,Z2472,Z3841,(R (R Z5281 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5683 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z1554 27),(R Z7303 u80 80),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2825,Z4494⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5793 u56 56) u107 107) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1861,(R (R Z7614 u35 35) u99 99),Z1861,Z1861⟩,Z3323,(R (R Z4722 u56 56) u120 120)⟩,⟨⟨(R Z779 u12 12),(R Z6733 u80 80),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z2247,(R (R Z7823 u35 35) u99 99),Z2247,Z2247⟩,Z3615,(R (R (R Z5135 u56 56) u84 84) u120 120)⟩,⟨⟨Z1089,(R Z6993 u28 28),Z1089,Z1089⟩,(R u121 Z2542 121),Z3878,(R (R (R Z5307 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨Z269,(R (R Z5718 u102 102) u107 107),Z269,Z269⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z7454 u35 35) u80 80) u99 99),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u57 Z2945 57),Z4562⟩,⟨⟨(R u76 Z580 76),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1945 u46 46),(R (R (R Z7690 u28 28) u35 35) u99 99),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z3384,Z4932⟩,⟨⟨Z864,Z6807,Z864,Z864⟩,⟨Z2295,Z7851,Z2295,Z2295⟩,Z3719,(R (R (R Z5175 u56 56) u84 84) u120 120)⟩,⟨⟨(R u7 Z1146 7),Z7063,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2602,(R Z4079 u102 102),(R (R Z5569 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5624 u107 107) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z7154 u35 35) u99 99),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2670,(R Z4162 u84 84)⟩,⟨⟨(R u71 Z332 71),(R Z5754 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1752,Z7513,Z1752,Z1752⟩,(R u121 Z3046 121),(R (R Z4640 u56 56) u120 120)⟩,⟨⟨Z647,(R (R (R Z5847 u56 56) u117 117) u120 120),Z647,Z647⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z7745 u28 28),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3471,(R (R (R Z5026 u56 56) u107 107) u120 120)⟩,⟨⟨(R Z966 u84 84),(R (R Z6864 u35 35) u99 99),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2413,Z3789,(R Z5262 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5650 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z7274 u35 35) u99 99),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,Z2731,(R (R Z4458 u56 56) u120 120)⟩,⟨⟨(R u71 Z366 71),(R Z5778 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1834,(R (R Z7581 u35 35) u99 99),Z1834,Z1834⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4684 u56 56) u120 120)⟩,⟨⟨(R u7 Z716 7),(R (R Z5871 u117 117) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u110 Z2175 110),Z7787,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3568,(R Z5060 u84 84)⟩,⟨⟨Z1032,Z6923,Z1032,Z1032⟩,(R u110 Z2481 110),Z3860,Z5286⟩⟩,⟨⟨⟨Z164,(R (R Z5695 u56 56) u120 120),Z164,Z164⟩,⟨(R u27 Z1560 27),(R (R Z7378 u35 35) u99 99),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2848 u56 56),(R Z4515 u102 102)⟩,⟨⟨(R u26 Z459 26),(R (R Z5798 u107 107) u117 117),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1866 u99 99),Z7627,(R Z1866 u99 99),(R Z1866 u99 99)⟩,Z3341,(R (R (R Z4727 u56 56) u120 120) u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z6764 u80 80),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2254,(R (R Z7827 u35 35) u99 99),Z2254,Z2254⟩,Z3656,(R Z5150 u84 84)⟩,⟨⟨Z1114,Z7007,Z1114,Z1114⟩,Z2560,Z3882,(R (R (R Z5311 u56 56) u120 120) u127 127)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R (R Z5728 u102 102) u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z7461 u35 35) u80 80) u99 99),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,(R u121 Z2957 121),(R (R Z4580 u56 56) u120 120)⟩,⟨⟨(R u76 Z588 76),(R (R Z5820 u56 56) u120 120),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u7 Z1992 7),(R (R Z7698 u35 35) u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3390,Z4986⟩,⟨⟨(R u26 Z875 26),Z6815,(R u26 Z875 26),(R u26 Z875 26)⟩,(R Z2318 u46 46),Z3737,(R (R (R Z5184 u56 56) u84 84) u120 120)⟩,⟨⟨(R u71 Z1163 71),(R Z7073 u80 80),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2611 u118 118) u122 122),(R Z4087 u107 107),(R Z5580 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5631 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1280 121),(R Z7173 u80 80),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2680,(R Z4184 u84 84)⟩,⟨⟨(R u7 Z336 7),(R Z5759 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1759 u102 102),(R (R (R Z7524 u28 28) u35 35) u99 99),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z4661 u56 56) u120 120)⟩,⟨⟨Z654,(R (R Z5854 u56 56) u120 120),Z654,Z654⟩,⟨(R u121 Z2117 121),(R (R (R Z7751 u28 28) u35 35) u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3500,Z5036⟩,⟨⟨Z971,(R (R Z6868 u35 35) u99 99),Z971,Z971⟩,(R Z2449 u107 107),Z3823,(R (R Z5267 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5660 u56 56) u102 102) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1484,Z7287,Z1484,Z1484⟩,Z2744,Z4464⟩,⟨⟨(R u1 Z392 1),(R Z5784 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1838,(R (R (R Z7590 u28 28) u35 35) u99 99),Z1838,Z1838⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z4704⟩,⟨⟨(R u71 Z742 71),(R Z6551 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2195,Z7796,Z2195,Z2195⟩,Z3574,(R (R Z5072 u84 84) u127 127)⟩,⟨⟨Z1054,(R Z6934 u80 80),Z1054,Z1054⟩,Z2507,Z3864,Z5292⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5704 u117 117) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1600 u91 91),(R (R (R Z7404 u35 35) u80 80) u99 99),(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4531 u102 102)⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1920 u102 102) u117 117),Z7634,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,Z3355,(R Z4904 u84 84)⟩,⟨⟨(R u65 Z843 65),(R (R Z6772 u35 35) u99 99),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2282,(R (R Z7831 u35 35) u99 99),Z2282,Z2282⟩,Z3696,(R (R Z5157 u84 84) u107 107)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),(R (R Z7020 u35 35) u99 99),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2576,Z3899,Z5515⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5736 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u65 Z1692 65),(R (R (R Z7472 u35 35) u80 80) u99 99),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4590 u107 107)⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5829 u56 56) u120 120),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u71 Z2013 71),(R (R Z7713 u35 35) u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3424,(R (R Z5008 u102 102) u117 117)⟩,⟨⟨Z887,Z6830,Z887,Z887⟩,(R u126 (R u110 Z2377 110) 126),Z3756,(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127)⟩,⟨⟨(R u71 Z1172 71),(R (R Z7088 u35 35) u99 99),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2634 u35 35),Z4095,(R Z5598 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17249 ok17249)
