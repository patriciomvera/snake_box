import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s16455 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1130494775330652172) (lf 548869) (lf 548869)) (lf 1414162721943142426) (lf 3195179) (lf 1008900882987483180)) (node (node (lf 12013707411) (lf 137999849865254) (lf 12013707411) (lf 12013707411)) (lf 1663170) (lf 3539303) (lf 8265105215404137693238)) (node (node (lf 56628540153895) (lf 74770951618568) (lf 56628540153895) (lf 56628540153895)) (lf 66526426882133) (lf 7527109337371195686940) (lf 963875881829974080)) (node (node (lf 3959873587) (lf 828753598283710502) (lf 3959873587) (lf 3959873587)) (lf 2056439) (lf 105561572507688) (lf 117656200708182))) (node (node (node (lf 4630585349) (lf 16844537878) (lf 4630585349) (lf 4630585349)) (lf 12953526449) (lf 3359035) (lf 7822284277342989189172)) (node (node (lf 954862087519248530) (lf 138000118693930) (lf 954862087519248530) (lf 954862087519248530)) (lf 6375989323) (lf 3375481) (lf 100064014680118)) (node (node (lf 10920724715757726105608) (lf 666609716973174796) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1558297154224275482) (lf 85769960767516) (lf 105561572966464)) (node (lf 1098979476296319140) (lf 7986798647) (lf 123152013983784) (lf 8456699994))) (node (node (node (lf 319495) (lf 138000118136858) (lf 319495) (lf 319495)) (lf 13758931077) (lf 3227975) (lf 1008905281033994292)) (node (node (lf 1286173) (lf 1103500668310323256) (lf 1286173) (lf 1286173)) (lf 5704933395) (lf 98964502642699) (lf 918836587021303866)) (node (node (lf 1351106279510458380) (lf 747678904554274836) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 7181492323) (lf 918828887084204072) (lf 112158239965260)) (node (lf 135252279746738) (lf 1040449) (lf 810742499382820908) (lf 8456585318))) (node (node (node (lf 94568470126724) (lf 134701180764196) (lf 94568470126724) (lf 94568470126724)) (lf 14027366537) (lf 3424599) (lf 864791190053584950)) (node (node (lf 11476967587) (lf 1103500669249847366) (lf 11476967587) (lf 11476967587)) (lf 1098997070630109332) (lf 819740897712603164) (lf 1008908579568877626)) (node (node (lf 3154468903) (lf 96761184387094) (lf 3154468903) (lf 3154468903)) (lf 69826438324327) (lf 864791188308672552) (lf 116555346919508)) (node (lf 66524816023605) (lf 3211535) (lf 864785694508711980) (lf 1103483072902791176)))) (node (node (node (node (lf 548899) (lf 137998105034764) (lf 548899) (lf 548899)) (lf 35738356244535) (lf 3178801) (lf 94566053888044)) (node (node (lf 5704491029) (lf 1103500667102363686) (lf 5704491029) (lf 5704491029)) (lf 44535388872717) (lf 3457387) (lf 963870384271835190)) (node (node (lf 12215181474) (lf 972852292208803848) (lf 12215181474) (lf 12215181474)) (lf 8120901719) (lf 864776897073512476) (lf 1008911876358930496)) (node (node (lf 12148170899) (lf 972886377069330494) (lf 12148170899) (lf 12148170899)) (lf 1728691) (lf 112158642372648) (lf 117656200757334))) (node (node (node (lf 9463472261) (lf 138000520839190) (lf 9463472261) (lf 9463472261)) (lf 5033746499) (lf 3506491) (lf 864790092555223092)) (node (node (lf 10256777044238822162438) (lf 1130514568956166192) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 7449862223) (lf 3539321) (lf 7527136375461634375738)) (node (node (lf 90068884478223274941366282) (lf 882782497342144524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 69825498701915) (lf 1008892086894460956) (lf 8265105227498765598796)) (node (lf 1499191) (lf 1693419988264353848) (lf 6845923368) (lf 123152416686176))) (node (node (node (lf 9740061023700435124228) (lf 138001863180314) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12027664488512300269574) (lf 3490125) (lf 98964503052340)) (node (node (lf 10537312397) (lf 138001058218040) (lf 10537312397) (lf 10537312397)) (lf 14295916691) (lf 102262634921995) (lf 954865384040333370)) (node (node (lf 97318390292621) (lf 7453232284685629177876) (lf 97318390292621) (lf 97318390292621)) (lf 1603336999258325028) (lf 94565113888808) (lf 963886875201421396)) (node (lf 1515577) (lf 3187075) (lf 819749698637578284) (lf 1130480481410842632))) (node (node (node (lf 918828892453707908) (lf 1103490771363348516) (lf 918828892453707908) (lf 918828892453707908)) (lf 14564335753) (lf 3473755) (lf 864791191127326774)) (node (node (lf 55528088969251) (lf 138002266046538) (lf 55528088969251) (lf 55528088969251)) (lf 52232775721031) (lf 6862963500321660567580) (lf 102262635282490)) (node (node (lf 7449468967) (lf 108856349278230) (lf 7449468967) (lf 7449468967)) (lf 15839396016) (lf 100063611633704) (lf 116556689129556)) (node (lf 4362543145) (lf 3227927) (lf 918828890439909420) (lf 1103489669972656136)))) (node (node (node (node (lf 1597573) (lf 137998105427980) (lf 1597573) (lf 1597573)) (lf 11732417495893935570990) (lf 3424565) (lf 7084369478396991160372)) (node (node (lf 99516339626131) (lf 1130504672948715562) (lf 99516339626131) (lf 99516339626131)) (lf 1062963875027697860) (lf 3309935) (lf 100064014581814)) (node (node (lf 12215181474) (lf 6124985642184786214924) (lf 12215181474) (lf 12215181474)) (lf 8120967257) (lf 918820093944234012) (lf 105560230625344)) (node (lf 1387139475112869924) (lf 8523817079) (lf 116556688949288) (lf 123153758814298))) (node (node (node (lf 10000375941) (lf 138001863180310) (lf 10000375941) (lf 10000375941)) (lf 13624729795) (lf 3277119) (lf 7896161325630509187124)) (node (node (lf 5972877321) (lf 138000521216048) (lf 5972877321) (lf 5972877321)) (lf 1513262256791076880) (lf 3383707) (lf 864793389882146874)) (node (node (lf 102266125508770) (lf 6125057699778824273932) (lf 102266125508770) (lf 102266125508770)) (lf 69825364418639) (lf 85770363502620) (lf 112158642487372)) (node (lf 30239992635415) (lf 16779215084) (lf 7114375208) (lf 123153758896224))) (node (node (node (lf 352267) (lf 138003205521434) (lf 352267) (lf 352267)) (lf 14027382981) (lf 3375445) (lf 7084387493895012302902)) (node (node (lf 1843393) (lf 138002668585022) (lf 1843393) (lf 1843393)) (lf 48933972369477) (lf 116556286296075) (lf 963872582892437562)) (node (node (lf 1062946280693907620) (lf 972858889278570516) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 13208400238163494748198) (lf 864790088797028392) (lf 116556286345300)) (node (lf 35737953558569) (lf 3318163) (lf 837764095804915756) (lf 137997836304392))) (node (node (node (lf 3288473613) (lf 134701181026340) (lf 3288473613) (lf 3288473613)) (lf 1663051) (lf 3514795) (lf 918834386387435574)) (node (node (lf 55528894341157) (lf 134704670687320) (lf 55528894341157) (lf 55528894341157)) (lf 103367511432038939215151126) (lf 774704906270769180) (lf 918839884214009920)) (node (node (lf 91880723694654925561987088) (lf 118753564753942) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 811091) (lf 102263037575208) (lf 117654858448982)) (node (lf 106115288719541) (lf 3375389) (lf 954857687056285740) (lf 1103500665089097736)))) (node (node (node (node (lf 106663500726404) (lf 1130496974890811412) (lf 106663500726404) (lf 106663500726404)) (lf 1581121) (lf 3359031) (lf 819754096684089396)) (node (node (lf 117110136348821) (lf 1130514568553513002) (lf 117110136348821) (lf 117110136348821)) (lf 5436465223) (lf 3424627) (lf 100063612010550)) (node (node (lf 31338833174537) (lf 7231790286609372577804) (lf 31338833174537) (lf 31338833174537)) (lf 15101272277) (lf 954848890963263516) (lf 105561170165824)) (node (lf 1387139475112755220) (lf 8523800679) (lf 117656200593448) (lf 8053899354))) (node (node (node (lf 13221666949) (lf 16845094934) (lf 13221666949) (lf 13221666949)) (lf 11953868503918561476612) (lf 3178821) (lf 963869284357554228)) (node (node (lf 50031738724379) (lf 1103489673193881656) (lf 50031738724379) (lf 50031738724379)) (lf 1843409) (lf 837764092583575559) (lf 918836584605384762)) (node (node (lf 26941055131661) (lf 6789167508031340363788) (lf 26941055131661) (lf 26941055131661)) (lf 15101272273) (lf 85770363551772) (lf 112158239916108)) (node (lf 93696104730989123407855638) (lf 69826438225983) (lf 8456699944) (lf 8053932132))) (node (node (node (lf 80999653353768227677749252) (lf 1130496975964553252) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 14027382921) (lf 3490133) (lf 837769593094619190)) (node (node (lf 2617548835) (lf 16845226046) (lf 2617548835) (lf 2617548835)) (lf 1531270608053633044) (lf 8456536075) (lf 102262635184186)) (node (node (lf 3288719403) (lf 90164114522134) (lf 3288719403) (lf 3288719403)) (lf 1630361895557480490) (lf 98962757812264) (lf 1008922873220038740)) (node (lf 66524279136297) (lf 3178765) (lf 7822284272944942678060) (lf 1103475376321282056))) (node (node (node (lf 5436219409) (lf 1130496976098770982) (lf 5436219409) (lf 5436219409)) (lf 99739700883462732043010058) (lf 3457381) (lf 7896161326730020814902)) (node (node (lf 98967590576290) (lf 5460866824533992112136) (lf 98967590576290) (lf 98967590576290)) (lf 1108004270019068102) (lf 810733703289798684) (lf 954868682172563520)) (node (node (lf 12886352044) (lf 7305739406784581795878) (lf 12886352044) (lf 12886352044)) (lf 2023669) (lf 1008911876090232872) (lf 1008923971389489238)) (node (lf 12886417588) (lf 3227943) (lf 94566053789740) (lf 137998104707084))))) (node (node (node (node (node (lf 286727) (lf 1130496974353940492) (lf 286727) (lf 286727)) (lf 16778748082) (lf 3309867) (lf 94566053871660)) (node (node (lf 14161191059) (lf 1130512369261789222) (lf 14161191059) (lf 14161191059)) (lf 1679437) (lf 3359083) (lf 963870382527004726)) (node (node (lf 88858040197222780681601030) (lf 828737101985169416) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5973401685) (lf 837755300651417628) (lf 105560230543424)) (node (node (lf 12282405043) (lf 7969822195638356869162) (lf 12282405043) (lf 12282405043)) (lf 2023603) (lf 1008918473160097832) (lf 117655798071382))) (node (node (node (lf 2483134469) (lf 137999715434518) (lf 2483134469) (lf 2483134469)) (lf 12953518256) (lf 3391803) (lf 7896071253637961613364)) (node (node (lf 954862087049461892) (lf 138000520953904) (lf 954862087049461892) (lf 954862087049461892)) (lf 7449731147) (lf 3408249) (lf 100063612059702)) (node (node (lf 1400875) (lf 666609718046916620) (lf 1400875) (lf 1400875)) (lf 1558295504352788506) (lf 85770363420700) (lf 954875277900152908)) (node (lf 1098979476296319124) (lf 7986667575) (lf 123152416636968) (lf 123152416669792))) (node (node (node (lf 581639) (lf 138000520839194) (lf 581639) (lf 581639)) (lf 14295801989) (lf 3293511) (lf 98964100382772)) (node (node (lf 15944730714125) (lf 1130522266074546232) (lf 15944730714125) (lf 15944730714125)) (lf 6107619411) (lf 864791188308672523) (lf 954865381624414266)) (node (node (lf 1351104630041640972) (lf 81368021385236) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 15235301538) (lf 963864884028997672) (lf 112158642618444)) (node (lf 1107986675685277862) (lf 991329) (lf 819749696221659180) (lf 8456700006))) (node (node (node (lf 112160656171140) (lf 137999715647524) (lf 112160656171140) (lf 112160656171140)) (lf 1777861) (lf 3359067) (lf 8265006136212335362102)) (node (node (lf 12013838499) (lf 138001997611078) (lf 12013838499) (lf 12013838499)) (lf 1098995421161226388) (lf 85769960357916) (lf 102262635266106)) (node (node (lf 4228243499) (lf 101159230963734) (lf 4228243499) (lf 4228243499)) (lf 13503584176538181550126) (lf 918834384642424872) (lf 116556286443604)) (node (lf 3825639465) (lf 3244303) (lf 864785694911365164) (lf 1130504670667014152)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1130512367516958732) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 69823350956091) (lf 3309873) (lf 94566053920812)) (node (node (lf 3556941829) (lf 137999850127398) (lf 3556941829) (lf 3556941829)) (lf 1495237412451287052) (lf 3506539) (lf 1008906378532306998)) (node (node (lf 1368226) (lf 666609712141336588) (lf 1368226) (lf 1368226)) (lf 66526963769429) (lf 864776898415689756) (lf 1008911876761583680)) (node (node (lf 12550856883) (lf 108857959956542) (lf 12550856883) (lf 12550856883)) (lf 9224480056518695862450) (lf 1008922871206674472) (lf 117656200872022))) (node (node (node (lf 10000343173) (lf 134702522892310) (lf 10000343173) (lf 10000343173)) (lf 5570650179) (lf 3522875) (lf 864790092957876276)) (node (node (lf 1543675913) (lf 1130517867491098672) (lf 1543675913) (lf 1543675913)) (lf 1513262256791076940) (lf 3187075) (lf 7896071256936496496698)) (node (node (lf 90068884532267569981440010) (lf 76972122357772) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 69825498701911) (lf 85768752889884) (lf 963882478497087564)) (node (lf 34638441930791) (lf 2056379) (lf 7114358824) (lf 123153356210272))) (node (node (node (lf 1122436) (lf 138001997414426) (lf 1122436) (lf 1122436)) (lf 12027736546106338197510) (lf 3178833) (lf 98964100431924)) (node (node (lf 10537304204) (lf 138001863180350) (lf 10537304204) (lf 10537304204)) (lf 14430134419) (lf 105561169854475) (lf 963872580879171642)) (node (node (lf 95119232770189) (lf 7305739396888977145876) (lf 95119232770189) (lf 95119232770189)) (lf 195719848296484) (lf 94566053412904) (lf 963886876543598676)) (node (lf 31339772813353) (lf 3195139) (lf 7527109346167288709164) (lf 134699301388296))) (node (node (node (lf 385041) (lf 1130514568150859812) (lf 385041) (lf 385041)) (lf 1712265) (lf 3490139) (lf 864791192066850870)) (node (node (lf 29140078370853) (lf 138002266177610) (lf 29140078370853) (lf 29140078370853)) (lf 52232775720983) (lf 7527046286976412385308) (lf 102262635315258)) (node (node (lf 7449600047) (lf 114354578505750) (lf 7449600047) (lf 7449600047)) (lf 974947) (lf 100064014286888) (lf 116556689244244)) (node (lf 66524816023593) (lf 3293463) (lf 7896161321232462676012) (lf 1130512367248523272)))) (node (node (node (node (lf 1335443) (lf 137998641578004) (lf 1335443) (lf 1335443)) (lf 11732696719620923932718) (lf 3473717) (lf 7527091336166825705524)) (node (node (lf 117108525670547) (lf 138000118300714) (lf 117108525670547) (lf 117108525670547)) (lf 1062963875027697804) (lf 3482023) (lf 1008906380142968886)) (node (node (lf 26940786663461) (lf 6272559594774731063308) (lf 26940786663461) (lf 26940786663461)) (lf 123709622509781) (lf 918820094346887196) (lf 105561170149440)) (node (lf 1387139475112869908) (lf 8121147495) (lf 1008923970718318632) (lf 8053882970))) (node (node (node (lf 11074117765) (lf 138001997414422) (lf 11074117765) (lf 11074117765)) (lf 1613893) (lf 3309887) (lf 8265096207105371308084)) (node (node (lf 5972860937) (lf 138000521347120) (lf 5972860937) (lf 5972860937)) (lf 15101206733) (lf 3441023) (lf 864793390150582330)) (node (node (lf 12483649698) (lf 6789140486433576091660) (lf 12483649698) (lf 12483649698)) (lf 12913288357932669026382) (lf 85769021341724) (lf 1008918473428697164)) (node (lf 34638307581975) (lf 8523735135) (lf 8053899304) (lf 123153759010912))) (node (node (node (lf 614411) (lf 16845094938) (lf 614411) (lf 614411)) (lf 1630405) (lf 3391829) (lf 7896044233139708969014)) (node (node (lf 15101075613) (lf 134704670638142) (lf 15101075613) (lf 15101075613)) (lf 48933972254741) (lf 8053800971) (lf 963872583295090746)) (node (node (lf 1062946280693907596) (lf 90162369609750) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 61030076604459) (lf 918833285130780712) (lf 116556688998484)) (node (lf 4362543159) (lf 3547567) (lf 837764096744439852) (lf 1103472077786349576))) (node (node (node (lf 5435957261) (lf 137999715909668) (lf 5435957261) (lf 5435957261)) (lf 58829979623499) (lf 3375461) (lf 918834386655871030)) (node (node (lf 99517413499043) (lf 134704670818392) (lf 99517413499043) (lf 99517413499043)) (lf 1108004270019068102) (lf 7084360458003596869660) (lf 918839885153534016)) (node (node (lf 11215908654132681342992) (lf 972878680487821338) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 811059) (lf 918839882200645672) (lf 117655797973078)) (node (lf 105565532897460) (lf 3440925) (lf 954857687458938924) (lf 1130522262853320712)))) (node (node (node (node (lf 1089541) (lf 1130500273425743892) (lf 1089541) (lf 1089541)) (lf 35738356228145) (lf 3408183) (lf 837768494790950964)) (node (node (lf 117110136283269) (lf 1130517867088445482) (lf 117110136283269) (lf 117110136283269)) (lf 6376005711) (lf 3506547) (lf 100064014663734)) (node (node (lf 31339370061861) (lf 7305577262904345001996) (lf 31339370061861) (lf 31339370061861)) (lf 123159866687700) (lf 954848891365916700) (lf 105561572819008)) (node (lf 101716973740197) (lf 8523800663) (lf 123151745499176) (lf 8456552538))) (node (node (node (lf 13221798021) (lf 16845226006) (lf 13221798021) (lf 13221798021)) (lf 13758931139) (lf 3195205) (lf 98964100300852)) (node (node (lf 10404224881745549475850) (lf 1103490772705525816) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 1728595) (lf 94566053412875) (lf 918836585410691130)) (node (node (lf 24741897609229) (lf 7453313345080875483148) (lf 24741897609229) (lf 24741897609229)) (lf 15101264080) (lf 85770363666460) (lf 112158642569292)) (node (lf 93696104703966975552176150) (lf 14093884494345342271550) (lf 7084360466799689891884) (lf 8456585316))) (node (node (node (lf 81000834017446539126980612) (lf 1130500274499485732) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1777863) (lf 3539285) (lf 837769593363054646)) (node (node (lf 2885984291) (lf 1103500669115629636) (lf 2885984291) (lf 2885984291)) (lf 1531272257522401300) (lf 8053932043) (lf 102263037837370)) (node (node (lf 3288719399) (lf 882795691481792534) (lf 3288719399) (lf 3288719399)) (lf 1941709) (lf 98964099989544) (lf 116555346903124)) (node (lf 8120639543) (lf 3244301) (lf 8265006130714777223212) (lf 1130496974085505032))) (node (node (node (lf 1204243) (lf 1130500274633703462) (lf 1204243) (lf 1204243)) (lf 99740291233317385788735498) (lf 3506533) (lf 954863183674900534)) (node (node (lf 94569074278532) (lf 6789032397843495747592) (lf 94569074278532) (lf 94569074278532)) (lf 135254360342726) (lf 7084369465202851627036) (lf 954868682575216704)) (node (node (lf 1466419) (lf 7453313359374526644262) (lf 1466419) (lf 1466419)) (lf 2056437) (lf 105559827677224) (lf 1008923972329013334)) (node (lf 34638576050203) (lf 3309863) (lf 94566456442924) (lf 137998104739852))))) (node (node (node (node (node (lf 286739) (lf 1130500272888872972) (lf 286739) (lf 286739)) (lf 16778748074) (lf 3440941) (lf 94566456524844)) (node (node (lf 1220629) (lf 1130514568285077542) (lf 1220629) (lf 1220629)) (lf 44535388921869) (lf 3391851) (lf 963870382929657910)) (node (node (lf 88859811084653856798556166) (lf 6789149491433807593480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 66526963769431) (lf 7822284264148849655836) (lf 105561170067520)) (node (node (lf 12550840499) (lf 7969903268128231079992) (lf 12550840499) (lf 12550840499)) (lf 2056403) (lf 112157300195368) (lf 117656200724566))) (node (node (node (lf 4630618117) (lf 137999849668630) (lf 4630618117) (lf 4630618117)) (lf 1597507) (lf 3440955) (lf 8265006135112823734324)) (node (node (lf 954862087519248516) (lf 1130511270421233712) (lf 954862087519248516) (lf 954862087519248516)) (lf 6375989319) (lf 3449251) (lf 100064014712886)) (node (node (lf 58827831877675) (lf 738667307118805004) (lf 58827831877675) (lf 58827831877675)) (lf 53332690034775) (lf 1008892085149630492) (lf 954875279242330188)) (node (lf 1098977826827436180) (lf 16577650871) (lf 123153356161064) (lf 123153356193888))) (node (node (node (lf 1122313) (lf 138001057775642) (lf 1122313) (lf 1122313)) (lf 954875284410613892) (lf 3195211) (lf 98964503035956)) (node (node (lf 156132597514260) (lf 134702523203640) (lf 156132597514260) (lf 156132597514260)) (lf 14430150867) (lf 100063611633675) (lf 954865382295502906)) (node (node (lf 1351106279510409228) (lf 6789140490831622602772) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 195719848542276) (lf 94564040146984) (lf 112158642733132)) (node (lf 135252279746726) (lf 991297) (lf 8264961094718503436332) (lf 8456700010))) (node (node (node (lf 112161729912964) (lf 1103489671851704356) (lf 112161729912964) (lf 112161729912964)) (lf 1613961) (lf 3391835) (lf 864791190724673590)) (node (node (lf 11476983971) (lf 138001997742150) (lf 11476983971) (lf 11476983971)) (lf 1098997070629994644) (lf 85770363011100) (lf 102263037919290)) (node (node (lf 7449468971) (lf 909828284765110294) (lf 7449468971) (lf 7449468971)) (lf 1941713) (lf 1008906378532012072) (lf 116556689096788)) (node (lf 66524279119913) (lf 3260687) (lf 918828888023990316) (lf 134699301715976)))) (node (node (node (node (lf 1204357) (lf 1130514566540247052) (lf 1204357) (lf 1204357)) (lf 69823350956087) (lf 3375413) (lf 94566456573996)) (node (node (lf 5704687637) (lf 137999850258470) (lf 5704687637) (lf 5704687637)) (lf 114912724082829) (lf 3539307) (lf 100062403969078)) (node (node (lf 12215181474) (lf 666609712409772044) (lf 12215181474) (lf 12215181474)) (lf 6510288981) (lf 864776898818342940) (lf 1008911877701107776)) (node (node (lf 1482805) (lf 118753564753982) (lf 1482805) (lf 1482805)) (lf 2007253) (lf 116555346772008) (lf 123152013983834))) (node (node (node (lf 11074084997) (lf 138001057775638) (lf 11074084997) (lf 11074084997)) (lf 6644392003) (lf 3211583) (lf 918833288083767348)) (node (node (lf 5972877333) (lf 1103500667773452336) (lf 5972877333) (lf 5972877333)) (lf 12396644407632502292496) (lf 3219847) (lf 864793389076840506)) (node (node (lf 11544125602) (lf 765688905285713932) (lf 11544125602) (lf 11544125602)) (lf 52232909938767) (lf 85769021325340) (lf 963882478899740748)) (node (lf 34638441930775) (lf 2056429) (lf 8053882920) (lf 123153758863456))) (node (node (node (lf 106507) (lf 138002265882650) (lf 106507) (lf 106507)) (lf 98531217821735768159698950) (lf 3211601) (lf 98964503085108)) (node (node (lf 1581213) (lf 138001997414462) (lf 1581213) (lf 1581213)) (lf 963886882651390098) (lf 105561572507659) (lf 8265105217603160948794)) (node (node (lf 97318390243469) (lf 7674674278363839266836) (lf 97318390243469) (lf 97318390243469)) (lf 61029808136231) (lf 94566456066088) (lf 963886876946251860)) (node (lf 3825655861) (lf 3227907) (lf 837764094731173932) (lf 137997836271624))) (node (node (node (lf 9961593105863934033926) (lf 1103496268921569316) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 1777801) (lf 3277151) (lf 864791192469504054)) (node (node (lf 55528357437477) (lf 138002668699728) (lf 55528357437477) (lf 55528357437477)) (lf 48934106488855) (lf 7822194192156302082076) (lf 102263037968442)) (node (node (lf 1450033) (lf 118753161887766) (lf 1450033) (lf 1450033)) (lf 974931) (lf 1008908577555300392) (lf 1008923970718351446)) (node (lf 8120705081) (lf 3195163) (lf 954857685043019820) (lf 1130514566271811592)))) (node (node (node (node (lf 1597587) (lf 137998641610772) (lf 1597587) (lf 1597587)) (lf 11732696719620923899950) (lf 3506485) (lf 819754095341912116)) (node (node (lf 117110136283283) (lf 1130511270018580522) (lf 117110136283283) (lf 117110136283283)) (lf 1062962225558880396) (lf 3359091) (lf 1008906380545622070)) (node (node (lf 22542605918217) (lf 6493920523659648335884) (lf 22542605918217) (lf 22542605918217)) (lf 14564384981) (lf 7896161312436369653788) (lf 105561572802624)) (node (lf 11363446580124630417428) (lf 8121147479) (lf 117654858416168) (lf 8456536154))) (node (node (node (lf 13221601413) (lf 138002265882646) (lf 13221601413) (lf 13221601413)) (lf 55531042021443) (lf 3408193) (lf 954862085102796852)) (node (node (lf 5973155861) (lf 134702522941496) (lf 5973155861) (lf 5973155861)) (lf 1712333) (lf 8053391371) (lf 864793391090106426)) (node (node (lf 1417261) (lf 738667311011233804) (lf 1417261) (lf 1417261)) (lf 12913288357382577635406) (lf 85769960865820) (lf 1008918474770874444)) (node (lf 65424633159703) (lf 8523735103) (lf 8053932072) (lf 8053899364))) (node (node (node (lf 1155085) (lf 16845226010) (lf 1155085) (lf 1155085)) (lf 14564335815) (lf 3424597) (lf 837769592289312822)) (node (node (lf 15033958556) (lf 138003205521470) (lf 15033958556) (lf 15033958556)) (lf 1531272257522516036) (lf 123153356161035) (lf 1008908577555562554)) (node (node (lf 1062944631225090188) (lf 101158828064790) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1630363545429098570) (lf 954862082686615592) (lf 1008922871475208276)) (node (lf 66524816023607) (lf 3178761) (lf 837764097147093036) (lf 1130493675550572552))) (node (node (node (lf 3288473609) (lf 134701181157412) (lf 3288473609) (lf 3288473609)) (lf 58829979639883) (lf 3391845) (lf 918834387595395126)) (node (node (lf 99517413499013) (lf 138003205701720) (lf 99517413499013) (lf 99517413499013)) (lf 118761685926086) (lf 7527082315773431414812) (lf 918839885556187200)) (node (node (lf 11215908654132681310224) (lf 828753595062485030) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 679987) (lf 954868679756480552) (lf 117656200626262)) (node (lf 12416630964) (lf 3490077) (lf 8265105209906579554348) (lf 137997836861448)))) (node (node (node (node (lf 872488965) (lf 1103483073708097556) (lf 872488965) (lf 872488965)) (lf 4362592305) (lf 3424567) (lf 837768495193604148)) (node (node (lf 810733704834072708) (lf 1130522265135022122) (lf 810733704834072708) (lf 810733704834072708)) (lf 7449747535) (lf 3539315) (lf 100062672502838)) (node (node (lf 26940786647049) (lf 7674512144379207122956) (lf 26940786647049) (lf 26940786647049)) (lf 52232909840411) (lf 963856090218020892) (lf 105561170198592)) (node (lf 101716973740181) (lf 8523800631) (lf 8053801000) (lf 8053932122))) (node (node (node (lf 73735) (lf 137999715434522) (lf 73735) (lf 73735)) (lf 14295802051) (lf 3162439) (lf 98964502954036)) (node (node (lf 10404368996933625331722) (lf 1130514569493037112) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 5839167571) (lf 864790088797028359) (lf 918836585679126586)) (node (node (lf 26941055082509) (lf 7969903243938975268876) (lf 26941055082509) (lf 26941055082509)) (lf 6913040483) (lf 837764092583575592) (lf 112158239932492)) (node (lf 101167352135846) (lf 1040505) (lf 7822230229749414133804) (lf 8456700004))) (node (node (node (lf 112711552835717) (lf 1103483074781839396) (lf 112711552835717) (lf 112711552835717)) (lf 1630345) (lf 3359063) (lf 837769594302578742)) (node (node (lf 2886000675) (lf 1130514570432561222) (lf 2886000675) (lf 2886000675)) (lf 119311307415701) (lf 8456585227) (lf 1008908577824047162)) (node (node (lf 4228259887) (lf 828753594659684374) (lf 4228259887) (lf 4228259887)) (lf 1941677) (lf 98964502642728) (lf 116556286427220)) (node (lf 35737953542185) (lf 3293453) (lf 864785693166534700) (lf 1103478674856214536))) (node (node (node (lf 1812111379) (lf 1103483074916057126) (lf 1812111379) (lf 1812111379)) (lf 1671371) (lf 3539301) (lf 954863184614424630)) (node (node (lf 98967120789636) (lf 666607515802435592) (lf 98967120789636) (lf 98967120789636)) (lf 1777753) (lf 819740902141902876) (lf 963875880487796800)) (node (node (lf 3691421747) (lf 7674674288259443916838) (lf 3691421747) (lf 3691421747)) (lf 2007251) (lf 105560230330408) (lf 1008923972731666518)) (node (lf 1414164371814629418) (lf 3408169) (lf 1008900881376870444) (lf 1103472078054785036))))) (node (node (node (node (node (lf 548883) (lf 1103483073171226636) (lf 548883) (lf 548883)) (lf 137451504287914) (lf 3522861) (lf 94565114363948)) (node (node (lf 3557007381) (lf 1130517866820010022) (lf 3557007381) (lf 3557007381)) (lf 42336231399437) (lf 3441003) (lf 963870383869182006)) (node (node (lf 88859811120685952352403462) (lf 7453313342881852227592) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6510288983) (lf 7896071240443822080028) (lf 105561572720704)) (node (node (lf 12148170915) (lf 972878680890736696) (lf 12148170915) (lf 12148170915)) (lf 2056371) (lf 112158239719464) (lf 117655798104150))) (node (node (node (lf 4630814725) (lf 138000118136854) (lf 4630814725) (lf 4630814725)) (lf 4765294659) (lf 3473723) (lf 864790091213045812)) (node (node (lf 5838921751) (lf 1130512369932877872) (lf 5838921751) (lf 5838921751)) (lf 7449731143) (lf 3473785) (lf 100064014827574)) (node (node (lf 90067113590792198824411146) (lf 828739301008392204) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 53332690034767) (lf 1008892086491807772) (lf 954875279644983372)) (node (lf 1098979476296204436) (lf 16577642678) (lf 123153758814248) (lf 123153758847072))) (node (node (node (lf 2751602697) (lf 16844832794) (lf 2751602697) (lf 2751602697)) (lf 1630279) (lf 3440973) (lf 98964100399156)) (node (node (lf 156132597465100) (lf 138001058086968) (lf 156132597465100) (lf 156132597465100)) (lf 14295916739) (lf 100064014286859) (lf 954865383637680186)) (node (node (lf 97318390292645) (lf 6789149498030877360148) (lf 97318390292645) (lf 97318390292645)) (lf 195719848542244) (lf 1008900880973791272) (lf 8265105231896812109908)) (node (lf 135252212596902) (lf 794689) (lf 819749698234925100) (lf 1103458883646619656))) (node (node (node (lf 112161730035853) (lf 1130511269615927332) (lf 112161730035853) (lf 112161730035853)) (lf 1777873) (lf 3440987) (lf 864791190858891318)) (node (node (lf 1351717) (lf 1130517869235929162) (lf 1351717) (lf 1351717)) (lf 1761367) (lf 6641602571436743295004) (lf 102261695758394)) (node (node (lf 4228243495) (lf 972878680487821334) (lf 4228243495) (lf 4228243495)) (lf 1712305) (lf 100062269456424) (lf 116556286476372)) (node (lf 8120639541) (lf 3293455) (lf 918828890037256236) (lf 137997836599304)))) (node (node (node (node (lf 1335429) (lf 137998105296908) (lf 1335429) (lf 1335429)) (lf 69823216705591) (lf 3391797) (lf 94566456688684)) (node (node (lf 46732801187861) (lf 1130500274902138922) (lf 46732801187861) (lf 46732801187861)) (lf 114912724033677) (lf 3285391) (lf 100063611928630)) (node (node (lf 1491111) (lf 6051198665889813790732) (lf 1491111) (lf 1491111)) (lf 8120901717) (lf 918820093004709916) (lf 1008911878103760960)) (node (lf 31339638464533) (lf 2007221) (lf 116556286296104) (lf 123153356161114))) (node (node (node (lf 13221568645) (lf 16844832790) (lf 13221568645) (lf 13221568645)) (lf 13624713411) (lf 3244351) (lf 918833288486420532)) (node (node (lf 3825393673) (lf 1130522265537675312) (lf 3825393673) (lf 3825393673)) (lf 1513254010252525584) (lf 3416479) (lf 864793389747929146)) (node (node (lf 12483657899) (lf 76972122390540) (lf 12483657899) (lf 12483657899)) (lf 69825364451415) (lf 85769960849436) (lf 112158239834188)) (node (lf 31339772698647) (lf 2007277) (lf 8456536104) (lf 123153356243040))) (node (node (node (lf 221195) (lf 138002668584986) (lf 221195) (lf 221195)) (lf 14362927298) (lf 3244369) (lf 98964503199796)) (node (node (lf 1843357) (lf 138002265882686) (lf 1843357) (lf 1843357)) (lf 1744981) (lf 116556286296071) (lf 963872581952913466)) (node (node (lf 130303739076749) (lf 7969822183543728963604) (lf 130303739076749) (lf 130303739076749)) (lf 13208400242012121219110) (lf 819754091852234792) (lf 116554944168020)) (node (lf 66524279136309) (lf 3293443) (lf 8264979109117012951084) (lf 134699301421064))) (node (node (node (lf 1140957193) (lf 1103500666968145956) (lf 1140957193) (lf 1140957193)) (lf 972891882010476680) (lf 3318163) (lf 918834385582129206)) (node (node (lf 55528894308389) (lf 138002668830800) (lf 55528894308389) (lf 55528894308389)) (lf 52232641372183) (lf 774704905868115996) (lf 102263038083130)) (node (node (lf 35737416605737) (lf 6308741142) (lf 35737416605737) (lf 35737416605737)) (lf 974899) (lf 102262634922024) (lf 117654455795798)) (node (lf 8120639529) (lf 3293467) (lf 954857685714108460) (lf 1130517864806744072)))) (node (node (node (node (lf 1597603) (lf 1130493676355878932) (lf 1597603) (lf 1597603)) (lf 11732696719070832541742) (lf 3522869) (lf 819754096281436212)) (node (node (lf 99516339626117) (lf 1130512369530224682) (lf 99516339626117) (lf 99516339626117)) (lf 1062963875027648652) (lf 3391859) (lf 100062672486454)) (node (node (lf 26940786663433) (lf 666609714825691148) (lf 26940786663433) (lf 26940786663433)) (lf 15101272279) (lf 954848889621086236) (lf 105560230641728)) (node (lf 1387137825643986964) (lf 8121147447) (lf 117655797940264) (lf 7114375258))) (node (node (node (lf 11074183301) (lf 138002668584982) (lf 11074183301) (lf 11074183301)) (lf 55531042086981) (lf 3547567) (lf 954862085505450036)) (node (node (lf 5973155849) (lf 138001057824824) (lf 5973155849) (lf 5973155849)) (lf 15101206733) (lf 8456044555) (lf 864793391492759610)) (node (node (lf 26941055131685) (lf 6789149493632830849036) (lf 26941055131685) (lf 26941055131685)) (lf 1843297) (lf 85769960898588) (lf 1008918475173527628)) (node (lf 93696104730989123407855654) (lf 8523604031) (lf 8456585256) (lf 8456552548))) (node (node (node (lf 42334217805837) (lf 1130494776941264932) (lf 42334217805837) (lf 42334217805837)) (lf 1712327) (lf 3473749) (lf 8264979114614571089974)) (node (node (lf 1335331) (lf 16845094974) (lf 1335331) (lf 1335331)) (lf 1531272257522515988) (lf 8053882891) (lf 102261695660090)) (node (node (lf 1062946280693858444) (lf 747687700647411734) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1630363545429098538) (lf 1008905279020367912) (lf 1008922872817385556)) (node (lf 3825655849) (lf 3227913) (lf 7527136367765052981292) (lf 1130494775062216712))) (node (node (node (lf 5435957257) (lf 137999716040740) (lf 5435957257) (lf 5435957257)) (lf 58829979607107) (lf 3424613) (lf 918834387998048310)) (node (node (lf 810742502000967812) (lf 16845226078) (lf 810742502000967812) (lf 810742502000967812)) (lf 135254427492562) (lf 810733702887145500) (lf 7896161332227578953792)) (node (node (lf 12953460909) (lf 7231952430489609371686) (lf 12953460909) (lf 12953460909)) (lf 1666396739890462770) (lf 105559156588584) (lf 1008923970986836054)) (node (lf 12886417590) (lf 3162407) (lf 963864886311043116) (lf 137997836992520)))) (node (node (node (node (lf 2483101701) (lf 1130514567077117972) (lf 2483101701) (lf 2483101701)) (lf 1441187619047669808) (lf 3522871) (lf 7527136372163099492404)) (node (node (lf 954848892909928580) (lf 138000118562858) (lf 954848892909928580) (lf 954848892909928580)) (lf 5302214727) (lf 3252619) (lf 100063612026934)) (node (node (lf 31339370061833) (lf 7969660049559096819724) (lf 31339370061833) (lf 31339370061833)) (lf 1558297154224275530) (lf 85768618590236) (lf 105561572851776)) (node (lf 101716973625493) (lf 7986798679) (lf 8456454184) (lf 8456585306))) (node (node (node (lf 188423) (lf 137999849668634) (lf 188423) (lf 188423)) (lf 14295867589) (lf 3211591) (lf 1008905280631341108)) (node (node (lf 10404369013426299748362) (lf 1103496270263746616) (lf 10404369013426299748362) (lf 10404369013426299748362)) (lf 6107603027) (lf 98964099989515) (lf 918836586618650682)) (node (node (lf 1351106279510458404) (lf 909804096851623948) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 7181475939) (lf 864785690750451752) (lf 112158642585676)) (node (lf 1107986675685277862) (lf 1040481) (lf 810742498980167724) (lf 8053932134))) (node (node (node (lf 112711552966797) (lf 1130504672546062372) (lf 112711552966797) (lf 112711552966797)) (lf 1712325) (lf 3408215) (lf 837769594705231926)) (node (node (lf 11208532131) (lf 1130517868967493702) (lf 11208532131) (lf 11208532131)) (lf 1098997070630109380) (lf 8456699915) (lf 1008908579166224442)) (node (node (lf 7449485359) (lf 972868784883023894) (lf 7449485359) (lf 7449485359)) (lf 15906480301) (lf 837769590141796392) (lf 116556689080404)) (node (lf 4362543157) (lf 3162383) (lf 864785693300752428) (lf 1130500272620437512))) (node (node (node (lf 1812127763) (lf 1130504672680280102) (lf 1812127763) (lf 1812127763)) (lf 13691871426) (lf 3359079) (lf 954863185017077814)) (node (node (lf 98967590576260) (lf 747672307484508168) (lf 98967590576260) (lf 98967590576260)) (lf 53332287348821) (lf 819740902544556060) (lf 963875881427320896)) (node (node (lf 3959857203) (lf 7969822193439333613606) (lf 3959857203) (lf 3959857203)) (lf 2007219) (lf 105561169854504) (lf 117655798054998)) (node (lf 1414164371814629402) (lf 3162411) (lf 1008900882584829996) (lf 1130493675819008012))))))
set_option maxRecDepth 524288 in
private def p16455 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc94193868907920bdc17d8077133e0954473420d87020eac1c2865f06520cbc32b8653062e0bda0b9c38707020eac1c2883f038e2204445817304120c74442899f0502220c17d801705de04cc43c81fb0ca608343694209875628ec104820d0db505ce4458a0511020e1c1c081c7107e013c01e83ab0d5621e4099812f002e04d41408885063a19840bb887b00ea05740b9466187561984383820f0d591aae4458881107e0e041d5838503f6215c35b86ad063a0cbc44289cf0d55215e440816311162814066885710f60884057887e90af20fc027803d00ea05cc09a8139026e20044fb8856919707ec108428f803600740108809051e232a510c3ab01ae0374510428f851e018a526c8a1084621da517c117022a28bc4214a4b82c605644514a49854623da523c16b1141291644981ad1121290e46781ad117929064f1810910b128fe4678281147b005c08849bf835226fa51dc3ab0d22082c32a4a3980da08541f28a37891e10c2501c42311260eb40a6836711b20d4c467827d14060a02519c06d07be12ac20481749463086409a8178944b05243fc49db85420a9441a899f106526e645181b31051205633486b288070f9c093846f08051e261d5885b13b6223a219c433042208540fd86fd87722152219c43308de0f9c03686cf8552271233dc67b10a9108e07084228cf707ec45041498756052409743d9937228720a5c3d900d903de019814b01c203da32dc88f03f6228a211c3ab028e04c21f4c2c3064a0c82094c3ad0756047e099815480f712bc21140478cf6205451888210252196c1738a2b0c2a011c421811f108a211c410815d0cf6205408e883d006e067c01e81a903f2086437e86cf042a10bc24f83e9062a02a403d80a28dfb289442346cf85fa0ef4325879d1452105c18a84370ece116c24c465b8cb61e1c1de87888cb728cc410885304b60bbc425412981622142023c67b102a0f443e880470c2a0e1c1c082210381011e5158047108e00f432d8179026a20841c083ab070a278c429884113ca058c094884b05f60bbc37e86cf04161e22094c99f109a0a8403683e1095a100409480d7021528ce5198850946b11bc1ee4a3381622082511c077144528be41e814d829a05e2511c367109d28660a689f68cf719ec3e88821015a09b4428499d8806002c23783ce8d0b20e41dc883a8c2b18545178815133a211c1078a2f06f60e1450c876905c20c5434280a710412866423899d0cd2288c10780890a72034c34bca190f89185651788150c2a19ee05588208c2b1f445178a2b06f60e1c1c2804b005a00bc0d282e30d2e185433d80ef011a205a342c685041e1e22517c8470cd2288c5158821145e28c61e887d0945f02bc42282211086047441e89f9833e07d24cec3ab13f22672516c11d107911962578464945728ac2db4453895e114a515c3bd0b6928a60bf8192944f05fc0ff4a218266224a334c219075619a4510899c94470eac5114a2590aa26741dc8852944719a435949eb80820eac4e5810313d6210232dc83f108e0e1c1c083ab1042071c0d9865b0cd319a4104820f0e3d19a6352820b0cd12886106865a943f0eb415b8368943b05fc0c84a1b877a192a50cc3c30f61285e1e287c4942b060410781fe942721041a9884c9337266c3e84a05854a0a845024a1189e20ef42774a0f8026003407d4a0d8252276603689d90801281e1e285e293fb281c4fe8802941722644cf88969413127c1fc47d58226045c3ea4a07827a04e442c43d7893e0f5a3f5c7ed133e1faa502c885133e220a1e4c03f00da0f24054442189621082501c22f052d0a364cf827d10160a3446f4a018e3a27fe1de871e93fb04dc3ff49fb910a0d3446e49f9877a1baa4eac37713aa11ca1d9c3b30f3d27de019806087b30f7c25583d893eb00a403049f3805200ac06549f185460a9c46e49ef893e11024f6c0410086220a4f5c0d7026527a611482ef0499279e028813900e2000a205c99f11c50ffe425899f10990f46015804a87930fa424f83e282e701b41f3815f82e60f44205400382be05c44e48409000600fc02183c9104e20cc1ff899f02520d4c41a49e5809e014442049c78192271a4f1c3ab13c3039409949df9392271447b49dd82ae276e070813293b312b41f049d7805a012a4eac4b10929274e146827c93a30f441fd49cf933e0bea4e6c02900951216257848481ff0fec03683d107cd03e607c800f01fd272e06e8102939305c4036840909560f7a4e3c03100c1271615282a1138723944cf88ea9383152c1de854c937f21dc084c0df021126f606f810a883f0e3411f82de87a70f4c20f49b5936a10824ddc0b9018926e6251840f895e103a4dbc38f0306068a20cc4b1083126d6258840c89330afc16b41b9814e06e2231c49906ed0fce1f98455894a11521f8c46309620fc24d9c32103fe10a62358471085126c62588462935f02e410049ad88a21176258845c9357021c0c949a987e610462528410934f0b0c19049a587460c1c4d1c0a705e1268615e82d481c7038c0708206933f08c4140409d813a004c07e43f787ee12ac20442078756081a166c1850341020e04182cc933b0eac376499b8fda0c743fa42f584a20bd24ccc38506fa0ec24cbc4a308eb12bc23a499584e60c8a4c9c2c7059200624c8c0e50221263e19282c3063d) (q (ReplayFast.packedGroup 6 0x209c44f889905de0a04112824884ef27941d582770db602fc03f868484ef19ec0fd8827113e0ee417783348423093405c800113c62794001810502e20844128c3850702091c17d83ab1142209c07f889e849b000410e811982320a02108c03d00da0f94247843107c212b4200810b021e035c0d4812714620842116c00f021508ae1c28381048e0bec1d586db0da60c741778834843b00044f180478ca6011a109c35304f506d6413889f05de0ee418e833482e3058c5234119802e042a082c2a7054a23da001c003114600044f18003111e210c0fd83ab020a229c4cf88a9116600261a983b50dd9001e0b181fb000e002405f82770255041600188430002278c44781fb1166091c1c083ab070a20a417d88b101ff0bbc1dc86d2800700044f189e502e6000c42388d91126235c417807f02320412001c1b50002278c0b9822b00060a8c07f40038002278c0b981b50456279401e806d07be0f94255848f081210c400183b910a6227c0fd82110352042410e8872800700044f189e502e600f403683e5091e10c40da82130006209c0fd8820800700044f189e502e600f403683e5091e10c40da82150352084c1ef84ab081208ac1d680031482042408e815102e227f405589c71031000e00089e313ca07ec0238125021228b4001422b8002278c4f2803d114219ec47b89c500da0f7c1f284ab091e10242188211137e087608e813702e106d600089e302e608740da40ff855203fa10fc1370ba903fe15380fe841b267c47441b593c6279442388d91126235c417807f020a0d4c18e83c10f3d041608288cf147e267c0d488cd05de0f220d8c9f111ca0a7c47541af87be01b20bac9d3119d05ce525815d1125058615082a507fd041615082a5119e267c46640ff881623a2054c89311320ee418e879a80370d4c36b4001800200f41d58821104a20e4027801b13b602a44138133002e03844118115107605a408280ff00ea01bc5128828820b0e041c2834d1066093c12d82f681ff03fc08240a9800220ec000882502c220e44ed8821015220d408cc31d017b0d4c1d940a980362084027803d133e09f41408833050600540088225045e0d344188021049610f421f8441095612b424f843907960f8c11c800b00da0b3c03e806f10261fe4064809e80370eac06b80dd0266209a000c387070205cc000801b0366071c08c81af036205d403781b3015202bc0da40a980fe06cc0b3803d075602f40fd80a90206035c06c81330f122164450880307722864066866c81530fec1fc846f093e0fac21780a9042a0cac197866101a21a2a0bac1b3023206bc03f804f02ce00f405781b502ea036408183fb07f211bc24f83e707d610bc03680a9066208520dac3ab118e22c41108661098e19420d8c1730002006c0d983870702071c08c81af007a01d40d888f7009e059c1d581b5113e07ec2af41b5875604cc0978017026a0a044e482a311d106c601e81670366046403a81af009e02f40d883b9055228e20d8c3ab13be19ec09a812e835f059c42989eb07f2127c21786fd042904660d98167007a046408b8115035e214c4228843107a08842118a23098610cc42041af822a045c08c81b302ea0c9c4638221116105d605e81fb0f1205d411086610cda02e419484fb019e198a0bac8910846217a05ec3ab041a195200dc17311ae211c02780bd0232045c08a88b71146088400d40bd908e05cc1c38381038e235c0008657035e22dc05e88d9108e013c510803d02d20aa40ba89b9036204141fd846f07ce110c036822d00de233c404831d02921c0c1a9889283630d34466899f119e0c742bb417582d200f403a8a32817b211c027803d0756033411089b900ea056c46c82a9139204d4097889313ce04dc40489f710c500761fb817480030944423804f04a208640b988d70002045c08a801b807a2884451886302f2108c0a68a03026a224c40488d902c201bc1548a0c8003094446b8173070e0e040e3832d144201fc027803d0362234403b829b00da0f7c1f083e3095612b424f83d507960fb422283f9020a23641a688cd133e233c18e80bd0182006c0008048803700f40058279003600741418063101106c632b81af036a06c4510807f007a08ac08283fb08de110c11688cf05420c7410f422d933e0a04466822505de0a94126422b91b20d3412b88cc843f013c01e83e7079e0fbc03680bd00ea0304147821f001610d4115822d092f12bc24b83768caf288403f804f007a0cb408183fb08de0f9c1f580a901620bbc46a88cd133e233c150831d00da1a4403b832b11a20ce4345432d82d22362128c21902e60e1c1c081b3038e094442983270659131e0278167007a0eac0fd80b9113e04cc097814901ae04d4407810300de007402c8a3507f50cb61d5856b0416157a193c04f02ce00f408b8115116221cc0bc8423029a04d41b3889f101e23dc47680dd03f601bc14e89d9024d094633481b31476059c10c83270dfa00f41d684c704a20bac1778325065a21444258695133e195c19c884d00da09cc1f18677093e0a4c1fc8a2f13d50946263803d07020eb41c2868905f6267c42682a104e619dc32b806d07920f8c002849f07f2040c517829504a20a4a32bc99f00ea01bc42187fb0292194e5098854864f28ec1c08385009e01fc18e820d041602e427f80cf0d2a) (ReplayFast.packedGroup 6 0x275c06e80ff801e00a4094813081bb000402587de8047006c1c38381075a03340e3802300b6275c0a889f481af223443b80410226272205fc3ab02ea196c40a40bd87561ab4359831d06a623da03ec3ad07562774097406d83f6013c2008009024e04e440840238036008c0368117017a01f2011c3ad02a60e1c1c081c700021f6c4478879113e209c18e81b30046170a05dc21b0ca101b60fd801b00d6013c1d683ab02a602fc05d813900e2173425c85d1063a09d4445806d01ba100a05fc0010756266c09587c8817b07ec00083ad07560e143ef88b1063a275c0a8885b0b9a04ec402802900ca271c1308269083e206c45288af05a61b0a054c3e500d901f61d683ab02a60a4c03e81fb017602a445588ed02720c742e640bb875a054c1d58805101e0c7401185cc81530eac14285cb0d7204e418e88b080fb0eb40a9888f1006227c44d831d050a1794011c9d713f9006e000838707020eac1c2801b108e21343e8883f00a601040b3804710aa108c0a4812f054620f43fd8135004601f40a58073109e214c1dc8269038e208442882f703660bac344407d80021f44143828510920984427401b8002006c03e816480ff0d4c40a407d870e0e040e3801b04ba016e00087d70f9a1fdc4cd87f5036606aa00dc04f13da06c400d88cf110223644668a2104520d34417807f00b60d4c44980bd0846218c011800b079612b421f89e911ad016e0a6831d11ad006e1b38381070e0eac00d888511d627ec0e388350366196435081fb0416226407f866680370e1c1c081c713da013c1d683ab003602a42118149025e04cc1498209026a035c03f805b036a01f418e80bb035a0464110887e815302a444f40bb875a0a4c0d988370ff220cc14280bb069a083c39f407d8292048c03e8211017e0834443407d80fa1a32108c34d11be202c106c2850ce60d8433b407d8d3a09cc338405b809e20ec477807d149a239403f805a836b23b44718873101e016e1148023050a01cc02d800b036a0f6a104c3ad05260eac10888370ff20a1435c8731041e19ba0a5c14b00b5059612e87e6803707ec1c38381038e0e1417d8165063a006c47b41ab87721a420b2c3ab023219543658221014e20940d5882c822f0e1c1c081c700020eac3eb87cd0fce266c08b401b86a6006a054c8a1112e059405441759152223c1a988b282e714fc29e820b0a9905c65258173111d0596450834d10f1053644088d9119a0d343cb412b8272173208cc2090cc1001601e8004822f07ec0d98654820b0eac0fd83b90db503fe0bb812e817f21e40a48800817b20240a4889281770eb402a828505260eac35e86c106c21aea03ec8a10292204200ec04f003901ae0ae816710f5007603f81b30791006e44588f70756238c1a686e6800f01b41f3846f09220d8a002c117003a272a001c06d07c60f5c0244001800601bc03b80010ff6213c4e9821c8003000c03b806f0756001414680070176000446b88e911ee07ec00d40018176001c001806f00ee001414683ab00021b5c36d806b077201f2035c0070756000436d800300ee20ec477806b0d960bac19588f506721b52035c00300ee0014477806b11c90006000800300ea01dc05d81fb11a2278c1b3865a817700040018077000a001c4f18893112e209c44f88a111360ee405d877505d6095444e40bb8002000c03b800513c6226c44b806b87020e1412a82f6800f0014001807500de01dc146800711ce0d9c4544007863a000c03b88ed00ea0d9c4584005800601dc037800113c60e041d58385048e0bec0028007017607ec36b86cb0db602f41a983b900d602fc41c40bd91ee0bbc41d40bb870a0e0412382fb11ae20bc46c88d110120bbc4e9807d0ee1001e1c28381048e0bec4498827113e228417783b90ee900161c28381048e0bec001807700de01d400089e3000e02ec05e81fb017e01ac18e8005116102fe05f80ff101e274c47640ff875603fa05fc81113a623ba035c8eb11d20ee411540058002278c001806f00ee001c05e81fb017601fc03589e504520c7447b880f06a600144398a19019a053205ec8d711a2202418e8174817708443fc89d3106d001e44f880311360c744e98898800b00f400f80db133a04aa001c0050006212c4cf821c80070014001800113c6279401e80bb02ca046403683e107ca12b424783ed08021114218846d02e2267c1068105000e01fc05f81fb11ae02f446741059076041446c420d9126209c44f88a107720ccc1e382150e0e088452241719066225c466810580fe07ec05f4007905e20d400382128177001400089e313ca00f408281650176046403683e5091e10c40b8899f041a07ec00488e90772085c0d4810e801307ec1d58008842320e418e8834841b23dc18e89c282e3278c05d81fb11ca238c18e83b911ba085c14081a9147905960b8816302ca23620b8c9e302e2224a0dac49f0799046636788e314920832082c8cd11ae267c18e88ce8177282c18e889e800b0014126407d86a6233a002c005048e00044f18381070a235c44988d900fa20bc17d82ef119e0d4c18e877080fb04640004005820a00044f189e5007a05c403683e107c60f94256849f091e0fb4200844108da093413b8211036a02ec128800500fa01fc0938813026a26f44e3882302761fe20dac00113c600f433d81fb036a))) (q (ReplayFast.packedGroup 6 0x20e041838a8923022427b448f877a1432244c3ab07620dfc09b4483856a100223fc3c1078a1bba22cc4590c820f0431244799436193223bc7a7077a1e92238c6e1077a1b7a237c3c50e1511b64d4819888d70ef437c44638c6e0ef431a4461877a1c5222cc3c7077e18aa226c51b077a1462224c757077a1d62222c3bd0a51110631f843d877a190221dc375032510e61c883970c3110de3148215877a18aa0b1c1630429001603a800487f707b41fd4335857a0cd221ac185040d08960278051044910ce078814288630c6419d442f811a0d8a216c315024d10ae076812104f211d41fe44278026003407e4423830a04da156c237051d08e61cf839507361f0a0b3c763046e1cf2020c0d902ce0102116c0e101f5052e01a8060804b0a2401280730532089c1168203087e27bc0a5844f04720c34156422d851200940398303060e08e411682ac883f0c0c18383090ead0bee1be837905f5107615f82d4882f266408c440b88b606940cc440981e2101e0cc83cb0695100e207819888030d7c02f829682b7056c0c843ff84d209e21fdc1e903be156a1fcc17108d10fde0d284a907510fd602b83e687e70eac1d8436f867e0d12172c36d06de0b921f7c3a505e50fb60c4809502710fae1af805f02a50f9e06383f305b10f9601a806887c70cfc1a3826984d211f21f0c08906c50f7e076834a827b04f41eac18f05a90f3e18c8126879b0d1c1e5c16508250f260be89aa876b05f40c9424b8626092a1d9c0ed05410dee139835486ef09cc18f4365861a12620dcc3a303710d8e15e830305ad0cd61d180a70606022417889ad05ad0cce19f8125065b09cc1ac4327857e0c3404682e585ae0b8e0c982e1834a116a16fc2c313290b3e0b88426859b05941a242a381da09e2150c33f068d0a7e1c783b081cb0394085429b806a01920bcc22102f1086e162821a851f0cfc1a4428d923e02c44854285806e028a13dc18b040d09e619e834684ef0af417f82d6829b053423940a588ea0d1a050c0a5001a028213ac1ad090d09a60d2819084c3114c23a834506e20b52128c185027109361d281c084970b140974249936a28a2116c14b089908ae04c8138845305dc1b4422582fe0802096c0e10259087e0298051043b0cfc1ac421b813204ba10bc2bf064508560fd8216805300a4031421386be0a52108c38d076108361ae83b0841706d4233831e8413060c0824081813e02940408104840b0c54162841e8407089c0e341c586b60ec20dec3650761056e09d840c829f053c1d84103837a0e0c0e2400582b6001200ec1670039027601b809c809300f402440418082040a021c043049501660268058838f010c12441078082041a0dac4a508c506c62528460835f129420e41ad894a11da0d5c4ab035d069e21b842a834b10dc20b41a3886e101a0d0c47108d5063e238845882eb11c4224417388e20fd20b8c493091105962498478827712c409d41618962120a0a6c4b108fd002e256800a829712b421d4149893a0dda09ec49b06ed04ee24a837680170f2c0054139871e069209bc3ab040504be1c682e082570e341724127871a0b7a08cc38d05c5045e1c781a282270e3c0d34105871e068207fc3ab04090376138800881b700043f540d7871e0b3205fc0010fe902f600087f2817700043f7407f80021fb203ec0010fc501b600087de80d700043ed405b80021f5a023c0010fa1006e15a82908013006c4f180470012006c000807f0fcd002603e81fb00d6006c4f1838707020eac05e800900da070405f80d700b602ec41a40d78756232441d821b035a194205dc8bd148602ea036c37b070e275c025802b034a07e2004c0bd00fa07ec00d89e300d605c41bd8387075a0eac10c822313ae012c0a8802b005227cc0d281f50352232c21684ad001222a440f880d13fa030c2744009801222cc43b80db00d902f600d89e3000203743fb407d80d6006c4f180010fb6226444783ad13ae012c0a8802b005227cc0178819100627f444a829501860a1c275406b803601ac03e807f845a012a03ec0010fda00243fb406b8036278c00087db139a006c00089e30fb6275c1d6806b0036278c40180010fb622641bd8387075a088444889d710b20684025802b13e600bc40c8895052a030c0c7828709e901ae0aa81788047037c07d401b80462134029801b108e20fc035807d108600043e883ad0756275c06b883d10820544089813702e501f6421804110a6058400087d10432275c41e8113022e27343fd40238036008c467888111ae0c7445180010fce275c431811301ae228c43183ad1126054409b854480b70eac0fd807e8047006c00080230fda23ac47483b901ae00043f689d700b5008e0118001017a01f43fa80d78756275c07f804a817b008c06b83870702041444f81fb06a602f40e38668820b008c03ec387070201f206ec0010fb6266c08287f481af0e1c1c088f700fb0c740e381188047006c035804f0002086401187ed110a22a447489d700821b3c4358113022e2734406405b90d622a41d683ab113205440fd821e8047006c11180010046016c3eb89cd00f9016e06b80dd00fa2734000899b0fea0ee402d81f10b3e03dc3ea4117827a01c44e440d781ba0864035804f00021fdc47b89d70d9e035c4e6881081af21dc038813d01ad037600083ab0fbe) (q (ReplayFast.packedGroup 6 0x26da17cc38907060bda165c2cb05f120c60f889b6905f07c41044003807a000a416c17f02750d460a683508427017c1094829872a0ea2413c3f71451209615f82d8904700e4051432b86520cac3c7478584fa002211cc2390f0915860f781db0ac104fe092813e904303840984813877a204a40fc1d703c6185a40dc185022d07d62bb842303e9204e0f381ef0ab915960f7856482af05dc0ab471f8aba0ef42ad46f785020022359c6f70c1d0fe61fc86b30ea10fee1fd89508d6f1adc092871e8c9703ac50e461b8c36049432546f78f8a04943774091812200621b6c1f7020906260c3818900310c9e0ee83bd064d0b561b682d486570cac3b94681822604e40c181f68cd71cdc13987908c57026408941e18dee204a0eec62b03c20774327462b8e42079c31541e183c21a021fdc96d01562422193c32707f6078c2bf41d38cd6074c0f485688cd719ac0eb857e8bd70e442f548198b4a205608087aa8f0b0e4c3c2470b8e1618460f386109027204c37c46f7861e0c2437b481386061bfa096c12d086918660ed86189023048c40840cf819e0522408c27106b1203e30480f10c8d203607880ef0a950d5619f83548fef0cbc3fb480189460ea23fbc2c313451276161849c8feb034c0a446fb8bc20f0430746d5871e1bea312c0ed0b7112761d1849c8bd70e6c1ce8686893b0cfc3fa4477857e17aa1fcc2bf05861d2a134c3090eed056e1fc89948293052423b83c302b5062e182874882b7170c0a4c50d04d2052419f849d026e062c0bd838910020ef4300869501e2073c3128233024e0c540ad46258fee0642134c149067e127409b818502f60e242ff863f01e21b5424386fd0e6a1e3c1398624829320040a4849d026e062c1bf817b077a112430086950df603c40e782690e6d200609b8185098d127624e850c8abf03c42af828e893b0f0c24e8149026e062c0c28800893b0cfc09b818b02f620342e385f70bf20e8c24e480d826e05ec0c2818b067e05241c4880d01e21b5423383bf0e061e2c4c786fd04e6172a406c6170c720e8c31d849d864a0b0c24b845f1349056e24e83bd0efa1f6c34a82c302b5202e0fa822280370d6c11f801a90130c3c22448058aee1a52401c3010ef915960ed856490030efc16286a70c9e1f14307817d039a0cfc0788191082605941a48233085907760ee87208ff7048c196470b89f60c9e1fd86288293170c19385ff084618fc07887af067e1ecc38581490aee1a4a0a4c17d073a05240d2819103961692193c3bf064e15dc35343278e06108c263832708911fe61ad829682b705f40e7815a8f931f24206467381e219ca3fbc3cb051d195e15e82370606195a1eac237057a0f5415647f581e205f409d87f388e60a82339c6730b811fbe19f83568fdb050c383c1a308f90aee15d849687d303c41f1434f82020d3a178c0a707460b0c19283e90e0e0bc23f5c3f906a91f9e16c849306dd0c9e0be81cd064d1f8e07886668c0f0cf4303470985860c9438483e88fbf124c1a547db8f220ef438147d78062028a3e8c2bd02791f36383898e8f9326c4190469782fa03ac34b40358ee200d4065478985860c944d242e3811a0b8a3b8c065019518460ed854f03d61842386c3110eb11c2e3c782bf0ead13ee0f381df09f51a861c8839707261a82340c62b03d6157227dc4fb0cd50a561408294893b0e541cb868085770aec1ba849d02311c2623381b1134908be117827e8e0f06c423347038f1e0efc3d04329865e0ca43bd46fd871a1bee1ad83f28dcf0efc3d546d5882206b40cb86d506911b5e15c84308dab08cc04281188da70f340cc46cf871a0fca312c7b30c4a1eaa365c35d07e512261ad84888bd70b0c2f546c386ba08a235ec16d06d11aee077885c87ab0f5423d46b9857e1ace15e87728a7f03c4077853e8d5b0f0c1e28708826704cc1ad827c8d570f0c3d3469d811a0b5a34bc1cb0321131e21e84c68d231ef4346c3c10e25098611b82608caf195c22b82d48a1b1a5c1de850c8d17022416b46858a260ef428842db85b611ea33dc23706dd19ce077854c8bcf17a41de85e68ce308dc1a2466f8c5e0ef4316466982fa0e8409d466782fa0642331c3cb033113a622284e88cc30cfc1e641dd83ba16e2171c2e3085d196e1e087bc8cb30adc19d465782ca0dba32ac03300d109a613482ac8ca705f40e781908ca3183c1df85fe8c9b0c0418587768c4b0d041b083548bab015c145443d878610f22e8c3bd0ed111161e184448b9b06940cb45cb8e6a0efc3a245c38f7a0efc3d24577831604da2afc3cb032d13d627a848f878a123a29ec47b08fa06940c7819706ea0b6216dc18f05b511262248529877e0f0c3b5450d877e1eba27dc1cb0afd11be1e1846e89eb14ec1e0850a89d71bcc1e0874489d314ec1df8526898f193c1df863e898703bc13c42ff8f4a0bfc3bf4207846e2682099c13307e60dfc10344b9835a0a3a258c2b70802098c19d44af895e0f041de8704895f1c1c1e287a0885310a41004133891204ca235c4af078211aa257c6fb078a1daa256ca010782285a254c4a909570f0c1e283bd0e1d12a625483c1078e1eca254c721077e1c3224fc49f094b0f1410a449f8c9e0f04314449d810a064a24dc1f910b9125616c8493831e11ea099c133002e0a021c5c4a3081e114c0c9837505ad) (ReplayFast.packedGroup 6 0x15662d681e70ab11f3e04288308df31be409c47cb81321be4115470181321c0411547c786b60a7a3cdc70102711d1e187808905b51c2e0448940828b015c0a2470786062682380c389025d071e14c81c68df30e2408c46d3813204aa0eac1d512dd1aee04c81190712045a355c35d053d199615c8368859b08dc166456783aa25b20b1c47308fa10840d181a502c50f4e16183d28723022412242ef877a1aaa09fc1a3027d0bb61ca839085d70ef42d341eb863204aa0eac1d505de0bac4c441d593160bb44c641d183a21a642b381eb0cc907460ea85ad03a21c4a0eac1d903aa15ea345c35f03e51a2602781aa87b30f641d4467986021574339c0ed01de170231cc63906060c3c34346398cf20c2433e42db846e0b6c33842e985d20bac4b4414b8526052c148463584d60a5a319c8fd0162250a1f5c3eb0a36021c31b4629858a049a2dec1731375157e4268089010e18d228ac5b9077e1692170c2e1032d0e461cb83910d11142e1df878a8a0b0cac3d041fb86b607ea276c1771069055e1ae815687af03241eb44e786ba047a1dcc39b0fed0c060c6867284730e4411c40078772001a166c33d06020b3224dc35d042106de1d081b6859b0b344d04497830206e2248c35f07e50bd617a8126890310642284207846e081c166c2cd08ad0fd611b82bd01120fd2221c2b9063510ce187874c85eb0bd419d41bb8202029c0dd44278302125a045c0f108ea103c045834687fb08cc042855e87b7021c04685048027003c009809e86af00dc01980ca859f08dc3f34071836e01c41a741fd86ae0b3c0fe43d78062018a1bfc0ef0da50d9e1e1873686530cac3d9420384060ea2052c0a507f90c360c48138854f20dc417424d83060932146c0ef0b3d09260f2859e84070e441c9879a8367107c0d9830f06221d1a0d9c41f03661dea0f9c2b3052d06ce20f830d0e9505a60bb822282c705fc0788847024a10cc06181968217049442040d98602081a054c11900ef08cc1a5403f81ea026c09c401d81b2248c47c828d0152242c4868921122e00fc4888077003a0bbc12d891a81530aa4490403f807e02a403bc07500ee042c48a40a9922e05ac49083b90552243402780a9146e043c07281a902c6244a085c3671239036612e891b01b2248a083c3bd06510366485826512320a9c0f98203088627444eb804b121e003c085891102d20d3406c81070366245a0f9c90b05da09b448f41dd8492289a08ac105136e03fe01b809e8147183c300830b0be501be32883bd00b30f0c30040498df2142c0478628807700ec276808d09cd00ee04380890b79007e16180fe801b05dc00f848102ee0124006826d0c6100360bb838f00921c2c0f9882b001a207401d82eb118901261c7817703f20de41bf81c0801b00341c6838f0145007e1c7817703f2007c006838d071e05dc3eb8515064e18ca00fc42700ee0d74037801f071e05dc09a81f9064e077424d805907b60f5c0248115092221f224dc38f064e07e41c680c1014218e2213c38f02ee07e41938367117d0a161e185a080df01bc0068177071a0e3c0fc8327050a18e20eec38f03f20c9c403406f82ee010643a887110c20e3c1dc81dd093500361c7817703f20e3c0bb8327001a0e3c213885d003e1a2c415801306f20dfc1c681350142030406481c1116a201c088806f00b221f41ed811503662824020468b801a05dc1c7832703f218e628a8633815620aa318c38f03e61c2c4604515871e07e4193881c801b00340bb804b0901124607289bd02a912061c781f9064e1f821f5c08d011213e21eec5510a7e15ea1e9c0b913650dee139805712790c7e1a0837a85a7015c49c4245857a0c0416b4191857e1a2a0afc319025d03fe13987eb063d03de0a28707069102d605a863481c30ef438040b5846e18b2045c373032101c61e9848080770bf401d830f062202cc05a80710116038407b88510a2903de4e6838f01a618e40fc880704d6097445f8025117503861c6838f0eaa162c077863281171ff407b4071816602b43e5403b816602b405a838d071e124416988530b1e18d43ae80ef01161aec0388631044203dc3f487d301f200ec07e801701c20fac12240f78096275c017886480e308641c6838f0c6a1d742c780ef0ffa1f843e982210fca01c407b87cf01fe1f62038c7dd02ba0e3c1c686350eba163c07787d301f204d406087c700e201640af83dc8ffb27344eb87fd04d60974436802510d11aee1c781f910550b4e1c6838f01a618e40fc82d30fc2163c31a875d13ae1aea248c491109d18e61c780d303f218c645c82650fc112461c7830f011a124228ac38d071e18e41878515010e18c2334c33d0cd118e61c78639071a1d2c047851c8eaf149c047875690a70e3c186808d0c7d21461bc837d05ed213e1c6838f0c6a021c28c484d8a32023427b484b87821e2a424c3bf0f85211e0bf812504010d3e1d0834e908b03bc0e5817d07c51c5e01880688d63061c08241b7820206040db45df8bbe1c5c09286b090871a040fc4841841e06040fe437785860dda216c2c5085907ee15b829081ff048c0fd80ff0d8d20fe2d6855b01e2152a41dc0eb01da190a2ccc19f0139093e1de859883ff06040ff40a38056028a118c231049d20e607c8023106f060c0f88037022d20d61ae81509067023c1da43838132)))) (q (q (ReplayFast.packedGroup 6 0x17b2178c2f10a9511761e183918b42160c130858a85e316742da84e30b2e15a42b787e50b0d0b7e08080a70e15056e0ad85fe84b709a41e1825b054211cc0b08391061217d436683330ed9096e18487788377096c05b850702b60b7c17887f30832117434787990db21dcc0c083a1037511760b0845d0a4a0ccc33a87890e55149632e87890da10bc637587870d4614dc178879c82b71dec36f878f0f5e149c0ad873484b70bb41d484a3078611d423282c10542096a160c7330eee1e8c3c686dd0582149216fc59d0b2e15a427182f10add0b0605c82de81070b043bd4013802a004c04145198d720b62210c4210e21142611b87068a0f1ce43dc86e30a5e1a643c986030fca1dfa282c5f10e4a015c28c43438f4a1e4c3bf87090d31020e1a1808289e709142ab423184620a42277c39704c1139e1ad82b50c99125611b84950ce1125e3718699092e1dfa25ec78b014e1a9a21fc09b07b50f7638c83c10f850f6e4c9885486cf172c195c3bd06cd0ca619583290a0a0c943c5439186120c443944097877a2002048c09701e603d4048436d90561452175c2eb0b490d561df8692869f076c0f78562845f08bc004405b8faa016a173c2e706271d342b440b78bf2171c2e985ff0bee0bc427740af815e25fc058895c815f02dc057895e85770aec2c34015802a004404f430d8efe1e4c19787bc85cf029c2cb42d18e96029c33e42c1814e1a4a01cc03902250aee1de858884b709e43d4423586820d841a74231846209ba0fbc0f3061907ae07383e2812b07ac04a80f30f350746168836e801712ac00582fd05720cea0e3c30f08d506261d5849a80170f1400589fe81b303bc333400b801619b2067c1890209018e0c081ba80170e5c005806303a20ea4251807b019e108c1e280d881d3264421a40d98d5e1c52067c00b00c607440fb835d053e14fc136807c80c70f14031800b072e07dc0ed83a9094611d424282a106de039c11980d70786033c06c80e903f609c410e83bd0d2903661cb81db0752128c23a82a107861b5c067c5db01da15e2031c00b019e0e5c0fb81db0752128c23a82a101ce1a0408280d7070e061c27380310d3a018a067c3c500160e5c0fb81db07520364251847500f6121415080e70c56033c074c0e901da176413085d681d315d41308572819f0dbc11980cf05060d5206cc39706ba0ea425184750542039c1b68027870e0a7a005c3c5072e18441d484a3090a114c207847503ee0364284821f05420dbc15d802705ce0c4c05083db0aa213cc25e862101d2022411a82d7129e0b04133825b001625344a5843f038d0c4e1cb83a9094611d420783dd06ba0c4c30f42bb872e18441d484a3081e0364283845305760e441edc3db07690e4627983910c410aee1cb86110752128c23a836f04660cfc24f840f02fa0aea06cc3970c220ea42518475081e0f7406c81f70c220e5c1d484a308ea103c1ee861f062e14fe31888c304190f761ee857b0bba1a5c31343dd854214fc1ee80ed0b7503661cb86110752128c2428453081e11d430f846106ba0cfc150836f01ce08cc02f86a901b203bc1da808d0ae9187e1e184590d5a15e4077865281b3188c30f80d90c411aa61088385079d177e09283610fdd0c4e108831311850d56354835b056a0a441388355043a1a541b085de8d531aa437a4811877a1bd2284c62706fe1422283c62306fe141a1e4c2ef0b850dfe0e683c884270adc3fc4071874201c208ac1e506fd02060c1811480bf017c4088212807300e40404855812a0f3a401c3bd08651aa635485d68edf1f2c35b822a8153039c0cf80a882bf083c24b4095848608f404a899302bd155e24c876e84d30c4413445558aae0c2c2aa4683872a0e5c34147dd87561f72326c23f052d00de121803702550c16182830b100514ae1a0852a831719340c54853861e1d7a428c30f0ec9213e3b2830b0f591aee04c86bb022e1ade121823d0311153e0f381db0a9d1a5635b85e285531a54185867e812f04140898097031102460488189022d001e15480068d531aa408586f081ff041408b8a0f01fd10be0c3842e909b0dc41a4466d878a0ef4336484787861ea2388c181024a26ba357c5dd0e22042c35748378142007241ac3bd07861a52415c3bd0eb30f0c2d3474d877a15aa21dc1a508750c163ac83050e99102e1d5840a88c30f14230482783de07b42bd40fb802e004407d481d877a1f4e1e187ac8eab14c430280570e7515660f78558807f00fc3e9418b83161d52403c00f01ea04e401884e68fc30ef41e28580812b026c04a415182a21f840a94433861210ca400c30906221df23fec12513051fde0f883828f931f245144095812a00623f5c3bd0a610b8615e808f05c11fa6125808501890bd616282f48c530c4c31442f586260bd23f3c0ed02a91f960c08323824a0c8a3f0c03301f9058e19f8163068d056e05c82c302b510a60be83fe864709cc16180b908520c8a3eec49b02911f661848395010e209a0adc15b06650bc605c82f08f9302e43e442c9824a0872163c1190df20b2416380f501e600623ebc17f07d11f4e0798992897312e4212442f802604e2205c20d019d077e21781df08151a761af829e827f04fc156426184c22002170c2e10d39124e249836282ab04fc150405f86be017c0aa413f827e11f2048c0970121) (q (ReplayFast.packedGroup 6 0x4743b4833f07d6045208ec18d046e0d2c23e81a50551028e1de8027008a16bc06981e700b70e34365805a80db0f0c37040598fe222b408e886e804f0164013804480b3131c06983bd0c5e13e4322855d008a091c31b805900b70d740bb84ed02ae08444f0802900b601b202cc64509f2091c0c48636804f055c01383d70271009e1ae8026808b0ef40ec80a3008a20bc11e82cd00b20f0c3ee86e10fae1ec2166c045105e07641de86d70479028e022882f098e034c022882f03b20ef42ae86730b82028c130847d0346050c091827b0c3a049423c426184f2192211ec261060208f439382cd08fa06940468198859b09e439f423d84c208f402c8449046e0234204423d81a6098411e87270a260a1618781ec847b0c0414282a9082605941a5823d046e1642154c3eb033108f61ef823704790a162f984f1046e023c20342618aba18dc2e0862f046e0f7c23d818f061e08dc16a826083b30f2406981d883cf1d7c42981e683b301141de87550a62181441786450b5e03ac043846d018d06e62e485e90be6043e18784ee816f08dc1a54045816e20ac05b8045077a06e43b7801304a21c5c17780590fa603b41e18835088a043c166873683730bbc086c3c3106a131c3d680d1860210a205bc6d70089028e27c80570c5d01163508045077a028c1c885af0b2216241858260814701144048045077a1a840dc83c8808b1a8402283bd0b5e164405b8588808b034c06883bd014610bc15c810d10a2214c17e830f0a361c9c022867e83730ea4251847503720a1439f40d181460ef406986a10752128c23a823d08a6004c128808509320b5c1b885230f2a1d1c39840a381a2028c06886a108ba03441de83c3106a131c0ec86008147028c17782a90aaa0ef4427830104f10aa61de884f0ce609e2051c47d034a0ef415480a3098e1f8c1e442d1877a281a0f3c08d03cd00e601c8142859b015c080893083db023c0f3c2e507160ea20ecc39707ee1a5a0ddc1d90c2505060f7854e8237079c30c410583da07bc2c04013877a096c00983bd020a046c0a081bb0bd219dc3938397061e0ea4251847505461cfa0ddc10502820ef41378397037602dc224426f89fe19fc123c747061e0dac13041bb862e10bc1de82b9072e04340dc8851008a0c3c28d4045867a01143a385f2808b040419e80ed00ae0d442158931048e01141f2826e837309841d48997047905061de869b0a621d7c09ec39710a60ea4251845303221e5208dc013020a0ef41e1813d02360bd441a413d8e76144c39f86c10bd21cdc151824b08f61cc404285bc82370ef408283c302360bd427486010f5a043c02b80ed0202019c498411b85ea0f22082c3bd0786169c2d785890ad60e5c17a8591016f0c3c130403982360502009c01302f602dc08282db027a072408980390e2e0b340dc81d70d0e13f42e3867507ea19f20dcc4e30b0e163c2a582e7046e015c494413d837604f417682d10372171c2b4867505be03b411b87de837306e428e85f70b2e0e8c07680890fbe14620dcc1b908a20f842848510837310640dc42d18be2163c16880ed12b10bb63ae877f0a5e125c24083e0827b17ac1db820f066a1a1c33a867d0c720af411b813d067a1a7a0ddc65d0dc61b1c36885d30d7e15bc07682370376029c1f2895a85bf0e7c33e42db820a02dc0098187071221541df83c90ca2044404186930b4a03b440a8956859b1a640eb85ac82b71c9402b85f0820b041405bc01302b602dc14dc3bd04b707bc0ed856a816f061c086817b04b6021417683bd08660bc405b425b85da096c1de84330752128c23a8453047a098428983e10e590a1615185e884b70ef43af87b70b5e1e0429882df0d35056e0098389030e21541de83c3079220d4274882b0dc21e44300877d0172056a11ec7650ebe08f42c841bb8cba140c37186d10ba61afc2b780a701da015c49241058dde14ec3d084bd020a02e44a9415b81da029c4a941058f7a189430740b7859a0ef419184330b2216bc16d858880c70f042dc4013802604140e480630536096c0dd815b060e142a031c0b705da018c142401382720e9c1c786d7002a004c13f8008847b0a8c2f9422b813208f41154333939a099431a42c783da158214dc3330b2e0c1c2d2424389c6161c02b854a847b0d5c3b841f781320b1c121823d003307dc00c40658132032c032829b08c90e462c5830f0721119601987ca87db283c1f6428586660d0c2518465090a0a142a485470a8215141398543131e15121a8c3a102020d4415143a38a4e1d2a19ac75d0a5e1a6419a877e873f1a1c1f084fc868709a41d44323867e0d042d442cd8b1a16ac2c285b1059a1652188c10d02121ac217fc2ff0eb90b061608687073e1a7a160c3a107461e0a031c3a909461284232841900c60b02178c3a90946128423a845305e20c44292847702760cfc303431181da0a8c15085330f2e06443b042f186220bc42f7431189e60c4415f813b032214ac29643118112147a178c74f0e46145c3a486c506461d6a134c3c30ac9018e13483c30bfa17d42e280630b9d09a61d484a308ea03b415182a1108d06ee1a187930dc602e429740b7816e141c17880ed0375096e12d826901da0c4418485f486670c44184859285830f0c1604285850a0f0c2d185830ada0ccc2cd4527846e1caa292c5e504c2) (ReplayFast.packedGroup 6 0x1ed40f181e981a604320f3c10d01a615dc37481e90c8e14d401c8087145210540b981e7018907a60f481fd83e205a20f4c7c3077e1eac0f187b483cf02e43cc410393c207c408141e583e2039408141e38a6a18240f281e30e79079629a838f06b6071436a83330f32011c05c86e883c70a0c02b86d70ec6059c04483e703bf0afc3cc41d987420e643534117822e159a0eac2dd1045074e41f81d3107620342df41d38b5a20ec30141d18cc2065a0e7c2c3065e082a0dbc20f036d070e10781fc83830f3450e41bb80720b1c0e9412b870e04e201ac035025506e635383bf01a61a4a0c4c0ed0ad1058e15b835b06d1045e17481d4815b0fec31980b3015a2402066c329130d00e60668039104e16b40f48712819b07240dc80390199036606c8586808b01142af40cd8ab203342d64105935a126206cc1e30c5903360f186428073072401c824d00720e3c06c81c9037603341c189b7020a02141c081c502c503360dd80cd022e036401c808503060e3c0e481c303820e041ae81c50422058e1fc806302c60624167846a838700e40c181c9037f1b5c07f41178072060c0e4811680c7018c2bf41bb807207240dcc82f137a040a0c4c1e90de5058e0f4871c82af07a438c40cd895200e40e4882f137a03340a7c3a5030606fa066c1c9007203640668169105e20c40c180fb01fe271c27384e90ca2172c02b850d0e060ca413f8273127d052e4d480c6824314dc047876682271d8c047853480730c9c0e4816902420c9c2bb80d301b2044c27b81210b7e156c23c861b067e0ecc239847d02c2068c1ac803904e2015c316835b056e052a090c4c702270c9c0e481690242078c06c8113064d04ee1f9856e8227044c06984e28227152c2bb8112824303640f18514822716d4089856e823b131c0468448822703c40b1411190961bfa087c745046e1daa086c6e70f85036608680d9102620bc41c81c9020504360e4816901b104161048183017b26f40e140a580ba0904345409d801e002a032c4ab001f0a6c01680d3013a0e3c016800f05fa029404c876f004e04bc0658065070a053a052c809001d009e1ad823f082d003e04e818d005a003c01380e7077a1a841a184a308ea09e43e9400f8f8e0414073800f017a029407d86f6820b0e1c15a813907a202f413180c90ff103d6187870c813b0504068809c814b098c1338400813b029404e40d182ee202a052c0d30059018607c8028805b0ef412d802d001500be38d85810546178a016c02d005e00ee15a86c2805f00bc1de803b00c20f0c22288350c02169c21183b30fb61b84210847280c3143401dc02f005a0e3c0e2803b0426098c32c403b870e01840188033027100be1de803b014a00bc1e18835108a169a017c3bd005e029601680a501a20e341af83b102ee287a068c0d1014a00ec1de802d0dfa03d42e487d70cbd034601680a500760ef42e0835b0dfa0adc30e855d0ce61af40aa40a581a2029401d83bd0cfe21142c840d1814a00ec1de80d1020a13fa068c3bd021a0342052c3bd0c6e0ef421c830f014a18f2086c17d072e0cfc41981ed082610340b281d10275041642284e481eb05f442283e90a9900ee1de802d00760d7c07a85390dfa0e3437683b10c2a02e43cf40f588f20ef43b482850a7100ee23c83bd00750346142867e814b18dc1d484a308a60fac24c409d877a043201dc6a501a21f02016c02d00760caa016c02d007609a2016c02d0076004c073809d01e60ef4088827d0d420f0c41a850d0b4e19ac3d6833f054204040528165024225ec253819f068602cc4a4409d805a00ec0098655077a1a8408480e7078620d427485a70c021eb402b833d04f204040528165024224dc253819f068602cc00e403b80760d3c01d801301ce0ef433b83970e860a840b284a707520c3c36b87268077002c1de825b0dae01b4009802d077a00ec07381b9021e1da428d82a100ae11f40d181430246049421a86c880770a6c0168013077a00ec07980f507b609ba01dc0e70d4a0a8423e81a309fe172402b81430246049421a865e805b00ec016809d0076004c073810502fa0ffc1de873e820b0ef433b409d80760ef4317403b878a0274308809d077a004c0738105007619b2082c215013b0ef408d83bd020a004c08980f906ba08441c2822f013a0462089c01301ce047433f817d07fe1d92082c3bd0786190400980f900db0ae43614013802601b4230401f865e007a06cc3bd020901b61de806d00260412051c23705b101b60368013078a2042036c01300da028a061c0ed0285028e009848f048e11aa036c6d7095100ee0be83ff0e3500b601681e5039e158a017c3c30c81004e0098029105e204a016c1bb0aa5004e00980290392055c1eb81130281004e01481c90282035c009402b811a077a008c1cb01b1003e02589f3139a00b40078129070e00ac09c8385005e046440b803b075604c442c886700220eb414a827f10d61ffc143883d0186143c0928500800f05ac0034045877a0faa014c029077a009c3ac804505de03bc02dc06d02fe0f8c286404585de0f0c2868845100900a606983bd008a028c0c4805b0ae213941ae8157042200a402380b90b3d016e022805b0147028c1de802703b2162427285910b6e023c33d82cf087611f20ecc1d90a261c9c3a1808f067e04520ecc0ef031a))) (q (q (ReplayFast.packedGroup 6 0xae40d94147849e165a02cc00d00b104d600683af06d1037e00683af071e037c0a880f88083062c17f400d871e033c00680f9008200341c780cf01f204d40bc885c826b00341c780528263014c0e9404183a60104110885c81eb16e407687bc80c30efc1e185b880a70ef406b404d877a0f141e180530e1e014c02686d7038d01361e28039077a014c02683a880a703d403680f502620c5c09880f501a61964009803900a6018207ac131078600e41de80f507520e4c3d640f5832a03d2098c097007208e41d4404d87261c6a003c04d000d000e026800280c71f84031411b846e03bc08d812d83de02aa08ac3c101871e8408a863d095e0f0c3c88795001e00e40f8882f10620a9c073805b0db6030c0b284a704060bf409685fb01360934401412d81a6148c09a822d138e1e7c32c812505a61cc208ac795051a0924257800f022a128c101830f06121d4c0ca8774822b11d4061c2a10f3d03064098568817b0a8c06840698fda0ab2029c18303e20e9405e4031806201a2028c62d09ee015c2df404d809a0f14028804d077a130425b80c101de014a028c0c100a201341de804d001e20bc073805380a61372060c04d077a1362029c2a104ea087a028c04d077a1332026c04d09960f0426f404f904204c40c38138809b135c02884db043e123424581a7009a12ec027805309921b3c268404d843e12340d1804d0969014626b84b509b6087c24681a3009a0d7425d404d809a0144061404f8182013c0268051044a080425f8181098a07c410482231432051c4964053809e014c0d0821709a5030606984df077e1352032c6d7103a034202dc1e504f500ce06084e902762074019805b025a12a202dc43d026a03c41ff83c302fe0524238403389520ef409a814900b60c14032800f00720f0c26384710efa03c40194065801e00e402d8135105e07c4153822d04f60ef418283c308e21ec418d87fc80b704d403284ab03620ef40328135029200e421e80f100b503061e183bd018200b401c81350b4e12a43d883b302ca129c08a81b1012e20a43be411587860ef42d380c1005a1ec41d9847d034a0cfc01c8135088203e43258115002611c404786fd089106c641781f1029f20e40a740c5818a0fc44d341ab8356126a0cac2c5085a0c540ca41ab862a0814162822f024d065612983ee83270e9413182530595046e0c98375023501c61078070832708dc3ef80a2812f025c36b88028313064c23c4171820205a20b5c2a108f1004619e801101de0f320b4c3110049025618c809482cf00e427d414d90321a4a099c2a3029a08d208dc0ef06960f2c0ca40d5883211ca05fc6d1014e197200dc31900361c0a00fc0d50b8d006e18c8315003e139c08d801b0c7e273419480bf0f8d006e18a8319003e046c00d87af02d21dec13887b30736073c099816a8237006c1388315077e046c3c587cd0f11046e1df84e70632046c05584c709521a9c3e381f1139a01f208dc3bf003609c418a818d0f16046c4c7813308ce1bbc2dc8411143a03bc3de401f8632143418c831502ce1cd40b4801e82d705fc36f401f8ef61ecc00f836101a105a618c833f0f49059e18a83bf0f160efc1e3831902ce1c8419283bf098e172c1bb8467035a06c43c486a7105e039c15087bc82cf0c941df83c70632063439085cb04e60ddc3ee846708d21ef437781b102e208740bf878902461acc08d81eb09d904ee01c800f037504b63fb800e822700e42da847903961a8a019c39507b100c6018803304a1035e33c85af0c0a03ac32240d583121a62055c039037602ac0eb81b90156075c01c816706aa02ac0eb803901aa171c34c80cf01a20a8c239816102ce035c32e85df0d45035e0e48185037d03560dd81c902d102ae05580cf071e04ec0b3803902d603542d68569073a060428a859d01a202e419e8a15084a06d415f86d70b1d02ae06783ad0d5616b401c856902ce033c2a585b5067e035c2b780ab06c2044a06bc1c9025a035a0b5c1bb077e034c2d2416782ce075c2dc411b8072046c35341678072096c35341418abe20da067c0390282207c01c81410ab607342b4409b8632025404d843f002e03cc067415780720a6a06ac0d503b6075c27140d5807213f40f784e0815f0d041b080ab824a06040e1407387260762012c02512fa21f443f81bc804b035401289cd12ba01cc012887f120a02bc055894707ae271c34e83190141035601289cd00e6257406a8025120a02ac4a38169138d01ce01280c9128e01cc0e0890480e72734012c02512ee01cc0ab890480e700941328976804b24dc012897502ce241401e828900e60abc225816700e601344c0816b03550706055895c804b24dc136825d12fe00944bc4167853a26020abc263015d054e07881c08227044c2d940d181a20f72089c0d102ad04363c283b081a3043408981e701a1044e086835d071e044c1f986e88227054c08987630f7e1ed40e8842509661f0c0f3869f041e0e744208a1506a60eec18e879882a7044c3b187b50f7e04340bb835d03a2111c243821d0246054c3618055056a1cf40b3828a83a30cfc0f3869f03021f0c1ce81df0369044e42486d70f55043608681e903ce1a7c0f1864702fa1ed440787bf0416044c0e8420b8f7e078c3da860903ce1a7c323817d04161e0c24e87988417092c1fe862883c7) (ReplayFast.packedGroup 6 0x16004800506ba05dc00586650f5d0016004800d0dd6182c0028479007e03c400780591439003e0048113000b002400785370b6a04b400686eb0c1608643e2803f01da0344151847308fa10640d181b70d4620bc153883103e2040c0118a0f013e271c4eb8025004e1d0402b81451272001447d400f81a61432006c42300121fd4515803f08f2002c3d783ab01861d0436b80090ece048408d400b80120efc3e24009801200343f5800f00120ef430287bb001600540068157000e006400986550e7603e407d805704e609fc49d819f04960f2200cc0270015005604b800b001e0034013801301f6002401383c300261954003827f077a1eec30287a70e760c641bd400b802a002c00bc2b9062e0cea00ac00d002a025c02684a308a6055c00483bd08c214c43af878103da09143e78644802b00341de8157012e002434183a90946114c298875f07c21e02007c3bd001a003c00b804d0946114c004875f0a62214c00a4017877a0024007875f001a14c40ab813d0d3500560c88006801f0ef4004800d0016003c322853102ae06ac18c80270f02004c3ec803701fa038c372400f812a026c013859900250036005800901a61182005c3c9001304ec005835d00120e14108800c80130274007800d009a128c23a8017002a002400980e7069608cc1e784aa802f1dbc0548382801f0134251840f08ea00340178085001e049c119836f002e0d12007c0150032003c00680090052004c0178015012607541e78458805f00640068015009a128c23a811904660dbc23c80ef078a15f2014c0e7003301342518475069608cc00683cf054211bc00ac04d094611d40048029002a003200bc37303110056073827900c9003604e801508d601342518475001a039c00a80b7078a0024408400d8016002400c818302720824009835d053e003400b80dd00fd005e13f8017019204a200cc00b0012004c00a80df03f201f44f9804a802b0024014804d094611d407382a10ba2039c00581fd009a128c23a816b011a100a007c0ef0fc10026004818d0016003c052803b03f2012c03e80c2801f0ad4005835f045212aa004c09d009a128c2428475001600240c18027001e08ec00c802f002a20c4256402f8476120a00cc33f0542039c09c805f0029003e004809d009a128c23a800f0542039c1b78233105e0a040fd84a8801f003c004809d00b612b2007c0090a1a0acc0058027013a0064017805d06be003c1408290801f001c02684a308a6002c119800f012e10742e8402f8012002c013809d003203cc1af811f005e07cc286402f81ce0134251847500ed006604881f10959003e0c9809f0031002604e804d0946121423a800b06be11e40b580e7094a05dc2768123043a0da4138800900e9002e1de802f0c1a00bc005800f009a128c23a8033105e039c13c87c08067002c0078039009a128c045847501ae0982017c00b001e013425184750542039c4178052805b07c406984310101002e01682d1013a00e401784750066022c15c8035078a002a01ac0c3006a0dbc2564035850600cc19b8233042607ec4e682710176036c14c82270556113c4f7804305461f82017c4a3009a0272005c4a5001601342518475006a11ac017867b095900be2b985d707661bc2016c02d009a128c23a83c5077a00ba01ac319006900fe1e4865b025e010401f86e30f7a14bc062875d011e001c05c82bf013204541db87c8818b001c020818d019e00fc371852f010e28a420a8173081a26c41e487bd017207743f483b7134e1dfa020c041000e190c2d6812d0cb61c4c01f86e30f7a04d429780b907920c5c0628699041e07fc21281af036e0342062c1f1105e25cc4eb890301622552020c6430b5a04b401f86e30cb61c4c3bf830d02a21a6441881f1018a14bc09787f700820c6c06640c5810a001c05c80c482a300fc37181810f7a083c186877f000e196c38983bf0f4a0f4c069852e829306a4096817101a100fe05184230c8600fc29780870c060eac061873900ae15dc34c814b06fd04d63de868d0b860864097c0d30e25026609685ac807f1a4405187f4806b02643698701025e00d435b803e822b023c0ee40f381e610ba086c0f10331038607086fe8007000c08640e58006102a06fc0030419030e00181c48147000c3654075800606f2036c0030761009e15a823f004e0d7c32689cd040a08c418c86c30951009e27389c7004d00361e889d70052210a003c0070186003438183c101a61c12006c007001900860018490801b16743c9800d0c7603bc010803900da1b6429080871452104c0b282a10f3901b62bb802080b3104c0b2827901a100f611b884d0145008600380210d1e1e4c2ce88450f39008600680070c7500360038703000e14843c9800d02da00842fc803d02c61cba01ec0570b3a1b5c3a8823701120f7c23d8173018d0086006816d06ba1992006c007022a1c1403680070b3a14843c985f901da1e7419f800d0e5e1b543f386d8801b015c07b82370dae1d42003c3bd0185000e00683af06d209ac09a8267026a0ae41bc838d06fa054417981b311e2054447082a511a60034456815d029201d401e813511e6001c0bc834d0042222400180e501be01620bcc25f11b5054612b8134829304d41bc837d02a21fc417b814882a304d41c68443026a095417d4149871a)) (q (ReplayFast.packedGroup 6 0xc4081801d13f22492010c03f02be106c23a80bc802f00fc0458013000601fc0208009006a034415180d50299000600981f1002e0084000809d083e0c6c0418007009a25c2011c053028e006404f80ed020d000601f8013001607c400180d1000200bc18980a509260a8a000c00303e20004068803f0046051c05b80188047002c0038303020a0ee2000c03f01a20cf403a80810086014c0808303040e052402e80010185008600981f100060024010804300b2060401f8087000e034419e8279057e01cc4ea40218026000c00481f103920014010800b007e001c19f82bf01a20d8424a811900e10086004807d08e2019405780d0802f005c042808900420efc01180050026000c004805900ea0494027803d0f8e00fc043802a807b04ac4eb806a805701740228055019500860098017011207c407e83bf0046010c02980e500b2008422f8789000d008615e8427024200fa00bc0d100260efc00180750102001c1b2845702ca0a8c01f401380560084009846b00be10dc01e809b002e033415e839b007e011c22881211059011e00b8707019900f623580a30012038415e8077002610dc010803f01ca03c4024853d025e0b62010c013005611ac21b803f046e0234049803d004201dc08f8122807b026c01e8436805711ac0238013093e004c098801700560332023c46b0146004c0a2847f007b05fc0b3801705c60332009c01308d6001401f803d0192005c32b80cc807b12a400b80cd057a028c34e84b1070e001c27a8807007a017c04d832f01720c84233808908aa0d8a01ec00708fe02e40258046802700f400980d700c60f040b786d5007e03d423f81550009004e01f801300ee00f4076806901360014047805509520d6c15b8297052608cc138813d051d023e03b801301da01a404d8125028604a420240698daa00f601f846b007a024c00b80cd01a20cf40f08206808b0494034403d878200f403180750046017402b805f02de00fc07a80db024203da01ec06301ca00f402e805f00ea010402c816f007e03d409f8004807b035c00b80cd078203242358005007e078408f83d4801303942448017001200fc2bb8045031a00cc0058007007a025c04c80d9057e103433480d0807b002c01f8033007a01fc08d89c0807b002c01f803301e200f40be808b046e04d201ec03f01e2002c019803d032e113406f814a807b08dc0cb853d082a063c01e4009891200cc0228577031a112401f8131001202cc209841502ca063c01e8366801300241f54045808a061401981f501fd01161d5803308c6127c263800b0186001c05a882508ae05940a840338dae0c54019821b01a2009c0d5803f06da01bc1b384e9054611ec0ba80450baa04540024045862a0b1411981268067033c0688195035600fc0988017002a00cc008c045077e0db40088064806718a40058233080d005601f871f011e005401980b782660012059c199032e04b40be8312815b0d8405b408781ea01d203dc66f010e043203cc0c5077e020a022c0430022020201bc03704f5003e4dd800f018d00de0888004801f00dc02b803a8017034c36b8085066e003c005800d025a01144188041011602b418b80a9014e0ce4059822101d200d40a0815f12de25ac4b0841b066201e403d82b103fe210422581590d1102ce40d814112c502b636b800f010a034c0228831016603a40a082f9015a275c09c40e98dae034c21180448167021436b800f01a60114418808b001a02a405381170282094407489d701a204044af80b311fd045e08b80ad04b20cea085c10f0019003e06986d7001e0112083c4b90215003e042800301a602245088831001e008c048803f000a04cc06840878cde021c34240ef807e03bc0a281308163261448380b112c90136083804d064a014a05ac03f0dae02d20a8c03f002a02f438f40c1807203020a6c12d036d0526096842a828b000c24f40d98cde03641da41418082022c1078034827b09d4164413b807619bc2f3833d02a504d629e8825025f0d2422d83730b99005e00b84a8825306b405e412381a209e4193866282430cf4068411f81da018a08cc3170cb10456139800680130efc0044071812e0aec02e80710075000e0bb835d00060ad41b4400386ba000a089c3bf0085044619f87fa800b0014256400980121d5a087c009029100fe004803e8107002404140f5801203d2028c00900a102f600480bc81b3002406c41038012141207ec0090581007e004801e81e700240a640bf801202fa00dc009003502ae00480aa81c700240a040d18012034206fc00902b50376004824281b7002408740d780121bea066c009022102d600480b48193002427540c5801212f205dc00905cd01260048048816f002435940a980121d2a052c0090d0d027e00486d0813b00243bd409b80121ad204cc0090e49025e0048674812b0024395409380121bca048c00909c5023e00486168117002433e4081801216e203fc0090be101f600485fe80ef00242f040758012183a032c0090d25017e004872080bb00243a2405980121bba029c0090f15013600487b280870024353404180121daa01dc0090d7d00de00485d2806b002436340338012193a017c0090b8d00a6004856e8047002429d4019801217da00ac0090b7d004e004857e801f002427e400d8012163a005c009099d) (ReplayFast.packedGroup 5 0x1001212a2000c001001a000c09880d1007e0cf41a3847d034a0054059800b00210006001800d026200fc00280390006034419e800d068e11cc23e8161034a0004003832d063e00dc05640018002009c2f3813b01ca01ea006c001004e00fc006882f106207c402d838301ce000c07d80d1067a275c003827f000a02140558001004e0d1c23d801b02e602c400781150d090036001801f026e000400c8021004e004c32a800c8027007c00c8009000200cc010802702721c5c003804d003a004a006c0010dae006401084e9002e003200fc0010066006401080d10156009c1c48185030e215400b8023004a1c5c0ce892702d224cc05d8101003d00960008027003200840c281870d6e0e2442a80170df2008e2748655001b003400340218002009c3b781f70d76066c11540198002000c1f640178002009c00e4013807e0004019892b126a02ec00f80ed014e0062006c00100660134495892f017202fa004c6d70003005c2248001011a0022000c001002e131a004c001002e131c00481c90026000c037836d01d606642098165001a00fa00ec06f09d2015c1b34017802e034c009401780260004001813101f2007403380e300a2005c06e401d80160d6c050881700d900260008013000603e4000801d098e0074004801300060084075806e80430024096885f01860024096801d0002008408e8944804302142248367023600fa00ec009025a0004009800b01de251406980a0802f00fc0968013001606642098165001b130c068400986da004c0018001001a002c06980910e3e0024014817f0262065c20a81731376001a006c0010026000c006814706da002c09880d306060af438f809105ae0b8422d817d034a03040cc40018002005c00e836d004206cc0968013105e008418d807912cd007600b836d0002005c0118109025a00740124023804206cc0108013106202140018023089201f4175809d057a00fc01682d6804714a401080131062021400183bf00ea02040298277005a00fa010c013000600840a7882e803b00740794021815605a40798061003b043c08940178002004c0018017062e034c17c80fe802f000400b803f0026000c015801d01a603fc1c3817b0186008411b8005035203f419f802306061f42010c0ab012a0aec02e85e7004200ea00ec001005600fc009800b000600740178313014a0d8c016c45702ca02f200ec013000620bc15c801c8057004c15c80030216022c417801d941e00b200bc0130006061407280fe8003004c00181c903e20004020807f001a022c224800b007e03b400b80a9014e008401a80e50daa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16455 : (runProg 6 (evenMask 217) (s16455,get4 s16455 0) p16455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h79 h80 h84 h94 h100 h109 h110 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u119 := (R (R (R (R (R Z2877 u87 87) u103 103) u115 115) u117 117) u127 127)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s16455 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z6052,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1472 u30 30) u61 61),Z3519,(R Z5297 u127 127)⟩,⟨⟨(R u65 Z421 65),(R Z6416 u95 95),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),Z3792,Z5474⟩,⟨⟨Z926,(R (R Z6755 u75 75) u95 95),Z926,Z926⟩,Z2245,Z4968,(R Z5624 u127 127)⟩,⟨⟨(R u57 Z1248 57),(R Z7596 u119 119),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2954 121),(R (R Z5126 u84 84) u127 127),(R (R Z5806 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6172 u75 75) u77 77),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u80 Z1649 80),Z3589,Z5342⟩,⟨⟨(R Z489 u76 76),(R Z6492 u119 119),(R Z489 u76 76),(R Z489 u76 76)⟩,(R u7 Z1992 7),Z3858,(R (R Z5502 u115 115) u127 127)⟩,⟨⟨(R Z994 u52 52),(R Z6898 u111 111),(R Z994 u52 52),(R Z994 u52 52)⟩,(R (R Z2318 u46 46) u61 61),(R (R Z5034 u109 109) u124 124),(R (R Z5652 u124 124) u127 127)⟩,⟨(R Z1336 u94 94),(R u57 Z3033 57),(R (R Z5172 u84 84) u114 114),(R (R (R Z5837 u109 109) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6248 u77 77),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u100 Z1751 100),Z3645,(R Z5402 u127 127)⟩,⟨⟨Z652,Z6554,Z652,Z652⟩,(R u57 Z2093 57),(R Z4311 u127 127),(R Z5541 u127 127)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z7040 u75 75),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u57 Z2518 57),(R Z5062 u84 84),(R (R Z5748 u117 117) u124 124)⟩,⟨(R (R Z1390 u75 75) u95 95),(R u64 (R u62 Z3268 62) 64),(R Z5207 u127 127),(R (R (R Z5865 u115 115) u117 117) u127 127)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z6366 u95 95),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R u100 Z1857 100),Z3719,(R Z5435 u109 109)⟩,⟨⟨(R u65 Z843 65),Z6638,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2185 u110 110),(R Z4906 u84 84),(R Z5571 u127 127)⟩,⟨⟨(R u7 Z1141 7),(R (R Z7239 u75 75) u95 95),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2836,(R Z5089 u84 84),(R (R Z5779 u115 115) u117 117)⟩,⟨Z1407,Z3384,(R Z5245 u124 124),Z5990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6068 u95 95),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1554,Z3545,(R (R Z5305 u115 115) u124 124)⟩,⟨⟨(R u12 Z453 12),Z6434,(R u12 Z453 12),(R u12 Z453 12)⟩,Z1937,Z3806,(R Z5480 u127 127)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z6852 u95 95),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,(R u12 Z2252 12),(R Z4985 u114 114),(R Z5632 u114 114)⟩,⟨⟨(R u121 Z1271 121),(R Z7778 u95 95),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u121 Z2963 121),(R (R Z5147 u84 84) u127 127),(R (R Z5813 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6192 u75 75),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u1 Z1672 1),Z3595,(R Z5350 u124 124)⟩,⟨⟨(R Z519 u15 15),Z6512,(R Z519 u15 15),(R Z519 u15 15)⟩,(R u7 Z1997 7),Z3864,Z5510⟩,⟨⟨Z1046,(R Z6909 u75 75),Z1046,Z1046⟩,Z2404,(R Z5041 u127 127),Z5718⟩,⟨Z1341,(R (R Z3095 u52 52) u58 58),(R (R (R Z5178 u84 84) u114 114) u115 115),(R (R Z5843 u115 115) u117 117)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z6264 u77 77),(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1787 u36 36),Z3677,(R (R Z5411 u115 115) u127 127)⟩,⟨⟨(R u80 Z689 80),(R Z6568 u119 119),(R u80 Z689 80),(R u80 Z689 80)⟩,(R u121 Z2119 121),(R Z4415 u124 124),(R Z5550 u127 127)⟩,⟨⟨Z1105,Z7101,Z1105,Z1105⟩,(R (R Z2585 u54 54) u58 58),(R (R Z5069 u84 84) u117 117),(R Z5755 u114 114)⟩,⟨Z1394,Z3318,(R Z5221 u127 127),Z5956⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6374,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u100 Z1862 100),Z3738,(R Z5439 u117 117)⟩,⟨⟨Z868,(R Z6664 u111 111),Z868,Z868⟩,Z2194,Z4923,(R (R Z5579 u115 115) u124 124)⟩,⟨⟨(R u7 Z1148 7),(R (R Z7258 u75 75) u95 95),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R u120 (R Z2928 u119 119) 120) u128 128),(R (R Z5100 u84 84) u124 124),(R (R Z5785 u117 117) u127 127)⟩,⟨(R u12 Z1411 12),Z3425,(R Z5267 u127 127),Z5998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6100 u119 119),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1574 u15 15),Z3566,Z5314⟩,⟨⟨Z472,Z6456,Z472,Z472⟩,(R Z1971 u110 110),Z3824,(R (R Z5487 u109 109) u127 127)⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u115 115),Z6888,(R (R (R Z969 u67 67) u87 87) u115 115),(R (R (R Z969 u67 67) u87 87) u115 115)⟩,(R u12 Z2261 12),(R Z5010 u124 124),(R (R Z5639 u114 114) u117 117)⟩,⟨(R (R Z1310 u30 30) u58 58),(R u57 Z3019 57),(R (R Z5156 u84 84) u127 127),(R (R Z5822 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6204 u75 75),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z1698 65),Z3610,Z5373⟩,⟨⟨(R u12 Z555 12),(R Z6524 u111 111),(R u12 Z555 12),(R u12 Z555 12)⟩,(R (R Z2055 u36 36) u56 56),Z3881,(R Z5516 u115 115)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z6946,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2418,(R (R Z5046 u114 114) u127 127),(R (R Z5731 u109 109) u127 127)⟩,⟨Z1355,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R (R Z5183 u84 84) u115 115) u117 117),(R (R Z5849 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6280 u77 77),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u100 Z1845 100),Z3707,Z5418⟩,⟨⟨(R u80 (R u79 Z794 79) 80),(R Z6584 u95 95),(R u80 (R u79 Z794 79) 80),(R u80 (R u79 Z794 79) 80)⟩,Z2138,(R Z4583 u124 124),(R Z5557 u124 124)⟩,⟨⟨(R Z1124 u94 94),(R Z7141 u95 95),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R Z2637 u52 52),(R Z5075 u84 84),(R (R Z5766 u109 109) u124 124)⟩,⟨Z1399,Z3326,(R Z5231 u117 117),(R Z5968 u77 77)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z6390 u111 111),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1871,Z3763,(R Z5459 u115 115)⟩,⟨⟨Z882,(R Z6690 u111 111),Z882,Z882⟩,Z2212,(R Z4936 u127 127),(R Z5604 u117 117)⟩,⟨⟨Z1203,(R (R Z7287 u75 75) u111 111),Z1203,Z1203⟩,(R u57 Z2945 57),(R (R Z5114 u84 84) u127 127),(R (R Z5792 u109 109) u117 117)⟩,⟨Z1421,Z3451,(R Z5275 u124 124),Z6014⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6124,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1606,Z3572,(R Z5326 u127 127)⟩,⟨⟨Z485,Z6472,Z485,Z485⟩,(R u7 Z1984 7),Z3837,(R (R Z5497 u114 114) u124 124)⟩,⟨⟨Z978,Z6893,Z978,Z978⟩,(R u100 Z2279 100),(R Z5019 u124 124),(R (R Z5645 u115 115) u124 124)⟩,⟨(R (R Z1314 u30 30) u58 58),(R u57 Z3029 57),(R (R Z5164 u84 84) u127 127),(R (R (R Z5830 u109 109) u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6224 u75 75) u111 111),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1734 u36 36),Z3632,(R Z5388 u124 124)⟩,⟨⟨Z609,Z6538,Z609,Z609⟩,(R u120 (R u100 Z2073 100) 120),Z4197,(R Z5534 u109 109)⟩,⟨⟨Z1079,Z6972,Z1079,Z1079⟩,(R u80 Z2498 80),(R (R Z5053 u117 117) u127 127),(R (R Z5741 u114 114) u124 124)⟩,⟨Z1364,Z3231,(R (R (R Z5192 u84 84) u124 124) u127 127),(R (R (R Z5858 u114 114) u117 117) u124 124)⟩⟩,⟨⟨⟨Z268,Z6356,Z268,Z268⟩,(R u100 Z1851 100),Z3713,(R Z5426 u115 115)⟩,⟨⟨(R u1 Z814 1),(R (R Z6600 u95 95) u119 119),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z2161 u46 46) u58 58),(R (R Z4691 u114 114) u127 127),(R (R Z5564 u109 109) u124 124)⟩,⟨⟨(R u7 Z1132 7),(R (R Z7206 u75 75) u95 95),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z5082 u84 84) u114 114),(R Z5773 u127 127)⟩,⟨Z1403,Z3372,Z5237,Z5982⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6404,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1893,Z3780,Z5464⟩,⟨⟨(R (R Z912 u84 84) u114 114),Z6713,(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,(R Z2239 u75 75),(R Z4951 u127 127),(R Z5615 u124 124)⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z7590,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,(R u121 Z2949 121),(R Z5120 u84 84),(R Z5798 u117 117)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z3501,(R (R Z5290 u109 109) u124 124),(R Z6036 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z6056,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R (R Z1496 u77 77) u94 94) u95 95),Z3524,(R (R Z5301 u114 114) u124 124)⟩,⟨⟨(R u65 Z422 65),Z6424,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1924,Z3801,(R Z5475 u114 114)⟩,⟨⟨Z938,(R Z6769 u77 77),Z938,Z938⟩,(R u12 Z2246 12),(R Z4977 u124 124),(R (R Z5628 u109 109) u117 117)⟩,⟨⟨(R u121 Z1265 121),Z7648,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u121 Z2957 121),(R Z5141 u84 84),(R (R Z5809 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6180 u75 75),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R Z1654 u94 94) u95 95) u128 128),Z3591,Z5343⟩,⟨⟨(R Z490 u76 76),(R Z6500 u95 95),(R Z490 u76 76),(R Z490 u76 76)⟩,(R u7 Z1993 7),Z3859,(R (R Z5504 u117 117) u124 124)⟩,⟨⟨Z1023,(R Z6900 u119 119),Z1023,Z1023⟩,(R (R Z2320 u46 46) u61 61),(R (R Z5035 u109 109) u127 127),(R Z5711 u114 114)⟩,⟨(R Z1337 u94 94),(R u57 Z3034 57),(R (R Z5174 u84 84) u117 117),(R (R Z5839 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6252 u77 77),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u100 Z1753 100),Z3649,(R (R Z5406 u114 114) u124 124)⟩,⟨⟨Z657,Z6556,Z657,Z657⟩,(R u57 Z2095 57),Z4319,(R Z5543 u109 109)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z7044 u75 75) u95 95),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R (R (R Z2556 u114 114) u115 115) u117 117),(R Z5064 u84 84),(R (R Z5749 u117 117) u127 127)⟩,⟨(R Z1391 u75 75),(R u64 (R u62 Z3276 62) 64),(R Z5214 u109 109),(R (R (R Z5868 u115 115) u124 124) u127 127)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z6368 u95 95),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,(R u116 (R u100 Z1858 100) 116),Z3733,Z5436⟩,⟨⟨(R u65 Z845 65),(R Z6644 u111 111),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z2187 u110 110),(R (R Z4919 u84 84) u124 124),(R (R Z5575 u114 114) u124 124)⟩,⟨⟨(R u7 Z1143 7),(R (R Z7248 u75 75) u95 95),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2850 u56 56),(R Z5091 u84 84),(R (R Z5781 u115 115) u124 124)⟩,⟨(R u12 Z1408 12),Z3385,(R Z5246 u127 127),Z5992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6076,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1557,Z3550,(R (R Z5308 u117 117) u124 124)⟩,⟨⟨(R u12 Z454 12),(R Z6440 u111 111),(R u12 Z454 12),(R u12 Z454 12)⟩,(R (R Z1949 u46 46) u54 54),Z3808,(R Z5481 u109 109)⟩,⟨⟨(R (R (R (R Z966 u67 67) u84 84) u87 87) u115 115),(R Z6884 u75 75),(R (R (R (R Z966 u67 67) u84 84) u87 87) u115 115),(R (R (R (R Z966 u67 67) u84 84) u87 87) u115 115)⟩,Z2254,(R Z4989 u124 124),(R Z5634 u117 117)⟩,⟨⟨(R u121 Z1274 121),(R (R Z7779 u95 95) u111 111),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u121 Z2964 121),(R Z5150 u84 84),(R (R Z5816 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6194 u75 75),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z1677 1),Z3596,(R Z5351 u127 127)⟩,⟨⟨(R u12 Z548 12),Z6516,(R u12 Z548 12),(R u12 Z548 12)⟩,(R (R Z2051 u36 36) u56 56),Z3866,Z5512⟩,⟨⟨Z1049,(R (R Z6914 u75 75) u111 111),Z1049,Z1049⟩,Z2407,(R (R Z5042 u114 114) u115 115),(R Z5723 u124 124)⟩,⟨Z1346,(R u126 (R u121 Z3157 121) 126),(R (R (R Z5179 u84 84) u114 114) u117 117),(R (R Z5845 u115 115) u124 124)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z6268 u77 77),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,(R Z1788 u36 36),Z3689,(R (R Z5413 u117 117) u124 124)⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R Z6572 u95 95),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,(R u121 Z2125 121),(R Z4463 u124 124),(R Z5551 u109 109)⟩,⟨⟨Z1108,Z7130,Z1108,Z1108⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5071 u84 84) u124 124),(R Z5759 u124 124)⟩,⟨Z1396,Z3319,Z5224,(R Z5962 u75 75)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6380,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u116 (R u100 Z1863 100) 116),Z3739,(R Z5441 u124 124)⟩,⟨⟨Z875,(R Z6672 u119 119),Z875,Z875⟩,Z2196,Z4926,(R (R Z5582 u117 117) u124 124)⟩,⟨⟨(R u7 Z1149 7),(R (R Z7260 u75 75) u95 95),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u57 Z2939 57),(R (R Z5101 u84 84) u127 127),(R (R Z5788 u124 124) u127 127)⟩,⟨Z1412,Z3428,Z5268,Z6004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6104 u75 75),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1577 u15 15),Z3568,Z5316⟩,⟨⟨Z473,(R Z6460 u95 95),Z473,Z473⟩,(R Z1974 u110 110),Z3830,(R Z5492 u124 124)⟩,⟨⟨Z971,Z6889,Z971,Z971⟩,Z2269,(R Z5011 u127 127),(R (R Z5641 u114 114) u124 124)⟩,⟨(R (R Z1311 u30 30) u58 58),(R u57 Z3020 57),(R Z5158 u84 84),(R (R (R Z5826 u109 109) u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6208 u75 75),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1712,Z3611,Z5375⟩,⟨⟨(R u12 Z561 12),(R Z6532 u119 119),(R u12 Z561 12),(R u12 Z561 12)⟩,(R u100 Z2067 100),Z3883,(R Z5517 u117 117)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z6949,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,(R Z2425 u15 15),(R (R Z5047 u115 115) u117 117),(R Z5732 u114 114)⟩,⟨Z1358,(R u64 Z3219 64),(R (R (R Z5185 u84 84) u115 115) u124 124),(R (R Z5852 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z6284 u77 77) u111 111),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u116 (R u100 Z1847 100) 116),Z3708,Z5422⟩,⟨⟨(R u80 Z800 80),(R Z6586 u95 95),(R u80 Z800 80),(R u80 Z800 80)⟩,Z2151,(R (R Z4643 u109 109) u124 124),(R Z5558 u127 127)⟩,⟨⟨(R Z1126 u94 94),(R (R Z7174 u75 75) u77 77),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2735,(R Z5077 u84 84),(R (R Z5767 u109 109) u127 127)⟩,⟨(R u12 Z1400 12),Z3339,(R Z5233 u124 124),Z5974⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z6392 u111 111),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1879,Z3775,(R Z5460 u117 117)⟩,⟨⟨Z895,(R Z6698 u119 119),Z895,Z895⟩,(R Z2236 u111 111),Z4939,(R Z5606 u124 124)⟩,⟨⟨(R Z1206 u56 56),(R Z7358 u77 77),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u57 Z2946 57),(R Z5116 u84 84),(R (R Z5794 u109 109) u124 124)⟩,⟨(R (R Z1442 u84 84) u124 124),Z3454,(R Z5276 u127 127),Z6016⟩⟩⟩,⟨⟨⟨⟨Z35,Z6128,Z35,Z35⟩,Z1611,Z3574,(R Z5338 u124 124)⟩,⟨⟨Z486,Z6476,Z486,Z486⟩,(R u7 Z1986 7),Z3840,(R (R Z5498 u114 114) u127 127)⟩,⟨⟨Z981,Z6894,Z981,Z981⟩,(R (R Z2291 u76 76) u124 124),(R Z5020 u127 127),(R (R Z5646 u115 115) u127 127)⟩,⟨Z1316,(R u57 Z3030 57),(R (R Z5165 u84 84) u109 109),(R (R (R Z5831 u109 109) u115 115) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6232 u75 75) u119 119),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u100 Z1739 100),Z3633,(R (R Z5395 u109 109) u124 124)⟩,⟨⟨(R Z620 u15 15),Z6542,(R Z620 u15 15),(R Z620 u15 15)⟩,Z2083,(R Z4247 u124 124),(R Z5537 u115 115)⟩,⟨⟨Z1082,Z6995,Z1082,Z1082⟩,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R Z5056 u124 124) u127 127),(R (R Z5742 u114 114) u127 127)⟩,⟨Z1365,(R Z3237 u61 61),Z5195,(R (R (R Z5859 u114 114) u117 117) u127 127)⟩⟩,⟨⟨⟨Z270,Z6360,Z270,Z270⟩,(R u116 (R u100 Z1852 100) 116),Z3715,(R Z5427 u117 117)⟩,⟨⟨(R u1 Z817 1),Z6614,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z2162 u46 46) u58 58),(R (R Z4715 u117 117) u124 124),(R (R Z5565 u109 109) u127 127)⟩,⟨⟨(R u7 Z1135 7),(R Z7207 u75 75),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u126 (R u120 Z2812 120) 126),(R (R Z5086 u84 84) u124 124),(R (R Z5775 u114 114) u117 117)⟩,⟨(R u12 Z1404 12),Z3375,Z5240,Z5984⟩⟩,⟨⟨⟨Z387,Z6408,Z387,Z387⟩,Z1897,Z3782,(R Z5469 u117 117)⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z6721,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,(R (R Z2241 u75 75) u111 111),Z4953,(R Z5616 u127 127)⟩,⟨⟨Z1235,Z7591,Z1235,Z1235⟩,(R u121 Z2950 121),(R (R Z5121 u84 84) u114 114),(R Z5800 u124 124)⟩,⟨Z1461,Z3505,(R (R Z5291 u109 109) u127 127),(R Z6040 u77 77)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6060,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z1497 u77 77) u94 94) u95 95),Z3530,(R (R Z5302 u114 114) u127 127)⟩,⟨⟨Z440,Z6428,Z440,Z440⟩,Z1928,Z3803,(R Z5477 u117 117)⟩,⟨⟨Z940,Z6808,Z940,Z940⟩,Z2248,Z4981,(R (R Z5630 u109 109) u124 124)⟩,⟨⟨(R u121 Z1268 121),Z7755,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u121 Z2959 121),(R (R Z5144 u84 84) u117 117),(R (R Z5810 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6184 u75 75),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1659,Z3593,Z5345⟩,⟨⟨(R Z492 u76 76),Z6504,(R Z492 u76 76),(R Z492 u76 76)⟩,(R u7 Z1995 7),Z3861,(R (R Z5505 u117 117) u127 127)⟩,⟨⟨Z1032,(R Z6903 u75 75),Z1032,Z1032⟩,Z2402,(R Z5036 u114 114),(R Z5715 u124 124)⟩,⟨(R Z1339 u94 94),(R u121 Z3060 121),(R (R Z5176 u84 84) u124 124),(R (R Z5841 u114 114) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z6256 u77 77),Z141,Z141⟩,(R Z1763 u114 114),Z3663,(R (R Z5407 u114 114) u127 127)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z6558 u111 111),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,(R u121 Z2112 121),(R Z4363 u124 124),(R Z5545 u114 114)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z7085,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5065 u84 84) u109 109),(R (R Z5752 u124 124) u127 127)⟩,⟨(R (R Z1392 u75 75) u95 95),(R u64 (R u62 Z3277 62) 64),Z5215,(R (R (R Z5871 u117 117) u124 124) u127 127)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z6370,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,(R u116 (R u100 Z1860 100) 116),Z3735,(R Z5437 u114 114)⟩,⟨⟨(R u65 Z849 65),(R Z6652 u119 119),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2188 u110 110),(R (R Z4920 u84 84) u127 127),(R (R Z5576 u114 114) u127 127)⟩,⟨⟨(R u7 Z1145 7),(R Z7251 u75 75),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u120 (R u116 Z2916 116) 120),(R Z5095 u84 84),(R (R Z5782 u115 115) u127 127)⟩,⟨Z1409,Z3386,(R Z5260 u109 109),(R Z5994 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6080,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1560,Z3563,(R (R Z5309 u117 117) u127 127)⟩,⟨⟨(R u12 Z456 12),(R Z6448 u119 119),(R u12 Z456 12),(R u12 Z456 12)⟩,Z1954,Z3809,(R (R Z5483 u109 109) u115 115)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u115 115),(R Z6885 u77 77),(R (R (R Z967 u67 67) u84 84) u115 115),(R (R (R Z967 u67 67) u84 84) u115 115)⟩,(R u12 Z2255 12),(R Z4990 u127 127),(R Z5636 u124 124)⟩,⟨⟨Z1288,(R (R Z7791 u95 95) u111 111),Z1288,Z1288⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5153 u84 84) u117 117),(R (R Z5817 u109 109) u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6196 u75 75),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z1678 1),Z3608,(R Z5371 u124 124)⟩,⟨⟨(R u12 Z550 12),Z6518,(R u12 Z550 12),(R u12 Z550 12)⟩,(R Z2052 u36 36),Z3868,(R Z5513 u109 109)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z6920 u77 77),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,Z2412,(R (R Z5043 u114 114) u117 117),(R Z5724 u127 127)⟩,⟨Z1347,(R u126 Z3197 126),(R (R (R Z5181 u84 84) u114 114) u124 124),(R (R Z5846 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6272 u77 77),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1791,Z3690,(R (R Z5414 u117 117) u127 127)⟩,⟨⟨(R u80 (R u79 Z787 79) 80),(R Z6576 u95 95),(R u80 (R u79 Z787 79) 80),(R u80 (R u79 Z787 79) 80)⟩,(R Z2131 u109 109),(R Z4467 u127 127),Z5552⟩,⟨⟨Z1114,Z7132,Z1114,Z1114⟩,Z2632,(R (R Z5072 u84 84) u127 127),(R Z5760 u127 127)⟩,⟨(R u12 Z1397 12),Z3321,(R Z5227 u109 109),(R Z5964 u75 75)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z6382,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,(R u116 (R u100 Z1864 100) 116),Z3754,(R Z5442 u127 127)⟩,⟨⟨Z877,(R Z6680 u111 111),Z877,Z877⟩,Z2198,Z4927,(R (R Z5583 u117 117) u127 127)⟩,⟨⟨Z1182,(R (R Z7261 u75 75) u95 95),Z1182,Z1182⟩,(R u57 Z2940 57),(R Z5108 u84 84),(R Z5789 u109 109)⟩,⟨(R u12 Z1413 12),Z3443,(R Z5269 u109 109),Z6008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6108 u77 77),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1578 u15 15),Z3569,(R Z5323 u117 117)⟩,⟨⟨Z476,Z6464,Z476,Z476⟩,(R Z1975 u110 110),Z3833,(R Z5493 u127 127)⟩,⟨⟨Z973,Z6890,Z973,Z973⟩,(R u100 Z2270 100),Z5012,(R (R Z5642 u114 114) u127 127)⟩,⟨(R Z1312 u58 58),(R u57 Z3021 57),(R (R Z5161 u84 84) u117 117),(R (R (R Z5827 u109 109) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6212 u75 75),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1720,Z3615,(R Z5380 u124 124)⟩,⟨⟨(R u12 Z562 12),(R Z6534 u95 95),(R u12 Z562 12),(R u12 Z562 12)⟩,(R u120 (R u100 Z2068 100) 120),(R (R Z4183 u84 84) u124 124),(R Z5519 u124 124)⟩,⟨⟨Z1076,(R Z6956 u111 111),Z1076,Z1076⟩,(R Z2427 u15 15),(R (R Z5049 u115 115) u124 124),(R Z5736 u124 124)⟩,⟨Z1361,(R u64 Z3220 64),(R (R (R Z5188 u84 84) u117 117) u124 124),(R (R (R Z5855 u114 114) u115 115) u124 124)⟩⟩,⟨⟨⟨Z247,(R (R Z6292 u77 77) u119 119),Z247,Z247⟩,(R u100 Z1849 100),Z3710,(R Z5423 u109 109)⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R Z6588 u95 95),(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,(R (R Z2157 u46 46) u58 58),(R Z4667 u124 124),(R Z5559 u109 109)⟩,⟨⟨(R Z1127 u94 94),(R (R Z7178 u75 75) u77 77),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R Z2740 u54 54) u61 61),(R Z5078 u84 84),(R Z5768 u114 114)⟩,⟨Z1401,Z3351,(R Z5234 u127 127),Z5976⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z6398 u119 119),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1885,Z3776,(R Z5462 u124 124)⟩,⟨⟨Z907,(R Z6700 u119 119),Z907,Z907⟩,(R (R Z2237 u75 75) u111 111),Z4941,(R Z5607 u127 127)⟩,⟨⟨(R Z1207 u56 56),(R Z7588 u95 95),(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u57 Z2947 57),(R Z5117 u84 84),(R (R Z5795 u109 109) u127 127)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z3456,Z5278,(R Z6020 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6130,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u64 Z1615 64),Z3575,(R Z5339 u127 127)⟩,⟨⟨(R Z487 u76 76),Z6480,(R Z487 u76 76),(R Z487 u76 76)⟩,(R u7 Z1987 7),Z3841,(R (R Z5499 u115 115) u117 117)⟩,⟨⟨Z982,Z6896,Z982,Z982⟩,Z2310,(R Z5027 u124 124),(R (R Z5648 u117 117) u124 124)⟩,⟨Z1317,(R u57 Z3031 57),(R (R (R Z5170 u84 84) u109 109) u124 124),(R (R (R Z5833 u109 109) u117 117) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6240 u77 77),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u100 Z1740 100),Z3642,(R (R Z5396 u109 109) u127 127)⟩,⟨⟨(R Z621 u15 15),Z6548,(R Z621 u15 15),(R Z621 u15 15)⟩,(R u57 Z2086 57),Z4261,(R Z5538 u117 117)⟩,⟨⟨Z1088,Z7023,Z1088,Z1088⟩,(R u57 Z2509 57),(R Z5059 u84 84),(R (R Z5745 u115 115) u124 124)⟩,⟨(R (R Z1388 u75 75) u95 95),(R u64 (R u62 Z3265 62) 64),Z5198,(R (R (R Z5862 u114 114) u124 124) u127 127)⟩⟩,⟨⟨⟨Z292,Z6362,Z292,Z292⟩,(R u116 (R u100 Z1854 100) 116),Z3716,(R Z5429 u124 124)⟩,⟨⟨(R u1 Z823 1),Z6632,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2177,(R (R Z4719 u117 117) u127 127),(R Z5566 u114 114)⟩,⟨⟨(R u7 Z1137 7),(R Z7217 u75 75),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z5087 u84 84) u127 127),(R (R Z5777 u114 114) u124 124)⟩,⟨Z1405,Z3378,(R Z5241 u114 114),Z5986⟩⟩,⟨⟨⟨(R u1 Z392 1),Z6410,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),Z3783,(R Z5471 u124 124)⟩,⟨⟨(R (R Z914 u84 84) u114 114),(R Z6739 u95 95),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,Z2242,(R Z4964 u124 124),(R Z5621 u117 117)⟩,⟨⟨(R u57 Z1239 57),Z7592,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2952 121),(R (R Z5123 u84 84) u117 117),(R Z5801 u127 127)⟩,⟨(R (R Z1469 u30 30) u61 61),Z3509,(R Z5293 u115 115),Z6046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6062,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1498 u77 77) u94 94),Z3534,(R (R Z5303 u115 115) u117 117)⟩,⟨⟨(R u12 Z452 12),Z6432,(R u12 Z452 12),(R u12 Z452 12)⟩,Z1931,Z3805,(R Z5479 u124 124)⟩,⟨⟨Z943,Z6842,Z943,Z943⟩,(R u12 Z2249 12),Z4982,(R (R Z5631 u109 109) u127 127)⟩,⟨⟨(R u121 Z1270 121),(R Z7763 u111 111),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u121 Z2960 121),(R (R Z5146 u84 84) u124 124),(R (R Z5812 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6188 u75 75),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z1663 1),Z3594,(R Z5346 u114 114)⟩,⟨⟨(R u12 Z503 12),Z6508,(R u12 Z503 12),(R u12 Z503 12)⟩,(R u7 Z1996 7),Z3862,(R (R Z5508 u124 124) u127 127)⟩,⟨⟨Z1044,(R Z6907 u75 75),Z1044,Z1044⟩,Z2403,(R Z5040 u124 124),(R Z5716 u127 127)⟩,⟨(R Z1340 u94 94),(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R Z5177 u84 84) u127 127),(R (R Z5842 u114 114) u127 127)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z6260 u77 77) u95 95),(R u12 Z158 12),(R u12 Z158 12)⟩,Z1765,Z3674,(R (R Z5410 u115 115) u124 124)⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z6560 u111 111),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,(R u121 Z2117 121),(R Z4367 u127 127),(R Z5549 u124 124)⟩,⟨⟨Z1103,Z7097,Z1103,Z1103⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5066 u84 84),Z5754⟩,⟨(R (R Z1393 u75 75) u95 95),(R u64 (R u62 Z3280 62) 64),(R Z5220 u124 124),Z5954⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z6372,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,(R u116 (R u100 Z1861 100) 116),Z3737,(R Z5438 u115 115)⟩,⟨⟨Z864,Z6656,Z864,Z864⟩,Z2189,Z4921,(R (R Z5577 u115 115) u117 117)⟩,⟨⟨(R u7 Z1146 7),(R Z7253 u75 75),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u120 (R u116 Z2923 116) 120),(R (R Z5096 u84 84) u114 114),(R (R Z5784 u117 117) u124 124)⟩,⟨(R u12 Z1410 12),Z3388,(R Z5266 u124 124),(R Z5996 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6092 u111 111),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1566,Z3564,(R (R Z5312 u124 124) u127 127)⟩,⟨⟨Z459,Z6452,Z459,Z459⟩,Z1963,Z3823,(R (R Z5486 u109 109) u124 124)⟩,⟨⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u115 115),Z6887,(R (R (R (R Z968 u67 67) u84 84) u87 87) u115 115),(R (R (R (R Z968 u67 67) u84 84) u87 87) u115 115)⟩,(R u12 Z2258 12),(R Z5008 u117 117),(R Z5637 u127 127)⟩,⟨Z1302,(R u126 (R u121 Z2998 121) 126),(R (R Z5155 u84 84) u124 124),(R (R Z5821 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6200 u75 75) u95 95),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z1692 65),Z3609,(R Z5372 u127 127)⟩,⟨⟨(R u12 Z554 12),Z6520,(R u12 Z554 12),(R u12 Z554 12)⟩,(R (R Z2053 u36 36) u56 56),Z3875,(R Z5515 u114 114)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R Z6929 u77 77) u111 111),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,Z2413,(R (R Z5045 u114 114) u124 124),(R (R Z5730 u109 109) u124 124)⟩,⟨Z1349,(R u126 Z3204 126),(R (R (R Z5182 u84 84) u114 114) u127 127),(R (R Z5848 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6276 u77 77),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R (R Z1817 u67 67) u103 103) u115 115),Z3691,(R (R Z5417 u124 124) u127 127)⟩,⟨⟨(R u80 (R u79 Z788 79) 80),(R Z6580 u95 95),(R u80 (R u79 Z788 79) 80),(R u80 (R u79 Z788 79) 80)⟩,Z2136,(R Z4581 u124 124),(R Z5555 u117 117)⟩,⟨⟨Z1121,Z7133,Z1121,Z1121⟩,(R Z2635 u52 52),(R Z5073 u84 84),(R (R Z5762 u109 109) u114 114)⟩,⟨Z1398,Z3325,Z5228,(R Z5966 u77 77)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6386,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u100 Z1866 100),Z3756,(R Z5456 u109 109)⟩,⟨⟨Z879,(R Z6688 u119 119),Z879,Z879⟩,Z2207,(R Z4935 u124 124),(R (R Z5586 u124 124) u127 127)⟩,⟨⟨Z1193,(R (R (R Z7262 u75 75) u95 95) u111 111),Z1193,Z1193⟩,(R u57 Z2941 57),(R (R Z5113 u84 84) u124 124),(R (R Z5790 u109 109) u114 114)⟩,⟨(R u12 Z1414 12),Z3447,(R Z5271 u114 114),Z6012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6116,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1579 u15 15),Z3570,(R Z5325 u124 124)⟩,⟨⟨Z483,Z6468,Z483,Z483⟩,(R Z1976 u110 110),Z3835,(R (R Z5495 u114 114) u117 117)⟩,⟨⟨Z976,(R Z6892 u95 95),Z976,Z976⟩,(R u100 Z2273 100),(R Z5015 u114 114),(R (R Z5643 u115 115) u117 117)⟩,⟨(R (R Z1313 u30 30) u58 58),(R u57 Z3022 57),(R (R Z5163 u84 84) u124 124),(R (R (R Z5828 u109 109) u115 115) u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6216 u75 75),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1729,Z3620,(R Z5381 u127 127)⟩,⟨⟨(R u12 Z566 12),(R Z6536 u95 95),(R u12 Z566 12),(R u12 Z566 12)⟩,(R u120 Z2070 120),(R (R Z4187 u84 84) u127 127),(R Z5520 u127 127)⟩,⟨⟨Z1077,Z6961,Z1077,Z1077⟩,Z2454,(R (R Z5052 u117 117) u124 124),(R Z5737 u127 127)⟩,⟨Z1363,(R u64 Z3221 64),(R (R (R Z5189 u84 84) u117 117) u127 127),(R (R (R Z5856 u114 114) u115 115) u127 127)⟩⟩,⟨⟨⟨Z267,Z6352,Z267,Z267⟩,(R u116 (R u100 Z1850 100) 116),Z3712,Z5424⟩,⟨⟨Z811,(R (R Z6592 u95 95) u111 111),Z811,Z811⟩,(R (R Z2159 u46 46) u58 58),(R (R Z4687 u114 114) u124 124),(R (R Z5562 u109 109) u117 117)⟩,⟨⟨(R Z1128 u94 94),(R Z7202 u75 75),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R Z2741 u54 54) u61 61),(R Z5081 u84 84),(R Z5772 u124 124)⟩,⟨(R u12 Z1402 12),Z3353,Z5236,Z5980⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z6400 u119 119),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1888,Z3778,(R Z5463 u127 127)⟩,⟨⟨(R Z911 u84 84),(R (R Z6708 u111 111) u119 119),(R Z911 u84 84),(R Z911 u84 84)⟩,(R (R Z2238 u75 75) u111 111),(R Z4950 u124 124),Z5608⟩,⟨⟨(R u120 Z1223 120),Z7589,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5119 u84 84) u109 109),(R Z5796 u114 114)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z3498,(R Z5283 u124 124),(R Z6028 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6148,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1627 u16 16) u30 30),Z3579,Z5341⟩,⟨⟨(R Z488 u76 76),(R Z6484 u111 111),(R Z488 u76 76),(R Z488 u76 76)⟩,(R u7 Z1990 7),Z3854,(R (R Z5501 u115 115) u124 124)⟩,⟨⟨Z987,Z6897,Z987,Z987⟩,(R (R Z2316 u46 46) u61 61),(R (R Z5030 u109 109) u114 114),(R (R Z5649 u117 117) u127 127)⟩,⟨Z1328,(R u57 Z3032 57),(R (R (R Z5171 u84 84) u109 109) u127 127),(R (R (R Z5834 u109 109) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6244 u77 77),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u100 Z1749 100),Z3644,(R Z5401 u124 124)⟩,⟨⟨(R Z625 u15 15),Z6550,(R Z625 u15 15),(R Z625 u15 15)⟩,(R u57 Z2089 57),(R Z4307 u124 124),(R Z5540 u124 124)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z7024 u111 111),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u57 Z2512 57),(R Z5060 u84 84),(R (R Z5746 u115 115) u127 127)⟩,⟨(R Z1389 u95 95),(R u64 (R u62 Z3267 62) 64),(R Z5206 u124 124),(R (R (R Z5864 u115 115) u117 117) u124 124)⟩⟩,⟨⟨⟨Z293,Z6364,Z293,Z293⟩,(R u116 (R u100 Z1856 100) 116),Z3718,(R Z5430 u127 127)⟩,⟨⟨(R u65 Z840 65),Z6636,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2183 u110 110),(R (R Z4731 u124 124) u127 127),(R Z5570 u124 124)⟩,⟨⟨(R u7 Z1139 7),(R Z7223 u75 75),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 Z2818 126),(R Z5088 u84 84),(R (R Z5778 u114 114) u127 127)⟩,⟨(R u12 Z1406 12),Z3382,(R Z5242 u115 115),Z5988⟩⟩,⟨⟨⟨(R u1 Z398 1),Z6412,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1922 u69 69) u109 109) u117 117),Z3784,(R Z5472 u127 127)⟩,⟨⟨(R (R Z916 u84 84) u114 114),(R Z6751 u75 75),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,Z2243,(R Z4965 u127 127),(R Z5623 u124 124)⟩,⟨⟨(R u57 Z1242 57),Z7593,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2953 121),(R (R Z5125 u84 84) u124 124),(R (R Z5805 u114 114) u124 124)⟩,⟨(R (R Z1470 u30 30) u61 61),Z3517,(R Z5296 u124 124),Z6048⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16455 ok16455)
