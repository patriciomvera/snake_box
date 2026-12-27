import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s29077 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424599) (lf 90117) (lf 90117)) (node (lf 88521290481808) (lf 112158642372636) (lf 88521290481808) (lf 88521290481808)) (node (lf 14295867589) (lf 1103464382010146836) (lf 14295867589) (lf 14295867589)) (node (lf 66528037642341) (lf 93465468403754) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1155085) (lf 819738704125280280) (lf 1155085) (lf 1155085)) (node (lf 12416508041) (lf 9150611975841031946284) (lf 12416508041) (lf 12416508041)) (node (lf 5436465223) (lf 134703731114058) (lf 5436465223) (lf 5436465223)) (lf 1657386792662138928)) (node (node (lf 14161207443) (lf 1117024658043895920) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 8486529194683838267446) (lf 16040583343) (lf 16040583343)) (node (lf 6376071191) (lf 828755799320117260) (lf 6376071191) (lf 6376071191)) (lf 2105565)) (node (node (lf 720660063086346376) (lf 8855446045267516456984) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9076626847213796245654) (lf 1026937271729553492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332689952801) (lf 720660608680460314) (lf 53332689952801) (lf 53332689952801)) (lf 3277089))) (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 1080987063388209180) (lf 15235063971) (lf 15235063971)) (node (lf 13960249480) (lf 134700241453078) (lf 13960249480) (lf 13960249480)) (node (lf 1071986469458690218) (lf 12348883014) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 647185) (lf 123154362794012) (lf 647185) (lf 647185)) (node (lf 11611234467) (lf 1026919677798383668) (lf 11611234467) (lf 11611234467)) (node (lf 62128917192781) (lf 7010438362724686807048) (lf 62128917192781) (lf 62128917192781)) (lf 974931)) (node (node (lf 117110136283283) (lf 1080947480969052184) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174686353) (lf 1008922871206674496) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769429) (lf 7674566191972782178324) (lf 66526963769429) (lf 66526963769429)) (lf 3195139)) (node (node (lf 2214830107) (lf 810742494416699420) (lf 2214830107) (lf 2214830107)) (node (lf 12752076954) (lf 1035947769519194202) (lf 12752076954) (lf 12752076954)) (node (lf 1859683) (lf 8781442900588476366880) (lf 1859683) (lf 1859683)) (lf 3211569))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565667) (lf 136347898544156) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314800843) (lf 134701181108260) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929895) (lf 1071961172301365310) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187857) (lf 100064618348598) (lf 1187857) (lf 1187857)) (node (lf 3288702989) (lf 8634058110177997701172) (lf 3288702989) (lf 3288702989)) (node (lf 15101206673) (lf 101164197281800) (lf 15101206673) (lf 15101206673)) (lf 1108019663920054450)) (node (node (lf 100615985504407) (lf 8486313005409049673752) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557187621) (lf 1035953265466703936) (lf 3557187621) (lf 3557187621)) (node (lf 120410684874907) (lf 720658410730946582) (lf 120410684874907) (lf 120410684874907)) (lf 3178765)) (node (node (lf 4228112407) (lf 954862082686615580) (lf 4228112407) (lf 4228112407)) (node (lf 11732417495893667069982) (lf 9150666049822886068324) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 57731139018789) (lf 936836690403262496) (lf 57731139018789) (lf 57731139018789)) (lf 3309887))) (node (node (node (lf 1368199) (lf 3473785) (lf 1368199) (lf 1368199)) (node (lf 10846928735012479320070) (lf 981879282807078956) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 121509793849541) (lf 1103512762401538096) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507192058063) (lf 114356189331536) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879456905) (lf 1008922873824018516) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 918834384642506806) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 6493920523659648335884) (lf 48933972254741) (lf 48933972254741)) (lf 16712130791)) (node (node (lf 48929945329673) (lf 1116976278525181976) (lf 48929945329673) (lf 48929945329673)) (node (lf 11437512784544503578662) (lf 8486529206778466173004) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8523620447) (lf 855766397270605846) (lf 8523620447) (lf 8523620447)) (lf 3162391)) (node (node (lf 35736342749213) (lf 1080963973643681820) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235326147) (lf 134699301781512) (lf 15235326147) (lf 15235326147)) (node (lf 56631493189671) (lf 936849888703545382) (lf 56631493189671) (lf 56631493189671)) (lf 3244363)))) (node (node (node (node (lf 155655) (lf 3440987) (lf 155655) (lf 155655)) (node (lf 1008894837821472912) (lf 1053958868151468060) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14295801989) (lf 1103475377126588436) (lf 14295801989) (lf 14295801989)) (node (lf 61030076604459) (lf 96764003287088) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017446539126980612) (lf 1026904286984699928) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589961) (lf 1116987274044571692) (lf 12416589961) (lf 12416589961)) (node (lf 6375989323) (lf 16442523736) (lf 6375989323) (lf 6375989323)) (lf 141303419363537)) (node (node (lf 1220629) (lf 136347898544139) (lf 1220629) (lf 1220629)) (node (lf 62126769446929) (lf 9150620988537844842550) (lf 62126769446929) (lf 62126769446929)) (node (lf 6375923735) (lf 999900281742016524) (lf 6375923735) (lf 6375923735)) (lf 140753864851676)) (node (node (lf 828750302635262088) (lf 8634103130781108699160) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 101717107974297) (lf 1035944470984310868) (lf 101717107974297) (lf 101717107974297)) (node (lf 1585320401054597152) (lf 999900282681540634) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3162407))) (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 1053967664244621340) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 134702523744288) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 999913478834339920) (lf 16175177963) (lf 16175177963))) (node (node (lf 81605370723245044590002182) (lf 136348502523932) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15772016811) (lf 1116991671687970868) (lf 15772016811) (lf 15772016811)) (node (lf 12396716473473078771728) (lf 828747002958528520) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 679987)) (node (node (lf 117110136283269) (lf 774702703086764056) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691405347) (lf 1080980466318344256) (lf 3691405347) (lf 3691405347)) (node (lf 1794139) (lf 828753600833699860) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 18143888187405) (lf 954857684640038940) (lf 18143888187405) (lf 18143888187405)) (node (lf 532525) (lf 8486529217773582450784) (lf 532525) (lf 532525)) (node (lf 7181459523) (lf 101165807894560) (lf 7181459523) (lf 7181459523)) (lf 3375413))) (node (node (node (lf 10000375941) (lf 3441009) (lf 10000375941) (lf 10000375941)) (node (lf 15369347237) (lf 8043591158634331406380) (lf 15369347237) (lf 15369347237)) (node (lf 1053962173398221003) (lf 134701315194918) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 69826572574823) (lf 104460584681534) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5435957261) (lf 100064618856502) (lf 5435957261) (lf 5435957261)) (node (lf 95119232770189) (lf 1008905281033994292) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 882780299661443080) (lf 1728595) (lf 1728595)) (lf 2007221)) (node (node (lf 819738705199775878) (lf 819738699360550936) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101716973740181) (lf 125352782102592) (lf 101716973740181) (lf 101716973740181)) (node (lf 990912328639266970) (lf 747680006213517334) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293453)) (node (node (lf 10805829783) (lf 1035926877187244060) (lf 10805829783) (lf 10805829783)) (node (lf 105015575691422) (lf 9150666050922397696102) (lf 105015575691422) (lf 105015575691422)) (node (lf 1603338648727093284) (lf 999887085186564128) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3547567))) (node (node (node (lf 1188959098322862084) (lf 3219847) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11745419427) (lf 1053936877918748716) (lf 11745419427) (lf 11745419427)) (node (lf 114912724033677) (lf 134704134553680) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080995317913796814) (lf 1071978764487688286) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14027202705) (lf 116557293273172) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 1026920777310011446) (lf 4228243495) (lf 4228243495)) (node (lf 1531270608053633044) (lf 666609715362562060) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2039929)) (node (node (lf 10330573015638421454856) (lf 8265096191712208519192) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 101717107957927) (lf 9150621000632472748108) (lf 101717107957927) (lf 101717107957927)) (node (lf 105785658228184424664121374) (lf 882787996242837526) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3408153)) (node (node (lf 35736342732825) (lf 116553870213148) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 134699302060040) (lf 1613893) (lf 1613893)) (node (lf 108203214755541699262988326) (lf 1071957877524906022) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3178833)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 1008926169741606940) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 134700107087892) (lf 125907840311429) (lf 125907840311429)) (node (lf 1630361895557480490) (lf 104465953390654) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112711552868493) (lf 1116976279532273688) (lf 112711552868493) (lf 112711552868493)) (node (lf 101166882275464) (lf 8486322028001467220020) (lf 101166882275464) (lf 101166882275464)) (node (lf 14027448523) (lf 5460866824533992112136) (lf 14027448523) (lf 14027448523)) (lf 141303419117745)) (node (node (lf 46731190542357) (lf 83567178907672) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124835161333678096) (lf 1116992771602710582) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12618104422856315682838) (lf 5903633724897170210836) (lf 12618104422856315682838) (lf 12618104422856315682838)) (lf 1720444884563509310)) (node (node (lf 10404368998033136959498) (lf 8634112137980363456536) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12416622745) (lf 1117009264277127252) (lf 12416622745) (lf 12416622745)) (node (lf 123709890896033) (lf 828753601639006240) (lf 123709890896033) (lf 123709890896033)) (lf 3309863))) (node (node (node (lf 1409359877) (lf 3309929) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275589) (lf 1053968763756265500) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385788735498) (lf 1103478676735262756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177957) (lf 12348883032) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695889) (lf 1008900883591462956) (lf 1695889) (lf 1695889)) (node (lf 26941055131685) (lf 8265096207105371308084) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101206735) (lf 738665111585325064) (lf 15101206735) (lf 15101206735)) (lf 2007251)) (node (node (lf 7822230218758660702340) (lf 9150359763266782461976) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170915) (lf 1053962166686400576) (lf 12148170915) (lf 12148170915)) (node (lf 1558297154224275482) (lf 101165002588180) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3547567)) (node (node (lf 1302559) (lf 1035922479140667420) (lf 1302559) (lf 1302559)) (node (lf 368669) (lf 9150621011627589025888) (lf 368669) (lf 368669)) (node (lf 15369789603) (lf 7674701306558673305632) (lf 15369789603) (lf 15369789603)) (lf 3359031))) (node (node (node (lf 13221666949) (lf 3391859) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499013) (lf 8633886968994110799916) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921925) (lf 134701583761450) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324327) (lf 8191291225207982391364) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288604689) (lf 126450682822663) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693907620) (lf 1026919679543509044) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 680003) (lf 74773770731528) (lf 680003) (lf 680003)) (lf 991351)) (node (node (lf 18143619768341) (lf 9150404799263056248856) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098979476296319124) (lf 126452293746752) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14832853197) (lf 8781442895090918227990) (lf 14832853197) (lf 14832853197)) (lf 3244303)) (node (node (lf 12819095707) (lf 98964502642716) (lf 12819095707) (lf 12819095707)) (node (lf 4362477601) (lf 1117021358905032810) (lf 4362477601) (lf 4362477601)) (node (lf 1099008066820260004) (lf 999889283538681892) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3342661))) (node (node (node (lf 1122437) (lf 3408255) (lf 1122437) (lf 1122437)) (node (lf 15503581351) (lf 8265096202707324796972) (lf 15503581351) (lf 15503581351)) (node (lf 8707854109071898132676) (lf 134706147819630) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1080995317645164718)) (node (node (lf 1812111379) (lf 1080987064931844192) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 1116992771199598646) (lf 11879702695) (lf 11879702695)) (node (lf 1098999269653364932) (lf 8191020978444014092300) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 206716307046488)) (node (node (lf 101715094462613) (lf 8855392002071987912728) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669479) (lf 8486511196778003169364) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008928926708908190) (lf 1071939182068809750) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3195163)) (node (node (lf 53328528744465) (lf 126450682822684) (lf 53328528744465) (lf 53328528744465)) (node (lf 55531042021381) (lf 1103475376589717516) (lf 55531042021381) (lf 55531042021381)) (node (lf 1108016365720846502) (lf 91265371258918) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342673)))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 3422904355) (lf 119855223881756) (lf 3422904355) (lf 3422904355)) (node (lf 12027736546106338197510) (lf 1103472078725873686) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407411962027) (lf 111063023042630) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 918828891648401540) (lf 98959536390155) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90068884478223274941366282) (lf 918833285130879028) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 666607517547266056) (lf 16040714443) (lf 16040714443)) (lf 9445818464107209818288)) (node (node (lf 83417800140907063963435012) (lf 1008889885857382424) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174686383) (lf 1053954470104891456) (lf 16174686383) (lf 16174686383)) (node (lf 5973385241) (lf 828747003763834900) (lf 5973385241) (lf 5973385241)) (lf 17248952545)) (node (node (lf 14698111123) (lf 8855491081263790243864) (lf 14698111123) (lf 14698111123)) (node (lf 12819194011) (lf 9150593986731289870426) (lf 12819194011) (lf 12819194011)) (node (lf 1153045214564941984) (lf 7674638256163890004000) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3244331))) (node (node (node (lf 2483134469) (lf 3457387) (lf 2483134469) (lf 2483134469)) (node (lf 11611185315) (lf 1117021358502264860) (lf 11611185315) (lf 11611185315)) (node (lf 129206375243971) (lf 134701180829732) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906676909) (lf 130854232637544) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433759) (lf 98960341893131) (lf 1433759) (lf 1433759)) (node (lf 24741897609229) (lf 9150539922645040398388) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432081) (lf 7674638242969750470664) (lf 14027432081) (lf 14027432081)) (lf 2023603)) (node (node (lf 3691192343) (lf 7822230218754297856024) (lf 3691192343) (lf 3691192343)) (node (lf 12282388627) (lf 1053965465221333056) (lf 12282388627) (lf 12282388627)) (node (lf 121510733373595) (lf 828750302432985110) (lf 121510733373595) (lf 121510733373595)) (lf 3227913)) (node (node (lf 6375612447) (lf 94566456066076) (lf 6375612447) (lf 6375612447)) (node (lf 69823350956087) (lf 1117015861346893920) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772442819) (lf 882793493800976416) (lf 15772442819) (lf 15772442819)) (lf 3522871))) (node (node (node (lf 319495) (lf 3375481) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 819749694476828716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1495237412451287052) (lf 1103492971191943216) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 110621361578709332299202606) (lf 130849266401350) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10805715085) (lf 136347495432199) (lf 10805715085) (lf 10805715085)) (node (lf 1433647) (lf 1053941277307781172) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 5903624713299868942348) (lf 14698569923) (lf 14698569923)) (lf 8523800631)) (node (node (lf 48930482233367) (lf 1026904284635594776) (lf 48930482233367) (lf 48930482233367)) (node (lf 1499191) (lf 1117024657037197376) (lf 1499191) (lf 1499191)) (node (lf 1008927827197329612) (lf 101165136805910) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3178773)) (node (node (lf 14966841503) (lf 1008906378532012060) (lf 14966841503) (lf 14966841503)) (node (lf 5033730115) (lf 1103472077786349576) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 855785095410728998) (lf 1892455) (lf 1892455)) (lf 3293511))) (node (node (node (lf 106507) (lf 3539327) (lf 106507) (lf 106507)) (node (lf 12416508069) (lf 9150566939844758159404) (lf 12416508069) (lf 12416508069)) (node (lf 8707854107422429315212) (lf 16442392646) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129856913457)) (node (node (lf 12013707411) (lf 1117018060974129252) (lf 12013707411) (lf 12013707411)) (node (lf 12819226795) (lf 9150566945342316298294) (lf 12819226795) (lf 12819226795)) (node (lf 1098999269653250196) (lf 693631314334793740) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 136905708437688)) (node (node (lf 101715631349909) (lf 981868290106933272) (lf 101715631349909) (lf 101715631349909)) (node (lf 135802505322647) (lf 8486529211176512684116) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610177917086) (lf 1071939182068957206) (lf 122610177917086) (lf 122610177917086)) (lf 3326235)) (node (node (lf 87046201075363972919820304) (lf 8456241180) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14295802051) (lf 1103492968776024076) (lf 14295802051) (lf 14295802051)) (node (lf 1108016365720846502) (lf 1071947978161979430) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3490133))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 155653) (lf 155653)) (node (lf 1008894837821472912) (lf 1008922871206674460) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15369609413) (lf 1103469879568367636) (lf 15369609413) (lf 15369609413)) (node (lf 1621357445551800420) (lf 936849889374634032) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 42334217805837) (lf 83571943931928) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589989) (lf 8855473077860397006892) (lf 12416589989) (lf 12416589989)) (node (lf 6376005711) (lf 1103503968053215306) (lf 6376005711) (lf 6376005711)) (lf 1657386792661942320)) (node (node (lf 12013756563) (lf 131950456062064) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 8855464076158700388406) (lf 1450033) (lf 1450033)) (node (lf 5973270551) (lf 792710507210866700) (lf 5973270551) (lf 5973270551)) (lf 2007277)) (node (node (lf 828750302635278484) (lf 9150593950447406153752) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9076653869361651826838) (lf 8634112170965712289876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287299617) (lf 828753601236353050) (lf 53332287299617) (lf 53332287299617)) (lf 3178789))) (node (node (node (lf 1597575) (lf 3457381) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 1117015860944044060) (lf 11476983971) (lf 11476983971)) (node (lf 1605768) (lf 134700241584150) (lf 1605768) (lf 1605768)) (node (lf 1071986469458493610) (lf 130854232637510) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 385055) (lf 125351036682251) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 1035926877187342388) (lf 129204227498147) (lf 129204227498147)) (node (lf 62128917192721) (lf 675614716802023432) (lf 62128917192721) (lf 62128917192721)) (lf 974899)) (node (node (lf 99516071190661) (lf 1116976278524887064) (lf 99516071190661) (lf 99516071190661)) (node (lf 1080961229026328720) (lf 1026937269984591936) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287332377) (lf 720657310145576980) (lf 53332287332377) (lf 53332287332377)) (lf 3227907)) (node (node (lf 15944730714125) (lf 819749693805658140) (lf 15944730714125) (lf 15944730714125)) (node (lf 11946770586) (lf 9150666044325327929434) (lf 11946770586) (lf 11946770586)) (node (lf 6913040483) (lf 855785095008075808) (lf 6913040483) (lf 6913040483)) (lf 3244337))) (node (node (node (lf 10000343173) (lf 3309935) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436579) (lf 6715425585324827770924) (lf 125906229436579) (lf 125906229436579)) (node (lf 129207314768067) (lf 1103512761596231716) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574827) (lf 936853182003937342) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1140957193) (lf 981884783385329718) (lf 1140957193) (lf 1140957193)) (node (lf 3020201997) (lf 981883683269722164) (lf 3020201997) (lf 3020201997)) (node (lf 16174948497) (lf 999900281473581064) (lf 16174948497) (lf 16174948497)) (lf 2040053)) (node (node (lf 100615985488019) (lf 8855247886883911794712) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557072917) (lf 1053967664244621376) (lf 3557072917) (lf 3557072917)) (node (lf 999920078253867210) (lf 738672808166719510) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195149)) (node (node (lf 6375596055) (lf 981883680853491740) (lf 6375596055) (lf 6375596055)) (node (lf 11732696719620923834398) (lf 1080989263351119972) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1603338648727339076) (lf 8781587015776552484896) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3350935))) (node (node (node (lf 1122313) (lf 3506553) (lf 1122313) (lf 1122313)) (node (lf 10847144907794593103878) (lf 1008900880973955116) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 134703329247300) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058031) (lf 999913473465630800) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14026940553) (lf 1053958868151468043) (lf 14026940553) (lf 14026940553)) (node (lf 3154468903) (lf 954863182198341686) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522516036) (lf 828743704692031500) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 16712130743)) (node (node (lf 48930482233353) (lf 83571339952152) (lf 48930482233353) (lf 48930482233353)) (node (lf 11437512784544503578646) (lf 8855464088253328293964) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510338079) (lf 855766398478565398) (lf 6510338079) (lf 6510338079)) (lf 3227927)) (node (node (lf 35736342749209) (lf 1116992771199516700) (lf 35736342749209) (lf 35736342749209)) (node (lf 14161633475) (lf 1103492968507588616) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 101166210547750) (lf 61029808136231) (lf 61029808136231)) (lf 3342667)))) (node (node (node (node (lf 155659) (lf 3473755) (lf 155659) (lf 155659)) (node (lf 123156108083344) (lf 1080980466318344220) (lf 123156108083344) (lf 123156108083344)) (node (lf 15369543813) (lf 1103478675661520916) (lf 15369543813) (lf 15369543813)) (node (lf 1630363545429098570) (lf 1071953475720118320) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000834017453136398098442) (lf 1035911486239457304) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 101166882275492) (lf 819754092523339828) (lf 101166882275492) (lf 101166882275492)) (node (lf 6375989319) (lf 134706147213400) (lf 6375989319) (lf 6375989319)) (lf 141303419363505)) (node (node (lf 15944596496403) (lf 774702701744455704) (lf 15944596496403) (lf 15944596496403)) (node (lf 11215908654132681342992) (lf 1035927978309894198) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856315781190) (lf 101164465848332) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 69826438225983)) (node (node (lf 1269787) (lf 8855464059666025971736) (lf 1269787) (lf 1269787)) (node (lf 136901614297269) (lf 8855491114249139077204) (lf 136901614297269) (lf 136901614297269)) (node (lf 123710025212113) (lf 84669375381530) (lf 123710025212113) (lf 123710025212113)) (lf 3211559))) (node (node (node (lf 873787397950718084) (lf 3424615) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8338730055520019054755) (lf 1080989262411497500) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 1103489671583268896) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726117) (lf 114361558171728) (lf 15906726117) (lf 15906726117))) (node (node (lf 1187975) (lf 810742499986800684) (lf 1187975) (lf 1187975)) (node (lf 15771984035) (lf 98964502741044) (lf 15771984035) (lf 15771984035)) (node (lf 14027448525) (lf 828750301493461000) (lf 14027448525) (lf 14027448525)) (lf 1666396739890462770)) (node (node (lf 810731505810817156) (lf 7822194189957278826520) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3691405331) (lf 1117009263874179136) (lf 3691405331) (lf 3691405331)) (node (lf 52232909840411) (lf 765693306419363860) (lf 52232909840411) (lf 52232909840411)) (lf 3449251)) (node (node (lf 2214830101) (lf 981879282806915100) (lf 2214830101) (lf 2214830101)) (node (lf 532509) (lf 8855464099248444571744) (lf 532509) (lf 532509)) (node (lf 15504023779) (lf 999900283084193824) (lf 15504023779) (lf 15504023779)) (lf 3391797))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 12148056197) (lf 8264952087519248678956) (lf 12148056197) (lf 12148056197)) (node (lf 1053962173263995074) (lf 1103503965637296166) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 62129856897103) (lf 1071961172301512766) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 2214731785) (lf 116557292929088) (lf 2214731785) (lf 2214731785)) (node (lf 97318390243469) (lf 8486529193584326639668) (lf 97318390243469) (lf 97318390243469)) (node (lf 696403) (lf 999873890375745544) (lf 696403) (lf 696403)) (lf 2023543)) (node (node (lf 819742003801809030) (lf 7822239225953552613400) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 99517816152213) (lf 1053968763756265536) (lf 99517816152213) (lf 99517816152213)) (node (lf 999919527894007962) (lf 747680007421476886) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326221)) (node (node (lf 12819112095) (lf 1053941275965161500) (lf 12819112095) (lf 12819112095)) (node (lf 4362592305) (lf 1080990362862747750) (lf 4362592305) (lf 4362592305)) (node (lf 125909316706469) (lf 828753601907441700) (lf 125909316706469) (lf 125909316706469)) (lf 3178821))) (node (node (node (lf 1188963496369373188) (lf 3416479) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12282290339) (lf 1080958476085624876) (lf 12282290339) (lf 12282290339)) (node (lf 121510062301325) (lf 16443179096) (lf 121510062301325) (lf 121510062301325)) (lf 1080995317913796782)) (node (node (lf 7674638256168252833928) (lf 1008926172358901850) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468967) (lf 1035927976698970166) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522401300) (lf 7453151215494289850380) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 1693419988264484952)) (node (node (lf 10330573015638421438472) (lf 8412670144302153367576) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105015777091751) (lf 9150666036628746534988) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025195727) (lf 82469278236694) (lf 123710025195727) (lf 123710025195727)) (lf 3490073)) (node (node (lf 53328528777241) (lf 119852807749660) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042021443) (lf 1103512759717183496) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143526567) (lf 855775193363628070) (lf 131407143526567) (lf 131407143526567)) (lf 3211601)))) (node (node (node (node (lf 548883) (lf 3375457) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 1035947767908483100) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 1103492969312894996) (lf 125908377182341) (lf 125908377182341)) (node (lf 13355938164155175485482) (lf 104465953521726) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112711552835717) (lf 83571944439832) (lf 112711552835717) (lf 112711552835717)) (node (lf 101166882259080) (lf 8633895980591412068404) (lf 101166882259080) (lf 101166882259080)) (node (lf 14966989007) (lf 5534689829625983565832) (lf 14966989007) (lf 14966989007)) (lf 1153054011731837136)) (node (node (lf 46732801155093) (lf 918817891967795224) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124835161333661712) (lf 954875276826345536) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 12618104422855913029654) (lf 828744804740546580) (lf 12618104422855913029654) (lf 12618104422855913029654)) (lf 1720444884026638398)) (node (node (lf 10671579283) (lf 8855473066865280729112) (lf 10671579283) (lf 10671579283)) (node (lf 16711622837) (lf 8412724223781565628506) (lf 16711622837) (lf 16711622837)) (node (lf 141302345375905) (lf 747685504979615776) (lf 141302345375905) (lf 141302345375905)) (lf 3326247))) (node (node (node (lf 2483101701) (lf 3342697) (lf 2483101701) (lf 2483101701)) (node (lf 10773132750418740527108) (lf 1080990361923141660) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 120410416455883) (lf 134702523777060) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177933) (lf 130854232637528) (lf 16175177933) (lf 16175177933))) (node (node (lf 1302663) (lf 1116987274648551468) (lf 1302663) (lf 1302663)) (node (lf 3288703019) (lf 8412670159695316156468) (lf 3288703019) (lf 3288703019)) (node (lf 16174948559) (lf 738665112659066888) (lf 16174948559) (lf 16174948559)) (lf 2007219)) (node (node (lf 954862087049461892) (lf 774702707247513624) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12148170899) (lf 1117012562409111616) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224209946) (lf 8191291198819703324692) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3383707)) (node (node (lf 2214846491) (lf 1053936877918584860) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 1035951068054077536) (lf 1564735) (lf 1564735)) (node (lf 15772475619) (lf 855771896036704288) (lf 15772475619) (lf 15772475619)) (lf 3408183))) (node (node (node (lf 13221798021) (lf 3424627) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 8855247897879028072492) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388921869) (lf 1103512761998884906) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833871) (lf 999906875724726340) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5436088337) (lf 126452897726528) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693907596) (lf 8855473082258443518004) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698586323) (lf 1071931485487693832) (lf 14698586323) (lf 14698586323)) (lf 8121147447)) (node (node (lf 13745439023113) (lf 918817891968090136) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002839869819446395028) (lf 1080992560946430016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101305045) (lf 855785094336987158) (lf 15101305045) (lf 15101305045)) (lf 3260687)) (node (node (lf 14966579355) (lf 100059853537308) (lf 14966579355) (lf 14966579355)) (node (lf 1441187619047604256) (lf 1117024657439916144) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1099004218327990436) (lf 90166933520420) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3162439))) (node (node (node (lf 10268844169) (lf 3441023) (lf 10268844169) (lf 10268844169)) (node (lf 15503646887) (lf 8634031084182186917932) (lf 15503646887) (lf 15503646887)) (node (lf 8117504253868195217548) (lf 134702925807678) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1076488969238724782)) (node (node (lf 1812127763) (lf 1117015861950873696) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 100064014368822) (lf 12819243183) (lf 12819243183)) (node (lf 1098999269653364884) (lf 666609717644263436) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141303956299961)) (node (node (lf 88520954929289) (lf 9150539907251877609496) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642841239) (lf 8634085149367948017748) (lf 105015642841239) (lf 105015642841239)) (node (lf 123160269373598) (lf 8191291199919214952470) (lf 123160269373598) (lf 123160269373598)) (lf 3244315)) (node (node (lf 53330676293657) (lf 128649974513692) (lf 53330676293657) (lf 53330676293657)) (node (lf 11953868503918561476612) (lf 1103478675124649996) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 130857387704486) (lf 999890383050162214) (lf 130857387704486) (lf 130857387704486)) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 1026943867054456860) (lf 11208532131) (lf 11208532131)) (node (lf 14027366537) (lf 1103478675795738646) (lf 14027366537) (lf 14027366537)) (node (lf 131407411765419) (lf 114361557975110) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 112161729937549) (lf 9060220956) (lf 112161729937549) (lf 112161729937549)) (node (lf 10994736874783047434250) (lf 954862082686713908) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040845519) (lf 666607518621007880) (lf 16040845519) (lf 16040845519)) (lf 1153054011731607728)) (node (node (lf 83418980732527781374738436) (lf 1026904284635299864) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686289) (lf 1080976068271767616) (lf 11879686289) (lf 11879686289)) (node (lf 8120967257) (lf 693635712381304852) (lf 8120967257) (lf 8120967257)) (lf 141303889133792)) (node (node (lf 119857371898002) (lf 1053925884144992280) (lf 119857371898002) (lf 119857371898002)) (node (lf 12013887643) (lf 8855464095949909688410) (lf 12013887643) (lf 12013887643)) (node (lf 9445746397716005126304) (lf 792721501253402656) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3260715))) (node (node (node (lf 4630618117) (lf 3506539) (lf 4630618117) (lf 4630618117)) (node (lf 12148056227) (lf 128651317035036) (lf 12148056227) (lf 12148056227)) (node (lf 129207314784459) (lf 1103492970386636836) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906480301) (lf 104459510792254) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695903) (lf 1008905281637974068) (lf 1695903) (lf 1695903)) (node (lf 3020251149) (lf 954862085505450036) (lf 3020251149) (lf 3020251149)) (node (lf 132506252353741) (lf 792708308187611144) (lf 132506252353741) (lf 132506252353741)) (lf 1859795)) (node (node (lf 3691241495) (lf 8043591147639215128600) (lf 3691241495) (lf 3691241495)) (node (lf 1466531) (lf 1080987063388209216) (lf 1466531) (lf 1466531)) (node (lf 122610245066955) (lf 7010483406417541988374) (lf 122610245066955) (lf 122610245066955)) (lf 3260681)) (node (node (lf 2080595991) (lf 819754091852234780) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956079) (lf 9150621013826612281444) (lf 69823350956079) (lf 69823350956079)) (node (lf 15772442787) (lf 8191237162221244547104) (lf 15772442787) (lf 15772442787)) (lf 3162431))) (node (node (node (lf 581639) (lf 3408249) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 9150404810258172526636) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 134701986283568) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192090855) (lf 122052770775110) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 11879456909) (lf 136348502523968) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 9150666023434607001652) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 6051198665889813790732) (lf 14698569875) (lf 14698569875)) (lf 974951)) (node (node (lf 48929945346057) (lf 1035911484024553496) (lf 48929945346057) (lf 48929945346057)) (node (lf 30239992635415) (lf 131949851967552) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 999900282413105174) (lf 1826911) (lf 1826911)) (lf 3195157)) (node (node (lf 8191210140627843104918) (lf 1026920777309929500) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5033746499) (lf 1103478674856214536) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 882806693175001126) (lf 61029942616135) (lf 61029942616135)) (lf 3342663))) (node (node (node (lf 221195) (lf 83571943637016) (lf 221195) (lf 221195)) (node (lf 11208532105) (lf 9150593961442522431532) (lf 11208532105) (lf 11208532105)) (node (lf 8707854109071898083468) (lf 134705073340486) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856716849)) (node (node (lf 14161191059) (lf 125353386295396) (lf 14161191059) (lf 14161191059)) (node (lf 16040452267) (lf 8412724203990356328502) (lf 16040452267) (lf 16040452267)) (node (lf 5973368903) (lf 828750301761896460) (lf 5973368903) (lf 5973368903)) (lf 140754200461496)) (node (node (lf 101715094446217) (lf 8412724187497681911832) (lf 101715094446217) (lf 101715094446217)) (node (lf 7010591510958326464662) (lf 8634103163766457532500) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 999881587628425238) (lf 1843297) (lf 1843297)) (lf 3178785)) (node (node (lf 87046201075363972919787536) (lf 1026932871938015260) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15369543875) (lf 134699570364428) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243941) (lf 999890383721447462) (lf 62129454243941) (lf 62129454243941)) (lf 3539285))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 286725) (lf 286725)) (node (lf 123156108132504) (lf 1026937269984591900) (lf 123156108132504) (lf 123156108132504)) (node (lf 13758931077) (lf 1103472078591655956) (lf 13758931077) (lf 13758931077)) (node (lf 1621361844068098150) (lf 1071953475719970864) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 80999653353768227677749252) (lf 954846692946640920) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879620745) (lf 9150620983040286703660) (lf 11879620745) (lf 11879620745)) (node (lf 7449747535) (lf 134703731245130) (lf 7449747535) (lf 7449747535)) (lf 1657386792259289136)) (node (node (lf 14161240211) (lf 136347898544135) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446959) (lf 9150611981338590085174) (lf 62126769446959) (lf 62126769446959)) (node (lf 6376022039) (lf 855785093665898508) (lf 6376022039) (lf 6376022039)) (lf 2007261)) (node (node (lf 828746454143238280) (lf 1008889887871205400) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653868811560468630) (lf 8855473099850629562452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457315920) (lf 792718203792261146) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195173))) (node (node (node (lf 1335443) (lf 3506533) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 123153758814236) (lf 12013854883) (lf 12013854883)) (node (lf 1704072) (lf 134700510019610) (lf 1704072) (lf 1704072)) (node (lf 1062978719843958954) (lf 999910180299456586) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 647199) (lf 126452897726492) (lf 647199) (lf 647199)) (node (lf 15772000427) (lf 1053941275965259828) (lf 15772000427) (lf 15772000427)) (node (lf 12396644407632502292496) (lf 8191029983444245594120) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 811091)) (node (node (lf 117108257235077) (lf 83571339657240) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466419) (lf 1035944469373550656) (lf 1466419) (lf 1466419)) (node (lf 66526426865689) (lf 8191075026037589147668) (lf 66526426865689) (lf 66526426865689)) (lf 3252619)) (node (node (lf 1946378261) (lf 94562295316508) (lf 1946378261) (lf 1946378261)) (node (lf 104465551409306) (lf 1080983765792981082) (lf 104465551409306) (lf 104465551409306)) (node (lf 7181475939) (lf 101165807747104) (lf 7181475939) (lf 7181475939)) (lf 3309873))) (node (node (node (lf 11074084997) (lf 3375473) (lf 11074084997) (lf 11074084997)) (node (lf 12148121765) (lf 810742495222071340) (lf 12148121765) (lf 12148121765)) (node (lf 981897982156300482) (lf 134702523793446) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129856929871) (lf 8191291221909447508030) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 2214731789) (lf 1008906381149601846) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292645) (lf 8412724202890844700724) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353681) (lf 101164197412872) (lf 132506252353681) (lf 132506252353681)) (lf 2007269)) (node (node (lf 6715326495144419672198) (lf 9150395792063801491480) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1387137825643986964) (lf 1080989262411497536) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999920078253867162) (lf 738672809240461334) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244301)) (node (node (lf 6375858207) (lf 1008905279020367900) (lf 6375858207) (lf 6375858207)) (node (lf 12819292335) (lf 1117018060370149476) (lf 12819292335) (lf 12819292335)) (node (lf 1603338648727339044) (lf 999887084515426336) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3506497))) (node (node (node (lf 9739988966106397196292) (lf 3539321) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144912192639614982) (lf 1026915279751872556) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121509793849485) (lf 16443179078) (lf 121509793849485) (lf 121509793849485)) (node (lf 131407411994831) (lf 122052770775128) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 11879587985) (lf 1080980467862077524) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 981884780365217846) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522515988) (lf 7010429357724455305228) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 16577781943)) (node (node (lf 10330573015638421454868) (lf 7822338305145354944536) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11437512780695877238806) (lf 9150611993433217990732) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8523604059) (lf 8191210135125922136086) (lf 8523604059) (lf 8523604059)) (lf 3277079)) (node (node (lf 53328528793625) (lf 100064014286876) (lf 53328528793625) (lf 53328528793625)) (node (lf 15235375299) (lf 134699301928968) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798918) (lf 999900283486847014) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391821)))) (node (node (node (node (lf 286731) (lf 3490139) (lf 286731) (lf 286731)) (node (lf 1335331) (lf 1117009263874179100) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 134702523645972) (lf 125908377247941) (lf 125908377247941)) (node (lf 1630363545429098538) (lf 104465953243198) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 95117487743109) (lf 1053925884748972056) (lf 95117487743109) (lf 95117487743109)) (node (lf 96768164659336) (lf 7822239241346715402292) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449731143) (lf 134705073422430) (lf 7449731143) (lf 7449731143)) (lf 132507191877809)) (node (node (lf 46731190509587) (lf 810731499300290584) (lf 46731190509587) (lf 46731190509587)) (node (lf 11216124835161333678124) (lf 9150666024534118629430) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12618104422856315781142) (lf 999876089399148556) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 1720444884563640414)) (node (node (lf 10404098780955983101962) (lf 9150611964845915668504) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12416639129) (lf 9150666041026793046100) (lf 12416639129) (lf 12416639129)) (node (lf 141302345490641) (lf 738678305724858400) (lf 141302345490641) (lf 141302345490641)) (lf 3227943))) (node (node (node (lf 1089541) (lf 3457383) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 1117018059967332380) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 134700912541728) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726093) (lf 1071971072872398928) (lf 15906726093) (lf 15906726093))) (node (node (lf 1302673) (lf 94567060209708) (lf 1302673) (lf 1302673)) (node (lf 1053937981860438178) (lf 7822338320538517733428) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 123709085573325) (lf 720650713075810312) (lf 123709085573325) (lf 123709085573325)) (lf 2023669)) (node (node (lf 954846693886673028) (lf 8043555118842196099096) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12282405043) (lf 116556688949312) (lf 12282405043) (lf 12282405043)) (node (lf 50033349713947) (lf 792714904183635988) (lf 50033349713947) (lf 50033349713947)) (lf 3482023)) (node (node (lf 2214830093) (lf 1008900880973791260) (lf 2214830093) (lf 2214830093)) (node (lf 434221) (lf 9150612004428334268512) (lf 434221) (lf 434221)) (node (lf 15772459235) (lf 101165808025632) (lf 15772459235) (lf 15772459235)) (lf 3506485))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 15369412773) (lf 8412526040109193527340) (lf 15369412773) (lf 15369412773)) (node (lf 1053962173398212802) (lf 134701315325990) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856897071) (lf 1071961172301643838) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3288473609) (lf 123154362794048) (lf 3288473609) (lf 3288473609)) (node (lf 130304007577741) (lf 8855464075059188760628) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 936823496263729160) (lf 6107603027) (lf 6107603027)) (lf 8523817079)) (node (node (lf 819742003734659206) (lf 8264961083723387158552) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101716973625493) (lf 1080990361923141696) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101305051) (lf 8191102048734865047574) (lf 15101305051) (lf 15101305051)) (lf 3162383)) (node (node (lf 14966595743) (lf 1080962874132037660) (lf 14966595743) (lf 14966595743)) (node (lf 4362592289) (lf 1117019159881777254) (lf 4362592289) (lf 4362592289)) (node (lf 130307497435301) (lf 828755800930730020) (lf 130307497435301) (lf 130307497435301)) (lf 3195205))) (node (node (node (lf 1188963496839159814) (lf 3359103) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15503515811) (lf 1116987273641459756) (lf 15503515811) (lf 15503515811)) (node (lf 130306155323533) (lf 134705074077790) (lf 130306155323533) (lf 130306155323533)) (lf 8855513644349823500462)) (node (node (lf 1204243) (lf 1026943869403299936) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 1053942375476887606) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 7674512144379207122956) (lf 117112149942421) (lf 117112149942421)) (lf 206716307161192)) (node (node (lf 88520954929301) (lf 8486457120597125791768) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015777091735) (lf 9150566961834990714964) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025195679) (lf 999881586957139990) (lf 123710025195679) (lf 123710025195679)) (lf 3522841)) (node (node (lf 53330676293661) (lf 123151745286172) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042086981) (lf 1103463281961631756) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941351) (lf 855775195645329446) (lf 135805726941351) (lf 135805726941351)) (lf 3244369)))) (node (node (node (node (lf 548899) (lf 3408225) (lf 548899) (lf 548899)) (node (lf 3422871587) (lf 1053962166686400540) (lf 3422871587) (lf 3422871587)) (node (lf 8412670172895966150788) (lf 134700107235348) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407546245291) (lf 1071961177267748926) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 94567664820356) (lf 98959536390151) (lf 94567664820356) (lf 94567664820356)) (node (lf 1400875) (lf 8855256909476329340980) (lf 1400875) (lf 1400875)) (node (lf 16040730831) (lf 5903624711100845686792) (lf 16040730831) (lf 16040730831)) (lf 1153054011731837104)) (node (node (lf 46731190509573) (lf 954846689523630104) (lf 46731190509573) (lf 46731190509573)) (node (lf 11879702701) (lf 1026932871938015296) (lf 11879702701) (lf 11879702701)) (node (lf 6510288981) (lf 675621313871790100) (lf 6510288981) (lf 6510288981)) (lf 17249018097)) (node (node (lf 120407194820755) (lf 9150620972045170425880) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622809) (lf 8486511200076538052698) (lf 16711622809) (lf 16711622809)) (node (lf 1153045214564942032) (lf 828759099197227040) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3162411))) (node (node (node (lf 4630585349) (lf 3391851) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927599370608674) (lf 1117019159478976540) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 129206509478091) (lf 1103486373316771876) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175177901) (lf 122058139566174) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433735) (lf 98960341893127) (lf 1433735) (lf 1433735)) (node (lf 26941055131661) (lf 8486457135990288580660) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101206733) (lf 828753600028393480) (lf 15101206733) (lf 15101206733)) (lf 2023651)) (node (node (lf 954862087250813060) (lf 6715425574329711493144) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1499315) (lf 1026943867054456896) (lf 1499315) (lf 1499315)) (node (lf 1558295504352788506) (lf 81370840498196) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178761)) (node (node (lf 2214846487) (lf 1080958476085461020) (lf 2214846487) (lf 2214846487)) (node (lf 35738356211759) (lf 9150666047623862812768) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007363) (lf 8191210140623480274976) (lf 15504007363) (lf 15504007363)) (lf 3424567))) (node (node (node (lf 73735) (lf 3506547) (lf 73735) (lf 73735)) (node (lf 125905692565637) (lf 9150395803058917769260) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 134702523875376) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833839) (lf 107759119564868) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 5436219409) (lf 126450682822667) (lf 5436219409) (lf 5436219409)) (node (lf 1062944631225090188) (lf 9150620987438333214772) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916739) (lf 5534689831825006821388) (lf 14295916739) (lf 14295916739)) (lf 8523800679)) (node (node (lf 48929945346069) (lf 954846689523925016) (lf 48929945346069) (lf 48929945346069)) (node (lf 1098977826827436180) (lf 1117021358502264896) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305037) (lf 101165136658454) (lf 15101305037) (lf 15101305037)) (lf 3293455)) (node (node (lf 12819095703) (lf 918834384642424860) (lf 12819095703) (lf 12819095703)) (node (lf 1597507) (lf 1103458883646619656) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 828755801064947750) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211591))) (node (node (node (lf 1187977) (lf 3473791) (lf 1187977) (lf 1187977)) (node (lf 8486322024707295297670) (lf 9150539918246993887276) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707800064226900869260) (lf 1103503967247908926) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1974385)) (node (node (lf 10134659219) (lf 123154363039840) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 8634031089679745056822) (lf 16040468655) (lf 16040468655)) (node (lf 1098995421161226388) (lf 8781316788803793485836) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140754200477940)) (node (node (lf 101715631349911) (lf 954846692342661144) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015642742935) (lf 8855446078252865290324) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008928926708908190) (lf 999881586957287446) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277083)) (node (node (lf 87045020344130017658339344) (lf 131948912050204) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 11953940565910645915652) (lf 134702523580428) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 135255434215590) (lf 999890383050309670) (lf 135255434215590) (lf 135255434215590)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 1035951066443415580) (lf 11476967587) (lf 11476967587)) (node (lf 1704132) (lf 134702523662358) (lf 1704132) (lf 1704132)) (node (lf 129207851638955) (lf 12348751942) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112161729912964) (lf 4295196683) (lf 112161729912964) (lf 112161729912964)) (node (lf 11745468587) (lf 981883680853590068) (lf 11745468587) (lf 11745468587)) (node (lf 1712209) (lf 5903633718300100444168) (lf 1712209) (lf 1712209)) (lf 1153054011597390000)) (node (node (lf 99516071190675) (lf 1035911484024258584) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686381) (lf 112158642372672) (lf 16174686381) (lf 16174686381)) (node (lf 6510288921) (lf 828750302298767380) (lf 6510288921) (lf 6510288921)) (lf 3162371)) (node (node (lf 18143888236565) (lf 9150666008041444212760) (lf 18143888236565) (lf 18143888236565)) (node (lf 12752142506) (lf 9150612001129799385178) (lf 12752142506) (lf 12752142506)) (node (lf 1153045214564843680) (lf 8191147090228696973344) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3309867))) (node (node (node (lf 4630683653) (lf 3162479) (lf 4630683653) (lf 4630683653)) (node (lf 15369281699) (lf 1117024657037197340) (lf 15369281699) (lf 15369281699)) (node (lf 120410416439491) (lf 134701180977188) (lf 120410416439491) (lf 120410416439491)) (node (lf 8855504637150434525356) (lf 999903577189695550) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1695919) (lf 1080962875676033076) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 8265123228703135580212) (lf 3288703013) (lf 3288703013)) (node (lf 132505178579089) (lf 855785093397463048) (lf 132505178579089) (lf 132505178579089)) (lf 1859763)) (node (node (lf 84022336846697872777953286) (lf 8264952076524132401176) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466515) (lf 1117015860944044096) (lf 1466515) (lf 1466515)) (node (lf 122610245066907) (lf 720658409657204758) (lf 122610245066907) (lf 122610245066907)) (lf 3293449)) (node (node (lf 4228112411) (lf 98960341893148) (lf 4228112411) (lf 4228112411)) (node (lf 69823216672815) (lf 1035953267077333092) (lf 69823216672815) (lf 69823216672815)) (node (lf 8634112179769926238370) (lf 87966836375584) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244351))) (node (node (node (lf 1122439) (lf 3424633) (lf 1122439) (lf 1122439)) (node (lf 56628540137507) (lf 918828887084367916) (lf 56628540137507) (lf 56628540137507)) (node (lf 121510062301387) (lf 1103503966308384816) (lf 121510062301387) (lf 121510062301387)) (node (lf 132507192090831) (lf 1071978764487606342) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14026940557) (lf 136347495432203) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 1080962875072053300) (lf 3288719399) (lf 3288719399)) (node (lf 981901281160872082) (lf 6124985642184786214924) (lf 981901281160872082) (lf 981901281160872082)) (lf 7986798647)) (node (node (lf 18143619751945) (lf 1053925882802470936) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638307581975) (lf 136347898544192) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338139) (lf 101165136936982) (lf 6510338139) (lf 6510338139)) (lf 3227925)) (node (node (lf 1318945) (lf 1035927976698888220) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 134702523547656) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 101166210400294) (lf 61029942616103) (lf 61029942616103)) (lf 3162443))) (node (node (node (lf 352267) (lf 774702707851493400) (lf 352267) (lf 352267)) (node (lf 12416589991) (lf 8486529189186280128556) (lf 12416589991) (lf 12416589991)) (node (lf 1695823) (lf 16442523718) (lf 1695823) (lf 1695823)) (lf 62129454063665)) (node (node (lf 10403111059) (lf 1117019160485757030) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 8486511180285328752694) (lf 12819226791) (lf 12819226791)) (node (lf 5973368855) (lf 720652912099065868) (lf 5973368855) (lf 5973368855)) (lf 2105589)) (node (node (lf 101715631349897) (lf 8486511163792654336024) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361651925158) (lf 8855464092651374805076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690018385) (lf 1071939182069088278) (lf 53332690018385) (lf 53332690018385)) (lf 3211553)) (node (node (lf 87046201075363972785569808) (lf 1053954470104891420) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 117111747289283) (lf 134699570495500) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755045) (lf 8781650069469870669862) (lf 66527500755045) (lf 66527500755045)) (lf 3359063))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 548869) (lf 548869)) (node (lf 123156108132496) (lf 1035944469373550620) (lf 123156108132496) (lf 123156108132496)) (node (lf 15369674949) (lf 1103473178103300116) (lf 15369674949) (lf 15369674949)) (node (lf 1925227) (lf 999895880608448560) (lf 1925227) (lf 1925227))) (node (node (lf 81000833945388945089052676) (lf 1008889888475185176) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416491657) (lf 9150666019036560490540) (lf 12416491657) (lf 12416491657)) (node (lf 5302214727) (lf 134705073340504) (lf 5302214727) (lf 5302214727)) (lf 132507192107185)) (node (node (lf 7748434236364146507923) (lf 136348502573176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 8855473083357955145782) (lf 62126769446957) (lf 62126769446957)) (node (lf 5570617367) (lf 101164465717260) (lf 5570617367) (lf 5570617367)) (lf 1941725)) (node (node (lf 828750302635278472) (lf 8486529178191163850776) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416639157) (lf 9150621005030519259220) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401457315872) (lf 936849887898239002) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3227941))) (node (node (node (lf 1597587) (lf 3539301) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 1035953265466703900) (lf 12013887651) (lf 12013887651)) (node (lf 13960249480) (lf 1103472079396962336) (lf 13960249480) (lf 13960249480)) (node (lf 1071985919098699946) (lf 114361558040656) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 647215) (lf 126450682527755) (lf 647215) (lf 647215)) (node (lf 11745452195) (lf 1080962874132135988) (lf 11745452195) (lf 11745452195)) (node (lf 12396716465226540220432) (lf 675614717875765256) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 811059)) (node (node (lf 117110136316053) (lf 6641602569237720039448) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691421747) (lf 1053958868151468096) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769369) (lf 720657311219318804) (lf 66526963769369) (lf 66526963769369)) (lf 3260675)) (node (node (lf 1946378253) (lf 918828887084204060) (lf 1946378253) (lf 1946378253)) (node (lf 532533) (lf 1117012562812010586) (lf 532533) (lf 532533)) (node (lf 7181492323) (lf 936849888300892192) (lf 7181492323) (lf 7181492323)) (lf 3326257))) (node (node (node (lf 13221568645) (lf 3408241) (lf 13221568645) (lf 13221568645)) (node (lf 11611185285) (lf 7822230229749414133804) (lf 11611185285) (lf 11611185285)) (node (lf 1053955576194228418) (lf 134701315047462) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 62129856929839) (lf 999903577189843006) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3288473613) (lf 1116992772206690358) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292621) (lf 8634085131775761973300) (lf 97318390292621) (lf 97318390292621)) (node (lf 8855446076609906966672) (lf 855758702970912776) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2007253)) (node (node (lf 711652314142883974) (lf 810731504266543128) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 101716973740197) (lf 1117018059967332416) (lf 101716973740197) (lf 101716973740197)) (node (lf 999920078253801626) (lf 828753600967917590) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260685)) (node (node (lf 10805829787) (lf 1026919677798285340) (lf 10805829787) (lf 10805829787)) (node (lf 12819292319) (lf 9150639029324633423974) (lf 12819292319) (lf 12819292319)) (node (lf 1603336999258325028) (lf 87967910264864) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3522881))) (node (node (node (lf 9739988966106397196292) (lf 3187075) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10847144912193109417990) (lf 1035922479140831276) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 121510062301381) (lf 134703731900490) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407411994799) (lf 130849266532440) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14027071633) (lf 1117009264881107028) (lf 14027071633) (lf 14027071633)) (node (lf 7449468971) (lf 1008906378532094006) (lf 7449468971) (lf 7449468971)) (node (lf 12544182333624451366932) (lf 7231790286609372577804) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 136356019617974)) (node (node (lf 10330573011789929414664) (lf 9150503878454858579992) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512784544503480342) (lf 8855473095452583051340) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8523604047) (lf 855766399552307222) (lf 8523604047) (lf 8523604047)) (lf 3293463)) (node (node (lf 18143888220177) (lf 112155286831132) (lf 18143888220177) (lf 18143888220177)) (node (lf 1017928978064244931) (lf 1103503963624030216) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 108203214782563847118798886) (lf 101166210678822) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490125)))) (node (node (node (node (lf 548875) (lf 3244383) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 116556688949276) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 1103489670777962516) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630363545428901930) (lf 936853188446388286) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112709673787525) (lf 1080947482513244184) (lf 112709673787525) (lf 112709673787525)) (node (lf 101166211170440) (lf 8412535051706494795828) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449862223) (lf 134706147213416) (lf 7449862223) (lf 7449862223)) (lf 132507057660081)) (node (node (lf 29139004497941) (lf 819738698689249304) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795126800) (lf 1080963974583681078) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104419557378146326) (lf 76972793987084) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 1720444884563640382)) (node (node (lf 85232590831888008332066826) (lf 1026904286380720152) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 1080980467258097748) (lf 16711622839) (lf 16711622839)) (node (lf 123710025113761) (lf 738678306798600224) (lf 123710025113761) (lf 123710025113761)) (lf 3260711))) (node (node (node (lf 872488965) (lf 3178857) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 125352782102556) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 134700912672800) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726061) (lf 122058139484248) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433745) (lf 954857688062918700) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 9150503893848021368884) (lf 1417261) (lf 1417261)) (node (lf 132505178595533) (lf 720650714149552136) (lf 132505178595533) (lf 132505178595533)) (lf 2007267)) (node (node (lf 954862087250813074) (lf 8264916047727113371672) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1482931) (lf 1026940568519524416) (lf 1482931) (lf 1482931)) (node (lf 1558297154224275530) (lf 936849887495585812) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3514795)) (node (node (lf 1946329101) (lf 1026915279751708700) (lf 1946329101) (lf 1946329101)) (node (lf 434205) (lf 1026943868799320160) (lf 434205) (lf 434205)) (node (lf 15369789635) (lf 1071957877122252832) (lf 15369789635) (lf 15369789635)) (lf 3522869))) (node (node (node (lf 11074183301) (lf 3359091) (lf 11074183301) (lf 11074183301)) (node (lf 15369281669) (lf 8486313016404165951532) (lf 15369281669) (lf 15369281669)) (node (lf 1679437) (lf 1103512761730449446) (lf 1679437) (lf 1679437)) (node (lf 69826572574767) (lf 107758045675588) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5435957257) (lf 125353386082368) (lf 5435957257) (lf 5435957257)) (node (lf 792728653582860428) (lf 9150611980239078457396) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 745555) (lf 999873890375893000) (lf 745555) (lf 745555)) (lf 8121147495)) (node (node (lf 1253401) (lf 8633895965198249279512) (lf 1253401) (lf 1253401)) (node (lf 1098979476296319140) (lf 1117019159478976576) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14832853205) (lf 792716004769005590) (lf 14832853205) (lf 14832853205)) (lf 3211535)) (node (node (lf 10671579287) (lf 1116991671687872540) (lf 10671579287) (lf 10671579287)) (node (lf 35738356162593) (lf 9150666053121420951658) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099008066820260036) (lf 828759099465662500) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3227973))) (node (node (node (lf 10268778629) (lf 3383707) (lf 10268778629) (lf 10268778629)) (node (lf 12282355879) (lf 94566456229932) (lf 12282355879) (lf 12282355879)) (node (lf 121509793800333) (lf 16443179112) (lf 121509793800333) (lf 121509793800333)) (lf 1080995317913600174)) (node (node (lf 1543675923) (lf 1035951068658057312) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 1080963973643763766) (lf 11879702699) (lf 11879702699)) (node (lf 121510330671253) (lf 666609716570521612) (lf 121510330671253) (lf 121510330671253)) (lf 206716307161176)) (node (node (lf 84122774184073) (lf 8634031073187070640152) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107859607) (lf 8412724220483030745172) (lf 101717107859607) (lf 101717107859607)) (node (lf 123160269373646) (lf 82470351978518) (lf 123160269373646) (lf 123160269373646)) (lf 3162395)) (node (node (lf 35736342700049) (lf 125351036977180) (lf 35736342700049) (lf 35736342700049)) (node (lf 55530505150469) (lf 1103472078054785036) (lf 55530505150469) (lf 55530505150469)) (node (lf 135255904018658) (lf 8781505954281794551846) (lf 135255904018658) (lf 135255904018658)) (lf 3260753)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6644097059) (lf 1080983764853276700) (lf 6644097059) (lf 6644097059)) (node (lf 6912860231) (lf 134700107366420) (lf 6912860231) (lf 6912860231)) (node (lf 131407411962059) (lf 999906881764573252) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112159850864772) (lf 98965106622492) (lf 112159850864772) (lf 112159850864772)) (node (lf 10994466657705893576714) (lf 819754096684089396) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966972619) (lf 828743704423596040) (lf 14966972619) (lf 14966972619)) (lf 1085498367919390896)) (node (node (lf 46732801187861) (lf 981868287690506264) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849709) (lf 1035940071326974016) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120901717) (lf 675621314945531924) (lf 8120901717) (lf 8120901717)) (lf 17249018081)) (node (node (lf 14698143899) (lf 1035911485635477528) (lf 14698143899) (lf 14698143899)) (node (lf 1116994424628740248) (lf 8855446081551400173658) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1013431976714698912) (lf 792721500045443104) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3195179))) (node (node (node (lf 1409392645) (lf 3441003) (lf 1409392645) (lf 1409392645)) (node (lf 10773348927599370608644) (lf 1080992560946429980) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 120410282221763) (lf 1103489671851704356) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676941) (lf 1071978769453793374) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695879) (lf 98965106720820) (lf 1695879) (lf 1695879)) (node (lf 3020251173) (lf 8855392017465150701620) (lf 3020251173) (lf 3020251173)) (node (lf 16174948557) (lf 747672310840082440) (lf 16174948557) (lf 16174948557)) (lf 2023635)) (node (node (lf 1237015) (lf 810731500105793560) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 1035951066443415616) (lf 12282388643) (lf 12282388643)) (node (lf 122610379350219) (lf 6493974572352735019030) (lf 122610379350219) (lf 122610379350219)) (lf 3211529)) (node (node (lf 4228128799) (lf 1116987273641295900) (lf 4228128799) (lf 4228128799)) (node (lf 35738356211743) (lf 1080987064327864416) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007331) (lf 7674728328156437577760) (lf 15504007331) (lf 15504007331)) (lf 3473719))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (node (lf 125906229436549) (lf 810742499382820908) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388872717) (lf 134701986136112) (lf 44535388872717) (lf 44535388872717)) (node (lf 110620845065368920025317422) (lf 6980042822) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731940489) (lf 131950455947328) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693858444) (lf 1035926878798266420) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916691) (lf 5682263784414951669772) (lf 14295916691) (lf 14295916691)) (lf 1040503)) (node (node (lf 18143619768329) (lf 1008889885857677336) (lf 18143619768329) (lf 18143619768329)) (node (lf 1098979476296204436) (lf 128651317035072) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832804045) (lf 936849887629803542) (lf 14832804045) (lf 14832804045)) (lf 3326223)) (node (node (lf 14966579351) (lf 954863182198259740) (lf 14966579351) (lf 14966579351)) (node (lf 4765294659) (lf 1103463281693196296) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820014244) (lf 828759099599880230) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3227975))) (node (node (node (lf 1253513) (lf 3506559) (lf 1253513) (lf 1253513)) (node (lf 11879637157) (lf 954857687458938924) (lf 11879637157) (lf 11879637157)) (node (lf 8707854109071898132620) (lf 134702925938750) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129856913489)) (node (node (lf 10403094675) (lf 1080989263955099748) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 9150539923744552026166) (lf 11745452199) (lf 11745452199)) (node (lf 9003002017000365523092) (lf 828747003226963980) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153058410315284664)) (node (node (lf 101715094462601) (lf 8265123213309972791320) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802505322663) (lf 9150593983432754987092) (lf 135802505322663) (lf 135802505322663)) (node (lf 123160269275294) (lf 82470352125974) (lf 123160269275294) (lf 123160269275294)) (lf 3293467)) (node (node (lf 87046200935750735069642768) (lf 136347495432220) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13758931139) (lf 134699570216972) (lf 13758931139) (lf 13758931139)) (node (lf 135255904018598) (lf 91266445148198) (lf 135255904018598) (lf 135255904018598)) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 1053965465221333020) (lf 12013838499) (lf 12013838499)) (node (lf 13960249480) (lf 1103489670912180246) (lf 13960249480) (lf 13960249480)) (node (lf 1071986469458690250) (lf 122058139484230) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 253969) (lf 116557292929052) (lf 253969) (lf 253969)) (node (lf 129204361732267) (lf 1008905279020466228) (lf 129204361732267) (lf 129204361732267)) (node (lf 62128917192783) (lf 828744803935240200) (lf 62128917192783) (lf 62128917192783)) (lf 974947)) (node (node (lf 117108257235091) (lf 1053925882802176024) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030833297) (lf 981901273039798336) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120901657) (lf 7010483405318030360596) (lf 8120901657) (lf 8120901657)) (lf 3187075)) (node (node (lf 18143888236557) (lf 1116976278928293912) (lf 18143888236557) (lf 18143888236557)) (node (lf 12752142490) (lf 1026940570264436826) (lf 12752142490) (lf 12752142490)) (node (lf 1153045214430625952) (lf 792721502327144480) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3178801))) (node (node (node (lf 4630814725) (lf 3244399) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499043) (lf 131949851967516) (lf 99517413499043) (lf 99517413499043)) (node (lf 129206509461699) (lf 1103503965503078436) (lf 129206509461699) (lf 129206509461699)) (node (lf 1957999) (lf 104460584534078) (lf 1957999) (lf 1957999))) (node (node (lf 927837191354318982) (lf 1116991672695062580) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 26941055082509) (lf 8412697181293080428596) (lf 26941055082509) (lf 26941055082509)) (node (lf 16175079633) (lf 909828288926007304) (lf 16175079633) (lf 16175079633)) (lf 1728691)) (node (node (lf 100615582834835) (lf 8412526029114077249560) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482805) (lf 123153758814272) (lf 1482805) (lf 1482805)) (node (lf 122610245001371) (lf 8191075027137100775446) (lf 122610245001371) (lf 122610245001371)) (lf 3326217)) (node (node (lf 6375596059) (lf 918833285130780700) (lf 6375596059) (lf 6375596059)) (node (lf 69823216672799) (lf 9150639028225121796196) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876069) (lf 909815091565248544) (lf 1876069) (lf 1876069)) (lf 3277119))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 954857684640202796) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912724082829) (lf 134701986414640) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192090799) (lf 130849266532422) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10805715081) (lf 9060728896) (lf 10805715081) (lf 10805715081)) (node (lf 4228259887) (lf 1116991672091082804) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 6272559594774731063308) (lf 1744981) (lf 1744981)) (lf 974903)) (node (node (lf 48930482233365) (lf 1080947480969347096) (lf 48930482233365) (lf 48930482233365)) (node (lf 11437260579116744491030) (lf 9150539935839179931724) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 69825498701915) (lf 1071957876451164182) (lf 69825498701915) (lf 69825498701915)) (lf 3277077)) (node (node (lf 18144022470681) (lf 1053942375476805660) (lf 18144022470681) (lf 18144022470681)) (node (lf 14161584323) (lf 1103489669972656136) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 909828290939273254) (lf 57731273252903) (lf 57731273252903)) (lf 3195211))) (node (node (node (lf 614411) (lf 810731504870522904) (lf 614411) (lf 614411)) (node (lf 11879637129) (lf 8855464070661142249516) (lf 11879637129) (lf 11879637129)) (node (lf 5436465227) (lf 134706147213382) (lf 5436465227) (lf 5436465227)) (lf 1657386792662138960)) (node (node (lf 12013723795) (lf 126452897923174) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 9150593966940080570422) (lf 16040452263) (lf 16040452263)) (node (lf 6376071239) (lf 828753600296828940) (lf 6376071239) (lf 6376071239)) (lf 2105581)) (node (node (lf 6789122479188201341064) (lf 8634085116382599184408) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653869361651925142) (lf 9150611997831264501844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690018337) (lf 828750302701420570) (lf 53332690018337) (lf 53332690018337)) (lf 3244321)) (node (node (lf 123705863905425) (lf 1080976068271767580) (lf 123705863905425) (lf 123705863905425)) (node (lf 125908377182403) (lf 1103512759985618956) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642343) (lf 828759099868315690) (lf 66528037642343) (lf 66528037642343)) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p29077 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5320a4c05f0291051e02f81468b9f1b142e745d78d8a175a2e9c6c50ba5175636285d489f31b1c27c44f58d8e13d2278c6c709e113de36384f686a31b241a843578d920d5a1a7c6c9069d1be636186f88def1b0c37b4fbf8dc21bd2759c6c91d6539b60308e6c9f7b0c0479c4fbb82c607da7dcc05f039205d40a24fb780f603c40ce818c9f6b16e40154fb38e361c227d8c05f039205cc0a24faf8c760b4278fc2df01a20f3c18547979e3e1e5a7a8c1bd00b20d747a845718b1e15c2036c0cd00d93eb60e685788f7b1d8c3de4fab8c5e0b4a3e0c8110f811f8e3e187e29f5312dc238476f90ce1dba7d3c079018e0afc01c80849f4b009c20a4fa381ee00aa7d0c06103920dbc0a24f9f839202fa7cec02908293e6e17d86728ea719f4254426380b2098a054c75301513e6606c80949f2f03a47cac493017d3e4e18c80be9f23038405f475f90821d7a7c7c67b094d07d61e781f49f1b0c6c05f4f8b8fa61cd23eac7710fa93e261c6837c9f0f037404d4f179e2e02a277dc2e31df53e160748f828fbf21a43ef4f8385de02fa7c0c0e504013dfe18f80be9efb013404b4f7b86ba1e427bcc3cb06213dde25c80be9eeb00bc0444f7382ea08027b8c0cd090e1c92793c47f00aa3c9a3abc75701513d9e02a8f669edf013404a4f6d8b02164a7b5c14f04093da639c87ec8e4b0154392474d8e9a02a27b3c0a90e9a219c39a80689dfb3bf4131485190d62144355406580aa01927b2c7390f453d8e77b806c9ec301540364f5f896a167a032c03300c93d760ab80cb05ba1e427adc055006a019a791c3cf06213c3e2c084a88f2301543b388110f22098400880051e1d1d9e02a873d0ece3c8a78bcf1704cd1efe42087be8f3b20443ce47cf90ae1f3a3edc7c30fb51d3e3a780a88b2702a425485930e993d6617a86929eaf00c402a80cb033a019c3ad81189eab0154061808500ce3d4e39c87449ea303cc09e4f4f899e1574298429780fa0a5a7a6c7f10f861d2a3a4c79d10221d223c7c0db05961e3a7a5c4cd0a4a3bca397c72f0ff13d2675e85869e8f1b343764f4590e2201e435880690bb217c42e47558eaa02a27a1c803103621da3fac86b0fe93d0636b85610e213cfe2fe8e8c9e7b03644254f3b88d20262436c86f10da3bb23adc75b10d21cda79cc495017d3cde24d85748e53035c3944f3582fa037c100479590ce1e523c6c8570f193cce3bf873990ae1ce2798c7971e3e0c3a3a1c8690e853cbe73e881c9e531714782c6ab1e0a207278dc8690f2d3c5e78d878c8faf0164794478981ba0252394c04101291c7e3c487910e3e1ca439a87d91e2d1d463a880a88e4b02a43a687510e3e1c9439a87d71e2f3c5c0344f2d815210643a88f2b90ae1f5a794c21304c53c9e1ed84189e4b053c1004f2380ca000c09e4f21810a0c2c3a18f1f90d21e8278ec491017d3c6678c80a88ec7215c3b14f1b90ae1d4278cc7531d6a04f23d2c7290f493c5e00384188ec3219c3b04f1580ca3bde0548ef70e691dd642087749e173c2c3c44f13837604f2788c8670f111dc643487708fa7219c3e9478f809602523b2c76510821e3a787c13d00ca3c363b08f0b90ce1cd2784c77d1e0f21a43ad4f0590de213a781c45f08913c0639487909dff21c441ac86b10693bf63c880a90e521d5277dc21304c13be618580a90f3e3bde433874c9097012404a472d8e5a212a77ac6cd0e1e39fc3754e838d9a3a0a3dcc6c70802155c27847318e621ee2779c4e51de31fe4377872f8e5e218a399c73310d93bbe0f585869ddb1b3438847ab90d61eaa775c6c91dd51cce39988590ddd3bae19683509dd302f42bb46f58d861c5437a4ee78d9a1bba772ceaf0055205e2c384cb102e1fdc2724ee38db21c423d8c86f0f613b862c28edf8fea21ac40a4edd87223b6276dc07708493b66363832f024e0d4276bc13906c5214e42986aa8fef217c3fb476b8e5e1daa402c86f10093b56402886f10b13b4e36186f48e571cac3da83629da31aac404885f10a53b3e3f987fd90de1ff22dec025004e16f2766c6df0a3a3b2e09c850c9d930bdc1564ec78d6a1abc38b86f49d8b1c3433f8ec390da21bc4224ec18dd63afe2c28ebd90ba217c40b4ebb8db20ee41b04eb98996138a75bc21f043a0e8a5b4c39f074608745b3c2f905592d8e1a580f902552d865b08b630bf618045b44b6396d617f45b34b6196ca2d8c2ff8b608df71c5c37d47bb90ce1eea101c0b10176080a75ac8410ec93ace197834e9d6302dc0154eaf843e08843604ead892e1132755c0df039205cc1004ea98d261a7417a8ea7893602fa2b8c493039a15c2752c6e10df13a8e06f81c902e6080a750c0f50259082e2aa847a840b082c05682049d3f1b0c37d4e9d8172081a74dc0e506453a6625287d30b27219c3f4459185ea19c22c6c5930b221c222c5c58d0b161c2274bc6c9049a175a74ac1cd040115ce1ee8e948adf15cc05d856e9d2b116c749c49108893a4612b824300553a3e36985270ddd3a3637685c51d17216c40fc86b103d3a262aa87089d0f10ac29a4e858962130405f4e838dda3a063878e7f90b239f6437886c9cf71b4428f86ee820b04140cd4e798a36145c5ba4e778da61bba73ac3ab076229aa739c9f5075226d2738c4d509ae00aa737c3070d0939b611182f704e939ae2ae84cf0a5d) (ReplayFast.packedGroup 6 0x437e5a783a9150943765ac90db87522a1a436c86d10b143667338df70bc6395a86bc5a51d1943562668530a1a718042e490d19d161bb2867ca8907522d7253cca79166543362d285c6a19739b41464a73964e0ea45394a79875229e2864d0350c19431e34090c58e5a2182861ccef02b633527a2cf450a611a8e07380d919d90d9e6b78d710bba35221afc35f0d460d9a860c2b1052d42fe0178453010d42f6295842c8e930ad43a450bb809e04c23a4c0850e920a5a85ccf69094d3f3e01e8fcea16f0be405f475b89c2019c3ad811a9fff3ffc03350b5839602fa859c053005542c610882b9052d42be2da86e50d8142b605880af0cdd42ae04882d28f2f0b6c1858797052d02762ea86370c720272854c2db04220ac414c50a7891a176c20c50a58cf60c42851c1cf01fa0532850c60d213f0ecc84ec29507391a7e4068877101620cc321860b0d3e1c3284dc0db0131426684a85610fe639f438648178a2a205a84bc5a30b894256265851509c9422e265908a9e53168c79450938a2a42462b08f41211f161c846c81910ed422e28a8f4121131394843c7f710e54216122834ea107154c38450818aa613c209ac6cd1e9504be09a801b025d41fe321870ea0fb134c3dc507b85f20f2283cc4d309e141de3148708a0eb126c338507381ba131a838c81b106d41be38a8708a0db18c434e506b9da61ad42e850698abe161a833c54f09a613ca832c7f5103e170c35284e2a0c7132c3fa84e2a0c3134c27b505f865e0d5282ec40709f13aa60728595039a3aa282dc719097e167a82cc7f709c5415e4198610a0ab10342ea50538d921c22828c2a507453bce28b8ef28c1f190c307504f8aa210ec2a145338abe14ca826c8630ddd412e42d86eea09307cc2c450478b6216bc0155045893a1622821c4d30a853dfe18b8f7ea083217473b503f880e13c246ac2a50c41229e46a88a6a07b0a941ce48d58756235281dc32f073940e610e82aca06f01fc03e902ea06b217441b5033901240c642e86eea05f16943084535899a14d2816c0590fb23cac7808751001a098a815c5510a9140a6224844d07ba082a7fac0e71fe9409e1ed8f8b88323e2c0345025839a039c7ca5023835202121e0c2df079e0f02810c035203f0334034501d8b66187a80dc2df079e1d543e083c0a033010404b4fb181fa3ec280bc53d020940562d9866e8b3b19dc2ed86568b2f16743808596a0271bec1035011871a0532807c1c106ba04f2798c2b104223cc2806c1cb0411402e34683229f6b16ec7da4f5185e60c8a785c1cb04011d96785826288db0d747a8876504c10b36166846c9c33120470c500989061d32803c05f03aa02fa802c58f0411400e03390019ea6021a7ffc73f0fe212a27fec1c91ee53fee31686249f3f16b42e7469180be3e7a347c6910d1e1c227fcc0c3005e019a7fbc2e70ea13fd62c782069fe718cc3844ff18aae1c227f7c35907913fb61e4833507453fae17981d91f2d3a9e0ec8ea69fd3160c2524fe78cba02fa7f2c0f502993ef60ea805f1f793f8e131801508313f8624d8fc69fbf0b742ee86790cad3a9e1808ea69fbb16cc2fa4fdb8c521892799cf3303ed3f6622b80869faf04641d680849fab160c0fb4fd3815e02b41e44fd1804a09627e7c4e102351d7e0ec8f0e802f1d7c00b4fcd8c4a16b42dd82589e2f033478b4fcb9e021cf47b04fc98d921b0c1cb4fc7860219c27e2c3d7083111b623680989f87075407a81449f43168c7464f8f897e1a727bac4b70d393cc616d8f3105313dc63c687ec9ebb18b43844f57804a03fc1a882589eab200c3554f3b8e72019a791c0dd1e750f8639c8f6087bf0f841ef86c09e4306fc3a64f178cf612142534f0f86020f2277ec0cd05b600cc1588211053239cc3cc486f8e2a3a7a3dfc8190b090e0e0638039057e21ba1bdc37b0d720e0a3cdc79b0f7e0f02739c73900d101b602a806c90df01e4790486b80b23bf2434c0591e2d219e06a8f8e90bf01fc7b8471f80b61c7a42bc0cf094921562418f0e90a70b7c791484f81e23d5a426c0791ea9210e0da8f5c908301e47ba406980aa01a2035c05500d5019e02a8066831b01ec0c6426180b20982044c07901110a6603e8298831f01ec0c7419180f6064220cc05b0831021603c8084885f01fc217426580b20992133c05904cd04f602b813c885b01fc216408780f2021a045c07901150a6e03e829a886301fc218483d9cea39ca41cc1751f4120ae42f88529043217c415480190be20023dac85f0f69206e42f88208fcb21ac3f2472390ae1c8a3c3c8570f0d1d7642b875c8e9b219c3a6471d90ce1c723eec86710791f2643387dc8f8f1f243e347af8f921eba3b6c7c90ed9206640d8818901b206c40648039036200a3fcc81b0ff11f9e40d87e69067213441c482d909a20b2411c84d10451c9e43787268f871f0c41947f18f861fc23e8c7c30fa12046408884290632044418478190821e02390c8690e411f3643487cc8f0b21a43c246ab90aa1aaa393c84f0d55005e39380168e471c8c00b47218e42005a38ec71d002d3bee02c8efa9e2703cc02b8f129f6f06cc7db4f3583963cd27e0c6e11da51bee36186fa9d4b1b0c7524b63809e2d8a2e8c6c50ba10d4e364835286ab1b241aa427580c209d2279c6c709e5051602f81448297017c0a5414d80be)) (q (ReplayFast.packedGroup 6 0x34828f3c897075622da8a9c0cf22a51d1e16f87469eaf03d47ab513b8bfa44ea3f0c3d90fc11d2603c8748a14b035485250ed80b243b27ddc0cb1f75426636b9098a1e7124c879459d891a1672236c2e908d9468e0728206a31318bc8d1518581e2462201cc03923091a7e321869ea29306fc8a44fd981923f62872c2f321c9408e01b90229f1f1c647c74f758c663dd242ac0d310a9214e0688852909f0574427457583a615d28f2c1d32325462e01b918aa25718bc895416d839205b28f1c5fb212d47861dc8ee29feb07347fa42cd81ba0b327fec0e51ff9405e0e99016a3af025c02691d6a3bf112422384d307ba13da8eec2890d2d476e2f1871ea3b3151435f83a2a3af007c02490610895475624d82fb017d474e2508584a3a31cbc73d51cf8da2473677891c4a397217437651c9866a0df28e3c3951d3d47160899104a387127403183e9084135ee81a86ee84cb35ec13251c18d7a17d28dfc5ad0c5617428dec1570bed46ee066871ea3730cbc1cf51b782963f940c451b585623c7a866c49905f6186c336471f9af61c7a6c0c04f026533f61f690cc99f333e467e8d80a367154c27951b18db61b4436b8bcc909b00bc42651af8b0612a280cc0d7203146b602180f502de04b28d5c9a7135e0fb44d451a989a615128d3c5b700553b261118ec88aeb125c29f8574a34b18b42dc84390c3d19ae10d82748cd319a405e866aa3470a94168459385be035433e8592a3431e143c5519f8a32147428f8b76a2771b3c2d1913b0dd9467628b851b11c1204e2d188151026207c73e85c30bb61c328b8d1710dd945562f19154a3371c5c3845191a322218a8ccc7330e19465e0fd83ab03ed465632d85f2a32714fc0cd50f5852e1e7487a4cf98352067467c5191903216223e2c8190f89463e35b86bf070946361d4830ea09b137c08d41e183c20c2a79dc55108ed200e368850b10064132799c1b501963cca3bfcf3b0efd462e0d480c5010d462601b81a30235461e1ae88429e67055c7998066a30b0afc044518390c21bc28c0c20f04c145fe32483b921cd45f636886eea2f716340c347d785c61f5a8bcc8cb060e23928bbc86d1e8d1e863c287a0a2eb3ccc0325173824e085e45083af1175085610b82150e4d45c639388589ef716ac2e845f785d23dea2f9c5f70d6a17ca7c5c6cd0e1922f61d388bc885b0f6c2164e5d8a9e1c226f9c8190b0d36361c791689af700540028f8a9ae718c42e74d6d8b46170a6a6c55120a534fe31c8708999f04e46ba488191021274665c05d0849220672e8880996f0ecc1c24cb19a8632c40ab8d8c994b018402f805d196e352c0ab8d92910301846678df500be35d46529171016a02cc0558ccb041237140ab838f11020d741e48e46999f45c402f8ccf1ae60e54652805f016602ac1048d3f0196058c4438515110a017c6b680611a9a1ba405b80ab00ba3d842118d7b0e7a10042ef8831098e19d43024ccf8a0632940ad917119960e3c05980611be602d4440835d079238f2665c39522e1329602f805d199e32942818ccaa02b17d480a85f6a2e3397402f916f9c5e45b670f85031ab5397605b80b30aed327e6608159193d396e0a88c9e9a27396c0ab815d1a25396e68e81531a7137f60ab8daa9bf7396c6fd8df30bb637f272dd16d1cb6177472e516d8bbe178c734516b8e221efe3df8876a2d3018402f86e3066a0e028b3c3a710fd45962868ecf09c5458e030805f065a0e028b0c1132129187630d861d0bdd0f060db83c0a2bf0b74435471f8e3e098a8aec6bb0d7e08aa8adc335073d456628d8a1aa2af083c8aac2eb04c5454e2528e739ce61fb28a8c01f004600a473884f48fc311fc228842d07e61f3c3f0514f8cca16cc2f7514d816202bc339514b87ba11123bbc0f10346063a3a4c2e1018e1d423a3c2b50e8e063400180110e911d1e3bb87750f3a1d1c14b80050109452629581908e930b6c3a4514780ae070c3aa469b87ca1b020b6c16d028d1a5e34b86ff0d3545164f083ab15dd450e24c861707ca111a8a0c833101544fe89f91411236044c5025141821e045c4b5513f927e271c0888ab2a27b017c05f513b90b6207c2e151398d9e1baa89bc6e3071e1bda89ac6a7068944ce2d285c28d43072c85b469f8abe1a7c35286a10c163bfc386469f8abe1a7c89351318d9a1baa897c5ab0b9d44b63f38824a25716b414f8620a2530ccc0908354a24f157c29743fb87f6102c01551258722448e03b81849f4b006c7d2512186061a0288fc81b10910d5e1228356a23b0fa427a47658eca01a288dc1112209340615f8d008d571aac88cc7f909c5445e2158e6aa22b216c73b511380ee108a888c65b0d29346668e8d19033e338a887c70705a544362d285c4a2171af41aa5109885614ba883c4cd09c93b5e36f8ed6a20b132c28c84e4a20700bc813c487204d440636991008e571cac439510186c643fe377873110c943f62af8530908300bc0338f53108133f60d18cfca1f73c3409e42278dfa089c11486c0a1f31b0411483a2a1ef39ac28d855d100e20542c350f580fa0b6c3aa50f38aee02b426350f181d2131a38ec059041e1c72877c07f09121d32876c2e9038a1d42875c12306ad36ee875857d0b0636ea875ce530b0236e2874c0db058e0262873c6d50e1d439607290b4a1c70394870c1cd017d) (ReplayFast.packedGroup 6 0x14ba943c2a120fa45c493d8557003e103c0499285889a124423d528383e607b448d5205a40a27ba940c557003e103c049844d095e11ea93fc0bb079149f60f6891ea4f739c43dc4fa389e213cc1ee8fa2a4f3071c103819b0162009c226527787ba13c293ac6cd206149ce41b881b226549c607b812aa4df009c00f81309af714846bd526d874e2d22935c3a7168d49a61938344a2e3008c8b8519b8d86466a933c3a7164535ee6bd8610a4cb0c7416b52638db20ee438751f783960e7a8b8c0b7089939462d386cf22e114d627487f910490c7e1f283dd0b9d08a6114821d0ba1027618f8295085202748fe91f7075e0e9c728923713d614d493089f0a0671b342909033208147de8fb921f244214d4930923593920eac5515221a492270a90dd25f24b944e690d88728c2717fc89c45358daa19443098535101b20cc1d992208a6b13342d386d50c2620dc41d882b101a0c9491a8534a4c3100c897525587d2173a82bc1cf01fa066a307c6a909c9027682b809d063e0a54214924b24b6183c92f83af074e48dc92a89eea4bf0ebc918c3a713ed183e8fe921f0c1e190c41b8833106a21d4423925d0d9a1c3c1d9923107560f2c4e3924f8c021a02918caa1153a48c42d284cd0316493a92ec9cf07562aa292dd23d244d496624c866ea4af216c37652558c02183c36691cba39620da920c85b0de1415e04e831f2482494482b5253a46e487a928c40323dd48e61d9923583160e7a82bc717052a10a49259235242247f491b923920ae0ebc5155241863e1b0c04e84290e121554920524f90560c941cf524d8daa192438650578b4a18441d7883b20ae285a920d241249739448fb5241a48248d6907921f244e48d434f924987562a72923c3c706fd491614882c5051d490e37085eea483484491b83af074e27ac34f89f4a47f0a2416b52398d3e0ebc91c523d875e0e9c4fa5239874e27aa91bc3af074e27e291ac9c30d3e2732917c117022624928adc6430ca22b4a04eced50139440618e8698a0af2034820c4cd224d3b5624c84af1a4b0c7434b4d219cfa3d0256fcac313a2415c56f4ac1822e044c4884aa58abe45da04ec31d063e11341ee83e50b9e0c7c04e82c9246914ce35c839e813b0c7c2269239013a008c21482d708be0244232922f0a66077455283a7247e4842552d20f247a2a7487b8aa88a6710a418f844d00460f74013801f0266027491c82d708be119414e8091017e48bc55283c70a6639441d38ac1064e2b661d789d28a670a548fb853324760eac4e189cf13a226ec4e08ac79a42133473b8ed5224d2a9614a839f22b6076c1928137154a39441d38ac1a42247f41d789eb13ee27e44f784cd0d9a16947689126954b2a4c2998aa5241e0eac69089c0954b44042d28611075620dc4e79041137514ce54e89bd153e2aac299855f034206946924a939582272c5528ac7152648dc56c522f8e32166c38486a1245d48fe1d789eb21ee27da91ec3ab138643dc4e7523b87562712880cad1159e2a3c1dc9100813b0c7418f809d24691cce2658732a4731c54837845d0d3948d622683dd096e48d291bc55f03da0ee46da506f8d8641ba91ac47b24671c0434e505783da43da405c1111e9514ce9188a9a813b0c7c22680270336071c0c5801f07ba0f9414a84290592117c232809d20ae166c72883af074e48444f589f913de202c299459b8e32166a82bc29523ee47f491883ab1386415c4e35231953a2a8482bc5351017169482b880aa45f1acc1cf4ef389963bca778cef109d548b629084eaa45746dc0c352298172082275ec5891b6f3af4378486d90da1bba18fcdb7063d184e2d386510c25487610e85d48e67045c779431f8aa2151426d86bf0d761ac4150839f0e120ecc18f87330e321c5c8fe84371ca2479c015921d075e0e9c4f789f913ee27d430085170c863bd2779c6d11de51cce14a8733074e0ebc4f9842913da0ecc4fc89f51e823bfc307473387661c548fe83af074e27dc4f689f90d9a14843998f40863f15442a286bf073e0ecc14a8429063e47dc90f92270c1e190c41988750dae1c3a913c9cd244b0eac55352239066488643a870e863f15442a286b10e121afc1cf83b305420a7426d8433086e1c6438a831f23fa479c05f83c7243e424c1d589c5139e26ec28a8f411cfe39da849ca9f137a422c0d59092a43f27441d58aaaa43b104412a85d4a43721747a35219947a045c5c6431f8156024418f802aa42f19248735215838e02fa18fc4bd063e11ec02982d6a427483c908c3af074e27b2907c9c507562a7a8f6c113022e24626dbcdb723d9483612485d4a3ff1b3432885a71af6184a8f7c2490bad41c683885c4a3db0a840cc91ff086610dc8f391ed23de00aa905c6cd1d19482612485d0a40f216c375520583d62562901caa124030eac4e351ff854206642a8847b086e10148f3802aa3fb47e48fdc3af074e27a28fcc9c107562a6a8fbc9cb07562a928f3d1e923cd47d60f9890ca3e701dc0c051f181ee04ca8f7c0e9048e0b5a82cd059106d36de2198437012602446db51ed853a065c05f4db79b6e0a740cb80bf23d30ebc1d3889a9ca30e9c1d789f29b770bec3374db7833247a2690cd210afa160c6dd84e11a4934866908e510afe36da8f5c6cd0da62a5a8f4d1e7054200aa699c1c7040d34862708d330afe))) (q (q (ReplayFast.packedGroup 6 0x2b1c22e906e958f1c54349869d1eb21264339844d0dc20f9437b827d0be929269538448813b09545248ac7013a3e62563c491158d3e6638c92d30aaa166c9508f98a5a7112422580bd017600a401382ad0585292e1d38a4aa05326dc1d489f69f331134814801f1f3126864d08a54813b292412a809d0e32112418e929ea59f0a541d1529b850a1a5a918c3a7169d419632886d50e19412e1938851209540ce1f69064955309cc94d4a49a462095421492bb259e2922525c3ad14d929265248a4b155240cc54f52cfa59e0e9c1d68a63206629b2967c3a7075a2982525ca4b20660ea452a4a4b8752292a524ca9d0752292295dd2bb074e0eb453752bb94ae0ea455552b3874e2cd2918c255013a424e224844b09220f7420e4ac789761122528c2ad0739291e19a83a3157e066a4e5c111128d270635686af0bdd1f9e2aa92ba8587066c56383a084ab270412a82c3139618d43f349cb875e270612a86350586291c1d889c093430ea455442c384aa18d416189cb0c6a2942161c2c3075a2682418c8310fb1268616189a104aa18d49594d219a4220924d0c3af05870954318842913424b3c91883ed058640bc15d82b721250b0e1f682c2a46318cc1d48a989343095431a923113414b462b0870ca59f0ec44e34f3f8b461b3c79f52cd864e1b7439352cb8c7e182c77f92629eb33d6434e52c98dca0e0288ac5ab0dca4452963c5410d814b1605c8200a5870e9c56752c1874e271a526c3a914994afe38a9136a57b0bec1ce52bb8976165295cc1390ff61db63b681649f270c847c952b7896e1a4a95ac49d0c7e1a4a880c6cf22014ace1d389a4a56326841d489bc94a30ebc528469b87c61a6a957cf7b0be609dc34b52ad8b4e194430552a9897e1a4a918c3ab14891e1e3c3823290770eac91847e7875a26a2161c8371076206c3f38cfd058611624e5c9cb075a26ca94dc6e5239129461d88a5084ab4a6c12a92a9137a4aae1d689a4a5534a6c12a83a707522682953c71509224a8624c8692a537095493cc3ab075e48c61d88a44937f012c04b4255813a09544df906f0a720e841d18335246244b689683c8a46302b405d8447003e025c94d49bf937e47f2768c4910b2926fe4df809d04aa48c4768511584e617d2768ced1222948c604e825524623b4638c8ed0a4630eac82c89bf84aa15ec7f689bea25b02bc05e8317088e0b4c00f80969fdb0c747f649bf937e484a88ac9ed215f0e9c4e25059875e2a7a4dfd24b137e486a76ac0dd012d3b4618e82d105a61a7412384c3012d26fe12a809d085226fc1d783a713de279c1f690ae9a431fe427549bf8a4210a476889c713a226fc1f68d21137639dc42d881f0fca33f422c822d01020b52690c335073a0ecc82c8d210fe53b46290842907562aac5508a9907da3b545458ed1222942be18e82d105a608b4040909399fa44b422c4ed5866a424c1ce4d7b875e281a12ac09d05423b5412a8d7b23f9095638a8255215e0b142e883e52286111c24886929af735ec9255221852647fe80c82d69af73b5436292a3054202748ff9221075e35ec918425584aa3dec01382c5253e111a6bdc429052a0ebc93c82c51ef635ea93cc429075e4a7c6bd8447004e0952910c6c525460a8414a84290e02483412a83af246235ee6bd8eb1874e27c26bdc5a70d9e35ec90842558b5617442e7825507ba3ac422351ff88520a5476a86c525464a8490f925d058a49e438485392442271429091ff1ef648d2910d21f05420eac910833d073e424e1d99092a54b26fc1d58a98a5471c642a68708a5433b5404e9279253e0c7c223529f8922126434c527985421c049069221a3ce0fec8f7520d89b606642a251d98922111a768c7e50fea3b42880c5fd0dd942be34e869509223e6a76ad1fd1daa0a5404e842924960e9c1d789ef13ce40bc1f688371076206c3f38cfd08b208b40409264a1570c7434e4fbf8a2a2eb276ac29508523b5483785392496487c901902f106621d47df92350ca21b5438783b3073e1ae437a5059937e41061f68eb89dab10a404e829523fa4974925904107562a6476a8aa0a08326fc4e38ed587da40bc265851720b13b4627581af08b12b7e19a90ae952710740238424813b027456f8a9323b23b5405d844d07ca3b427f6c24905a13b461ee920c952702745498adf88ca4a6a563c19b1fd92a4e04e91d922e22a4c25d87190b361c2456f86b3073a44048554a93a3fa47648378429158e2a4a56fc1c703960e82563c3a72542484255fc335078e0e72549d1d91daa02ec2268027003e04cc1ee906f013a10a454983b3039607441e383a30d664a64907929f15be497491083ab158e26ea549c0bb089a0f748378429073a0e8419286b3066a49e494c8a93241e2afc2d2925d2442487c36684cd1da2410255fcabf159e2b445638a8e9dab027476a83a107461acc19a92991e1e0f2418b86969dab47640cd80271daa1132950c3af246e27dc81989eaa53f424c555529d873a07440cd529b863a0b4a94cc45f0d1e0b4a855cf7f21560c0434c51d9813a10dc219855123b2065c0cc91e725294a5e04982d2a52b3dfc16882d3012608e401550ab9efe42ac05f489991320eac45c5293874e2272880c49922014a462ab845b092213c426a84d308994a3e943809ca51b02c4226528b83da07a44bd52898aca) (ReplayFast.packedGroup 6 0x4de3fe8e7d099e15942868711026e32da298c5650a614a3e1f4928ea663147c4c2531b8dae04e48f08f439e861432953c60122724a9a776c643263514c642d8859100e39f47768530a65f1fd4524486d8d9a21b28c1d1830b8949d67a0927510e54cb611d824b00554cae37282730b6a17d2994c4290a5d4c9e1e4830105fa17ca415c3270db220aa992c63308f54c8e1d38a8ea6432a041d48b46a63f2da41aa531d8212425298dc6010579201640290d4a307208c8c142bd857a211c40f8835221a0adc8a05273a4e6450287ac2db21e9412e369904aa6330a5431f860ca3930d0c74543218642130c34b4e8b8dd63a2c8865071903e1fd4886907109c93b4619a8ed123914c5e43887f522094c563219222a11f423c3885313867a2d9a7e8c04f1fa14c4628a90408e27450477f8712a61f0ea44995071821208b41aa42bd8b4a1a0415982bd20e24502911d2232283169430650f9a1f22d9a7bbc4ab1eed3d3e8a0860a89bb00a426e482589962092400c4cf0aba20047a7530d809204c236dc6db09961aaa740ce810ddd4c2e87880e9017a0c8a984c0e704124c1e05d84c6a60b0ecc14a903aa4bb4974735530382120d52524c81510e22922459c8db075222ca980c24d0ba511262488448a50f190c94348b1875222c297fc42907d211c297ec8351cfa4282524c6d70ac2292297dc4cf0aba3b3297cc64324c54bde1c786f8a0f70e8c83d839ea5eb0c1c34052f38816174a978c2ef07394bbe24b8446a5db0a54306401786560ca400b8118a5d709b42fa52e98f320a5a973c5f504f6108a972c21d255d4b8e2d585d2a5c31b942fa52df8c623dea96ec6310bad3afe75f86eea1fb133487e50c9849e175a525d0c90dd9268652589a0a5b70c9c36983609ccb125c2bb4e619cc2371c2c08e64a5b34b2c1ce52d78d9a1b4c3678b0aa5ab169c320860ca5a70ea45214ac38ac215745614e458a36147c49e4a5394a60ea45534e43a5960e7a6dac51d126136c66d88e450b0636d26d8c57f0afa36c26d9cdb31c86160472352cb86760cf40155285a50a11e2957c2ef05593c2608d8f0903ed4ab61ee8446a54f190c7c550a18b4e194485090e6a533158428d87bf1f154a3e26484f0a50f431c7a352818c9217fc33f527b866a4272930c63724c149de13d85f2a4bf0f942e748098ac23bba400c80910023b3292ec8011011487651c83ab16a9472e319906e9fe70274925483b8c6a1c2204ec83b0e2a02747f9921d0892124424c91cb0e0e1a4a8e5cff3013a20ec90e91cb089548763198557254e11348e5c3e324ed3fce04e84d30a9e20ec7f99277088e124424c87151d3e47742124ff3813a153c41d87150d8e3fca8b8c3b91e81349613f85f2907720ec692925c95f32be459983b9174d446637285b70d81349641d925e958f012406d8094912f2d1c1d58a2c90772b1c44b8d25013a1b1c41d844b07ca0f8c0138449093202ec05e84290336487c8e59119246920ee04e8897158e3494224844b004e20ec05d80bd0586112c1ee83e507c6112424c8491240618d42ea82c50d321c042784d25912e34940128029089a02f405d883b05420b0a768cec90739349604e889722e218cc41d928124f5291e19a8a4701ee0e8a5b3c3a316ce0e7a41dc83b158f225c5638449013a3b4444b8ac708960f941f18449093202ec05e83af013a10a469280270d8e066c1d389f9239627c488ccadf079214cc2f74d25912e2b1c1d784490932124421483a713da27bc4fc89eb0c624abc2af911913e12b1e5638897075e34927f6c3ad14cd34962d2809d1fda155c31986c708523e649439299074e27b44fc89eb0abe487431f8d249fdb155c31986c70e321c22563c3af112e0e9c319809d13de2b1c9478fec9da3154c76852a38d7a0e72563c5570c661034956831f08f6113405e80b101762b1c04a801b05854a5674586eaa25b16c411e85d0912f225c04e903f89a6153c81f4897912e3e6444b883a9da31c647684897a25a10cc21b8635013a153c2698545032e48349438897074e0ebc44d9294a3af0cd41e2839c912f10cc21b8635112e22dc94a4897886610dc31a83ab112e4a52896d12d24be44b431a809d0d8e4a8c908809d0a9e0e9c91b86cd24ca0c748eb885b0a361bba8ebc5a50c6a10a441a902f0c160a5431f82d30d2e130c8eb52b589321a5a932c3af13dd44b692e809d0d8e18d42a78709243e134c2a281970852499495a88b715424b2c969912d073a1ae435e833b0bde126434591df05a601247d152d3916e0a8427884091f454b2e8e58aa2a56b1b1c31a92a3247618d40cb8429240616948f383ab239626ec4e492b5225a0e7435c86bd259617ba95ac54f09a610a414a82a1205e20dc42e8e8f121a419c0928fa2a4cb487c19a8635013a153c36384d3241a10a490191e7239648d43728adf0d82111c2db80b10056475c93292398a9e134c029804f09ed3bb691c8eeca5631b0c19a86e30d812b1e56382aca55b18c4248831f08994aae1e4839ca3971b342fe91cb255944c675f9130a43b182c77f8f8aa1a34344899409d813a47f288cd2ad1dfe4192412d13322322092849c83b1f330e9c1d792aa907720ec9584811875e26c212ac8110fb1027612a809d0c66424a527caa30752293a563c5b12439292638692b50b09027604e82551492)) (q (ReplayFast.packedGroup 6 0x258c0f589f88caf195c51281e91309195e0f981ed1249095612a86569aab18ac6aa53e58dfe0b429f1c43b205505c60b893e181ea05229efc1d502954f763fa91c4a7b71b3c7d053d985fe19aa9ebceb90e5e45f29eac0531f3a09629e9c47f094d4f4626193cf80ea10929e4c05304b149d628d9274a78f4df4015811d06a14f0e52e89a78756269a1f2c6bb0a8a15241f292eea77f125c2225353a6a624bc290892aa74329d453d852312614d4e293852514e148269ab9352a23f447c2e151bb8aae11ea8d4c30305213cbe2d985f08f37110c2a14297a42e3cbc8f1421984321e6c14b4ef981aa120c77c48338b4a208c41993c70b8946760298d14a0e7117c83951838a2e4f04773516380be390c07e802aa18b178c2ee8e20a07f0b748dd500381aa0c3c25387f10f4d3eee01880f1033a032c0c793a100cd3e1e17b80be9bfb03c40d9818e9beb11548014dbb8afe06e47dd4d9d81fa47926cbc49108be3e1c04b801f00964624223475b80621d6a6c6c3d709c20fca6bac61b1b7534de6ce8d970a1234da6adc62f0b5a48226aac5ad0c4123d62a791a891e7378c1ae8e1091e316cc46a472b8dae1cac7a048bf874e22fa477c21711b622042b088de84bf097c2f348ed9ab637f466148eb80c2017c6fa835d1ae9238630d8446918b181c33648bb8ac2224a458c4071ae522862b088c8910f180492786f7a18a1bb210bc21711de4f2445d8887118a23d49df86f6910f1b941c391628def018410b88ef0be618fc1ac88a10dee23cc05b80b311ea15dc74085010a064c9c71e4217842e238445088b1118a04e444386f711e6018402e8391051e08b41268de71c4223b428185e12305238645088b1118a04e444386f711e6018402e85fd11da238445d824d07220a3a470c8b1118a1bdc47985fd11da23846aa85ff11e21b4419386ef10b621643fa93c30b421c9a470c4cb099e238481f88ea9aab01748ce8407084522c66c688b0919b054c0a88cae916302d4055806100ba0a4414788cd11620c8c1228d5491632334030805d05220c7445853cd870e3aca9e5c49d083d05a606780d302d145ce19287269b1b0e1c10b4d718c9235c2450d1731b1a1bdc479805f110e147c9e58d3d119a07a445053cb816602ac10451738dee23cc02f9173110e147c6ac51738dee23cc02f9173233a35628b9c05f00ba45cc0c24d8d8722085a6aac3a711751bde030805f11021bdc6aa8d4909fe352a6aacd8d1aaa231237bc6f71b1a231237bc6f71aab220428485010272221c1ca8e1c8def018402e93c911760e4c147824500c2017414880b50156017c6ae8d550bbe23bc370939d0dee1a2c19153c9874e23329e3d141045a0a5416853c5812e0b5a9e1cd7307d2101c470919d1d714f06831885aa77f0ee4466539d80c217ca8bac8d5054a4a8a46ac62f11a944be203912ea14b0b848524dff8c5237fa7d4c5571f51415631b90548073031c01c5023818a408a83cc63927393c662a7907882db03d40b648138daa204a02bc0571e31406e0db901a9c3311fc70c4475819645d2239c4750e0e11ca9dec31d048a0a4a2e7c5cf225a0fea9ddc33306a14ee60738f38a76f08b42e453b58756277a9d9c2f521c54ec60f68586a75f157c77153ad817202ec33753ab827e0e029d4c3190cc61a5a9d3c6b70d72041a208c631082243229d2c0d701310ffe2d783ff0b9d1d1e0638746a7470dec13b85d10d7a1ad41bf53a18ee21cda9cfc5ed0d814e762d882410ba14e6e265933a9cb702bc914413180a204c25ccc5650ac22e626dac65f0c41344e6da8a7a992f344c6558e5b192d37fe32d86209b9b18c42e84d019bfe34046e652b5a29a1a5a703c1d9073d374625792b49a1b374468682bf1c0d4e662498576a72f0bbc17a8620a72b073c0a351118c6244427ecc03b1fb14e4e1978350a53f073c07e81449a2b0f740154ca387ba4a7c2224c999946348c64c81571a29328e9c88ca302ba34f29c8c15102a632b29c7c3e308894e367f983e6a66b02b499a4e659cca15229c5c3010ce5210e6e38cd11c1235dc4218df6a71310dc2385387828e0dea572cae50abe2b9a9c2ce111c5e1c2c7195383a5de15229c0c4cf09962db29bcc6e526f21b029bfc38102021b029bec331066600aa9bcc33726f13c8e0268f22a6f7075c0c35379867200aa740c6cd1d0146663669198a6ef383c2c18da2a6eb44a41aa833100554dce576865115d54dc6716870b1c1d4d769b0935c92ef15842b28976a6df15744bc536d8dce1b029b5c4db0a912cce599855f16794da607c80fb0d814d9e36886eca27344e47c5535da6ba2caa9b0c51726c14d962b292a6a13f427c83f53558a2e4d529b1c51f12e14d8628f8954a6bf2e3428c899ca6bb14644b0535b896a165a9acc60107723a0a9abc5170a3e24aa9aac51f12dd4d4e53a851912614d46576813912b92c3e36686d3161d2b4e2fe860115a54d3e15f884ca69b169430541378dae04da9a5c4bf08493b2e2b28ecaa69304e46ac5347897e1a5a9a2c2f30791427e84f9140a6870e9c56e5341a65a0d3a765c4cf1d954cfe1f4913aa67b21cc931533b8dae3d0c38653398dc24cde38b8ed29e8b1b5c2b284cf1e8a1c3299ac0b10af10af62fd864105794cce28f897aa5d7149c4b551a78b6a469a7d4c63308023ea265bc5b725d5) (ReplayFast.packedGroup 6 0x284053847d091a33d405f82fb19be084c7e58260a967338c1b78cdca1670f7c85954b199c60dbc66a54af83ae051aa56c4192957177c67954a9a92633d424d915fa2be33c2a53c03322795296019902680230044130549f8a0633ba8afc4ff19dd44f606780688b2705f4671400f81be0174240805b293e003c00a83db19d6529424c913d0bbe337417f80bf036207340e58cf119ca15f42c994a2a27b037c02e84810a0613fc66a8cf1039205cc9ca913d27663a9c66b82ff19c233940de8cdd01aa457aa4fd49f294b33d42ce94a2a93f037c240949f0832177c28184ff19ba335467882ff0392126c89e549f81be017424087d91e563c043f694a529423384a4f8752a94b3cac3f68481093633c42be875329473384a50c28919c51d4e06a8752a93f15f467881cd017e0b6417d82ff19be337410985df04c552762ce8cf2861f0ac4187549b86de338a418c5db28be429c418860287c7125c1f1549986d6338aa4bccdf0732335a956c5e3091a3cac3c68419231b00548aa50a581aa219e17594028fbb116c95647a7850e338a3b2c001001a1d9232ccf61192116762ce90a50b3a0b8433d80d5231916762ed82e10cf6035424087a30f3e1e9c79587dd0fe2429c2ce865910ce12a41ea83db0ac2181c2278ceb25de33c2a49cce105c20354a018cdd2926525613c8ce2a9273384170867b01aa336c01980690e7a1e9418783a906213ee6a498cd91f7205d407e8cd7037a33947e98f0aa92706cc8518cd6a9234554674548f82ee338aa46c2cb1e45522e292852716dd346631a831d28a133de67b8d18a91324dca43c3af122119ae3358292a90b36a4655815b1a7134460ad816102c63442a41c2cf212552061d589b6a7434d4c9d05109939625d27cec4cf0a5d2c4e58f9109162539ce01a80cf1ce63e7260ccc3d1832140c61c547f87ae429a8d7c481235d51f66478c7d0bc63132a3dc053082921060618840a87b01240994fff809a1b143638ffea7a701440994fff87ba50f27cec45127a531fe36286c7003a3e72627c0cf1ffd311e62385dd0bbe31fa623cc4f0bb6311a7a6cf4d094d51e60cb91b89e5f196c7975477874607441ce522f923a281c08989c8939748bc4e589d0a8eb1af430c83a28a6f18a49cb865f0d291186230853727e951ce11e91bea8e31c0423b5011831240440c0546f84e60a42a36c4a10b1151ae265851709c951a6126840725c5346e1c38eea99f333e468d52df849a4b7aa33c55320b94d5e06a93e89e9f4d5c1d493608a5f10ac7a7852ea8cb0c7434a54638d721af42f754619b46055c6a951c18d724702a2fccdb0b82339aa2ec5770a9a1522a2dc19f03ed1f563ea9148a0df18d48375295a52a44caa2cc2c705e60e8c0e880bea8af515415092d8a8ab00ac0cc8e42a8a70a948c482d501b6025aa28c24505a1513e49a894b022e243aa26c6fd0e061a72a25c5fd132551265698acb0bfe2b32a23c4631ef9511640f85c8a8870c747ba4f059e0a170aa20c2eb05ba3182959c20f05ba098a562d2b3158950fe8c49092a87b118c20a543b884610949b7d36f08d23df2966c5a3259928b636286c30d9228b27adc0cf1eb550de2299152a69701dc9a54db58d5e1c0c6da542f8d92424a975c1d90b313aa636286c30d8e50ba5c2c6c525d61494a1b8ea9170a261ca1cc5ff131550de2928521286a17f44bd52eb8d8a1b1c5bc8ea916e217f49758b6e96e32dc4293896ca86b1484292897ca867283408989ce970b2de430085fd170950c62908525130150be5bf8b8d0bf62e1a5c2c52513252de636286c7170a17fc3008b78970b1b143638b7d0bfa2e12516cacf022e28b2a16c4b308490c6618c826f05213aa638286fd0e063aa2a15d3b30d253aa625f8f8f1d52416a9b7c0dd01ae10926c6c03d1b1925de4bb936f130950a63728384a84f18bc2d98620a84b379c6ae835d1c25292e2d386410bfe292a419c30310650f8e1f1853b08994dfe363837d070207549bf8146a847255c1d3893ca8430a841d1541f8e0e13c2a0ec2490c721742206c557081a13c29d9c49b2765506e3188692a8330a2c1468077072d381e0e98e06a82f033416d821100660ac418587a1046550561e782df07053d967b28064a82718045134e5d8d8e3972a08c55f1f153b06368855d1d813d0e26586d71e82158428a8f429e1303bc0da8f08a74b01049d2540b80a213c2884c4cf22114b1e321860c9bff4b1c1d14b63809e2d8c0958199073d35fe2d98dfe99ef502c6bf8cf6a81f18dc2eb540d81ee03ec2a24ec58bf6192436a8ec4a03b196c80e53b985f64ee2a05c1a919ed502614b899ea80f265428c8b86a80b186c1565403891a476aa00c0c300d11d5e0db80d30ead4ffe2ab84f89fbb19bc7ee86709a3733bc68d819f1a4533de67d819d19ed35fe0d18d7e8def1bdc34253fd860219ba64fcc9f02c6055c6ac53fb804a04aa9fcc02f01094fde9b4812a8eff125c29f914a83fb1dfc0fe53f5892e452a9f9c52903353d967b2830aa7e3177c38f53ef87b6121c20c52ad89224ab29f6c1d702954fae2e593c8a7d3084415887968fa31f443a552f78dc64bda9f3ca1d123a07cc4f84fd58e2e167a6d9c0d31fa936c66d88db2a72b03f49ca515781be0822816c5dd22ae1e4c3e18602967f40b420c800f002a21aa32bc657167e)))) (q (q (q (ReplayFast.packedGroup 6 0x28405280a70eca018466e886919ca1d7c1ac879090d3028405280610f7b17dc66e476588da1d9417a8f968ecb338466c8c910eca21a423687bc90d311b474247bd88fa15da3b2c2ff060233748c38ce487831ef41e04725a292335202ccce900b217aea4f8cd48b27164c66e44a78732337a133c26719a90c468108ce685c7407c002826084cf099c7b2429b8eca21a2133c00f1d6a3362109d4bb19b9027e1ae826080b3099c02c8cf505f60c0407e80ff0749016604f878b04ce016467082f119ba0bbc253409f81fa335c133805919c20bbc66f82f119ba084c04f80bd05c603b40138f1b0ee20a6c0c886070c1214a42268cea80b333a402c8cdd0bd6324402a80fd19ae099c17e8ce5280a027c057807b05c611b424687550f4a0c441e78cd91ee6338a188d405062233ca2f5c26700b2337417e82f719be33940078cd9079e50149f4827b19b50166a509405013e016407e8cd700f60b8c3a892ad19d1129e66f82132921027e13380af01fa335c1718021013e06fc0d981bd19e233646728ea7001e0bf467a8c9119ba500c674426799d2099c67a802108da17ac05f80c10e4a337407e8cd705c6178c24684a719b206cc59f44a78182003ca018c9084cf03f408080ff17da099c25394750d81129e2368d2519ca0de41e44267804211b42f580bf01823494672872519ba040407e82e3004e4e2c33785d90cea33a48168ceb1f22111c22784bd0ebe33b41ac8481094e3dc4133502d804211b42f580bf01821c9466e80fd19ae0b8c2438b3f03663364007871f19213ee61b68ce28bd717ac3b38ced0926457c67445eb9a4a33942f58ce306da3ee22f5c47d0e4a337402c80fd19ae01ec17180a90eaa1d443ba8f011e5617ac67a8ce90bc6463423e84188bd703b424d84990bd633c27c8c44d088e15442a24d2581fa0ecc3f1c0ff073d1c96a4d87248fab00cc7b3472599d22fb408080ff004a09d42188cf50bb203f466b82e30fc6164c64887d50e4a06fc6788497092633ac6768d2529251f5624680ed0ece33b4248849319d633c41ed87d508311c965f684310b26324467a848d0bb201ec39247e397da040407f802504ea10c467a802108da02fc3f18c91205a038c67647e3804211b405f80c117da040407f802504ea10c467a848d0bb203f466b807b05c61c94010846d017e06fc0d98cf119b21a8c871949285c700945f682d905c61f8c67a8f9104ea452466a80ff020210c28a4d49f19d13e4617194bb19c20b7ca4c4d2599d209d413b85d91a4a336ca528c908fc70b8c17087c08bd7452467544318bd64e7a171c2d9004200942368cdd05d60b741718cf519c2337ca568431055a3dfc337443199ba0b8c66f82e919ca0e64a5682eb19ea11b42188cf128ba136c2bc443199ba0b8c66f82eb19ea186c675860705d233941cc8cd705ba338423682d9295a3e44648802121ca336405380ed0a5645243b987790e721f8c218800721de33baa56ccdd05d633d424c8ceb19d20f6c24d8cf105c6337c1748ce5014e03b41cc8cd722921dcc79594ac9f0b0bac67a846d092a3e12a5ec1c51f720db46724f6d83723db2a50c48d19d146f617a8f38a1df032c0b180669e2718fc2f947938f263c443ed87350832001c0354eb582b233ba3b3c0cf01a643ba236c76719c211b4a508c908ecf33cc2368c91001e33643b38cdd03620b740688cef19d2177c59f848b19e2075c2818cd488db33cc3b38cdd237a032c66c81c9038e072c66a8cd719ca0d74a5e8f1308da3ad4002873b00d546f68de876719ba06c467485df167e0ba4a618ce4a37b02848de8cf1091633a28dec76719ba06c40eb81d9039a335467291bd19b13d968618c908ecf3d94a5e87c10ece501606880cd21df33640078c908ecf53040d880b919c60a0413c8c9119e6336c02a94bf0ece1cf467887a5298a339416f90ef19d6531c66a81c919b20f3c8da8f1f0622337c1578cf504465012a63cce3050233cc3b38cf10a1233a2a62cce9298707540ec8cd50a1233c2a60c735297e3d92188c2e1062152fe03687c09e2707240e38cd51e26335aa4cd49919c91d9e0eb81d9039a33543b38cd8a97b33bc8618163039233627b2c59319211f06a5d8ce08ecf52eca5e8cf51922032c67281b1017233847b283590ece1f041e04f65992233941e782df0196525466d80331eca0abc1588cdf044639b41568ce90bb2186c8138ceaa97b32440658ce52976338433c88530f46525439c806519b552ee13e8ce2862319e418854b9819e3d9aa5bc1d5029909962ef8264a32f12848cb545f81ca1a42418cce707ae20c2816c27f293a3382007c00f0b270a04671400f99de33a4816800f19da037c02e945f0172164c27f900519e1517e24a90250d22517a007c00f19e5517e66a850119e140b68168cef19e6106c676800f801e33a2816ccf319ba33d4a2f87a72059517e6798679294540b666d945f205907ee0a281faa95333541ba8ce4828b053c0ab814519a9430616d90c09f63070c0df81b919aa335c66c8fb1295232427b6c4831ed951760ec861b28ba15e2a5acce304f2336aa47c7a719b53e4602e8f90a02306dc16f874c9f973f2c0bac17519c53e1616e82e319c23e1466f4fcb9f9633b42408ce89f9704fc0a08fcb01c640427e5c14100be053c1ac948f192206241b78cdd19d2) (ReplayFast.packedGroup 6 0x70628b9040837718bca1382d10c7e44820bac3e9230505360ec8576828b18bc09ec2a50c4903ae094923920bd029e21d8ffa814b0944094835481431c0437f84710f1211e204fc1c7005a4e4a032c6bd0d6a0df202cc63904923dea02bc301216900b607b819a801f06a4a0a400d85ea402a005c0d32011000e334867109321892000c001001633740018ce505be1f02001c0030017338c00082e919ca0bac67a80a101563e14676814d19aa003c648800b19b2055c05380a30182003466d803300ca1cec39f87810fe200b43af8cf10b0221548cb9152805b0004679814d19aa003c648800b19b2055c05080c1001a336c03287351e22029c1ac826519d1003600082dd05063382005c0010142039467082df19ca0b74001ccdd19d20dd46774001800233a40a68cd50142003c240848d091633b43518cf5014a33c2000c213000604f439a8795029a33540dd8cd70002002c66e809f001a33841cc8cdf296a084486040038002002c66e809f001a33840a68cd5014203040078c9100aa3c540168003006a00cc02b8ce719b60d6402c400b829a003c64890c301d63384000814d19aa02840078c91013e002c0dd81c3036a335c6788cd90d4604f439a8f1119d2429467a875f06b23bec253413d8142030400786588017002c05040eb8002003404fc07d00f6525a006c14d19aa02840728cd9036a002e060800f192201547b14001829a335405080c1001e324467281c1000233840728cd902ae1ef43e08001814203040078c9100aa053466a8ce5038200043a8878d0e9a1cd40058cdd06ba0b8a005c00b029a335467281c1001e324402a80a1018200043a68735001a339c04f802d0066336c02cc21b014202bc055800f1922016413a85d91a2a33ac42f8ce8813f053466a8ce50382003c648805501420304000874d0e6a0c3a006c00f192200d409e4001801633940a68cd5014202ac02c807d00fe00040068cdf19d603ac66d821d233a339c09e87351e22027ca4a8cdc827b0284060800f19220164236817500ce1a8c0a240eb8142339400580eb19b21a8c0078c9100020304679867d00d21cf43d28f7881d7003c648807b19ae01fc675814d19aa070405080c100b211b40ab83cf00ca1cd439d91e50f761e0467881fb0ac20f0a005cce504ce337414d80eb19ce016403e8cdf044601fc67580a10156467466d800b06b2053466a81c10182003c64890c302790c3e0078c910baa028209ec13d1e1a0192075c29b001600041ac814d19aa070405080c1001e32440758ce101ca33640ab90fb00cd03ae14d800b06b2053466a81c10142003c64880eb0d4633640ab83c1027903ae1818359029a3354050800f093a03ac1878761027a053c188873f0fe233cc3a9857b04090c46007817519210c3e0078c910e6a05d214dc359029a33540e080a10182003c64880550e9a1cd4187829b02ea339a187c0a10182003c648805519da1a8c0748cd92036338214dc14d19aa07040078c9101420304055805917da338c1b4837105361f5466d429b843642ca133c14d19aa33940e080a10182003c64885f70427099c0a6c05908da0534a598ce92956084c67082dd001e3244674805908da05340a38fcb0142030438f421380b211b40a682131f723392109cce900b211b40a681471f960d641098cdd29560284060800f19220ba40728cd9036e0a6a109c05908da526c0a640a1814233a20bac0352279028602c846d014217ac0a38fcb029902860ba8cdd2956028416e800f1922501438f417582ea0bfc67a80a1042633b4a4e8ce8842705d417b8cdf05fe33d40509405001e32446798679292a336c79882130c0e18243d18ceb0e721f74188417580c211b41878ced1e3a33ac674830f19da018423681751f2a33c20bac30f19da018467980a1001e324423680bf092a33d42ed82e110be05d4671430f80c202842368cf3017e0c3c674859d19ea1e4c24d827519e21424a58430f99e633a42ec847d001e3244050867d280a11b42ce8cf5093612646788ceb1e4e3cac3ed87ed0e7e1d4c42a8f610af633640a7820884270b6c1874175a97a070c66a40a199c202846794145828a3362050c2130142177c67440a18142017c39240a18426164c67a800f192211b41758175017e0284674848d0e3d05d6175800f192211f40ba871f19d105d60078c9102ea1c922c9c00f192211b43b282f519da02fc3b3847d0932126c6748ceb19e23c9c03f87d91e563c04813803319b609dc66e800f192211b487682651fde3392007d4a30b2633b4071800f19b201742368ce91a4a1e9c67a8495017e0bfc17d830119ba337c67287d70f1a1e8c8da948e8f4f33a42c98ced19e619e43d3841b106134960718cf300ba11b42ef85db19ba33d417f8f38967f0bec2f945938b2633cc59f8ce905ba12042ef87530fda3cac3c68fe2967f003c66c858319dd21a62408fc48f270c0c67a849b19e2083402d876708fa086c1118cdb19be0ac487a8fb103860714a5445d5818201a21bac05908da140c66a83750299005678887d322aa005485342f18b5a17520bac0cb19b205d4a028ce10ece33b423680630142017c0658cd928be3a1410140a19922501467080a100b211b417a82f105de33d466e8cdf0bba1f5c6748793029e051c86147918c5e0b5a3b2c0e92379029666c8c9102ae)) (q (ReplayFast.packedGroup 6 0x26f4849814511aa126431f89c9244e39ac4e3885d0d02211c40f91e3045a16448c4485da12605148f3830321f64624025822d1e7e486c8908dff08864b2a0ddd093137a0a942d988f10c7e494c89e83351376498c1dc86d910ea1cb442e918903760c0c3008683243637fc99c80a7138a12847c6485d937a424c47892530c7e44f419a89bb24c621cc42e86d9067a16cc8f391550c0245228aac9bd2126479c37691499572486c2218dfea27b424c47892530c7e16cc152839d22420ecc418921a9cd7424c124918905aa0bc406d94469bff424c6ff88d50c7e05143178e6aa26b356c4e34e6b87560e9c4e189bb0852494c9318871100e44d473589c4a26b0eac1d389c30852466c2a991fd099a4a22890cdff11aa0a941ce94771e1d37fe3618145054a4ac43718335157e37fc08290509f1b4a941d38f8ca2330b0c05d8444a2170c6c87d808d231202ac2218ab9259606648284371816202b405783710585442673c8bb50a2a2e32666c2c9283132e665c8cbb0cf6333265cc6770cf232e287dc2a51f55431628b936291c3126447050558332136c0834f2180f63c8281ac0c32805406e2b28ac89fe315945d7460b88a2182a73fc6c71fe138e673b8e7f24c5184e309903525a9370671c8dc10afa398271cc57f1cc1011e02384149a5b38e48628de69a57000469582b51a59189e2dc84430c4d373e03b80df1e1534062c98921022e250a4a5c94b0a32145c4a8494b9296147c57b4a87979a2f4c2fd8bc4856f340415982b71b9d2a161d4935c95032a1454385fb15013ce61fb901a9e6301f416d87509a433ce4798471f87da348438f4d6189fe14046b04f6f88ee3dbc238459d8b3a477a151c2a30455103620686bb20a9370e29091069927056464949cb93964424507810f15753686013801f02652ae611c824700551d1e0d18746826b044409a497392e650cc088810f157125ce4b98923022e2512693cd27119a35026cccda11b3219e46e14da18cfa19dc6d050f5976a148c5c650e189761a727dccfb923c1432617482e51ba93e361d789e69d7b0c547c6497f9d7a2ce450f81e912fd431e4c0895f03da2482861ce6d04ea0bfc6aa50c184924b7285ecb45074e2b3207fc0ff296d42d61d88a22974f2e645d350a5823e0494015478d83661e3278ac6d51e29338e0d98ce2a133034c8d7508d8dae4b42802c1cd2009365e06e8d968e8f06f43a3442d890e10b2841c63b24a107fe26081fe9a9b18ec6a6507381d20032754c22127d52de65bc8ea8a08f00bca005043892241ca6bac4991ae937f60ce8dfc9f0f01847c350418dd246c2809c633202540b62a790429f3f18ac7cf501d8c524072765c6d71d95408606690269eaf006c7ab415582aa4e4280dc55127113d7e2aa8f5e866f0cdc88c50138e2a4ada04ec6070139403e335829081b303647be4ee5809e3b923c6c0c528b51d8e095812f00a23c62008c7630f1a0044807500b856a4fe2804c04f02553fbe29f8eac9fcf0bec30d90389fc7186c8ec4fcb8aa61c5c2ca47e78e321f9a777d01324553af675e81eb03e627ca75ed27d12b936de2938db71ddd0f461e88ebc9f8b0c1432686809f7715848b54fb9a11a4ec22fbc1390bed0e6e31d839b252e4b2a7a4cf4922f93ec61ca8ea49f2f0fe42784f95a18e1bb2761c49b0cdd1a0e3878ec30d053e162a985949ef318ec3844d3f8d8a34fa7b9c51f26913dc63fa946a9ecb04448e8946a8f771b1c3dd4f6387da460a7b0ccf51cda0e7279ccf39179219445e74f398c8619245e34f31979a2f4c3208bd09e4f518465e4f158b4e19442f34f0d880635ca781c6250c3e3c0617d86709df750ac34e4ed58aae13c275ac38d070e04ba748d3771c213a2609c83649be70aac1154d259b22351c0ab8cb499eb0bf413a4cf385fa33c60e883c8902b168c38f4587900e20540d5858699df08b479f42f18c560bc23e8c03b07e61f440434ced8a4e3b9a032c0650be133ae28d917c99d33ed47ed468b836a07da343c68b0d0e1c22673c15f1b6533960af8fce99c705747dd4ce18d7a0ce419b83fb1ae5337e087811313d1337638a946499b7100ca074cd987620eac5314cd7803a00940964cd5815e4b1264fd22f193e044408b8940993f25b40878ab4889b11ec2a8844d08e5324632191408eb703c43ad4489891242f25f6cf9b27160e72129c25326e92ee60248ed4974b03645cbc049012d2e5626d84d91d212dc632b82051b5121de364937d0d81217e5cc8bb88a17176c28548318c023a0a3ecc715238d1f5e36b92d12676426443b81511be50b5631782a505a91f56250867e8f83207c3d591350b891ef631987191d111eee38c90828b9f173c896904707f643223d3c141066a491a3c9c65b11e11d9e32f8fe68ec34df41aa4725a216174a38fc3ed0b851a8e2d592f286a71c0423d4123865a0e2409183528cb309cc2f945f78de205943b58862808b013c02281848bd70c7431a8f8e8bab09149e641ff83fe165a2cec027003e04aa2c9c5930222044c4e645939416043c55b453189223c0a253d43516e111b624b90e0878712d410543c18ac22e521bacb970ac22e92188c311130614544b94371804e1112188c51b0a2e25a2187cc9f29090b8e20093fe85370e449de4267899e14c2132c75d0235084e6fb835d1aed07ee1b185011dc5) (ReplayFast.packedGroup 6 0x21f63678ef3110a23942ff86ed10c21cb402e8425093a21f494088fa90fb3bcc367888511ca0e242ff86ed10c21cb402e8425093a39bc43e805d07121b3c2ff86ed10c21cb4212849d1cde02d4055806111120c8c146824d115522262ec80b7016a356c336851f118121f62ff88a900c20174444887d1ab60924446828d0606397a442cef30d9e22a402e88f710b61bbc21188b70716085c2938889080e221247bc7f51cce3bcc1f488a911ee22241c58407042e22142908eb891ef22a41c480b301560e2c10b82090a4e07cc47b8ca49b27364c47bcdbd0bbe371a472c8a900ba223c47b842307d2101c472852527821bba793c51f03d217da779c05d267e108a733c05d0845397e36786411f2938ee71d8d649c1701848ca4d7d8a363d22665c6010bf623f245dc55d23a522ae1d388aa915f45e445747c58f8a0f4a454c87f0722479a44fc51727ad220605b80b500be192433888ba90ff35f443f887b90f60e2243fc38910fe22041d5889e9103332c80d487f91020e2443f83ab115121fe8f48d7d1cbe382c43f487b875621ea705ce0b1de5006602e80230032109421184b50b1a173420a4e5fa03604247794e0b82124e4a702c1b903ed23ce4798d58919f1c644674d7d829e02cc055820100be01741874d71a2fa3546397946a9a4b1afc1a848ef821251aa475c5031bc522068b488809177354470285031c1522061c480b5016602ac030805f00ba0f2437d82171102228447588bb041207cc6928f2706ba34e2475c0b30156017477748db816e02d403086e1202922b624e86f6871322b41c480b50156018402e88db05220c8c469c24523cd22b645688d300c217cc1c4805d0522237e346842491b70e24030805d051d233e31a90529183018486c48b780ba148421284bf042d22b6460838900c201741478291063a22b40308d2c915b22b445b88da9183236c1c4806100be017446f83b306f623041478291063a22b447588b78bfa233c12688b691d70ecc47748df8c7e23ac46d8e8311bd23ae1c488db00c201742fe828f0522233c18e824d11d523be030805f2849236e46d83890df623ba475c8ad116f0eb445b43898712237a441c6410cfd0e261c48883042e02dc059806100be479c2bb85611102236c93a851b23320ecc47586491182234c1969428919700d4a5c488391060e246b888db0d9a1bbc42d87f51afa232c72f4d798a1235e2465c05d0c02108c46783e9080e3ae44654e5f80be35dc2848e569bf338ec6b14d7d91060e246b888db0d9a1bbc42c8e7d249a35f43864d718cea02dc05a80612672234c33886491cb237e42ef8e6691070e2433a80b7016a017c72f88db2672220c469867109fe14046b84e5f8712017428b88cb1cbe18042118407119d397e36b805f0dda216473e8e5f09fe14046b74e5f871244e49268d7d8c7e4e744694ccb824e479a441c3890cea02dc05a805d2672234c338924d10e21fd466585fb0846233c20383950726232c44191c5116d332e324805f1cbe140c6be48d78b4617ec2e1438991ae0e2c1c4489b9db60e5a1c5c4bf19950e2605988d70712230405b82170aee158444088db24ea146c475438987124afc46d43898716218c40c885b0fea226c05980ab23ce0e2410088830a3e2b0c465910b1012085a885c55320b50e2e8f383890716220c46d851f1dcd440615583a2a1cf134c082501b80ba017c0c24f7b8c82182e305867e95870444a3544ed8d8e4da42768ee494e3146c28b8a70944b28442b28a24957b2b0c80d8abc9cc71bf438285949b9337242c18e629b3f020c0004d898c6e3dea29dc53b092e4e3a6c2cdab1a12067c6c44d039b3e340c0cf8d849e5b154c27c4e3d9ce213da188d19f062138ee71e85090a0238ea71ece3d0a06391a34fcbad178a2f045df869f1739353e6a08d67079e353a735c05b091a3cb258fc4cf163d0fd6270803d07e937fe3608d9789b613640154cef8c760f0a525c1cb040d2176242867b095121162cf81cd0b291106376885b106a3e54158860c86e31b3c3209101062e4f6c7ca886127d21cb406a867e862f1b3c52541bba1260a948f38317028a0dc40569477067a06ec18e90fb23122ae421c89be8377424c152831711aa11040a2862f244e000c0dd8e6b138d0dc6849831711aa11041b88617028a0a948f383c9017e0e741d0833d2216066a220c6670cbe2114913431786e2424c152862f0d7a16cc1ce9477108a0f249138301062e188c42e90fb1b2e1c5434c4371a1260a9431791e7066a2afc1ce83c506e2462416a80db017e185c2dc85b3108a489c3b384410c45185e0a2849911a90dc684982a5066a0e741e28abf0c5e479c30b814511aa126405f8371244e000c89e8249138d0dc684982a523ce3dfc87d809122160dc230bc22d21260a9419a839d0766494c31785ad0b66271c4e488450daa489c30b86230c7e1c3c438881f212e17f495f921a8c2f16cc42292270c2e4afc42ec9c9243621149139093054a18bc8f386231aaa23544e386bd0b720e74a3b885d13760f146778441854a18bc8c48f7f086a1104a29801b223121762fe835927b608b48c483170791211633a89c91bfe21744e488450c92494a422d093054a1af41ce83b30b5a271c4e488450d020c0c8c4822d052e494a422c3b3108a39f487392529bff424c2fd913490bb))) (q (q (ReplayFast.packedGroup 6 0x29fc30083af244a39d62ea8e74a06b2adc7b289429f2740d453f86011f26406c510892113ea40fe2b08020a06b29fc3008a3ea037146c28f89809f2729fc30086e504e60e3419c932b00ee0a3c47f89cd15720eb44da4f83871a01dc7c181231f26406c015502587ee11c280dc11d22494056090802a94ff29fc5a283ab145529fe2ff8a7f14fb289c1d78acb0baa29f27f5c5ff1f6b0eac5a04d818a3e145c4b540659b0201926b8c3f91b7d29fe53f8d7100ca382c7da8fe39f2a27ba7dacd7114fe019470581ff874e480a032d32b04e61b941c68077067251bc1478ab900ca0c8c99a81fe80cb1b940324d718dca29fc6c08fb51ae23e8c3b1c54d0d8e41f4833876301ee4da42d983e49ae3137c28b913f1ae13ed66c08e0b84e61b94196838707022aa40ea814701ea3baa6c0d32b04e61b941c6807728de0a3c705833911fe2ae46c081891d36019617982f500c90ce619c93aa9c171b1c2699067023e382a7d1d26715652eae49f8ba9874e256253fca7f175617fc5d48f57158929fe7d18a2b1f6a17541d88a7e9f6b3e8c85e4f57870e3d5a7d1c5ff1f46289c7da83871fbb4b044f74fb595520ecc93a8a2e9f4717fc7ca83870baa3d5c53ec3b114f93e561d583af15413d5e759824b0baa0cd4372827307023d5c6b592e09f2701dc0918f83027e00aa7c1c26b04760a3a091c24b02453dfe2b0851b2331324642c8e7d10b620d4648930520fd3dde07b812c814310e40504f0982a23c2278ec1d920f53bee31990e09de71c6425d85550b3d3b96221861e9d8304e43954ebd8c8620ca753c6650cce02fa74ec0331e6516762ce92ee9d0b415c1c24e71899e4b3227bc8c109e5094627b802309ae1354128823f0055340e1838d029cdf02bc74e4e67819e409a72fc1c90295393605880bb040133ae136915c8e5f335c1aa44eda2c21cbc6754019803213b271ec0191c79390e00c91d49c83006490a4dff803237fa6cbc0191b2d382e00c8ee49573006455c4def80323af26dfc0192149366e00c8efa873700641cd4d9380323e4a129c01904a5338600c8ce08ec300643b04b9580322e52236c01908d935ae00c91a690ef006443b476780321d9a6a5c0191e3934ee00c90b29a2b00648ce476580321d9202bc01900ad33b600c945899d30064a2b4cdd80324de2665c01928a932b600c93b8994b006496c4b8580322e12650c019278d2e9600c93b28b9f00642e7490780323452481c01926f9240600c8f7691ff006499648fd80324b2a47dc0191c8523e600c8fa287f700641fd46a180321a8247bc0191f0523a600c90e291cf006485b48e58032439246dc0191efd234e00c90249193006475348c780323faa05fc019017d230e00c8e848057006401548c1803239c245fc6c90f7922de19783912109205e368851720610db61b693de900b180445b458790b60d0442841a5a066481a0d0c55d034a441c40b87f3034220120d2c1a50b0e4352419c72d10661a0245ec63519b9137601284dc916f40cc920408f80324f8c0cc904f087618a41cc8ce90c463a9c25e808f1e7522ce15292a3028922be457839927c522be316843b014e188c2d98fe09153413c35d88a89157042482f48a98aa210ec05383990a8d1e6e00c8d970f3600aa452c0191f69228608e889380324d02448c5511eb9223e00c823b265a16e46ff488d824e419a445c1c70401222600c943d005639c4440c3fd1da921fe5d2812b025e03ec3dc487d8e324aa243dc0f5028d0bae17590348d0b0f5c1f945f78a3e17da1c5c51b1d81008e0118354816f02dc1aa43898a323ae205bc6bf236502d62a7906081674cdc35b91b28157190497a40618bfe397a02fc52908890176294818e80471afc27b402183e63d2200cc019004201842f988a9071202dc05a80b30156017c02e8fdd11b61b941e480231122241c4638425077204e46b18ca11ac2058c6b290051a75008e454887f11b602d403085f3016e3f7437283970d6e19bc1c58903111e147c011438b871622a428f887a87171b9435b88a900be008c44988c9027235dc30088fb042f09348df4023816a02cc1e480610be618fc1c4805d0046466471c855b1142109410b8565096a230c81d854d1fc6150a00cc01907120eac4524021803222a443f805d1112008447f8893084610941c5939d1c161a343ee868480430e2c10b8019115202dc030805d0046109424e84b70042382c2f984470c7e1a34342929911211a1605988a90156082410b8019071207cc28e805d194a32b46de8dbf1b36121c81f4021871222a444588fd0a4e07cc8c88cec80330064444887e8033006443e88f911660174212849d08460fa42d185d900c20084469828c80430c0c18e89011996447c342401990fa017421184070032239c454889110fe0e2428c80210272231c1c388be8043018402f8d4b1ad6177c6bb401990fa2234455805d084a108c20180ab016e131c99b86b50712101c454887f07265074010801922cd008605580b50646176447488af1101006628c805d00c202ac05a84250846100c05b84c7266e1ad4a0e8323051a101c454802110fe0e4c09886c500be006464c48ab90fe0e2448083931179223602e8423080e21f443f838b111202cc45480ab0412085c1c480611122239c0f985231b2522261c991e6910b39346f785df1c81) (ReplayFast.packedGroup 6 0x26e64f789e71ec627a20b4d10b21260084890839102d222764fc8585875226e20b4c1690a230ea44d189ad077249d20b4c6cd0bb222744e989ed12223a3c293885910c61ff43b5881924ea15847bf8139077a0efc2c28ecd0a2205a42688e6aa217424c01091b907620eac5328a6f224222fc87f93c31ec6297a87fc391065e12fc88c910b21fe381c726834d1b2641ec10090e720a601d414651b9a12600841d88cd9075629645379121072224a4747852710c62064404512199e2198c13885f299e30cbc759911f19e22da288fc32f1d6640e41ce472f86621cba87fd067097e442c88c91b31f5a1adc35d911ea0c312dc200841c9e9318d418e8f4923dd35c66b882d099e70e7467983a28ad715ac89090669f1743fc96d4b9f9d023e2c83083b90ac22bea2cec55d173d15ae0cc855309a623d42a4856b0b3946c6366870ea35f01440964d89849a36228d3c3b920fd467e0978000a07740ec5b481d1264d46761dc92229df71c6477d4bb985ae2ee434e518d81ce39028b4d32315d144f607a94aea06302c41914a53a3fe0a32408d3690259104625385ff16e904fe149836b05190086010813f1022101c5338d7b222a45a4010813f080e35ec208881114ce294a6bdc24d0b5d204609f8021231a17fc2038a67222a204255ad0810ba6135426b916682eb101c889413f827e00840ba85ff1af6455455a4d7b804245540ba85ff027e008489e8d7a82eb04fc208802102ea455455b4175804245540108411027e2b740ba8a52956b445455a4d7b95ae293c0bac17514cd04fe09f918d0bfe44f46bd814f145e41048e64a678c7247ba09fd18d0bfe008409f83a7222a2c9209fd18d0bfe00841d683a7027e16b4a0e911514cd04fe1d385ff00424454820895b071a145c8188873102218e412485cf22b204fc9d18b4b076641fc5a85197965246461d58a0aa31b0e9c1d7841113e9461e2d09254a2f3365c2a1516b866a42828b4c5ff149d20461d6881096eb50c45ba852712e1459e127823d0055183e377885b0fea1eac30783448ba7174c2eb86bb283d16be2e987250b5e16c480a5161815e02f42634253a02a094a8acc077071a0a4a208d13d00421044318915923de0c746ad8f4984920b5c9b78f48a2b300848499155849a4f3289ed1150041298653083b113d540fe32e914a9e933df406d92b49e1b05041e3837a830b130c20d8189030a39bc348444d8a420eac226478f8a36145c590444d8a2e280a208c631080649847868cdb096e3e7c2d791ef08221e3c3188473089a11ec24c870128351e3e04a878f256939ee9f381e903da25f26b8c9bf05a52e062ae8bb2969312f425780be8a5f02c405d820680cb169c2974021a27a019401085eb142f200c50b4a2f8a2e147c4b64a07874e293a4d7c3ab140d008689e80210671263e8338d711e31008689e8817004244f41d392010baa200e1d583a9135d13b61d5891a8043008489e89590a4e27bc0f58f48804300841c684ed227a3b640ff450b87564562276c021227a3e0c7f14021a27a008419ccb350756286a010d13d100600844c78b4917020e9c73d8ad110b6346c3fa931c8043200c89e851b067213b4010903f12d5008689e83390a36200c27683a70ac2142c010893e89db256459184ed1542142e1c3850a9007200c89e881796920eac5174803a27a146c19c8817100615848aa8a049007200c19c4817871a2c8c7f1850b8996158436793930212205c84a88730fe642343fe850a9007158426588031efd29f64bd852112d50ce689e833914f93d262b08f48a2bf0ebc4f851519b2e152a89ed151227945560f68f48a2a317f419c83a707520eac91a85d5136145268708edaa27b17f419c89f10bfa0ce41d78aa30baa44d61d88a669f07049c7c183f922a1200e2ed8802a24b2e5c16b4ff19fe22e4a890cd9b0255447e33085eea2331c647c2406f80de102421150e58e0e48ca871c3f907cd438625984c3017d418e8318870a0a7414c34b50d987d23ae286ac5430e0a1b0285ec70108e142de28d8b6ea1670a8416850a5878a0f1c05f5061966a50445975053a89a10c281ad395237123e66cd88f8a02b04a480a4f938aae3d5c27984f107fa36fa7abc55709aa23046df840f09f13c4e2bb81d30a91366ea0584f289771c6431984bb0fce366c7794e758d9a157c75f4ad38e0e1c0434a4a839fe6150a49cc5170a3e24e219cc065067217ac7ab909292eb145c28f897494ff401c0c34763864202fa19cce7514fe1d8c19c8f57153e09cc7228a8294ff39d453f8f57247529fe5698339867229fc929838716e10ce699580650dca09cc1c6833900ee51bc147831d11fe4aea73ad23724222b4e139851b15073b9c42c8e7d1e26423253fc51b2661285e4f783b114c91d8e032932b04e61b941c68077067251bc14788ff063a424a1bec1d9017d04de1d38ab68203180491386012479019653f85fd0c022a0c032876304e61b9453f860115a604dc913832d070e0df41c081d5028e03d408091b2826f01943b1813714fe180473a90348ec70ebc09bcad314fe180403289211cf6216409b89cd0baa20f209bc6011242147c13986e5067e473c5058763142e0cd409b8a3e80cb0194569ca7f0bfa18047c98a839466414c56985d507622a0a829ca7f0c0217f41d38b4ca09f0eac59d4f939f26)) (q (ReplayFast.packedGroup 6 0x5a43008339916e285a128ca3307562d320b4c169047105aea358b2282d301bc12886d302d205ac41e8ca1048a417c08486ef10b61fd419c909523210ce684a8b2882d71b4c300833914e21bbc42d886310ca1fd43b588190f8e1344502891b114627bc0f988030b12091424f867d20be0f4c08483b5076e05ac465922c89a318041d58b2312b24814088858902d6470c916425180de16a42ab840109a2094451f8e7684a31b4c30083390dde218c3b589fb123627bc09c81f304a2200a4fdc6d30c021bbc431876b07560ec44ac920514ca04e4128c165021209422d4c06f09a21b4c3778863103228fc30085a913f60eac58a4a3f90c6206442c8e7d194228fc4af8b5b101227d251fc3ab22e228fa650d04f144116a6300833928da4a0c90244d1a03618041b2c51b2665098e3d881391dae0d9410782e904c61e2c39085a909a21c9a5e5c6431c712f0e121872e91273284012889287f709341988391069d0cce5e185fd17950cc635e833106660fec98042cb8596426a6e8c4071af536165a285fd169933f60a493e109ae46ca4c5d44b131533ae02884229143061c44d94b68d470e44450939284af095c3514459834e11625b8cb710bfe504a65bc2a1045519be33788c0849f093c3514239996e17fc541823900b2424a65bc06f244e01bc91e4b71946617f45154b0780422c0c2fe8b0696c751ac502423980de08e2541d235122f0ebc758489b831203d40c3486d8d6e32dc460466f854233aa11cc101173d061624a866e82d339e430090b680df00840b4818500de08e418e8d19089a12dc67e8fa88b7b101c96e423982d201bc37480210c6a061418e886d0d3a294c3078247047223043808ae50b7a1b1c19e936c90db05a431a806f063a12dc43684c309663e6c6b8486d82d212dc0378f4909860c740c286c70c6a00843748ad30c1e442c12388c115ca13cc2de86e726d1064e0e88f0e80df0614830816900de0c740c286350326091468c832f014a44a416b82a1005640641fc8420832705a418e806f0d2e198431f86350d3a1c049d485eb030a0084374889b048e08e4460886d072e2b9419e9053052201d40138447067a081405f89bf21fe064c70383b31506245c5b18e450a4e48425b1ce8124a52b96460886d025600ac1fc8e3c90db21b4279489b91364882436cf971b7d01be0b484c3063a061431a806f048a0cbc05293c480df0084374818502d218d4261831d221601bc12384b31ae22d8c350829d200e43840ec8ff31ba20e5c1cc88f5076626fc2f5886d0a3e245e4bb8d851c4a244c48b842b123d21b637483970bd60c74436863f1d022dc2436c6e9072e49dc148825b24a61b444368abd1f160e9c5724dd1918247cc08f8dbf1ad6438a5b1c247118243fc55c8d6b07f20f9c224898f16c602d2037c31d0c6a0084374922105ae0e5c037809699fb1a5c6e88f9a999b15847f84a53863a18d402c82490c1d271e2fe8ad08ce72a842fe8aa28c1f506414dce6d05a106169e8829b0042061405d80bd02d218d425983c9063a510c6e886970e0211c423b866107ee1014307831d1a3209143b089031cda0a2c1c8812d01ee0e7a307c4b302d20c7434b8661004202ec05e83c90dd232947368ccc853705a40c284b30c1e3b6c14d418582d2183c0c2444d863a18d42268d188c1f01648418f48830b05a42f586e9030a0c440b4831d030a0a6c25b86970c7e17ac10286350c1e346412282fb05ae02fc049832f20be04b470380f521fe0ecc74086571b8a34f42848dbc8c1f05a418e8185053612dc34b86350ce606140b4831d053612dc34b863f28861c044e38239048e183c92949c7830a00840b486e9072e0c7414d84b70d2e18fca2187010bd618d4a0c82d704da024c5b8860f896e18d474091990766156c87f8ff3204a00aa226ce6d048a294a14dc1690bd61ba41888169063a18d414d832f048a44941aa429b82d21ba418e863500420e5c910822d24a61b34773885b103e47f47c6924b19fa44fc7ca860f138d06160b485eb0dd20c7431a802100ee0a6c890910b1ae20a740c28275283208b4226802125ae1bbc42d881f23fa3e349258cfd173f3e547ee418582d218d418e91211ae20a7405f8295221617ac03b829b226a091c0c2863f089a494c01086d10dde216473e885b106a46642ad8ff31b422e7c8a0924a9b43065c8a84185a26a05a431a831d224235c414e80bf0bd601dc14d869715a606142269253157243fc1d984470a8e21b455e8561242106162da8da10bde17cca3186b704f2381c0c2938ca26b05a431a831d00ee50ec16b444d8f1e11348fe4547832e44b42a386bf1c0d44b60cb85488ce74e2c3398f9b21fe02e41d0839d03363ce41cd512180ee446625b8424a217007411c93c4a1ff009c00d8ca511f60a740c980be96272c4c59350b78a2e42da1e0c5650781415625385fd14e13d8e3ee842282d305a431890930b9e44b4747416982d22bac2fe8a169d9b45341904e8f867a3a3a44ec58511393a3e1268b6701ee417a575caeb13620ea44f84aeb875644d24eecaeb07562772735c199262529f619e905494e3522c53e4a6f88120fe4481456d8ada364a4dcc3a914e105a684992df02d116161d58584913b27e41d88a6e8a230eac2884169a12600848858169224222fc87f889d13720ea48d591831351) (ReplayFast.packedGroup 6 0x13b489481490dd6218c3b5813903c607be1028a011a79078e09c80b71a8604242fb816703d2078c0f7803311463d9a32ac6d10dd621844168653048a097c431876b10b239f442d8835103e44348999037007e195446883ab123245c449249139f5e244a468c8ab114f04e42fb816703c607bc7b346538b4e194c20b85e48cab1bac42d810b903e44cc1f490811e5a1afc094810a84bf169c32a825e84c7492c1319351048a44a40a4806f1aed098e1228b430046098c4bf83ab076b01bc596891e84c7091405b812922760fa484086bf02172d5c842402393fe2a0c57589ff0da201bc375885b103e216451888a710c61dac122802313e2256c4688b41221a44cc1f4803f076a04240858355064a098a1dac13902ce018c211402380de27fc36886eb10b6216451882450ffa0ed450e80231d6528762a78553075628721daca271662261a011c245103e44cc1f48023021204a45ab8e7b0bee0ed25abc24516ad2d2e5a588c096af420421188c105022d2e150915c946328c41d58b4a969b22fc4564a21a096132427a93e1075e0e9c6ac81391221287650e891d25f6284a209c6350f750ffe4fa81f31441094e31c83ff20f2175c209825294032804945920516692d0e0378a2913122d0c598c1e9165b22ac2fb4a3b818628ea351c32f0d45217606a885c963b030c80542e581a60b9258dc2f31d350dce073900481ff0dcc07f41fb8dae07ea0fec0cb03f928ee01d8df48eb705843ad4a3781a24042005c1b90015287e3179452942b28bca0342e589023fa210cc2e50431283e1d68a58940327bc48d81f3143527fe41289e780de1ba41cb8e30939b27344de893703d62a7a4e6c3ab23ea27124d7c9bd139a2f2c4e8494b8e3220ea481d3e127760522412c16b116e0cbc351932b1205093e1d5891482d7093c0b58585904a147c4d3416b82d6093c705806f0b0a1bc44a589a79222205e1d889288de3274c1d88a588b5733644f645858a221612268c5a509a1093e122816b0dd20cbc82f85ab06220294894866f1ad61ee424f824e8c2301bc5b98af50c2225ba2d5c06f048a1bc442d87f520be04242ea816b0b56205ca3589e916422b8c4aa81eb0bed205e3fa83ab28d6280c4eb89150c2307cc2fb45ab80b205ac03785ab135e184459a89ef12b2269c40b49af80de2ce44f98b5712ba269e2b08db68b5701bc37888591cfa175402c816b075616ac3088a1b13b645c440b46118d920cbc12280a50cde44a46b586c10d964a5482f849f202a1bc42ea83e90b4a216c41a83e70852184414a87c7a8ee1f1a2d5c9df147645c450f44d1899645cc838416b82d616ac7a789af02d616ac7a786d10b52154c03790d10dda0fa442d84f1103e20d4268482587520eac28f890a8b5716ac6c4816b142e05ac36485ab0f7a20f42d4806f0da21bac648889c8b5705ac4d3806f0b52209450b85ab049a2f0c980905f1d1e46ba412c8ad104a1b440d289b394be0ec44f448258b7e0ea41d591ab104a26a24d3c16b134e26bea348a16934f05ac2d4806f0da21bac94a885b07d2207c41a908109a31adc268494b827226ba456c8ad13ce0ec452e48ad8752269a2d4c5a914d20ec44f945a987520eac4d9416b848a1b2482f816b0c6a0c743de8719177105ae2d480590baa01bc12286d10dda216473e894b10b620d43fa905f02120cbc0b589ff0c76155425a88ad21a216941f48cef08e2024c214812d0c2203dc96748ad80de1b4437688591cfa252c51b8a15115a2d324ffc06f0dda283c50090d1232e0fb44ff4a0f963628da500cc9114020eac59688051639280650081a5141d2c6e03786ed16c627f41d58b19034a27ea4fec06f13fa06945044a1590b21ff450a83ab16ae099c59849ff96360eac4ff4a37946e0eac5a94b6394520eac5a148ad8c76024c02882d708f60c0c4564b4d825a009c07b940d1e3a33a250aca3b123e277c7658a14967f01442134b0fa8ee4aaa527c3111c61252e36886e9218a25d44a59355234e4d7251fc051082928ce7a38ebd10c1282e2249080940f371c1e78e4882a7054c6bb484f9b1634d46e3884f19a128162cf831093f72c9c6488b2c935f0cbc7188d7702e2428c98f4903865e0e444d78eb291270e444818892849f40541fc824e935f33c481d8271167d134619786c9221a1694116905f225204a46b586c1118209b411593190be1112620483f9202a23048d9424f824204a478c9015118235ac1f38449083908e627884f909aa4052037c06f047105a65038fed149d01be1278169049a0cc41aa810907f6374403784d1107a1b4c53383e9232e4314778424f8bfe05a4126833106aa0fec6e8824f15d6299c1f48a2f22fa216c3fa8eb9119726bc59243b587562472127c24d0e5e01641278e8f025905a61da806f02d236141d58b7087a74c0c8824169804205a403783b5161e08e441e83d3048a16a482f8109218a1bbc42d87f511960eac4af8ac31651232e50591051241219667e8f728f8f4c9c1ce43b5876a17fc300806f0f8e3ed45b847c78da608e40b48a17048a22dc82f81090b523604377885b0fea05ae5b183ab02d516a6122905f065e154c05291290cde13c46b583f9202a127e1368cb682d305a424f84d180de00848a2449f82d20ed6010860113b60eac574416982d20ed411c806f07a722dc41e43b58472))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c920a4c3a9074e249a011c0230b0a0d6c0a48383004605249b0438380460eac28b891483cb2554290895682930e0c0a483f107560ed41ad83830da601bc0f2891a87e30d6c4ac83b507061b4c03781e4876b0d6c01183b507560f4e28d8918876b146c4ab41e5865e16948688e8d014a0fa411681e48713280c1d58b2087070d6ca44837187560e9c486435b8a3e008a198c3ab215d0c5e82c89ec861b153446742b385423292130c1eb14c509760f483fe84a72b0466f8954849f2a640e08a9a83c7104c37841df83ce077a0b5c25d141e2a2a0a4c24d04a50356680859312e102ae13189b280470354055802315ea253c7b289de81ab05244f380d500de1b4405586eb10b61fd401182b314e5052601180ab13ce01bc36886eb01aa09340a4885b0fea4364533414980de25bc0a48b2681ab02ac06a85a88293417c50481091e4d035601180ab13ce05ac03786d10dd603540a488591cfa078c4c8899922fe266a0f1c0230156279c0b5824500de1b4437580d503c6132c42c87fd10b61fd456181390a1a156c51489fd076a07749ad897e8293078c03786d10dd6216c68c8e6d1bee05246bb835b099604e442889910b4626220f1c06f0da21bac431876b10c21cb4416885b103e09145bd88e312de2e0c2d1905f021218442f58b8b1f8a235c8f1803f114e105c32585e481ab216c3fa8b2712ba2b0c4f940ab81aa02ac2098261061a0354037824f02d61b44375886101560cc431d8317075627744f081e313b50cc636886eb10c21cb442d88350fea0eac4ee890f13c227542d38f7b0711098618680d500de093c0b580ab04c2104a18bc24d19b50986368833f055e091418e8d191cda374c6fb8e09041e0b74130878b0f0a08d411983f125290c3606a80ab00460eac4eb424f81560354127830d126a1ccc487430d9eca0e9c4dd425d874e4b4a127c0d50156008c1d38a8c83c7190441940ab81aa39dc430872d10b620d43fa881f004601bc4f3816b04ba078c12780ab049a3ae4a3583e902121c92055ce7710c21cb442d86d300de0eac490891d123602ac18b80611d1640cc4858295060608b448942b3849a0cc44778354849f25b44b885a701560c5c030892b052a0c0c1228faf28a2259431c8f7b226625aa0f1ce7710b61fd4037824f03c639dc42d88590da6134427641e3a1b2078a12ec13913ce0cfc06a806f04ba35dc0a590a327be05c40e48a07109e0a24704426387560ea44d4425d920635720f1c6311d2d035603780d500462b8c4a486d10dd6216c3fa8ac313a503564ff89e703c61b4403786eb10b61fd401180d5049a098c592825d12b5098e1268cdb0da21bac430872d10b620d43fa85a704c625544af89531ef63ae2131c24d0b7e0cfc36886eb10c21cb4416885b0fea098c1868dd284c70934594825d86620f4a06ac06f0dd6216c3fa80d5164a256c56189f081ab01bc37588610e5a20b42d3826306e20c5c32080611106179c06a825d05661e5a1b8c06f0dd6216c3fa8b29158627d20a4c14921464f7c3f1430d8b4e097c18b864100c2220c108844101aa0c2c3d0823484c701bc4af837112b107c61d6892883c71b4403786eb10b61fd401186e91c620e5c0f186311d2e0fa40f88d7702723ae44aa41f1849a373435e817106a9078e374806f004638c41cb86d10dd6216c3fa881f03e2078c1f4913312b20e2459141f190b2216c59284d11681078e03786e91c620e5c72a86d10dd62184416825f03c6216c3fa8023083a108c25b8289050e4e947048dd31a1e0afc1c18a5f158624a20f1c33f0cea0abc122831d1a32374c7048e6d007e0c346fb87a304ba1e1a011c10b0046078c9da81f103c6008c4ff806f04c62772209c3ab0752268a131c6d10dd6216c42c8e7d106a0eac19790a113c907c60f1802303cf0e9c1d589ba83c7008c368806f0dd6216c40f894915da2ba48869133045a0fa40ef89d303c62b9c7968129076229640f2cb571d65078e4e9806f1b6e158457941df95b22a2a011c0230217101c5338d7b2125008e368806f0046042c0f181f1142e1bac430882d0ca6097c431876b10b21ff442d8835103e44348999037045a00fc1f481df03ca205c3758861105a194c12f88630ed621643fe81e7082507960f2891083bf1bac42d881f22660fa4886803f106a40dc430882d0ca6097c431876b1e5a33f4084826303be205a131c911027235da0f8c1e30216008c0378a170da21bac430882d0ca6097c431876b10b620d440f910d226640dc116803f03de234484941ef87560ea448541e38b52042e01186d100de1bac431876b10b21ff4430882d10b620d440f82630b4e097c08581ef221a44cc81b81e3007e0fa432981f12912104e0f283af03be2a7c08492fb016a2a720f8c6e9072e2194510893683df01bc011826302162e7a0f1c6e900de008c131810b072e0e9c0f18205139a36a20f1c86507562432085c6d10dd6218c3b58245225205240f1810b12b204e40f78245067e104c05b8d43168a042418b8061282e059a085c2450da21bac42c8e7d10b620d440f910d226640dc1f4803f0216079c19790a112c5079e3758861105a194c12f88630ed621643fe81e51156077e09c85f702ce077c0f38f6683cb04e44f692fb13d602d408485f702ce07c40f28f6683c7091436886eb10c220b412f86530caa) (ReplayFast.packedGroup 6 0xd5e2498598867332e4669425784ae0ce21a7c98302722bfa19ccbb70aca0dd212bc55d06e9013e1a78351009e3a8205bc40704ae44bc9718707069a02da194c5fb0627168c38f430d897e1c6482d88451f01098e2038ab484874cd42cb41e58b4e194483284ff0bc9070603b84b5083d068640f883522664bfc9a6411589a60ed41ee8548821b079429385251641005e00b81e3021a005c0ef409d93ca0eac5794017813a005c2d440b7848638f204ec10d002e492a035c5170349018654e8023875e27aa00bc061022a0684011801700d602740e0812728cd01ae0d0811500c201ac4dc409d8342045400b86d300c2008c04e80b70383145c131409d93721b4c03786ed10b6049c28585a5013a3a320d0c017021b22dc01140b780de049c05b810d045a435a08ac02300c2005c03583fb116e01bc40186d30dda216442d84d104c504360938593100501ae00b8edd0045005e086801700c2008c03581150277145c8fe4115880e519c0d09080821b0434030802302764d2c0e0410d821a005c8419092821b424c00b830d021a1b4c030806f0dda216c3fa8a6707d20e9c75c8ab1155a045455b430d802e1ba45299092821b018409d810d03830eac4d7410d802e1b1408685531296424a08ac4a10229043609d806100de0eac36986ed10b239f44e2917113a1005e030802300de04340e083a7002e145c55940178da6169474690d1007e1bb442d8835206e053c00b41c1821a01840378023074e480c0a786d30dda216c41a85a5252a3a2c81b803f002f1b4c376885b0fea21641d591fd112a132c1f5946b002e1c9a086c06103fe01bc0118061021a01ac2a986d303824342086c10d03fe0182086c10d0aa6008c369806f252a07061f4908109f2068678c84d5212605d632a8dbe821b01840378023021a480409dc3a700c104961db813b06c504363699295074e0fa41d5810d066104561e886f6821b01dc78c89c327960e2a035c51b066101860868175022a0434037806b0dd2424c31c805904922a0c307830300c20684913406b804601ac0868553080e4174840811f0ba613548b3411580464d2c035410d83820494591806f0da6145c375885b0fea51ac084810d0046045450b424f8aaa1c6425f8f5f08e21f9c24b8fac83831694092810d00d61b4c03786ed1d1a216c116824f03820c344558f70861b1b4c2d2806f1d1a2ca452f84410c820e0a0e0c6ed10b61fd45a681c11365093e08686d30b4a01bc746822d20be008c369806b021a049403786ed10b61694746822d049e042403786ed10b61fd4a3589fb232d093e08488070fea169425f830d049e2144192834f02f23bcc2cb855b28d62c4a127c4cb163d0496086806b0046049c2a984f309f2223436983e909aa1324093806f0dda434442d89ef165e04942078f57142e08fc3b04125900e1f9458a842b08b23a1a086c12500d601bc7f19093055e1b4c376885b106a1fd440f88590b4a40dc868910d07d200fc1898339137a22d41278a9b021a155425a863b09960fac238872708520ca4817934d0e460b9c97443398da61dac37643138fea1b4c325946b153504960358125004506ae2d285c3251e1c9a092c6d300de154c0d58125212506ae27c83e921a23f8a092c6d30aa604947f190d107d23c642788655118104561c8835680d70454035817587f6008a08ac06b004601bc369811506721e3c36986ed10b6216426888b713650456376885b100e207c093888d05c60d6c886809d862608b4192835480d71b4c011806f00d61bb4430872d022a05d43c7809d24c206844de8a9f15362a9c55184cb0762220c30980611ca2128c194879683430c9c8fe8a830996394204ec78f0da61bb4431881910b61fd47c6909323fa18e404e89bd153e2a9c84a81ab28d905d6011806b022a101c5339092822b1b4c03786ed10c6206442d87f510c205d43c784ed21261bc44de8a9f117222d45508a9b08262a9c08a889f021a1694265863b07d621440d58329106635f42c487210c8e19142b184a30e9d05d6037817505c641f43dc90930caa3d5a0bac6d30dda218c40c885b103e3e340ba87250a3648420bacb9f0b4a44cc1f48f1902ea2a7c91388bb153905d682583af099e27aa035c02300de01ac0ba86d30f1e1bac42d8631013a2a6c44f83e92182424a04ec78f0da60c9c2fb873280d71b4c037806b0c6612dc1f8878f0dd6216c40f84ed0de226f454f8aa1153644cc1f481a103562a746be85510ab6027423846f18de24992276c7f51fc6169432584ed153d192e1938851099647f21f8d07d0f723ea426a8ead013901ae369802300de424c325806b0f1e1bac42d87f508260fc436992650f1e47223b5c85b0de3207c1a1910c80d70abc33a814f00ee0c7403586f10e4a1b4c19392570627169440f88512266132488e406b9a6a3344704803100d6033439e87a50625192e369806f0212192c3c783f18dd6216c3fa8fe3049e0fc4399c3af13d11c9628d8a9e8de3146c59a465586760a84329c3a328ee00b2325d093004601dc092811f0c222b9427784228c2300a418e8ab90c6a42ca2fbc7f509963ae48c388508b273cb4224823f016d13b684a8a9a8827093c55043f19aa21baa1dac4d3270623d21adcb15166a445c597402380460d6c4ae83ab123d008e1ad802312920eac4874383904a)) (q (ReplayFast.packedGroup 6 0xa1c197836d06360f0413c8425098217cc75394770f420d2c1c9839103b6417c14386c906da0c6c1e0842504f217cc30a858c878308141888c990fc61d821a4c1ef0fce134218dc34b07220e4c3d0834b0722076c82f836d050e09b425a842484db08143d141db86960d341a484670502076c1c9826d10ca228c38683c10be509b636484010aae18b4453847108f610e4136872883b70d2c2338281051201c41a4834d021216cc1c883930d9220447bb86cb03b640643c885f30c7e1e841cf83b30fc6433c40b870f099642220edc46700e20d2c1c886c90b66204435b8f77235a0a041448075069a0e4c9f183fb093a12d42f9871f040a0c442b7863f03b60c6c04a83b3113a3a045cc8d0d0de10fee364834b072216cc233807110221adc7bb93e30d960a0403a8349072610741f485f30e3e18fc18d8f7702120e7c7038f350b2e0c441fd426d84da4052453c4b5100b1c6c402446786960d241a6839107261b24211805110ca228c1c18425082a12d431684671f65228e1fc901490cb16cc43248a1a18a4d7a44fc9f7076229b240bc81714190a8e7e98f5084db16cc13682a2912b03a47a892f10645224e5a38b0507722f12446c0bd06022942432c26d1be50c6e19785b3048a462446a82a5063651dc753485f924626744b08d03126116362c687a2909f0eac4f14843933e04e45884833875628e240bc3ab16551e164db83ab14d9142e3c2892289a3142c2688c9a900b155c7ae47a3993207ba083c195020d1e5e42282010b3d1dae0ca85448e1b04a41a846f7a6f648aa331c7a312a2267c1dc89608c7b38c46d681591ab9174e50a90c512ea19242e94627817a4ff495e45ed86460a2a2e9d0c51b0220c44ba4301817a49fa11bcfc7060249fa11ac5dd0bb637aa002c235000a08da2dac0331ccd13ae05780b10ce10f061e0841c89471e5c25343c1892a131c03a842286970f041a586a300ee0fdc21143fb87f6117677880aa87f70fec27587f31cfa2274387870d15f22ccc2af926315fd0fee5bb881716da157c5c843c18696117437d80771d660fec35188b7065e1b241e0934b0dce0f7c20f84a316d218f4851917a89470d2c2518eb308ba1bec1e086e700ee1a8c013832f0d92223c3b543c186963acc22e80770d4622dc19786c90b6a174c211842507ba1304258866304e217b437b8cf10c4e0f02331c5f320e60a42307c3a9290111761a588b708ba183c1a580770d4622dc19786c908460f741ef86e71d660cbc331901d0be63b2481d46638cb6198c678460f86961a8c014832f0c1e3d8445b883322c201dc14880e90645183e1a586a30b6a009c01488b7065e128c364880509b220cc8b090f319e21e6c22187071b42187c839860e90673b6c1a5481796ee28345958b911f722bda402c34b0d4601dc013832f0ed70f040cd462789b2189c30f82a90e0e44b405f43c18782072c450472587562902251c24b21d5117603b8ea50fb211749158eef01ce10921a5c34b09460cbc75993930e4a092c7bb876b073e381c19790851d66092c9c9812d039609349ad8804901722742b28a78900b1bec7d287a1142e22b405583ed1ca6393c2848d689007153490647e7907a180450b47e597362df44058a2a8fc720f450b88ad100a02aa3d1c99d132a50244c647a1950a4822199c333150d082e25a862d04150ed62a2854b0e0e0ed49508f9089471e842518eb304960934122822d06960cbc9c98f77073e21bc14bc3b3142e227441e829715d51e8675284a28f2f41547d08a7089470cbc1a58eb304964e4c3b58e070e4a0c44251478b947a0eac5ac478783d607a459e4747971a2ed48458bd28c8f17ec4ce445d81721d1c807434b9d6608ec125834b06a32304505434b9d66092c122823b0d921e2c4378647050a0d2c1a88121202a23041fc84f11e322b4c0cd80b90f2e33c21a5c6bf06961174279841b21c9191e3c383510c8e40523cbc8a50cb64db23c7c5610b551e2e759824b04761e1c1a88121202a230444083f91e32066c05680bb098e10723c3c34b14de11723c2c98303da25821a7c56f0b520d3c6b2476b865e4e4c7bb907a8ec3248c1d5896087fb02f481841ef83de269a050c3fd014239fa3a3c0b9015a0c8a0cdc19b20f51c9694f8fc3073d1c8673d895a830f15bc4bb8e46813f027c82b818687830cbc1cf90a3013e061a199c3330bfe18045de42578782095a38fcea70be51bde46184248de329ec52d8a890dbe3eea325c4391ff5191e1fc84228c8b33348474613903e478a307c4311d4e01d414845f79cca15122e9c3df25cd170e4ca8b870a462ec22ced0f513390c4e5b58bc117920c4c5c6445988b233146d681571ab90f062e183c10bf615842ce43c1878215745d045c38b8617ec7f845c387822eca2d4c85f0aba2e9a2b1c62d0005054e69a815319a1142e693815d02ae345a27ace091b1638047248d350e8e343a276c6290d3913464668ca6842739241098842894738bc6ac85091c39117669284f488b325dc71a44418aae11e2209c4391125103e6f1815b1a8d0fc61f885dd0bbe388a1f8cddd0bb637a2001c0030c410db61b6903487d7229431043d19b8e33440ab8d76876f030c0658cfa8573372c67f82b91ba90ed622e91d88707009c00f812c86eb0cbc82f8b6700a23dda162c2c525c90d6e018802f0001) (ReplayFast.packedGroup 6 0x36e466481571ad10c2610281ef196217041e842ad849629f447f88a51dc9076e5b38187005904b64b0878713ed049605b92df024a0d2c1c9832f07221b241568245063a18d468c85eb20be0b5c14a8049059e18fc330812d0cde10c41469061203104b6102801703aa0e0c1888f77025a0fec83d839f01f6381c1d98f910a9616a40ed8dc50e2625fa167c3210d2e12dc5cb42bd880246ea156c12506960e4c119c017041d061e05c82ad28ed049605b834b0cb6061c092420f8f0a062e1d4889e830f09e42f94125816e196c1a58d7f0556417c09288a306d9054e288878f1d7e16aa092c0b70cb60d2c1c8905f070635fc15482ab203a049413e85f2824b02dc1978ad30d2e12dc8708e931c0e483423d879a816f02dc1a58393030e005c0928b5917a62c345e78d211792498c2d38871106a436c97682ce824b054c0c3801706960e4c3928125049a062c20385ae831702dc0928153049a417c197818706960e441c9872f04663d84205820e816f0494126905f065e061c1a5839100b202dc0c5834e84bf0a841674233802e3ddc1cf83a307660a54119921710e220d496a88328467005c1d58a34841f0d2c1c88125049a1cbc82f832f030e1b249808e970d761ad431c831b21f1054e0c3801706960e4c5aa8153169e169c5ae8af10db20494126905f065e0e441078dd10e5e3d841a7420f8c86093482f832f0c720b3c2e7829501ee4b1c406839e82a7061c00b834b0726049402c8a6d002e054a0c3c2170249054e1d889f6824b061c0a9801706960e4c69082bd059e0a540928bcf17922f045ac8b0d17a61b548ce412586960e4c0c38153057a0b3c14a82af002e348419f832906662f445e68909178a24145ae8b110b4e450493986dd106e20d440d87b51042211c8f1825f0bca179c4418681007e0f5c240820f061208cc3c1871d0e9a0cac092432986960e4c0c38153057a0b3c14a82af065e005c690832906720d1c00b884f0daa0ee4911921c868f2c245e386d923390ce65df8bbb160a169c97c8eff258d0b3e122905f065e2c3c05783151f5e2e5c1674329802e2d545a78b4715e2236446e85fb065221c443a881f106a1cb48f192d511064d5c3404329a142485c9268835077e0ef442388831df21a0215ec01721ba0d5400b90df0c1e2d5415e8a6c82a7054c189c32f048a0a948c48315161d054e1a58391065e07540c3839302a603ac0cd831320be08b411d824b050e198c1a88205065103ae1a58391065e0754075905f016a29f41fc88fe81d7134c075832f06960e4c3648121114a4db2189c15306960e4c0c38391065e07540cd905f049608ec1a88205050e0d220cdc32f0d920484094819b114a51dc155820b91824db20a9c34b07220cbc0ea81870726082c82f822d050e0a0c1a384cd093e205c99083132642198c2688cd51c9a19c4814811108ce20f425a833902a6056c0b08d16899b417c125834b07220cbc0ea83930d9229f4373888e893f4b5c24f827116e23fac3f2898a893f1bb4208c85b107a285c3098aea868f081415186630653134499083138f1617ec57541d5a53e41ec0ea839e8547285c138cf3f15d5082e197818706960e441c9834d04e2082c15183290626433a194c0711eee41ec703812d10060e7c1d981090626205c99086d70996119c5b083ed09d21fcc73e880b0e210a8e66b8f6105460a32189c0711eee0e7c1d985d30fc5082e1a5832f0722082a138c89d06960cbc1c8827105120a8e44a82a3073e2cfc7bb427186960e4c364871b0722061c08483292642205c1978cd71ec20d34146807100ea1ca47bb907b073e02ec70383b3046e09c444884c7062620f410285fb1b3239ec5a74313840a217c1898523216a4e82138c2710b3a4e842e183a90bf619245998e6886534b5c208832911220d1a208c6ef08221bb2194d2d710b239f41944467915a2bac53c83ed099a14d46b6420b896a082c7bb907b073e0e8c05680bb1c0e1a842cb420b80a20124105432983de20f40f180ab15d63d2c8bf8a6086270c4c456832915d50d1e0f780ab0a4a1f8a138d0dd15d629e490b9087220d04369a983a90219076e36b8bad112626345a381f30c89061e0ed8245065e119c1a5905f030e0d1c89488a304e20db62f9828108450d1e1a5839106da076c122905f065e061c00b8393112e1f1c14a829d068e0e0c24f85f30502108c2128051096a105224fd3ad215a390c0c282010b2d0d1e084801706220fec1a383b3073e3ddc23dc07119d5119e2db849e868f005c1a3874687f7081432b88431a790d1e00b86d7262a48720edc34b03b60d1c13c81870782189c2f943c1a0722c3a1aac01726410d3e66b8b6706373ddc038828d255e0a8c1ce41db830e0cbc0c5905f06960e440ed81210be609c631393ad24b23b0c136d02d0335076e82f832f19ae0dd45b38f7700e2109c44a828c831709c47648b0e830f061c122834b031609f4140943b0f21062e0c3824503b647041aa418783b60c6c1e085b306960e4c1c886c9065e417c116823b04960a1c13c836d11820d44360871b0d9617cc31f86670cca2c3c30a8e5d084a108c26383e9015a3f4c83d818b030e09b41a78af91e8a433a1a7d01b21a60d920c3c205030e16141a7851d03dd061e64c818687830d2c1c986c908023cb4402431b86960e4c1c881db20be))) (q (q (ReplayFast.packedGroup 6 0x3e72035c6d100d50cde36384d3066e263a0f7c9ad03de12844da43818b66337210bc01707023e3410b88ac8703013c00b909323120a94026830323fa0fb489d8a83284e1e4c929863f24b61b34443412d804204b21bbc5a51052208440f88351092182c899428f84e601dc1474375a0323df420f436d8cf6400a1abc6bf210104562a7811480230d7400843558b72192a1a8c4d511010d3e027941886970124444434981a63db21a3c04910fd023e04788af11510ce636b8fba85d3156c6e0401185d20042199c0db19d90476269854f0ad501361528a1f009a047400d801f016a0cb435e929d20a10cb60a2861708890cae703857686534ebca088321876618fc8ba431b87da1722050c0a1222a0a5a18cc90722f10c4e1b7829286130d5c2cf42f1a6ba0e9c49c42ad9e8e216c42c924b25fa2a0a14bc2cf009e028414b825705590b3e0279252859716b43158625207e3552156cf4710b6216441a8e7d2496494c8b58a82855304cc0c442a38aee4e6424d8698852f0bc4136804d943e013416a427183a602fa136c04f2125097e742839e84af46fc037424d8a9a1512125c51d10110916056930684771c041f242339202109205bc0b71a25085e08e905e84172d945ce842b177d07be4d6838b1355048e36f8122834b012c16541a18a3e0f4a092cfbf16fd048e7aa92fa816f146c28f892e80e7363c6a281571965013e039804f016e17541c38ea5041d04861528652809f04941a5832f210a01cc09081251d660cbc842804f069609341168073041e1b8c14b8ed082434afc107404f824a0d2c759824b0476013c6cb832f0d92048409186e32562223c2dc819919960f1c89b87010bed0486092832f210a01cc37d820e809f0494759832f210a4e4c126822d02460d2c95f86e3009e1e9c0168297073d013e0928eb302464e4c11d824b065e42140ed812106961bec2b786e3257e093402781a1040a09ec22c825711da07ba090c1211182229495880b6824704941979085024506861a5832d009e0e020c5c553034a3e120c3ca7516be020c506412796fe148c5d64123841e01ce03985d5016d047650f804905a901ce039915500e60934050d1bf002d01ce092812300e620941a586e504e63cba039c125016e048c039832d1d6608ec0c3939316d203dc125802b01423b640ed820b078a08ec76688a321c2429421e902d0842232494d40a1824a02dc0918073065a3acc11d818727262da41258f7700ee0c648a44073824a068411d811d2726028408e8073024602dc01081250dd21b243de8a4e823b0684125823b024618a405b8125023a23049c990150f7604840938a47047640542dc88a3031613c45698fe707cd047609280b703424e4c03981230c520084374811d047618a4142818b147e3e9468a85b911be187a0c5c2850845049e314854f03161e6c221912d0cba15da08ecf8f149d01ce03980b70342092c0918629024a1a8c20991a50cba049c7868d930239049e13b811d896e3dd41fb90bc813f1d9c3104073816e049409381a1016e092c0918125042e047404f86a31e1a08cc32e87671b2601cc1484233914a3c3431483eb0c3e0aa421f8762813f085c08e81a1016e048c137827704f6027c1198689084908ce31486c920ee1a749a590e10ab20f1ca3c409f84962294351827b0476048c314832d024a1b240c5861f0d360ddc04f839e842f346c05b418b914a3b94015412383161614091418b824a3b6409180ab8a2e02aa091c0b7065a0494091818b0dca09cc41285b3024e4dfa105c32d1d6608ec0c3911f04de4e1a093c1271dd5069699a8796821b07cc08641a1a79a02da091c0b7065a0494091818b04e6013c964419b8b46179a091c0b7004204940919393023a062c3728273155235ac1d985f90c7e3bd444e418b816e0494759822d0042410420886ea82a71e2423841358cfe12740d0412d960617fc5804125870e02da050c129202a18b4050410d83d226b2075c787025a07cc51140b781d602dc092844d01d6097c122905f026a4054092832f016e0d2c1c986c9021a3ea209ac0eb048a417c05b8635063a0b5c0248313024a0cbc1a583911eee41ec1cf80bb27160b3a086c6e70d3503ae092834b072204d4086821701d504361978bed017a02ec446849909360f04012826d0e5d03ae09a832f016e197c5878619021a0cbc58782ab024a0d2c1c986c901d6417c125820a821b0d2c1c9810d20be08b409282a3041d043605b862906960e441c1810d117e3e3c25f8289147e109a086c34b0726083c1a58391024a054c08681a482a70d2c1a680b7026a0cbc32f8b0f0c3604947368629072212dc0c58ac702a611cc253933f14e1062e146869d0e5251c20a9d2d70212197c587861b158e11cc1f4845c826b02dc1a58391026a093496e91bf0b7a1cbc1ba413586960e4c119812506960e4419781d5016e0e4c314887d02a608b41a6823b04960a0c1568ad30d2e127427b820f25ae128c3778863103209c4500858912f6286c5d78b6f026a2e4a0a9c34b072602dc314887d065e0e4482f80eb061201c48ee8f77093a0e7c1d98311113a1b5c0a9818b0de103ae092834b072603ac0cd41a5a5ae285c57580ab115a17f40d24309a0be0d2c1c88383016e446451f80b70c5221f41a5839307220cbc0ea820f040a285c08681ef0612) (ReplayFast.packedGroup 6 0x50e0378e82828301bc905410789fe14246bb409f854a0b0a003c631013e041c18f814108964efc2228f9f237e02ec24c805305961a5c114828521d209dc47d91630a5e0a0c01693a3192e05fc00382eb0842195c218858126e105060a181410a72041c2ba8631063e0652109c35b00cd06569069166828718c46e6831f0b62175c2058cca828318c40a185d10282050e318831f0d7616b4977823b07690506318831f1ae6014c47d4107813e18c438c906d0d263d6424c91431ae617448a58053020e153429f83570b35041e2b6824d047a365a04fc4bf0c62119c7cf91bf0922452c22e84c3137e11dc0a082411a2a027c07b8532813f1adc2d68ce1098618c408390e1013e4e5c7c3804f0329041e0a18106832b1b8c35b84c3032a4e9c2a281430ece2b4a0cac4c30b5a22c47cf841b032a03f4870876706f644ac699838d04250906318947308cd084e0aa831107de008410941419f3e46fc02986c507ba16b467084c3116218c437a849f0d8237fc26d854104360874120918f1aaa027c3468141039242ec18884f519f200841f589b688ef124431884671f3e452c1ee84771f3e46fc02985ad08f5127e5ca887688f723f4362823d1bfd11de261863108ce16b47cf91bf0922452c22e86b708ee08f48ca849122963454299819521c214dc38a86e688ef09dc10d90c31a2a44446bf87010ed63e1a239cdf10a02352200ac48b0029119e8ec87dd24bd11762488f9f229614fc7cf91bf00a60f7447d43538dfe0d4a22cc707247d0ffe0a793e71cf607ac59b425d87fe07ac12e8b3a88a332fc661852b19510f9625983e482b705640ad8cae85d7376465e8e0d1a0a0bac70a4259843a013c12c444da0a21af40a2434f863a0a6c1a744418a2a158426587d68833115c74c886885bb031c7984015819a0b749f84007a37e3e7c30385bf1b5e36942468dad000e32ac13d8d91050a36547ef92ad107d001e2ed80070c0619e433b8d951b4e09dca468d91076e219a003c5db091a20bc3e187d30e7e106400380151b2209ec13b8cab203e365221fc47f08a2215a21ec031204d10e610184eb245219c20aacc991a2210e40aa815f193910e66888c93192910c64c2894d0772255a215cd611c75055e6a783cf02ae32ea213c4950ce10a5e66d82968843330c6d58de51c6e387c0658866882737742458de488230084741440581aa272c3248c9e8417082c34f43fb8abe3b8488343d1892a3c0a0ffc4b50aaa3e140ff884507a215e21fbc5530b3d0fbe4988967025e25cc04d8d9f12450fae4b9812f1a550f9e767910687cb18a43b3869287c729d408b89b687a7425476f824a87a318b40588435095a3dba1e3cadb0bf62b521e2d06321190f0619a903c87371fe42734393a14a43fa1c8c6110055054e2ab815308810e2e25c841e870f1a3c23b43838126101467741358c8604d21bbd0a124950d5e0728e40868b4f7c709433784b208747e64333887200aa194cf53208d0c8666088411a0d079666288411a15040612d85f28047013c01140b59c7e178c6f64023804602d408041df854a0ca40ef81e4816b005c05a80230bfa2a0a0efc355067a2ae2035c4350c45008e035801700460c840ef4329854a462416a8355012623f4652830106650c8692986d30dda2184396909324b60a941aa82ad10621a041d98303207a0e6c1d042ada12618fc32488f1150507be1d783a713a5008e84982ad066e0c841d39093055a0cdc0f7806b0642484400b86c70aae0ca41d9925322ee157c0114329854a0d548ba903d07421a1c1cd4321a3d61bb442c8e7d24a6005c190811d002e2a741948a8a8643005c08e8a9e83df0cdc1569093002e1e4c96b86ed10b6218c40c81ef24a64b5c37688591cfa0e9c00b8023068a157ca08832122ed07be40387f5243e005c08e8a9f15362a740f789bc868b0ebc4f6433780d6005c0479092855b01ac00b90930aaa1c64152883b1b6a1acc5874267854a2c3a10bc2ab194907fe25a855508023e148408f2d0b3e0f8c79e8472811f10ec0a288b30d76023a0f7c5211b8643f40ce906883cb0a944788667161d01ae0278f8d00d60e9c0358017023b0eac0dd406b80d60ebc08e85fd0c0201bc0358aa715461e4c93c411d80d60ebc555806b009a08b400b83af1e8e3cfc551885b10c249e440f872d0f2623c415285c924b618fc33383e907da1f5458791fd06ae2a7a035c9f90d9a0134116806b00de3a342d2924a80d701341168f3f00d6180492d89f1016b1e4c849406b809a08b479f86cd1e8e3a3442d85a10d4a1a9c40f87ab100e17241f483ed137a0eb41a2810913d202d4796806b023a079432d88d5134907967a3885b100e01ac0f788d50c7e3dfa08ec9b114260514214912680d726b45088a2526520512026c04f009a02840ff804f01423f8c026c04d009e3e32026c04f042e008419a804d074e0eac0dd924b0da201ac08e826706610476010806b23fa1b1c84985531296496c0dd924b0b4a0cd492986430706270c08e83370559013610b833521260084368806b23fa013492581e5062e099e28d92950dd60fbc92988591cfa216c41a851b0ac2099c7a091310fc20ecc84e902e83cb494c010806b23fa1b1c84985531296496c92585a50da2190c1bb838300c23c6408e83e9066e44cc94a8a83103a39f40f243838aca)) (q (ReplayFast.packedGroup 6 0x43bc39f87f10e6e1d0c00c8de10b06002c05684571fb210fc8c580a28077377406b8cff00f2037c6c880e11bae378c00580191bc2030401d8ddb028e113c2298ddf07ba4fd412d85291b06067c0d980a91bfa063c69480ed01e6351c0b794ae8153120402d85830ef21dd43b787f101521dec84c830503f1051e00c8de101be364406b8cff1bc602b417287eb0e86462c69485031a8e05bc43d402d833e14a40168d828077037c6c880d719fe00646f0845700760b943f687cf0a061a146c68d4709be46b469440ff9b0603f63bf8dde801700646f08de5001615f46f140e3803237840608de7208e19f485c400b9bca377406d8cff01fe364406f800b01c6377a005c0df196a00bc00580191bc2120c8a980e51bae037c65a807900b600646f08483018202c4056844f08ae0aec6ed8dd507ba0b6c2238607035a1e6478d879d0e721d3c8a38ff9037e351c0a78d8301fa051a0d6c2b505b6016c14c90a9041a372c68a822105ba06fc0e18d8301fa351a07fc07900b600646f08483018206e40d683490ea203fc65a80e11bae19f46f341ad801600646f08483035a32d40708dd705be0b6c6ec8dd505461fac3ef8743036a377c1ed845309120e646c141b58032378406080af0c360aec01c8dcb20720abc1cc81b501150aee227845711c20f746ed42a380320a8c6f041ad801600646f08483018200bc07f87450fda1294227845308ae377c6ed83dd11c2375415d81ad010903fe017873901fd002e00c8de1090603046f483df1bae03940708d91196a002c6ef845307d61292005cde907be375c0708cb501ca364402d80191bc2002c1f7885507d70fac3f643ef87be375c0728d910372038465a80191bc2120c06080b10c9a193c20c8ddb07d61fb440784a50ad2113c294914a87d702b439c85091ff2351c0a7815d07d5002e65a802f1b2201e400c8de100161cd407f43df80f2016c00c8de109060304170867b10ba0d243f687e91b221ce43a68f2101be070c6c18cb51a8e3fe40a7939481b7036c06b829085471d4c6f342218e72411a0dac19f1b0503fe8778de281d314046f140e3996a00bc00c8de1090650da051cd2901130fbc6ef401981ba038c67f8cb504423fe439b87430e6a1e540718cb501ba33fc01780e71b2203a46eb80c1188a03fc05181b9036e06cc0da8de51bb2360c6a383991b3a37540448ddf216211546e580191bb503fe07f8de901c6037467f80e71b2203a46eb80c107be0a8a1f7c19f1b0603dc8c943df8e6e1d0c39c8cb500aa108c7b185730c3637547988b1d0826067c29f8d8286f3210401c82af056a372c7f38dd48547377c6ee8de30e6a1f4c39c80ff1bd2038c65a805501ba33fc03c80e71b2203a46eb80ad090e4fbc51b82dd09fe17646ec8dd51bca45347f086150d121314151422181c632d40738d9103c3058c6f140ff9bc603a46eb82e101c632d402a80dd19fe00bc03c80e71b220304877873501fe379424781b90e9903fe07480e301ba33fc0738d91196a00bc877873900aa375c07f8d83036607843a440ff8e6e1d0c39a80ff1bb603a46eb82e101c632d402a80dd19fe00bc03c80e71b2203040f08a370e9a37640da8d47011211546ce8dde8113022415a83991ba907862468ddc81ff03a46eb82e101c632d402a80dd19fe00bc03c80e71b2203046228ddd091a378c87787350e6e1cf451b874d0e861e946ec81b9036606d46f28d831a8e00646e58fa7057e078200cc0e301ce00640c49394803303f407180e7015a46dc07f83791a760f7c1108eaf003214f426e43eb90f634a21f1c96903da24521e3cc170e110ed65a48f3a86fb00848bb425d84ba431a1bdc3ff0e410dbe90c8ada86d706dc3a64357a4620d5a1b4c29d05a50d5e0278ad4869f44fc011897285d7013c175431f885637e2175c5eb21250b2e2b087bf21190a5e027924a84d30104166858a84b714fc9df425789260df2126ca8f0bf62a52112c269044a2c3a120ccf5074907a638a863120d501ce039838f04fa0a0413c804f287639b4a41407380e6013c90d419b878e2b3a0b4c3e9084501ce027816904822b44039838d004501ce027816915ae096c374824115a21b3c13c81e90dda2184416819b0c7e2aac13e8281072e251c1b5836f00e6093412b934715b9095e0278ad704ae2aaa126c63f0d9e07a4376886310322aac1268add04af0ea43208a572312492a126c9471592149c8228696848309e414b41e984ae271a0b4c04f04fa09e40f4806f04ae512401086291cda090416881688483013c12b8673004201bca2486290dd217f41a78a4c83d31b34027827d04f2096c3768861105a09041c6836b06d209bc0ab8f15249646fc0f489371542066c31f8649154e18a434a86970e32127454f85271cea2a741cf8197169201320f4c04f0d9a1bb4430882d1e2a492c027811c82af013c541407383ba055c0f981e900e6353c74e8cc684831b3437688590f62096c736824115222a8c75d832519e5090600b91bf1cda1b3437688590f6239f412d82410c520b2c5508a8f24c63aec31f8325049a1882165c01704b61b343768861105a216473e91bf048218a4736819b0c7e188435e824d8b763d82120c02315422a3c8bf8acc847b00749fd423b8dd200841cb407d80fa3fda114c5290add06560979385139634c20bfc3e314a9) (ReplayFast.packedGroup 6 0x14c0168d2900320964162821d0b9a172c0e1802d1a5203b407789071a8e187c0e78764800f038414880e1010e0abc65a80d70102014c0168d29008e03c46c180ef1a8e002407680071bc2032401b801900160c147fc844f08a61ce46ef83dd120e096c10e8de51baa120c07f8d91034e2c6c6f48dd9038a01f2040c08101c300b4694804701e2360c0778d4700ee4e52040c081010f32d400c884c810307d465a802d1a52011c0778d4701e2360c0e78de1019200dc040801900160ae447b80670e6e1d0c85f8ddf092e06d2023c02d1a5200dc00c8047196a03847fc404781ae378c0f0802d1a5200dc00c8ddd010e113c023811b0eb21dbc0dc81bd89fe37920dcc3dd005a34a412d93f51b0614a46fe87771b2206f46e78dd8808f37840f080d707ba021c22784df0372379c02381f70cee19f46f48dd70932111c14291be83ef37846ee8481019200b46948037003212a43f687eb0eba1d0c7eb41b98a2a378a043cde11bba12046f180c9005a34a401b8019010e1d143a5875d0fe206e408d41e19bc203240168d29006e00646ef8453010e1d143ae811b005a34a401b8de11bc6377c22980c9010e1d2c3f8847f0373145425240e183c2213206bcde11bb600640168d291bc63f643a2875d019213847e7801301ad001e6f080c9005a34a401b80191bc6001c6ed84e11fb2035c3a2801304c9001e6f186751bc203240168d29006e020400c8ddd0902038422784531bbe0f740dc8d9103ee118412d853b27ea360c2798529000e32d40c78212800f0f746e78007008d07de6f08ddd0902378c33a80191bca15f46278cb50a12351c1758ea2837312040168d29006e03842298ddf089e032400c858321321fbc3c081f70f1a06e46c1825b1bc907d665a8dcb00324d3c6eb41bf80163df207fc02d1a5206a42c080fe831f00b469481a301e21cd439b876f0e86063c0168d290346002c0df81bd1bca376424b86a111ca0f820f0c7371e0e070e1d6811882db00b4694819d01e200646f1816d1f9e0f7c65a416f805a34a43b98fb682db00b469481b319ce3784065875b1bb615cc2948ce281f714a42b940f581a207d2057c02d1a5200640eb81cd03a6351c6c88d83033a1a2a054cf5b1ed210fa016c02d1bb901e601a90ee805b378c0e181e1005a154c03c84f101f63c6426f8ddb1bc615ec00c800b02da415c6c88d8309fe3794a57816f196a00d406580670e6e1cec3e687810d0a1e342278220805b00b40f080a9096a3782016cde300f2376c00c800b172e33fc0578ddf08aa23ac6a391ad196a28ec7fc873509fe1f240b68de5085a36440eb802c815f002c5cb8cff1bc6070c6f191ad196a13fc6f28d9d069102a66f180791bb6120415a8cb5235a070a03ccde303c200640058ddd00b602a46f0936f19fe01e40578ddf090e03d465a8ff901861cd427f8503040237946a384930b1e075c6c886f7017e429416c836b1bb103d605483d6815f02a46f0841b196a4dbc67f8ddd00323fe439d87811bc607842bd80190a06351c27f80f502da37948f280ae815312740548424815f360c3c68d90815302a4005820d004e0f741a88ddf1efa33fc22980af054632d2106cddd054632d406782bb019e378c24081e10af60fbc2528cff089e0832151cddd0546378a057c0191ff21cfc3f8873b0f021cdc3a180c303c215ec2528483090a11fc6f28de91bbe47941bc8d831bae1e340578d9087df4dbc6f0800b172e07842bd80cf01810aee15d87ec856b07842bd801905690fae20d8cb48183113c23180c1094903fe06180191ff203fc39d8de50f0238121f0cdd5163a375a1efc41b1bb50f5e20d8de08693360c0f0857b00323fe439d87810f1a05b46c843059ff2030c80040a980ee02a216ec07706210b6e2278455203233fa07fc0d3003200bc7fc87370e761d0c3c08087217e1e3422780fe856b3d6c39f87f1056a215a160c8c91bd10aee65a801907c10ad6005844f08ae0882151c503040205bc6a34221972e33fa106c0191ff21cec39f87810fe213fc2818de51a8e05b46c885830f1a0b946c1845304b6377a0f0c20d03c23b6a106cde31bba080627f85031bca44f46a341f983f250e44c641f98bfa191a0f0cde31bba140c27f8d471bca075c9cc41c38a06351a0dacde501d3378c27f8ddc81c704bc09580fb09e1006600c8d91036a07346f280e301d2351a0dac14f001600641008d90835b3aac6c841a785ea126434841478016080207ecb750b39038e00c8d910392002c79240e181923d3404340db87ae3772057c485090637a45d28de4803302bc00c40d788ae1f42057c0af1a52057c6f140af83c232d40a7804301ea013c09540a9809e04ba051c05b1bb902266a38de30077140c6ee40199bc605646a3400b8016036c67f400b815202c400580af011236444748dd7007632d400c8de101463fe4420873f055e0afc15a87f11b96375478b90391bd2186c07180c188fe377a054c0b1001602bc0448d9111d2375c01d8cb500323784227845308ae377c6ed83dd04b6360c05182c1034e2132051c03b196a378c0a7840f02c234a4056887a811300ec65a802f1bc6002c00c8de10b0643bc0b187370e761cfc3a187810fe21e346c180a31bb60224227845301f9022600c8de1018202b48c58087094a34a423f8088814700ec65a8de3005e)))) (q (q (q (ReplayFast.packedGroup 6 0x216447888d5127a39f44a086af0f7a485c4a140879ace38fc2818e48810b0cd412f407b809e01ec8494081804a39aa03fc3f11a5901f638486b3073901ee319855100f601f42a3807f063a020416b82d101220a747218b490d31020603e86330aa201fc3848d4d011e151c03d91cb01020a7416483b481030c74359863305a60e7404888c90d3212bc852808680ff013c04086fd00fa154403f8547010a023c8e58091017e475c043c0172435021618e807b095e126c34b408180fa154437e807f012602040cc85470c660a8414e802b16923ce2040d02b0d7e50846cb407d80f618cc2a8853f0866020403e80850e1101f6359831d1c0e0e7c1d188e7012212f403e4085863a020421b863315720b5c9f28093054200aa040c07b086e10cc012801b067a332c70388db1eea1c640a6407b80f6154490685430d62136403f8093072101fe2a885470c663cec1c38369169101f631982d305ae4c941508d1480f7023c0278ff280f3013c54a40679d4e23c2032c41b201d018e4b9919e80bb41f40ff405b8222043c546405980de4342025d285012a4a340a9404786e224da01ec3b3077200f2020c9451d064d641d9803d878224d201bc149126d001649b814900de3d1c42c8e7d10b620d440f801724960cd401b8005221a24fc02c90a1128100de2d285a7127e01644a04005802e01bc7a388591cfa216c41a924b000a18fc01b4005855e005c19a806f1e8e2184416885b106a0d649258937007a0ecc1dd839d052a19644a086511e2a45048c091a1000900f692581430ca219644a04037a36218341d9927a805b51240cd40198aaa466a006c3111911002e1748dc91cc100265e78b6b00ca2e8a003c0071b2202240e4800b040e37746f184ff1bca001c6c88089001a377c243857b0b1e378400c8cb502e6002200cc0071b2200346ef802d1a52006401880cf0152019c6ed873f0fe21294227845301b233fa004c0071b2207240a3400781d200346ef8007090e3772003c0371bd200246ec81b71bc637940068ddf00fe00b4694800b007a32d401880cb21de016c39b873b05be43243a187811bae390c00380af03a633fc2c18d83058e37840ce875b1e46376a01ecde5006e37a400580091bb20104051803d2192390c0eb80888083379424d8de303ba00b46948019188a034c06280d11bc233fc6eb80410eca1a3416681d71bce0a140c1841b04d2372c2eb8ddb21e2170417184e112d500f66f280371bd2126c0048dd9036e378c0068ddf00fe00b4694800b0e9e1d543a687430f4a1dec0038cff008200f40ce80951b060abc0e980bf05ea3c7c6eb403d836e00346ef807f0e9e1d0c3a6877b000e33fc3a887cf003203d46d98dd71bc2106c6f3803d1bb5001e0db802d1a5200640d48007204603d415790731bad00de0048dd9036e378c0068ddf00fe00b469482ed008e376c0258cff006e031400383eb00b7015402d404b8012376417681b71bc600346ef807f005a34a40258cb500aa00c4065805b9dee43ba025c0471bb600246ec82ed1bc6377402d83d7001a377c03f800b01a6160c3ab87f101823df2023c0a31bc600246ec8047018a034467f8dd71bce00f43e587d328fe377201ec00d1bbe0f640168d2909c200f41fa83f30b82113c0d28dca808f00346ef807f036e0bb40238cb507b200b469484e1007a1d443e782db07e5011e02a80cb1dee01e2004cde500160b040048de503b2002c023849311ce231c6eb8dd505ce00346ef86091bb6379c33c8ddd28fe176c12a4009808e0fac065802d1a5200c46f281d90016011c24988e71bc643bc39b874326de33fc0d48085057200246f340479bc637840058de5119237a46ee800d1bbe0f6c6f38677214e3cac3f690988077214c51b879e800f00b469481a9000d004e789856e801b06d40168d29001a33fc6f180190026113c22f84631bc2376c01d8cb51eb61cdc3e68d8d1bb900ee009800d19fe118c6ed845f1bc2113c6f1802d1a5237746c687cf0fda140c17281ad1a8d004e0068cff0016026c0168d290076376c01e84970026360c078807b001a33fc00582af008e007c020804b088a4bbc65a8dcb0a52181c02a8ce31b2211b416c829f1baa084414c879901b61c8a023c00d19fe002c04b403b801a06fc67f4013801a33fc00580131bc203a46f2849703a602fc16c91e50036009c0818097012a3fbc81e844f055e23241798de91bae12141b64013801a33fc0058c45036a117c29f81d304b614c400f85b9013218bc46a858b1e6d00366f1802d1a5200dc0068d91018a06a407480071bca004c6c1853f0ae6376c2708d9d1a8e3c242bd8574802700346c8802d1a5206a40038de301e206cc0b7875d19ca05b46ed877d0ae61dc402e400d9bc600b46948019002632d40618ff9001a360c0d1875b031e001c07d8dda801b03a46f2853f0ae20032009cddd1bc6003401d8d47037a05cc1b9400d805a34a40d780068013002465a841b000d0026003802d1a5200dc00c800b00c60c147fc884d089e1cd439b82af0fa61dbc78391a91bae00246c180f1230a046426f833f1d524f5400685cd005a34a4078800b00fa0b14177861f1a9606c40c640099bae0abc0168d29003200240238de900fa377485383d500264134a3d407d9bd235543ee8ddf1bba0f6c853404780160032004cdd7055e) (ReplayFast.packedGroup 6 0x3ffc86682d2822b31ac35786c30d8e1c0c36486250a06146460e876102da068205fcc6318ca002462a80cd0e0a1b1437e86c70e061b2405f947b07ba319c21e93ef022a1f6c937873f029e01b205fc00918aa0334631845b017e440c633412380120a42072c6af0d861c0c73686211a4102fe631846917e900b601a8033186d003685b812480131b1436186c70d92002401680bf05120034072812f02b6300c5eb81631829039638286fd0d8e1c0c3648c2f17d2057409783c6801b0a24364804701ca06bc6178be9075e00342bd80331e6611d461181b3272a3092072c6c30ec2033e0108fc8817f00b4361800918de033c05f8bdd18521c1437e86c70e061b240ae81d8819f31bc35786ad04fe001c63285df0bea1b0c3638357145e31aa05fc761004206d2016c0090d5e1ab407281cf039202fc01685d918ca17d44e0827704fe125424c8c3317ba31a42da8c66805b03940e780090d860724637812300de02fc23e80bd06ae06e4003827704fe30cc5ee81bf21c20824634857b294e033c7b4802c837f1c1436286fd0d861b1c38186c903b502fe0df80be83931ab435981cb03920dfc0da41238d5e1c0c9cb86c30d9200240e78c6f01ca1c1436286ad0dfa1b1c05f8123229e076e08781d9825e04520e7c00904fa073a016c6c306ae1b1436484a90cea17ec01641cf8d8603bc07286ad0d663ff47858384801b1b0c363800c837b2fa44208bfc824702ec05883e4801301dc09181cf017602c405e87050d8a1abc36186c70e061ac4a1681d91db608cc3b28d4b1382150c30f81db04160d5c9c085a9037a34842fd800883b700140378c8883b3124c76d41cf89621092091c1231bde50ba0e1c22f1459048e3568123071a1e9a091c6c50d861b2409141b58e0a1b1437e86c30d8e1c0c364812f036906fe35982f325e106f636186691a42323a0dcc5df18c906d61a78114835f31041418c6e835b04441e941ab8c8620dc439909e818f031c15f830a8353013c7d141a7867644020d2c04f173d068e79487f3068613920d0c89b0551067627f8d78816b02d444240a9815209b20cdc8591cfa216c41a8a8306ee494a0c9ce6f0a5e39048fb8206816b08d405a4141809e1ccc54d40ed8da203b201dc1410075063e0a08f66831b0504876418b82821d320c1c14110d505ce180814c80c30e9c030416fa522111a0b6c1c91959046607288f681fb19d42ec865b00de1812062c11901fa415406285fb06ad056e4b98021069d054e17c86a114fd0526249827081072abc4e7808314a9050e09786c727ed05060a0804f113105061d7929282770444023412d854a18bc459844d0326188a093c3a715c1048e90d8023173d03c6078802a81d703ac28540ab82b602aa08acc0d0e1103c610f821d253a3ada06dca250ac2048a021c4f90086038a064d0171b3649c427940ab994e058c6a0405ba89e016c4eb81131375028628e833880b33f4406d4005800a02ac00b8f83212602ac02c82490141016600b806f0da21bb442d881f000a02ac7c18b9f2496443411680588157013c09d4059809a18ec92580ab00de494c3668a3300b2496c1f4807b019102de92585a50282494a055c04f0a36484a002c115000a02dc08a8263000a04540558b9f01e2285a05bc04f0dd20d9472280a1075a092405b4005852e049c15781150292154c09685a5002e0d64055806f000a1b347a38643250e4a9c42d88590286207c41a81ab038a0f2c10c92c6800b03c428f86d1000a25e43768e8d099e161a078c5930caa03c2093c12d02a63bb41d4812682a702ac096851f125a4d94499412d825a05260d083af009e3912096c5a5022a01bc2a9812d0da21bb4746885b10b2207c0d58341028f013c913412d8e32045405584bf0315049e28f8962822b013c37482f0815702ac374831112ea049c037811505d6228208acf4710b239f436686e9250e41fc1e5935c8157419c0558f19022a03dc02883f9080e00ac096812b009a08fc50b412d9e320fa4093806f2266208c4309366824f02ac9aa8f19080e04b4093851f133504b628f8988824f01bc7a3885b103e3c641f4806f276e0132055c12720fa15443748311096a25d40558d810c6e100c1e1841f14ce1ca2055c6e9062201bc7a38861015618ec75e88a1061a3bea093d07d26a9048e2ae8a1881f3009407c81da821f043c0934095900202542968122805b49ac0164127809e00b493583570bf61e2a087c119009e00b40878b708237046c3008139160d046e09c812c823307e44c989870c020d5a086c10d121624a40f6892e821b043413089a482070f8c4aa40ff8e2a18d485540f5809e0cc2078c553089208e2077c04f072d03b601086ec81d30e9c48840e381c613e2070c31d1df5028620680a081b70d3480440d98a2a4cba06bc1b701e9034e300867e81a30e3414740c98c66093a062d48b024d030676086a9263502be1249083014102a612481e881472bf45d983b9166d026e85283c080bb100425a908100ba0d4c269884b1e7a090a04cc2531379025692e92fa811316b4458403d809e0ebc0234037874e256a002c6e9000a00dc4a386e9007901062aa8f78800b251c0028944807b251449b803d011201044a08f3f045a0132020c2a5128a1e4ca1389430c7e180402040898046023c010841106fa24ec7a3863f0abe)) (q (ReplayFast.packedGroup 6 0x5f406f863f0ab60734017919922720054037402f80121c0c007800d00620a1c06f81cd1c860b440be86c70d9200fc11d802f1266149453b403f801e00e6006803102fa1b2411d8c8880631b1c31f86c90062156c01c803f227200b44e5403f801e003401080771f9100e601c800f0d9208ec01f4039801e00e4028800c807f003c01c87050dfa1c0c1e340318062003c01c803f00a6323464484ff18f9014e00780390d8e003436286c30d92056c028c17723e500fe00686c30d8e0b7460a403b8d861b1c1884039801a1b1c364817b025d00c638286fd0b31003e00786c30d8e31ac188802d80ee0032007c00f001a1c1437e87030b3e21142ca80df1c86232403e40159d4e2e12007c00d0d5e1ab43618c6f18d6319400780070bea177c1ab80771709003e0068c6f0836318c63586c50d861b1c364827b1866170403b8d8125864d72006c039001e12fc00684930d660caa006c00f00121bf43818695001e00e400a8053097e1b1c36186c5001a1bf402b84b700c600fc00487050e06108c1c680230062328c2d48c5d18f6323463a8c83019a0b7c24393f1005a01f462580fd1cd900c6031800f00721ac4356801500a6108c1c684b718fe1b143638fa509661c1435786b30dfa151486a83191ec6014429b8162802b015c01c800f096e018c01f80550cea002436286c70d92321c62d8c7318f2033416f81c50916062c39a842319123e94036801500d200ec0a78c490062142461681311072300202bc039001e12cc26180090dfa1c0c34a8fbd00ae020c6108c870a1231e2041c423001e00e425b86c50d8e3e94364805327a60602031cc6b18da13fc63240538d861b1c25f8310807f2f9c5f284ff17c100e60078009289900be0048c5f18820ac4628402d8f861cfc036814f01dd003e2128423001e014c0178be5007200b464040398012316c61e86c50d8e1c0c1ee8fff08b61f7451f82d717f6013409e402d805e2f940048c5b00a630f4019901f0e6a1f4c63c802d001e0f6c81090a70bb2031c645402fa87600e463f806301ba014c007802d015600fc04180c318722fbc01780be81871c0c00482d70d8a1b1c7d28c7f01561b0c3648033017e2fdc15f93d3009a05fc60840bf80121b1436190210bb22de413a851922b207e2041c053001e00b4055800918ae30c401990270a06176460d831304e900e603180dd00a6003c01680ab00121b1436186c7089e12d42558469046600fc0d8803918ae30c40199027221217ec0064039807e00e461c8bef090e00bc0c7902105c20b7c2ec84ff188630d47f08c3e807300cc80f87350e6e1f243a1803917ee408424383db0bb2176c21788c517fd018e06e80530012018c227845b08d230ec62c80c317f1018ea1d86c50d8e3e9406e805300121b0c38186c905ae4f4c02680e50fba018c6188bf31816061c04181c302fd018e303835b00a60134381800905ae00b435686c30d8e1b2408b8bef00c602fc8ac861d1cd9045e0078053009a00b400486c30d8e1b240c38083052604f460c8c05107205840bf836f022e309c28a830703f904f630386c50d5a1b0c36386c91dfa0afc0bf8a810c3a3022072c70300120b5c36186c70d9230ec62c8bf918260afc0bf40dd80a603745f18fff08b60392055c6af0d5a0bfc2f780aa81bb50ec06e805301cb2f640048bdb17aa0afc38182d70d8a1b1c7d286c30d924f4c026817f17ad03765f083db090e04f40298bd900122f6c016800f089e11a45ea80390e8a1d0479587c9214e4fbc2178beb0bb2181c17f866c818f0bfc21340ab8d861b1400486af0e060bdc13782d10c4201bc54080e518c2310c1588c52805b014c016400f8d5e1ab435986c30e061ac40078491092a124c25890d50c3e322400285a91919003e6448be9001e014c055800918be31042118c7d019a00cc03487350e6e1f4c788874327de4acc6428c4d0fba031c17e8c410012317c09f80e701ba30bc5fe83991f4e067c612413f84ae401c6468501184502ae02985d9001e108c620800918be1c0c09f828d1cda33d417e82d118a2009463f82331e460ac4a5b844f039602ac0de413d97c22f9424984ff17cd04560bc8346801f003c0298c8d18ee07145f48c410066002462f82df019a045463e40c7818e314208ac48b031d031e3038efc81870ca401c40bf97aa3bf45f8403f801203340618bf2805b0024146400f9fea002462f8be900a63104066800f005a30bc034873d0f4a0a340048c5f18ee0f3c16f86b3236a031c6288bfd05ee03740a4839e805b00b45ef803f17b1003e029800917d2317c6208c7718fa0334019800f11a6163c8b08069089e11a439b8bfd0e8600e2007cbe90066002462f82df0e0a1b1437e86c70e0630bc0db80bf090e32147ff83dd08b62ff451f800f078d02fe5f4800918be03340c7405388461abc02986c90d8a02fc08a8703027a0cda05fc0bf04f21b0c35686af0bea05a41ab866902db311ca3e4169817e108c13c86ad0d5e014c2fa8115001205a4037866918fa32145f48c5f189a323ca208487019a476a0b4c6af0e060f4430f4163a14646340c0415d8bbe0d5a092cc110bbe301a091c6c70d9204ba08ac6c50d8e0f7422d8414817f05a400486c50e061b245ee8c6300a6048c10d8c6f2792319405f85d90bb62de4638849505fe4f643368021022a) (ReplayFast.packedGroup 6 0x4e640a5831f013a2cec5ad895f0a3a1584667409d87724d0a039c3952456468c807400f801a4bdc8a292bf009e027c3ec800f093a1bd435c807306e22522039c09d0a3a028416581e703c60ecc81e9372801f27641d58ae6801b003400785fb25ee2772007c00d0cea101c00792f715d2013c1d3824c801f4bdc580400d813e106c203800f001900ee002808109e5003e2fd8156801b19d41ac8009048a45841e480a50cea109c1ac849d001e013c0068acb0772029c01d8073060619aa053c0b50772003204fc407013e029c055800f009e4802055c5fb0156013c1d589c88157013c55140a7897e013c92d409f897e027c052c33f173d027e91e85fb122d026e2948578805b151401640918a9200b2047c43b005902260cb802c810b110c0164083833200b2040c54f005901f62a6802c80771b5401d4059869a016203dc08101f10126111804880bb0e9c08e4053892205ba026c515078901261358224805f169427186ab0fee0c940d54023805e012401183668093176c083402f833a0d9c2808e58804711cc28085dd1cad00860278000803701dc8ab4001a436013c0008b9f015e424a002c4d30059000613680050036000435d84d509a60cb4011802101da216c40f8005009a08b4886924b000a013400d800109a6135c26a86bf04da02940784001800a0134116802f04da091c0278023004203b442d881f212e2a0c0248000805f013c05b401b8046013c01080ed10b6207c00d822d000a47f418d8f8c80370134002c02301da216c010801b00a604243e0822d00ba0cfc136807d00f6154403b80091d6a053c31d844f055e1ba4047802f000a1c6c1c181c1026647c4190846326d501ee136802300ba03b442d80210036014c08487c1045a034419f83350242066a029c02300ba014c136833520a2023c82b838d2245014e02e802304da014c03d822d00fb0c748ac407b80360cfc05b405380f6017400d802301da216c010844f071a01dc002805307d2118c9b7846f288a020c118857b1982389c70c915280a70174011838d00ee01ec00d833f0382020c2a8846b08ca15bc0298e25198638a470b807d1ce5020e374871b04da18ec017407d80360cfc011802104da18ec9298a33249501ee02e814f00460084136844f055e0e3403b81e480d7044c8fd405d8036008c02e8009074e03b442d87f528d6050202ec00900ba006e01180ed009e006c925826d004218ec035802d066a494c0cd8a330dca09cc0a3808509760ecc552920e80d7154401180ed10b6013c00d924b04da0084430872d0c7601ec9138135243d006e136808f0046006c136831d0c760a948eb8abf21f60b0c04883930ece01aa00dc04f0046489c07688610e5a216c40f802104da0a9419a91d7157e0e8c0478355013e041400d80010ac616842e2822d1f5e0c0c92782ad24a501be2a1802c80db23d401640638222446c28c92b880c30e6c3d6405d874e094a02bc52302260fea000c0010701015600090768097000441d404980022b7a021c0010d1d00be00087088013013c00487b90d6e1be400483950aae100400bc0430845005636f8e88801341f4200800905c600bc84083510c7633bc32a84d7002a0d2a004c049001218b400b80090c76083a004d07d0ade012400485a900aa03bc07582051b5500560948557202a005432a804a801300042ab87090092008c83e802d0e363ea42148017002a02247c98009140243dc57d4055809e0d44171817513410126200855700ae01740248077071a3c64171811f09e20d4402a8f93250a1adc35d86bf04d6212c20f8f89157212ac0a9822a8093013c20085570092006c0714049809e0b8c2ab840100ae01740958049057a4a4423c405d80ba12e4255809b04d90176200855700ae0af4238843504da024404d4057809e18ec8494055880201d41c5405381b60ebc55e4051821249a2020c551005900fe71081071c6900ee324868280730364988403180020102017c05d05c500b6027802d075e4922016c061138500562dd802505560cec0d380a72539003e0278aa0801b013c568400986b2008c0d24001801a00044e080090e061bf434a8077001e1b0c36388a1142a05b41408c7118aa19e4637400f8002002437e87030d2a003c000800d0d8a1abc35686c30d8e322403b91ad18d6305414085f1021d003e00080090dfa1c0c34a8c210012316c0008c8b001a1b143618c890cf231e44e085db06ae01dc08d898a8003003400782870002005436186c70d9200b44b94001802a003c00680010502312464486af0d5a1b0c63c85f502b9000636386c9005a04bc3818009005e0b5c01686c30d8e0004904402f8d86005401687610d8a1b1c01780310072048c60285c10a322dfa01cc00d001e1c1437e86c70e061b241e38115235a30bc0ac8c22805f003400787050dfa1b0c36387030d92106c01783c7022a2812018c00d001e1b1c3648c0f022a46b46158159183d00be006800f0502005400487050d8a1abc35686fd0d861b1c38186c908361a742fa80c506ae167c08a8124800300246028c0b057e000200ac00f001a00c40be80cf001a003c018817d002a1b1c4ba8c88802b003c01c8015001e0034018817d0c7e033c7a388610e5a00bc007800d006205f401d402f8d8a1b0c3638e63093a12fc45080d31b010056007800d0062))) (q (q (ReplayFast.packedGroup 6 0x3bc02780b9015a02ec1228427201e113c22d84690646004c157812f00ee428c0e88195007e031c35c800f018a03bc18f8515022101de06386b701b21c04037801b08a233dc1ad83b700d21cdc39d87430f02022c6838cfb1b763422039c03f09be006c02780770312226c9e99112807f0314005810301de03f402780a31c6200fc1c488cb015e158403940a3818e1ae4062800b0022006c08180ef01fa013c01f83890146232c0578e35016b124c19540af828201cc09b8ec51f45028e2bf85611b5a2e24039cb8f0bf606a201fc0c70d6e0364380800f018a002c00880fd001213cc278824521e63f94039803e812f156c2b2807d005b03542cc400b801e127400d810301fa013c0628edb005a028c0059423012e02bc59a85fb167502be02780c500160cc204bc3450c79002e07e800f093a00b40518097003603bc0058db106023f1c02480070bba02bc6d74049809233d204bc00f093a3b6c9f680fd01de031404b8173005a006c7088da31d22384c6a98e1502b219dc4c040a3805a03f4062800f093a3b6c00d80ef04a202d40518173012e384c33b8e14816b4f7c1bd8da2814703f4077800f04a200b405180b5046e0c7a051c49d1db6031400d80ef01fa028c33b863c814712744c9897d0cee002a016c00f018a006c077802d0452043c05180671c5e160c6d5410f8766031c35c839d001e03bc73680d90dfe127408180fd009e2a4c212807500e201fc33482fb025a0cdc2f6402d8766031c35c86b701b21c0400780ef01fa0454037802d073a01c67368d7500fd00b6007849d1db6036438080c70d6e043c2128115005a4a7c03783dd00ea01c41d986b901fa031400d80ef0146002c128839d010619f41bd89071a6e0a9c1598322822b03f406280ef012e045470e8e311c66176c33b8250822b003c24e8edb27da03f407780c5012e031c35c801b0222160c6d285031a7104461d980a3073a39b403f410f893a107204bc09720e9041e7e9900c820b09ec13f829a808b458412290f31a9601ba00dc0c5001e031c35c8045020a03bc1cf839d038e39b400d9244820b3f4c0c94045801e03140228fd31495011608280c70d72003c08180ef01fa0e741cf8e6d2146071c022828b07fa0462022c04504b10416062820301de396c00780fd1d36031c35c900f01be4034720839e8207031c35a941d04d902a62ee80a480cb176c0334029a2c24c2c032401d8052007410b40218152008207fc0ff0041006600c802081fb21bc01040b38166008207ccfcb004103d645e802081e741bc01040f19faa0082077cea5004103b699b802081d74ce401040e5a0260082071cfc100410376763802081b71bd401040d99d3e008206bced30041035638b802081a71bcc01040d18dc60082067c6e10041033638a8020818f1be401040c1872a0082050c14107722a32013c0470272016a008c0210df63b6c1028021004e0044714842500e21bec76d80a1009e031c01d80830255009e01080111c521bec76d80a100da031a008c0211b4e009c21286fb1db6028402780c1008e05342bb8e0f0362074c0eb8d871aae03cc0c887730ede00443bd800704fe380c1d780d6804f008497b8021084a01c437d8edb014238ac06083011c1e10c401386570ac238a424d8e1b1c5a176c1bd8d6b2485009e013808311f5031e010804f01823b6c02386fb040a04bc6d38d2f0206195c2b091ec8143030405380a0818300840608da7029e389c0ac815f1aae34bc97b93e0818b1bec01040c180421bec7b540bd817602c405e84930181026e72681cd0135030e26093ce817f035405f406383d606b40318a968183352c00640bf809e081412e812f1a3902de5538add013a2a5205acd5f1c6e140471940af9c6615fc71b40ab92fa15844cb40a78aca15744c240a595fa158458540878a3a14641c44037809e424c01087011da61adc74f80a50042154c1ca838f009e13bc04085570e023b4c35c86b50dc2029c20d936f01f601cc01b831d117a443c24a81451f3500de1148205048a45841e4814b084e05540238087073a00dc2188e6d1bf6157c92940a7884a40641438458814b13c476a80a7014a108c80c8458814f00843808e9e814b0a1c21140a1845238a2006c0050019025e05c8ee8812b1ea49344093a5d60252046c51907ce3b2a042c4cb0dae1c9a033c5651701017e6d68daf0cf2365200fc2a5073a0cec19e9175116612641d0808500ce022400f80930665007e04b801f00bd019e152839d067a45d44598499074218bc03393f30b22023c6b84085854a0e7419e83a1116602b404693f3010a23f204fc32f28ee4fcc1d140958b320c2404d407388120004436800100423ec401080011f821c0427984090dc21bd400483f9001e02542d98072812b21dc0a140738dc24cdc122932722c206149218d6b01ee23ea007d2f700410036040806e8003013c000809f07d2003c0068073059e028404a809d009e1f641b84095809e028454185a3014a1c5404a87d9290d025619380950102012c7cc40a58ac226f43ec8205008e147412581eb102636f2050c0f5009e0c5a039c00d001e027c039409d8a3a15841dc80c080e702a424e804f0fb22eac0398aa115a2483c1dc80a080e749b45628139064e0ebc39583b913dd003604f800f001a106c0048359048a45841e4804f00e6) (ReplayFast.packedGroup 6 0x7c01185230032053c102812f1a45008e00380a11575007e003814f003e003c083800d009e483c09791f90a46006469140058cf219dc002401f801a013c003920f029e04bc1028d1f003307cc0114003800e09b4317804f001e053c152801900de0c54032826705aa1af419e8003261a00a400f93df02a9006613682a50c5e003c87d8025003235c47e9801e804b09b48c4805f009e003c01290fb054a18bc007801f1fa60c046b881df1f8d0096003814f22ea4f7c083812f02a9008e0f589bc803b013c00781391515005e1f6802e801b003400781ee801b48dc00383a7028200343f99104801b001c36c83a702820c9c3d887fd0012021409c8ed7002a132c9ee850d077e0ef410a850f0ed2159c2f0816502ce032c0c14009800e0e9c28c8140800f005c071801b001203b435c80d10aa6005c01f8309005a416c00680070ebe3c0402780c9074900360048553007e416c07686b9002e0c2401680251c0e37bc44a4007821600fc00480250076420400d841b01da1ae406880dd0166154c016800d009e2354064823d000e0a340228240801b00fc00480250076420400d841b1ec613042a980b31b36005c184802d009e03240958091012643fc8494009801200dc01d84f309e20fe46cd800d00e6013c93888fa801b0024037801701ae03440248301001a01fc276938a801b005c06b80d1060205cc004804f00ee3f1c0068dfb1505003600b80d701a20c047e38173006e00ec2798d9b001201cc027927100da01dc045802300cd00262128037002e00340048055001a00dc00b80d701a2002400e80b900961ae45878b690086011200ec01701ae1ae4068907a8013005c06b86b901a20024122907a801b00ec01b84f30012003407b801d048a4fca00ec0370076366c27883f909e603dc015801701ae003407d86b527e602e400e8051013e006c9384051802e00dc0258ec92072010c146401d85563f6a006c03b002e0204028806d001a020c0448009084610241fc80d711f2109402988a501a202f400e853721c100762638fd30039014602880bd0849014600b832b0d72035a01dc0170075012601b80170836012201fc037002e00fc024c4f100771adc06b402587ee005e024806f00be013ca1f8017009201dc02f8409009e006c3808025025613cc5a59092804b005c024807500de017c01d840900121c0437f802509ee01ec1ba82d68093109401dc01707f21024007804f00121c0406a8071019a09148b083c911f63294873822709e603dc57240178e02006c0278016800b07cc3e290488003001400086490c7e003c0278aef01ea05aa000c04f000a000432886490c7e492c55380f5148a0ec40dd40058ca2013c02e924a80030e9c00085e30bba01242d1832706b21b54002870b06ba00ec42887ff0a2500161d380010bba012402887b310e21b5419385a3000a05042d183270daa132c0fd80850345001677183630a0a1594782800501020fa42784051874e00042ee80490b460c9c1ac86d500762142000c3a7075a01242d1832706b2194432486d50c7e000402883b3011e039401d92cd103a02540a080db0d6e016204ac815163245d452e4059806e13c41f48f048077133c26581410076022c02c8e5709fa35ba02cc50709f635da028c3590daa0d843d987b710a220b42f48507099e132c27d81411aee022c01d4001875a01242d183270ca21b5431f809506c21ecc398885110f2132400084cb028100061ac85d9006e0144278822d1e82000401f80f114c6016459c409580920eb42d183270ca2192436a863f011e033404a8141006e03cc02a8a68812b132c42887b3002a03d400d8928811f0ecc5a9917514d501462d1803700a2171c1f484f109f2132408492cd0129014640e88271ce21ebc028803a80930eb40244059a31245d446a82a5268a1af4a3b40498ca2192431f83a700922d1407a8a64809300845a98d5b14d5011600790ca807f006c10280b30092011420d80df111600fc74a806c800f0164003408b82e2001a03fd1dd000d01de140800680e705ec003407181a6001a037c289000d0196141800680bf0a1c003404982f2001a022c007001205e421280e7008a1ae4003817911163c2c1cf404581b603b4984403f840a026c07c4029800e030406780d701aa081200dc0c1000d004e36b84cb0ac24592008c5a3019a255c0a084cb0db621441f68a490c66254a005c9cb00b60ee4129809902760502003c0fd01de002c00880c501b2031c38086b7002638c400d8e2f000e02c42558495008a38cc0328e1c800f004c00d8e2f1c6201cc00780c501de03f40148fc727be01247198d59000e17740528139015500a6009801b1c5e38c403980c70d72003c06280ef01fa07541ce8e6d1e0223cc00380a91c65006e06386b9018a002c05a80108027031c35c80c50016004405a80c5001e036438080c70d6e1ae403980fd01de00fc02f81d50026137c37f800b0036108c03a802880bf137c04340298022013c8b680ab014e01bc022904300e2023c33480bf00fe09ec13f8105056e043402f401380e6031c35b80d90e02003c062800b0022006c07780fd0836004c9cc814b061e45bc06280a70052410c0374029818a02ac053806f0922116c3ee807121e23eac01440138016004420d8073007e137c06386b701b21c0407e80c5001e)) (q (ReplayFast.packedGroup 4 0x5e00783a715e5004e001800b00020e9c0078a590bd60134573400d801e049a005c0070036003c0238003001a483c0058abb00c62742005c0070016006c023920f001e02745468441075218fc07a8a428017002c907800d85d6000a005c007000a2a8400d80470282002c1f68a990006039431f84411555002e00d80471556001c0a08523003a004a002c0210007006c001804f008e03a401e8003809e001c002806b0005001600380050006053c007800a800b001428c800723f100160a7800501860064785814f003200341ac8e5f0272358a002c14f003200341ac80290006483c00f8107087202dc00b8e49000a392a00cc007001a000c0a78019241e007c00b809d1395007e0038086802f001c0a08017155500660068359000603ac003814f139647e40138405012e14649cd40179e860544848400d800e000c0a7800f00b5000e003800d04da003c02780032496006400b92530dae007c54a8a8d262e41fa00fc007009e00348fc8019009e003c006826d0006492c00b92530dae04e488287f31cfa1ec4387835f0c7e04048ad4017a496008c00b8a9715561464265813909ca1fec1e6876c802f035401880230dae007c0128a8b1532146404684cb00fa34fc00b8aa0804b0ee40f3401f80f20ee45534019800e0034027920f001e) (q (ReplayFast.packedGroup 3 0x50400090930c6a003c58b8b3700722d42007c00901c50036000800b01d6457a004c0cd0005000600780090b46002c00680030036004c28c84cb0a2a0044000801512ad0046001801b12c626142f5930e801f0024006800b001e001c00186dd064e006c1d38963002200562f581f080030004415933c801f0034005800f0027001c8fe4009800e0034002801b001600245d491fb001f044c36e8327099604e49ee87690f661ffc0b381651dae0054286850f0196105c0c6873900d200cc01a806124d100260048ba8801b003c0029169000e002c8fd8003019a003c006944302d5003600583ad0016003400b83ed0025) (ReplayFast.packedGroup 1 0x13c002800b074e000400380090282002c00183af212648dc07080ff0096006c4f6849d0082015c48840018006001c0048fe3001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29077 : (runProg 6 (evenMask 217) (s29077,get4 s29077 0) p29077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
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
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h64 h69 h78 h84 h93 h96 h99 h100 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u107 := (R u43 Z2189 43)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29077 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z5011 u78 78) u127 127),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u100 Z1749 100),Z6102,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2677,(R (R Z7683 u108 108) u116 116),Z2677,Z2677⟩⟩,⟨⟨Z247,Z3990,Z247,Z247⟩,⟨(R u84 Z1004 84),Z5301,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1984 7),(R Z6658 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u65 Z428 65),Z4722,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),Z5494,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2196 43),(R Z6972 u28 28),(R u43 Z2196 43),(R u43 Z2196 43)⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z594 u108 108),Z4886,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1391,(R Z5778 u127 127),Z1391,Z1391⟩,⟨Z2463,(R Z7303 u108 108),Z2463,Z2463⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R Z5039 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u100 (R Z1867 u99 99) 100) u116 116),(R Z6218 u108 108),(R (R u100 (R Z1867 u99 99) 100) u116 116),(R (R u100 (R Z1867 u99 99) 100) u116 116)⟩,⟨(R Z2767 u125 125),(R (R (R Z7752 u28 28) u99 99) u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4094 u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u93 Z1054 93),(R Z5346 u96 96),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2044,Z6755,Z2044,Z2044⟩,(R u57 Z2940 57)⟩,⟨⟨Z476,(R Z4748 u78 78),Z476,Z476⟩,⟨(R u84 Z1227 84),(R Z5610 u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2254,Z7077,Z2254,Z2254⟩,Z3319⟩,⟨⟨(R u30 Z655 30),(R Z4921 u78 78),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5831 u127 127),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2507,Z7443,Z2507,Z2507⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z897,(R (R Z5056 u78 78) u127 127),Z897,Z897⟩,⟨Z1911,(R Z6394 u116 116),Z1911,Z1911⟩,⟨Z2826,(R Z7781 u99 99),Z2826,Z2826⟩⟩,⟨⟨Z334,(R Z4318 u96 96),Z334,Z334⟩,⟨(R u30 Z1090 30),Z5393,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u100 Z2074 100),(R (R Z6844 u28 28) u108 108),(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z525,Z4794,Z525,Z525⟩,⟨(R u30 Z1293 30),(R Z5638 u96 96),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2339,(R Z7200 u116 116),Z2339,Z2339⟩,Z3372⟩,⟨⟨(R u7 Z722 7),(R Z4942 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1574 u29 29),Z5860,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2576,(R Z7481 u116 116),Z2576,Z2576⟩,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z938 u20 20),(R Z5239 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1955,Z6530,Z1955,Z1955⟩,⟨Z2857,(R (R Z7844 u108 108) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z366 71),Z4562,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R Z5432 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,Z6890,Z2151,Z2151⟩,(R u121 Z3046 121)⟩,⟨⟨Z561,(R Z4836 u96 96),Z561,Z561⟩,⟨(R Z1363 u28 28),Z5738,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u43 Z2407 43),(R Z7258 u99 99),(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3422⟩,⟨⟨Z761,(R Z4963 u78 78),Z761,Z761⟩,⟨(R u65 Z1695 65),(R Z6002 u99 99),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2629,(R Z7592 u28 28),Z2629,Z2629⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3737,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z809 u96 96),(R Z5017 u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u100 Z1753 100),Z6122,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2735,(R (R Z7728 u108 108) u116 116),Z2735,Z2735⟩⟩,⟨⟨Z270,Z4026,Z270,Z270⟩,⟨(R u84 Z1013 84),(R Z5312 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1992 7),(R (R Z6694 u108 108) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2912⟩,⟨⟨Z440,(R Z4731 u127 127),Z440,Z440⟩,⟨Z1202,Z5501,Z1202,Z1202⟩,⟨(R u43 Z2207 43),(R Z6998 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R Z598 u108 108),Z4890,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1423,(R Z5782 u127 127),Z1423,Z1423⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7359 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R Z5043 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R Z6310 u28 28),Z1871,Z1871⟩,⟨(R u126 Z2800 126),(R Z7760 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4114 u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u93 Z1064 93),(R Z5350 u96 96),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z2055 u36 36),(R Z6769 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z2947 57)⟩,⟨⟨Z486,(R Z4771 u96 96),Z486,Z486⟩,⟨(R u57 Z1250 57),(R Z5614 u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2295,(R Z7097 u28 28),Z2295,Z2295⟩,Z3326⟩,⟨⟨Z663,(R Z4927 u78 78),Z663,Z663⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5838,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u57 Z2524 57),(R (R Z7449 u28 28) u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z903 84),Z5200,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1921 u69 69),(R Z6434 u108 108),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2830,(R (R Z7792 u108 108) u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z338 7),(R Z4366 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1108,(R Z5402 u127 127),Z1108,Z1108⟩,⟨Z2083,(R Z6859 u108 108),Z2083,Z2083⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R Z543 u107 107),(R Z4800 u96 96),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1317,(R (R Z5642 u96 96) u127 127),Z1317,Z1317⟩,⟨(R Z2346 u125 125),(R Z7220 u99 99),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3378⟩,⟨⟨(R u71 Z736 71),(R Z4947 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5866,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7486 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3868,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z944 84),(R Z5243 u96 96),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1963,(R Z6550 u28 28),Z1963,Z1963⟩,⟨(R Z2872 u127 127),(R Z7852 u116 116),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4586 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),(R Z5437 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6894 u99 99),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3071⟩,⟨⟨(R Z571 u28 28),Z4861,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1369,Z5745,Z1369,Z1369⟩,⟨Z2425,(R Z7268 u108 108),Z2425,Z2425⟩,Z3433⟩,⟨⟨Z770,(R (R Z4981 u78 78) u96 96),Z770,Z770⟩,⟨Z1712,(R Z6022 u116 116),Z1712,Z1712⟩,⟨Z2637,(R Z7596 u28 28),Z2637,Z2637⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R Z5029 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,(R Z6142 u99 99),Z1757,Z1757⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7737 u28 28) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z289,Z4042,Z289,Z289⟩,⟨(R (R u84 Z1021 84) u116 116),Z5322,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2007 71),Z6713,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2924⟩,⟨⟨Z453,(R (R Z4738 u78 78) u96 96),Z453,Z453⟩,⟨(R Z1207 u20 20),(R Z5508 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u43 Z2214 43),Z7038,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z625 u29 29),Z4894,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u84 Z1434 84),(R Z5788 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2495,(R Z7413 u28 28),Z2495,Z2495⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z884,(R Z5047 u78 78),Z884,Z884⟩,⟨Z1897,Z6358,Z1897,Z1897⟩,⟨(R u126 Z2809 126),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4226,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1077,Z5375,Z1077,Z1077⟩,⟨(R u100 Z2061 100),(R Z6802 u108 108),(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u121 Z2952 121)⟩,⟨⟨Z490,Z4782,Z490,Z490⟩,⟨(R u121 Z1270 121),(R Z5628 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7133 u28 28) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3339⟩,⟨⟨Z705,(R Z4932 u78 78),Z705,Z705⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5845,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2542 121),Z7456,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z907,Z5204,Z907,Z907⟩,⟨Z1925,(R Z6486 u116 116),Z1925,Z1925⟩,⟨Z2836,Z7809,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z342 7),(R Z4449 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1124 u94 94),(R Z5407 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R (R Z6879 u108 108) u116 116),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,(R u57 (R u43 Z3021 43) 57)⟩,⟨⟨Z547,Z4811,Z547,Z547⟩,⟨(R Z1337 u94 94),(R (R Z5646 u96 96) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u126 Z2382 126),Z7247,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3385⟩,⟨⟨(R u71 Z745 71),(R (R Z4951 u78 78) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u30 Z1620 30),(R Z5871 u127 127),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2608 u116 116),(R Z7561 u108 108),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3641⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3882,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z950 84),Z5270,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1971,(R Z6566 u28 28),Z1971,Z1971⟩,(R Z2876 u127 127)⟩,⟨⟨(R u1 Z392 1),Z4662,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R Z5441 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2183 u108 108),Z6898,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z575,Z4865,Z575,Z575⟩,⟨Z1376,Z5769,Z1376,Z1376⟩,⟨(R Z2449 u107 107),(R Z7277 u99 99),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3443⟩,⟨⟨Z776,(R (R Z4986 u78 78) u96 96),Z776,Z776⟩,⟨Z1732,Z6054,Z1732,Z1732⟩,⟨(R Z2661 u116 116),(R (R Z7614 u99 99) u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z828 1),(R (R Z5035 u78 78) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1788 u36 36),Z6178,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2758,(R (R Z7748 u28 28) u99 99),Z2758,Z2758⟩⟩,⟨⟨(R Z296 u69 69),(R Z4059 u78 78),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1046,(R Z5341 u96 96),Z1046,Z1046⟩,⟨(R u71 Z2019 71),(R Z6744 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2928⟩,⟨⟨Z461,(R Z4744 u78 78),Z461,Z461⟩,⟨(R u84 Z1215 84),(R Z5604 u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u43 Z2246 43),(R Z7058 u28 28),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u93 Z644 93),Z4898,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1487 93),Z5821,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2503 u108 108),Z7439,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3806,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z891 84),(R Z5052 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1903,(R Z6374 u99 99),Z1903,Z1903⟩,⟨(R u126 Z2816 126),(R (R Z7768 u28 28) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4263 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1082,Z5380,Z1082,Z1082⟩,⟨(R u100 Z2069 100),Z6834,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u43 Z503 43),Z4789,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R u121 Z1277 121),(R Z5634 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2330,(R Z7192 u28 28),Z2330,Z2330⟩,Z3353⟩,⟨⟨(R u7 Z714 7),(R (R Z4936 u78 78) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1560,(R Z5852 u127 127),Z1560,Z1560⟩,⟨(R u121 Z2550 121),(R Z7464 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z915,(R Z5209 u96 96),Z915,Z915⟩,⟨(R (R Z1949 u46 46) u54 54),Z6510,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2850,(R (R Z7829 u99 99) u108 108),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z362 71),(R Z4461 u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1129,(R Z5414 u127 127),Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z6886,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3031 57)⟩,⟨⟨Z553,(R Z4832 u96 96),Z553,Z553⟩,⟨Z1341,(R Z5650 u96 96),Z1341,Z1341⟩,⟨(R Z2396 u78 78),(R (R Z7253 u28 28) u108 108),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3412⟩,⟨⟨(R u71 Z751 71),(R Z4959 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),Z5974,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R Z7588 u28 28),Z2613,Z2613⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3886,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z998 84),Z5290,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1975,(R (R Z6638 u99 99) u108 108),Z1975,Z1975⟩,Z2885⟩,⟨⟨(R u65 Z421 65),Z4686,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1169 71),Z5486,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2188 u108 108),(R Z6928 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨Z584,(R Z4882 u127 127),Z584,Z584⟩,⟨Z1386,Z5774,Z1386,Z1386⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7289 u108 108),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3449⟩,⟨⟨Z782,(R (R (R Z4990 u78 78) u96 96) u127 127),Z782,Z782⟩,⟨(R u100 Z1740 100),Z6078,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2665 u99 99),(R Z7629 u108 108),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z806 u78 78),(R Z5014 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u100 Z1750 100),Z6110,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7692 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z267,(R Z3998 u96 96),Z267,Z267⟩,⟨(R u84 Z1007 84),Z5304,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1986 7),Z6662,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u65 Z430 65),(R Z4726 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,Z5496,Z1182,Z1182⟩,⟨(R u43 Z2198 43),(R Z6990 u116 116),(R u43 Z2198 43),(R u43 Z2198 43)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z595 u108 108),Z4887,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1392,Z5779,Z1392,Z1392⟩,⟨Z2472,(R Z7322 u28 28),Z2472,Z2472⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3780,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z5040 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R u100 (R Z1868 u99 99) 100) u108 108) u116 116),(R Z6226 u116 116),(R (R (R u100 (R Z1868 u99 99) 100) u108 108) u116 116),(R (R (R u100 (R Z1868 u99 99) 100) u108 108) u116 116)⟩,⟨(R Z2769 u125 125),(R (R Z7753 u28 28) u99 99),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4099 u78 78),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1056,(R Z5347 u96 96),Z1056,Z1056⟩,⟨Z2050,(R Z6760 u108 108),Z2050,Z2050⟩,(R u57 Z2941 57)⟩,⟨⟨Z480,(R Z4749 u78 78),Z480,Z480⟩,⟨(R Z1232 u96 96),(R Z5611 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2255,(R Z7078 u108 108),Z2255,Z2255⟩,Z3321⟩,⟨⟨Z657,(R Z4922 u78 78),Z657,Z657⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5835,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u57 Z2509 57),(R Z7444 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z899,Z5193,Z899,Z899⟩,⟨Z1914,Z6398,Z1914,Z1914⟩,⟨Z2827,(R Z7787 u108 108),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z335 7),Z4338,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u30 Z1093 30),(R Z5396 u127 127),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u100 Z2075 100),(R Z6845 u28 28),(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z531,Z4796,Z531,Z531⟩,⟨(R u30 Z1305 30),(R Z5639 u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2342 u125 125),(R Z7211 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3373⟩,⟨⟨(R u7 Z723 7),(R Z4944 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1577 u29 29),(R Z5861 u127 127),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7482,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3613⟩⟩,⟨⟨⟨Z141,Z3863,Z141,Z141⟩,⟨(R Z940 u20 20),(R Z5240 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1957,(R Z6538 u28 28),Z1957,Z1957⟩,⟨Z2858,(R Z7846 u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z367 71),Z4575,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1141 7),(R Z5433 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6891 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 Z3048 121)⟩,⟨⟨Z564,(R (R Z4837 u96 96) u127 127),Z564,Z564⟩,⟨(R Z1364 u28 28),Z5740,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u43 Z2408 43),(R Z7261 u108 108),(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3425⟩,⟨⟨Z764,(R Z4964 u78 78),Z764,Z764⟩,⟨(R u65 Z1703 65),Z6006,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R (R Z7593 u28 28) u108 108),Z2632,Z2632⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3738,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z5018 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u100 Z1754 100),Z6126,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7729 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z271,Z4030,Z271,Z271⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5314 u96 96),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1995 7),(R Z6698 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2913⟩,⟨⟨Z441,(R Z4734 u78 78),Z441,Z441⟩,⟨(R Z1203 u20 20),(R Z5502 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u43 Z2210 43),(R (R Z6999 u28 28) u116 116),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3231⟩,⟨⟨Z599,Z4891,Z599,Z599⟩,⟨Z1424,Z5783,Z1424,Z1424⟩,⟨Z2482,(R (R Z7393 u108 108) u116 116),Z2482,Z2482⟩,Z3500⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3787,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z859,(R Z5044 u78 78),Z859,Z859⟩,⟨Z1879,Z6318,Z1879,Z1879⟩,⟨(R u126 Z2803 126),(R (R Z7761 u28 28) u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4190,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u93 Z1067 93),(R (R Z5351 u96 96) u127 127),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u100 Z2057 100),(R Z6783 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R Z487 u78 78),Z4774,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u57 Z1251 57),(R Z5615 u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2310,(R Z7114 u108 108),Z2310,Z2310⟩,Z3333⟩,⟨⟨(R u30 Z664 30),(R Z4929 u78 78),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5840,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u121 Z2535 121),(R Z7450 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z904 84),Z5201,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1922 u69 69),Z6438,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2831,(R Z7793 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z339 7),(R Z4430 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1114,Z5403,Z1114,Z1114⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6866 u99 99),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3018⟩,⟨⟨(R Z544 u107 107),Z4803,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1322,(R Z5643 u96 96),Z1322,Z1322⟩,⟨(R Z2347 u125 125),(R Z7223 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3380⟩,⟨⟨(R u71 Z739 71),(R Z4948 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u30 Z1608 30),(R Z5867 u127 127),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2596,(R Z7491 u28 28),Z2596,Z2596⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3875,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z945 84),(R Z5244 u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1965,(R (R Z6554 u28 28) u108 108),Z1965,Z1965⟩,(R Z2873 u127 127)⟩,⟨⟨Z386,Z4622,Z386,Z386⟩,⟨(R u7 Z1148 7),(R Z5438 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6895,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R Z572 u28 28),Z4862,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1372,Z5750,Z1372,Z1372⟩,⟨Z2429,(R (R Z7274 u99 99) u108 108),Z2429,Z2429⟩,Z3437⟩,⟨⟨Z771,(R (R Z4983 u78 78) u96 96),Z771,Z771⟩,⟨Z1720,Z6026,Z1720,Z1720⟩,⟨Z2652,(R Z7598 u99 99),Z2652,Z2652⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R Z5031 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,Z6146,Z1758,Z1758⟩,⟨(R Z2745 u61 61),(R (R Z7739 u28 28) u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z292,(R Z4046 u127 127),Z292,Z292⟩,⟨(R (R u84 Z1022 84) u116 116),Z5323,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2012 71),Z6731,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z2925 u116 116)⟩,⟨⟨Z456,(R Z4740 u78 78),Z456,Z456⟩,⟨(R Z1208 u20 20),(R Z5598 u96 96),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u43 Z2215 43),(R Z7043 u28 28),(R u43 Z2215 43),(R u43 Z2215 43)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u93 Z637 93),Z4895,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u84 Z1435 84),Z5817,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2500,(R Z7419 u108 108),Z2500,Z2500⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3800,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z885 u20 20),(R Z5048 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1899,(R Z6362 u28 28),Z1899,Z1899⟩,⟨(R u126 Z2812 126),(R (R Z7765 u28 28) u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4246,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u30 Z1078 30),Z5376,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u100 Z2062 100),(R Z6804 u116 116),(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u121 Z2953 121)⟩,⟨⟨(R Z491 u78 78),(R Z4783 u127 127),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u121 Z1271 121),(R Z5630 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7164,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3341⟩,⟨⟨(R u7 Z707 7),(R Z4933 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,(R Z5846 u127 127),Z1553,Z1553⟩,⟨(R u121 Z2544 121),(R Z7457 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3837,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z908,Z5205,Z908,Z908⟩,⟨Z1928,Z6490,Z1928,Z1928⟩,⟨Z2837,(R Z7812 u108 108),Z2837,Z2837⟩⟩,⟨⟨(R u7 Z343 7),(R Z4450 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1126 u94 94),Z5409,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2115 121),(R Z6883 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3022 57)⟩,⟨⟨Z548,(R Z4827 u96 96),Z548,Z548⟩,⟨Z1338,(R Z5647 u96 96),Z1338,Z1338⟩,⟨(R u126 Z2386 126),(R Z7248 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3386⟩,⟨⟨(R u71 Z746 71),(R (R Z4953 u78 78) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5872 u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2610 u116 116),(R (R Z7562 u108 108) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3883,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z952 84),Z5273,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1972,(R Z6586 u108 108),Z1972,Z1972⟩,(R Z2877 u127 127)⟩,⟨⟨(R u1 Z398 1),Z4666,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),(R (R Z5442 u96 96) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2185 u108 108),(R Z6899 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3104⟩,⟨⟨Z577,Z4866,Z577,Z577⟩,⟨Z1379,Z5770,Z1379,Z1379⟩,⟨(R (R Z2450 u107 107) u127 127),Z7284,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3445⟩,⟨⟨Z777,(R (R Z4987 u78 78) u96 96),Z777,Z777⟩,⟨(R Z1734 u36 36),Z6058,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z7615 u99 99),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z5036 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1857 100),Z6190,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2761,(R (R Z7749 u28 28) u99 99),Z2761,Z2761⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R (R Z4070 u78 78) u96 96),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R Z1049 u29 29),(R Z5342 u96 96),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2023 71),(R Z6746 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z2929 u116 116)⟩,⟨⟨Z462,(R Z4745 u78 78),Z462,Z462⟩,⟨(R u84 Z1220 84),(R Z5605 u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u43 Z2248 43),(R Z7064 u108 108),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z4900 u127 127),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R u93 Z1490 93),Z5825,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2504,(R Z7440 u108 108),Z2504,Z2504⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3808,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z892 84),(R (R Z5053 u78 78) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1905,Z6378,Z1905,Z1905⟩,⟨(R u126 Z2818 126),(R (R Z7778 u99 99) u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4286,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u30 Z1084 30),(R Z5381 u127 127),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2070,(R Z6837 u116 116),Z2070,Z2070⟩,(R u121 Z2961 121)⟩,⟨⟨(R u43 Z512 43),Z4791,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5635 u96 96),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2332,Z7193,Z2332,Z2332⟩,Z3355⟩,⟨⟨(R u7 Z716 7),(R Z4937 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1562,Z5855,Z1562,Z1562⟩,⟨(R u121 Z2551 121),Z7465,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3859,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,Z5220,Z917,Z917⟩,⟨Z1951,(R Z6518 u108 108),Z1951,Z1951⟩,⟨Z2852,(R (R Z7830 u99 99) u116 116),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z363 71),(R Z4462 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),Z5415,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),Z6887,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 (R u43 Z3032 43) 57)⟩,⟨⟨Z555,(R Z4833 u96 96),Z555,Z555⟩,⟨Z1355,(R (R Z5651 u96 96) u127 127),Z1355,Z1355⟩,⟨Z2401,(R Z7254 u28 28),Z2401,Z2401⟩,Z3413⟩,⟨⟨Z754,(R Z4960 u78 78),Z754,Z754⟩,⟨(R u1 Z1672 1),Z5986,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,(R Z7589 u28 28),Z2619,Z2619⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3974 u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z999 84),Z5296,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1976,(R Z6642 u99 99),Z1976,Z1976⟩,Z2888⟩,⟨⟨(R u65 Z422 65),(R Z4690 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1171 71),Z5488,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2191 43),(R Z6936 u28 28),(R u43 Z2191 43),(R u43 Z2191 43)⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨Z586,Z4883,Z586,Z586⟩,⟨Z1388,Z5775,Z1388,Z1388⟩,⟨Z2454,(R Z7290 u116 116),Z2454,Z2454⟩,Z3469⟩,⟨⟨Z783,(R Z5006 u78 78),Z783,Z783⟩,⟨(R u100 Z1741 100),(R Z6086 u108 108),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2667,(R Z7630 u116 116),Z2667,Z2667⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z807 u78 78) u96 96),(R Z5015 u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u100 Z1751 100),Z6114,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7717 u99 99),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z268,Z4010,Z268,Z268⟩,⟨(R u84 Z1008 84),Z5305,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1987 7),(R Z6666 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z4729 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1191,Z5497,Z1191,Z1191⟩,⟨(R u43 Z2202 43),(R Z6992 u28 28),(R u43 Z2202 43),(R u43 Z2202 43)⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z596 u108 108),(R Z4888 u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1393,Z5780,Z1393,Z1393⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7351 u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3782,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R (R Z5041 u78 78) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R u100 (R Z1869 u99 99) 100) u108 108) u116 116),(R Z6286 u116 116),(R (R (R u100 (R Z1869 u99 99) 100) u108 108) u116 116),(R (R (R u100 (R Z1869 u99 99) 100) u108 108) u116 116)⟩,⟨(R Z2770 u125 125),(R Z7756 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4102 u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u93 Z1058 93),(R Z5348 u96 96),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2052 u36 36),Z6761,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z2945 57)⟩,⟨⟨Z481,(R (R Z4750 u78 78) u127 127),Z481,Z481⟩,⟨Z1235,(R Z5612 u96 96),Z1235,Z1235⟩,⟨Z2258,Z7079,Z2258,Z2258⟩,Z3322⟩,⟨⟨(R u30 Z658 30),(R (R Z4924 u78 78) u96 96),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5836 u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u57 Z2512 57),(R (R Z7446 u28 28) u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z901 84),(R Z5195 u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1919 u69 69),(R Z6410 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2828,Z7788,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z336 7),Z4342,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1103,Z5397,Z1103,Z1103⟩,⟨Z2076,(R (R Z6846 u28 28) u116 116),Z2076,Z2076⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z540,Z4797,Z540,Z540⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5640 u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2344 u125 125),(R Z7213 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3375⟩,⟨⟨(R u7 Z725 7),(R Z4945 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1590 93),(R Z5862 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7483 u108 108),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3618⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3864,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z941 u20 20),(R Z5241 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1959,(R (R Z6542 u28 28) u99 99),Z1959,Z1959⟩,⟨Z2863,(R (R Z7849 u108 108) u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z368 71),Z4578,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),(R Z5435 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6892,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z569 u28 28),Z4849,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1365 u28 28),Z5741,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u43 Z2413 43),Z7262,(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3427⟩,⟨⟨Z765,(R (R Z4965 u78 78) u127 127),Z765,Z765⟩,⟨(R u65 Z1704 65),(R Z6014 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2634,(R Z7594 u28 28),Z2634,Z2634⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3739,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z811,(R Z5019 u78 78),Z811,Z811⟩,⟨Z1755,(R Z6130 u28 28),Z1755,Z1755⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7734 u28 28) u99 99),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z285,Z4034,Z285,Z285⟩,⟨(R (R u84 Z1019 84) u116 116),Z5317,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1996 7),(R Z6702 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2914⟩,⟨⟨Z447,(R Z4735 u78 78),Z447,Z447⟩,⟨(R Z1204 u20 20),Z5506,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u43 Z2212 43),(R Z7031 u108 108),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z620 u29 29),Z4892,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1428 84),Z5786,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2488,(R Z7407 u108 108),Z2488,Z2488⟩,Z3501⟩⟩,⟨⟨⟨Z35,Z3789,Z35,Z35⟩,⟨Z864,(R Z5045 u78 78),Z864,Z864⟩,⟨Z1893,(R Z6334 u108 108),Z1893,Z1893⟩,⟨(R u126 Z2806 126),(R Z7762 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4202 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1072 u69 69),Z5363,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2058,(R Z6789 u108 108),Z2058,Z2058⟩,(R u121 Z2949 121)⟩,⟨⟨(R Z488 u78 78),Z4776,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u121 Z1265 121),(R (R Z5616 u96 96) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2313,(R Z7124 u108 108),Z2313,Z2313⟩,Z3335⟩,⟨⟨(R u30 Z666 30),(R Z4930 u78 78),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5841,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 Z2538 121),(R (R Z7451 u28 28) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z905 84),Z5202,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1923 u69 69),(R Z6442 u116 116),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2832,(R Z7796 u116 116),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z340 7),(R Z4442 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1118,Z5405,Z1118,Z1118⟩,⟨(R u57 Z2089 57),(R Z6876 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3019 57)⟩,⟨⟨(R Z545 u107 107),Z4806,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1328,(R Z5644 u96 96),Z1328,Z1328⟩,⟨(R u126 Z2377 126),Z7224,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3382⟩,⟨⟨(R u71 Z740 71),(R Z4949 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u30 Z1609 30),(R Z5868 u127 127),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2605,(R Z7502 u28 28),Z2605,Z2605⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3880,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z947 84),(R Z5245 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1966,(R Z6558 u28 28),Z1966,Z1966⟩,Z2874⟩,⟨⟨Z387,Z4650,Z387,Z387⟩,⟨(R u7 Z1149 7),(R Z5439 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,Z6896,Z2171,Z2171⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨Z573,Z4863,Z573,Z573⟩,⟨Z1373,Z5766,Z1373,Z1373⟩,⟨Z2431,(R Z7275 u99 99),Z2431,Z2431⟩,Z3439⟩,⟨⟨Z774,(R (R Z4984 u78 78) u96 96),Z774,Z774⟩,⟨Z1729,Z6030,Z1729,Z1729⟩,⟨Z2657,(R Z7603 u116 116),Z2657,Z2657⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z825 1),(R Z5032 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1763,(R Z6154 u108 108),Z1763,Z1763⟩,⟨Z2749,(R Z7740 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R Z4057 u78 78),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨Z1023,Z5324,Z1023,Z1023⟩,⟨(R u71 Z2013 71),Z6733,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z2926 u116 116)⟩,⟨⟨Z458,(R Z4741 u78 78),Z458,Z458⟩,⟨(R u84 Z1209 84),(R Z5602 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u43 Z2243 43),(R Z7049 u108 108),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u126 Z3301 126)⟩,⟨⟨Z638,Z4896,Z638,Z638⟩,⟨(R u84 Z1440 84),Z5818,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2501 u108 108),(R Z7434 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3803,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z886 u20 20),(R Z5049 u78 78),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1900,Z6366,Z1900,Z1900⟩,⟨(R u126 Z2813 126),(R (R Z7766 u28 28) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4261 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1079,Z5377,Z1079,Z1079⟩,⟨(R u100 Z2067 100),(R Z6808 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z492 u78 78),Z4784,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5632 u96 96),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7168 u108 108) u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3351⟩,⟨⟨(R u7 Z710 7),(R Z4934 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1558,Z5850,Z1558,Z1558⟩,⟨(R u121 Z2547 121),Z7458,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3840,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,Z5206,Z909,Z909⟩,⟨Z1931,(R Z6494 u28 28),Z1931,Z1931⟩,⟨Z2838,(R (R Z7813 u108 108) u116 116),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z344 7),(R Z4451 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1127 u94 94),Z5410,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2117 121),Z6884,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3029 57)⟩,⟨⟨Z550,(R Z4828 u96 96),Z550,Z550⟩,⟨(R Z1339 u94 94),(R Z5648 u96 96),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2388 126),(R (R Z7250 u28 28) u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3388⟩,⟨⟨(R u71 Z748 71),(R Z4955 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1659,Z5954,Z1659,Z1659⟩,⟨Z2611,(R Z7568 u28 28),Z2611,Z2611⟩,Z3644⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3884,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z969,Z5275,Z969,Z969⟩,⟨Z1973,Z6590,Z1973,Z1973⟩,Z2878⟩,⟨⟨(R u65 Z415 65),(R Z4670 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),Z5469,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2186 u108 108),Z6900,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨Z578,(R Z4867 u127 127),Z578,Z578⟩,⟨Z1384,Z5771,Z1384,Z1384⟩,⟨(R Z2451 u127 127),(R Z7287 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3446⟩,⟨⟨Z779,(R (R Z4988 u78 78) u96 96),Z779,Z779⟩,⟨(R Z1736 u36 36),(R Z6062 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z7627 u108 108),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z5037 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R u100 (R Z1865 u99 99) 100) u108 108) u116 116),(R Z6194 u28 28),(R (R (R u100 (R Z1865 u99 99) 100) u108 108) u116 116),(R (R (R u100 (R Z1865 u99 99) 100) u108 108) u116 116)⟩,⟨Z2764,(R (R (R Z7750 u28 28) u99 99) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z4071 u78 78) u96 96),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u93 Z1051 93),(R Z5344 u96 96),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2030,Z6749,Z2030,Z2030⟩,(R Z2930 u116 116)⟩,⟨⟨Z469,(R Z4746 u78 78),Z469,Z469⟩,⟨(R u84 Z1221 84),(R (R Z5607 u96 96) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u43 Z2249 43),(R Z7072 u28 28),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3317⟩,⟨⟨Z653,Z4901,Z653,Z653⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5826,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2505 u108 108),Z7441,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z894 84),(R Z5054 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1908,(R Z6386 u108 108),Z1908,Z1908⟩,⟨Z2821,(R Z7779 u99 99),Z2821,Z2821⟩⟩,⟨⟨(R u71 Z332 71),Z4302,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u30 Z1087 30),Z5390,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2072,(R Z6839 u28 28),Z2072,Z2072⟩,(R u121 Z2962 121)⟩,⟨⟨Z514,Z4792,Z514,Z514⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5636 u96 96),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2334,(R Z7198 u108 108),Z2334,Z2334⟩,Z3357⟩,⟨⟨(R u7 Z719 7),(R (R Z4939 u78 78) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1571,(R Z5856 u127 127),Z1571,Z1571⟩,⟨Z2556,(R (R Z7470 u99 99) u108 108),Z2556,Z2556⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3860,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z932,(R Z5236 u96 96),Z932,Z932⟩,⟨Z1952,Z6522,Z1952,Z1952⟩,⟨Z2854,(R Z7831 u99 99),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z364 71),(R Z4463 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),(R Z5416 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2131 u107 107),Z6888,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u57 Z3033 57)⟩,⟨⟨Z557,(R Z4834 u96 96),Z557,Z557⟩,⟨Z1358,(R (R Z5652 u96 96) u127 127),Z1358,Z1358⟩,⟨(R u43 Z2402 43),(R (R Z7255 u28 28) u116 116),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3415⟩,⟨⟨Z758,(R Z4961 u78 78),Z758,Z758⟩,⟨(R u65 Z1692 65),(R Z5990 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,(R (R Z7590 u28 28) u99 99),Z2620,Z2620⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3982,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1001 84),Z5298,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1977,(R (R Z6646 u99 99) u116 116),Z1977,Z1977⟩,Z2897⟩,⟨⟨(R u65 Z424 65),Z4702,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),Z5489,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2193 43),(R Z6942 u108 108),(R u43 Z2193 43),(R u43 Z2193 43)⟩,(R u126 Z3200 126)⟩,⟨⟨Z589,Z4884,Z589,Z589⟩,⟨Z1389,Z5776,Z1389,Z1389⟩,⟨Z2459,(R Z7292 u116 116),Z2459,Z2459⟩,Z3470⟩,⟨⟨Z784,(R Z5008 u78 78),Z784,Z784⟩,⟨Z1743,(R Z6094 u116 116),Z1743,Z1743⟩,⟨Z2668,Z7631,Z2668,Z2668⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z808 u78 78) u96 96),(R Z5016 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u100 Z1752 100),Z6118,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2719,(R Z7727 u108 108),Z2719,Z2719⟩⟩,⟨⟨Z269,Z4022,Z269,Z269⟩,⟨(R u84 Z1010 84),Z5310,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1990 7),(R Z6690 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2908⟩,⟨⟨Z436,(R Z4730 u127 127),Z436,Z436⟩,⟨Z1197,Z5500,Z1197,Z1197⟩,⟨(R u43 Z2204 43),(R (R Z6997 u28 28) u108 108),(R u43 Z2204 43),(R u43 Z2204 43)⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z597 u108 108),Z4889,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1422 84),Z5781,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7357 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3783,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z5042 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z6294,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R Z2771 u125 125),(R (R Z7759 u28 28) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4103 u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u93 Z1060 93),(R Z5349 u96 96),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z2053 u36 36),(R Z6762 u116 116),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z2946 57)⟩,⟨⟨Z482,Z4768,Z482,Z482⟩,⟨(R u57 Z1239 57),(R Z5613 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2261,(R Z7080 u116 116),Z2261,Z2261⟩,Z3323⟩,⟨⟨(R u30 Z660 30),(R Z4926 u78 78),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5837 u127 127),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u57 Z2518 57),(R Z7448 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z902 84),Z5198,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1920 u69 69),(R Z6422 u99 99),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2829,(R Z7791 u108 108),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z337 7),Z4362,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1105,Z5399,Z1105,Z1105⟩,⟨Z2080,(R Z6854 u116 116),Z2080,Z2080⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R Z541 u107 107),(R Z4798 u127 127),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1316,(R Z5641 u96 96),Z1316,Z1316⟩,⟨(R Z2345 u125 125),(R Z7217 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3376⟩,⟨⟨(R u71 Z733 71),(R Z4946 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1591 93),Z5864,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7484 u108 108) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3619⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3866,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z942 u20 20),(R Z5242 u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1961,(R Z6546 u28 28),Z1961,Z1961⟩,⟨Z2864,(R (R Z7851 u108 108) u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z369 71),Z4582,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1145 7),(R Z5436 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2160 u58 58),Z6893,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R Z570 u28 28),Z4857,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1366 u28 28),Z5744,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u43 Z2418 43),(R Z7263 u116 116),(R u43 Z2418 43),(R u43 Z2418 43)⟩,Z3428⟩,⟨⟨Z769,(R (R Z4980 u78 78) u96 96),Z769,Z769⟩,⟨(R Z1706 u99 99),Z6018,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2635,(R (R Z7595 u28 28) u116 116),Z2635,Z2635⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3753,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R (R Z5020 u78 78) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,Z6138,Z1756,Z1756⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7736 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z286,Z4038,Z286,Z286⟩,⟨(R (R u84 Z1020 84) u116 116),Z5321,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1997 7),(R Z6710 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2920⟩,⟨⟨Z452,(R Z4736 u78 78),Z452,Z452⟩,⟨(R Z1205 u20 20),(R Z5507 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u43 Z2213 43),(R (R Z7032 u108 108) u116 116),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z621,(R Z4893 u127 127),Z621,Z621⟩,⟨(R u84 Z1429 84),(R Z5787 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2489,(R Z7409 u116 116),Z2489,Z2489⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z882,(R (R Z5046 u78 78) u127 127),Z882,Z882⟩,⟨Z1894,(R Z6342 u116 116),Z1894,Z1894⟩,⟨(R u126 Z2807 126),(R (R Z7763 u28 28) u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4214,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1076,Z5371,Z1076,Z1076⟩,⟨Z2059,(R Z6791 u116 116),Z2059,Z2059⟩,(R u121 Z2951 121)⟩,⟨⟨(R Z489 u78 78),Z4777,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5626 u96 96),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7132 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3337⟩,⟨⟨(R u30 Z669 30),(R Z4931 u78 78),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5842 u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u121 Z2541 121),(R Z7452 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z906 84),Z5203,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1924,Z6446,Z1924,Z1924⟩,⟨Z2834,(R (R Z7799 u99 99) u108 108),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z341 7),(R Z4446 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1123 u94 94),Z5406,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6878 u108 108),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,(R u57 Z3020 57)⟩,⟨⟨Z546,Z4809,Z546,Z546⟩,⟨(R Z1336 u94 94),(R Z5645 u96 96),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u126 Z2380 126),(R Z7246 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3384⟩,⟨⟨(R u71 Z742 71),(R Z4950 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1614,Z5869,Z1614,Z1614⟩,⟨(R Z2607 u116 116),(R Z7512 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3635⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3881,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u84 Z948 84),(R (R Z5246 u96 96) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1968,(R (R Z6562 u28 28) u116 116),Z1968,Z1968⟩,(R Z2875 u127 127)⟩,⟨⟨(R u1 Z389 1),Z4654,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),(R Z5440 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2180,(R Z6897 u108 108),Z2180,Z2180⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z574,Z4864,Z574,Z574⟩,⟨Z1375,Z5768,Z1375,Z1375⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z7276 u99 99) u116 116),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3441⟩,⟨⟨Z775,(R (R Z4985 u78 78) u96 96),Z775,Z775⟩,⟨Z1731,Z6046,Z1731,Z1731⟩,⟨(R (R Z2660 u99 99) u116 116),Z7604,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z827 1),(R Z5033 u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u43 Z1782 43),(R Z6162 u116 116),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2757,(R Z7745 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R Z4058 u78 78),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R Z1044 u29 29),(R Z5326 u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2018 71),(R Z6738 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z2927 u116 116)⟩,⟨⟨Z459,(R Z4743 u78 78),Z459,Z459⟩,⟨Z1212,(R Z5603 u96 96),Z1212,Z1212⟩,⟨(R u43 Z2245 43),(R Z7051 u116 116),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u93 Z641 93),(R Z4897 u127 127),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1443 u96 96),Z5820,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2502 u108 108),(R Z7437 u99 99),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3805,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z890 u20 20),(R Z5051 u78 78),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1902,Z6370,Z1902,Z1902⟩,⟨(R u126 Z2815 126),(R Z7767 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4262 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u30 Z1081 30),Z5379,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u100 Z2068 100),(R Z6814 u108 108),(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u121 Z2956 121)⟩,⟨⟨Z493,(R Z4786 u96 96),Z493,Z493⟩,⟨(R u121 Z1276 121),(R Z5633 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2323,Z7191,Z2323,Z2323⟩,Z3352⟩,⟨⟨(R u7 Z713 7),(R Z4935 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1559,(R Z5851 u127 127),Z1559,Z1559⟩,⟨(R u121 Z2548 121),Z7463,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z910,(R Z5207 u127 127),Z910,Z910⟩,⟨Z1937,(R Z6506 u99 99),Z1937,Z1937⟩,⟨Z2848,(R (R (R Z7828 u99 99) u108 108) u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z361 71),(R Z4458 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1128 u94 94),(R Z5411 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2119 121),Z6885,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 (R u43 Z3030 43) 57)⟩,⟨⟨Z551,(R Z4831 u96 96),Z551,Z551⟩,⟨(R Z1340 u94 94),(R (R Z5649 u96 96) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2391 126),(R Z7252 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3390⟩,⟨⟨(R u71 Z749 71),(R Z4956 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),Z5958,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2612 u116 116),(R Z7578 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3645⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3885,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z997 84),(R Z5276 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1974,(R Z6594 u116 116),Z1974,Z1974⟩,Z2884⟩,⟨⟨(R u65 Z418 65),Z4682,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),Z5471,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2187,(R Z6922 u28 28),Z2187,Z2187⟩,(R Z3120 u108 108)⟩,⟨⟨Z580,Z4876,Z580,Z580⟩,⟨Z1385,Z5772,Z1385,Z1385⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z7288 u108 108) u116 116),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3447⟩,⟨⟨Z780,(R (R Z4989 u78 78) u96 96),Z780,Z780⟩,⟨(R u100 Z1739 100),(R Z6074 u99 99),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R Z7628 u108 108) u116 116),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z5038 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u100 (R Z1866 u99 99) 100) u108 108),Z6202,(R (R u100 (R Z1866 u99 99) 100) u108 108),(R (R u100 (R Z1866 u99 99) 100) u108 108)⟩,⟨(R Z2766 u125 125),(R (R Z7751 u28 28) u99 99),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4082 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1053,(R Z5345 u96 96),Z1053,Z1053⟩,⟨Z2038,(R Z6754 u28 28),Z2038,Z2038⟩,(R u57 Z2939 57)⟩,⟨⟨Z470,(R Z4747 u78 78),Z470,Z470⟩,⟨Z1224,(R Z5609 u96 96),Z1224,Z1224⟩,⟨(R u43 Z2252 43),Z7073,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3318⟩,⟨⟨Z654,(R Z4903 u127 127),Z654,Z654⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5827 u127 127),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2506 u108 108),(R Z7442 u116 116),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3821,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z895,(R (R Z5055 u78 78) u127 127),Z895,Z895⟩,⟨Z1909,Z6390,Z1909,Z1909⟩,⟨Z2825,(R (R Z7780 u99 99) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4306,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1088,Z5391,Z1088,Z1088⟩,⟨(R u100 Z2073 100),(R Z6842 u28 28),(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u121 Z2963 121)⟩,⟨⟨Z522,Z4793,Z522,Z522⟩,⟨Z1288,(R (R Z5637 u96 96) u127 127),Z1288,Z1288⟩,⟨Z2336,Z7199,Z2336,Z2336⟩,Z3359⟩,⟨⟨(R u7 Z720 7),(R Z4941 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1572,Z5858,Z1572,Z1572⟩,⟨Z2560,(R Z7475 u108 108),Z2560,Z2560⟩,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,(R Z5237 u96 96),Z935,Z935⟩,⟨Z1954,(R Z6526 u116 116),Z1954,Z1954⟩,⟨Z2855,(R (R Z7832 u99 99) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4466 u96 96) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),(R Z5417 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,Z6889,Z2136,Z2136⟩,(R u57 (R u43 Z3034 43) 57)⟩,⟨⟨Z559,(R Z4835 u96 96),Z559,Z559⟩,⟨(R Z1362 u28 28),Z5715,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2404,(R Z7256 u28 28),Z2404,Z2404⟩,Z3417⟩,⟨⟨Z759,(R Z4962 u78 78),Z759,Z759⟩,⟨(R u65 Z1694 65),Z5998,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R Z7591 u28 28),Z2623,Z2623⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3986,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1002 84),Z5300,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1981 7),(R Z6650 u99 99),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u65 Z427 65),(R Z4706 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),Z5492,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2194 43),(R Z6961 u28 28),(R u43 Z2194 43),(R u43 Z2194 43)⟩,(R u126 Z3201 126)⟩,⟨⟨Z593,Z4885,Z593,Z593⟩,⟨Z1390,Z5777,Z1390,Z1390⟩,⟨Z2461,(R Z7297 u28 28),Z2461,Z2461⟩,Z3471⟩,⟨⟨Z802,(R Z5009 u78 78),Z802,Z802⟩,⟨Z1746,Z6098,Z1746,Z1746⟩,⟨Z2671,(R Z7633 u28 28),Z2671,Z2671⟩,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29077 ok29077)
