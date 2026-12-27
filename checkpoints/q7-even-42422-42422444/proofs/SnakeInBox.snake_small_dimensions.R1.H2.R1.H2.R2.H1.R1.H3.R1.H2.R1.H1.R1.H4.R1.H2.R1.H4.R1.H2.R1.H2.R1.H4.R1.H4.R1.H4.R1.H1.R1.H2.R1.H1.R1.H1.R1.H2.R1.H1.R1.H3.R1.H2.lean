import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s41626 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 1103475378200330276) (lf 57349)) (node (lf 87046201075363972919820312) (lf 8264979098121896673304) (lf 8191246172719034187814) (lf 87046201075363972919820312)) (node (lf 40136939708425) (lf 7527136367765052981292) (lf 40136939708425) (lf 40136939708425)) (node (lf 1585320401457315920) (lf 1080990361923141704) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 83572548509830) (lf 3375457) (lf 1130525565414785092) (lf 83572548509830)) (node (lf 57727112241161) (lf 774704902646890524) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465223) (lf 9371810779537410097204) (lf 5436465223) (lf 5436465223)) (node (lf 57731273269289) (lf 1053959968602800214) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 14161240211) (lf 112159246352424) (lf 6272586614173472079880) (lf 14161240211)) (node (lf 3959840787) (lf 810742494416699432) (lf 3959840787) (lf 3959840787)) (node (lf 1531272257522515988) (lf 981886979388538938) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 131407411994799) (lf 1103486371437723656) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 119307280490633) (lf 1053962166686400519) (lf 7969714097152671875092) (lf 119307280490633)) (node (lf 96114251527134608856825886) (lf 112158239719464) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123709622509721) (lf 8265105220901695832128) (lf 123709622509721) (lf 123709622509721)) (node (lf 2089087) (lf 1103500665894404116) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335431) (lf 3391803) (lf 1103512761596231716) (lf 1335431)) (node (lf 1008911880453062808) (lf 83569595187224) (lf 7969903274725300846660) (lf 1008911880453062808)) (node (lf 57730333745161) (lf 1053936877918814252) (lf 57730333745161) (lf 57730333745161)) (node (lf 6913040483) (lf 8634085144969901506636) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552835717) (lf 3391859) (lf 1103500669518282826) (lf 112711552835717)) (node (lf 102815948431523) (lf 7527109337371195686940) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972615) (lf 7896161325630509187124) (lf 14966972615) (lf 14966972615)) (node (lf 1966313) (lf 8855473103149164445786) (lf 1966313) (lf 1966313))) (node (node (lf 117108525703317) (lf 918833289090400308) (lf 7453232278088559411208) (lf 117108525703317)) (node (lf 134152566751380) (lf 918833285130780712) (lf 134152566751380) (lf 134152566751380)) (node (lf 52232775721031) (lf 8634040099078023069754) (lf 52232775721031) (lf 52232775721031)) (node (lf 16175194321) (lf 1103512759717183496) (lf 16175194321) (lf 16175194321))) (node (node (lf 85231410240267290920763402) (lf 1144040757645852683) (lf 8781397859094644441110) (lf 85231410240267290920763402)) (node (lf 12953575585) (lf 1144031961552699432) (lf 12953575585) (lf 12953575585)) (node (lf 121510733373595) (lf 105561170149440) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227907) (lf 1130512368188047382) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 1103512761730449446) (lf 9463472261)) (node (lf 12013887651) (lf 8634058094784834912280) (lf 8560289163674697580624) (lf 12013887651)) (node (lf 129206375243971) (lf 981879283478380588) (lf 129206375243971) (lf 129206375243971)) (node (lf 61029942616135) (lf 963886876543598676) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433735) (lf 3441023) (lf 1130525566756962392) (lf 1433735)) (node (lf 95119165653132) (lf 85768618442780) (lf 95119165653132) (lf 95119165653132)) (node (lf 101553901350691461164236816) (lf 8634058110177997701172) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 925803) (lf 1144037459111116896) (lf 925803) (lf 925803))) (node (node (lf 84023517438318590189256710) (lf 1144016568994218042) (lf 8191246156226359771144) (lf 84023517438318590189256710)) (node (lf 4362510361) (lf 1053944574500093992) (lf 4362510361) (lf 4362510361)) (node (lf 122609976631447) (lf 8855473085556978401338) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023603) (lf 1103489670241091596) (lf 2023603) (lf 2023603))) (node (node (lf 15944730714125) (lf 83567715876888) (lf 8191327230915257237530) (lf 15944730714125)) (node (lf 46734412161093) (lf 1080990361923141672) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 112158239719496) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 1103475377529241626) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1237127) (lf 3473749) (lf 1130512370872401982) (lf 1237127)) (node (lf 98967590576260) (lf 837755296490520604) (lf 98967590576260) (lf 98967590576260)) (node (lf 42336231399437) (lf 837768491569725492) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407143297191) (lf 9372026969911710318676) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187977) (lf 1143997877296545816) (lf 7674476113383164837896) (lf 1187977)) (node (lf 16040452263) (lf 8486484144393913319452) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 9371981916323250487348) (lf 6107603027) (lf 6107603027)) (node (lf 69826438291503) (lf 1144046255204139120) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 48929945346057) (lf 954875280248963148) (lf 7674566187574735667212) (lf 48929945346057)) (node (lf 1414164371814629402) (lf 117653516124200) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287348761) (lf 7822338327135587500096) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986798679) (lf 1103469879568367636) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214846487) (lf 774702706844860440) (lf 8191327234213792120864) (lf 2214846487)) (node (lf 56630687899719) (lf 810742497637990444) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025162959) (lf 1008926169741606984) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326235) (lf 1103475377931894816) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548869) (lf 3195179) (lf 1103489671851704356) (lf 548869)) (node (lf 88521223381137) (lf 7527136356769936703512) (lf 8560226090190170095654) (lf 88521223381137)) (node (lf 57730333745223) (lf 8265006130714777223212) (lf 57730333745223) (lf 57730333745223)) (node (lf 123710025212121) (lf 128650914381896) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 614411) (lf 3514795) (lf 1130514570432561222) (lf 614411)) (node (lf 7046766601) (lf 8264916049926136627228) (lf 7046766601) (lf 7046766601)) (node (lf 6375989323) (lf 1008905279020531764) (lf 6375989323) (lf 6375989323)) (node (lf 66527500738633) (lf 1144031961552978006) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 46731190542357) (lf 9060515880) (lf 7305631303900850290696) (lf 46731190542357)) (node (lf 12148170899) (lf 918828887084204072) (lf 12148170899) (lf 12148170899)) (node (lf 121510330785989) (lf 102262635036730) (lf 121510330785989) (lf 121510330785989)) (node (lf 140203773452463) (lf 1103490769484300296) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 972865490711134356) (lf 1035951068658057312) (lf 8560226080294565445652) (lf 972865490711134356)) (node (lf 140200686117051) (lf 116554944118824) (lf 140200686117051) (lf 140200686117051)) (node (lf 1008925627905638552) (lf 8855401031261475225664) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1720444884563509310) (lf 1103466581167652886) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1597603) (lf 3211583) (lf 1103489671985922086) (lf 1597603)) (node (lf 2617548835) (lf 1143997876692123672) (lf 8191327254005001420868) (lf 2617548835)) (node (lf 50032947060803) (lf 8265060173910305767468) (lf 50032947060803) (lf 50032947060803)) (node (lf 15504007331) (lf 112158239916108) (lf 15504007331) (lf 15504007331))) (node (node (lf 918828891648401540) (lf 3375481) (lf 1103509465611436106) (lf 918828891648401540)) (node (lf 129205167055019) (lf 8855274910680699322396) (lf 129205167055019) (lf 129205167055019)) (node (lf 1712209) (lf 8634031088580233429044) (lf 1712209) (lf 1712209)) (node (lf 7449960491) (lf 9371999951612480929882) (lf 7449960491) (lf 7449960491))) (node (node (lf 99516339626117) (lf 1008905281637974068) (lf 8560036922513145774088) (lf 99516339626117)) (node (lf 12819259543) (lf 1008905279020367912) (lf 12819259543) (lf 12819259543)) (node (lf 103367511432038939215151174) (lf 8486484160886587736122) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974899) (lf 1130485979237498892) (lf 974899) (lf 974899))) (node (node (lf 102814874558611) (lf 131950456012912) (lf 7969885235038023893014) (lf 102814874558611)) (node (lf 5033730115) (lf 1080983764853276712) (lf 5033730115) (lf 5033730115)) (node (lf 120410684874907) (lf 8855491103254022799424) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 1103500666028621846) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 1130511270018580522) (lf 10000375941)) (node (lf 29140078370853) (lf 1008889887468552216) (lf 29140078370853) (lf 29140078370853)) (node (lf 129207314768067) (lf 8634085127377715462188) (lf 129207314768067) (lf 129207314768067)) (node (lf 108203214782563847118798918) (lf 8634085149367948017748) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187857) (lf 83571943735320) (lf 1130534362850115672) (lf 1187857)) (node (lf 7449468971) (lf 8265060165114212745244) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353741) (lf 1008905279289163828) (lf 132506252353741) (lf 132506252353741)) (node (lf 925797) (lf 128650914381924) (lf 925797) (lf 925797))) (node (node (lf 10268893331) (lf 1035933476472012864) (lf 7969930263337716285448) (lf 10268893331)) (node (lf 8120606745) (lf 918839882200645672) (lf 8120606745) (lf 8120606745)) (node (lf 8191327264458147414166) (lf 9371999934020294885434) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1859795) (lf 1130514566540247052) (lf 1859795) (lf 1859795))) (node (node (lf 1279038238836817932) (lf 1008889885857480728) (lf 6272640670563140157472) (lf 1279038238836817932)) (node (lf 55531042086981) (lf 1144042956669141032) (lf 55531042086981) (lf 55531042086981)) (node (lf 1826911) (lf 116554944118856) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 1130511268944838682) (lf 3326223) (lf 3326223)))) (node (node (node (lf 22541666230281) (lf 3408215) (lf 1130522266477199422) (lf 22541666230281)) (node (lf 10847144904496058220550) (lf 954848888546983964) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724082829) (lf 837768494790950964) (lf 114912724082829) (lf 114912724082829)) (node (lf 8781695141208057757862) (lf 981902374564741206) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1712273) (lf 810733703893778460) (lf 7969660047360073564168) (lf 1712273)) (node (lf 16174817455) (lf 8634085118581622439964) (lf 16174817455) (lf 16174817455)) (node (lf 14295916739) (lf 1080962874669400116) (lf 14295916739) (lf 14295916739)) (node (lf 110621361574202983892762670) (lf 1103464381204840456) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1677893641) (lf 1008922873824018516) (lf 7231889365801174908940) (lf 1677893641)) (node (lf 105015911276699) (lf 126450682888232) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287332425) (lf 8855355995265201438784) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577781975) (lf 1103473178103300116) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228112411) (lf 7822230218754297856024) (lf 8191237164420267802660) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 810742498980167724) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140202699612375) (lf 119854821228616) (lf 140202699612375) (lf 140202699612375)) (node (lf 3490077) (lf 1130512368859136032) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 1103492970386636836) (lf 548883)) (node (lf 123705863938193) (lf 864774698050256920) (lf 8560172049193664806954) (lf 123705863938193)) (node (lf 57729796874309) (lf 864785694508711980) (lf 57729796874309) (lf 57729796874309)) (node (lf 123709890961617) (lf 8634031101774372962380) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 81000833945388945089052676) (lf 3457387) (lf 1130522267014070342) (lf 81000833945388945089052676)) (node (lf 32438747488291) (lf 7527082315773431414812) (lf 32438747488291) (lf 32438747488291)) (node (lf 7449862223) (lf 1080962874132201524) (lf 7449862223) (lf 7449862223)) (node (lf 66528037642281) (lf 8855446081551400173658) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 83418980732527781374738436) (lf 9060679720) (lf 8560009900915381501960) (lf 83418980732527781374738436)) (node (lf 12550824099) (lf 1008900880973791272) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 8633995063081749282874) (lf 119311307415701) (lf 119311307415701)) (node (lf 9372026984762365821102) (lf 1103496267042521096) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1269787) (lf 126452897726564) (lf 6125039690877872898070) (lf 1269787)) (node (lf 12819325103) (lf 1144030862041055272) (lf 12819325103) (lf 12819325103)) (node (lf 1794139) (lf 8634058116775067467840) (lf 1794139) (lf 1794139)) (node (lf 1148555360443678942) (lf 1103472078725873686) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1130514568285077542) (lf 1409359877)) (node (lf 6644097059) (lf 8265096191712208519192) (lf 8560226107782356140102) (lf 6644097059)) (node (lf 99739700883462732043010058) (lf 918828890037256236) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047258211) (lf 9371999943915899535436) (lf 7047258211) (lf 7047258211))) (node (node (lf 647185) (lf 3473785) (lf 1103500669920936016) (lf 647185)) (node (lf 1053944579064430763) (lf 8043645193033766928412) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 44535388905489) (lf 8265105214304626065460) (lf 44535388905489) (lf 44535388905489)) (node (lf 131407411962059) (lf 1053965465221365856) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 6641530511650192507012) (lf 98965107179572) (lf 8781415865796572561416) (lf 6641530511650192507012)) (node (lf 16577257623) (lf 1080962874132037672) (lf 16577257623) (lf 16577257623)) (node (lf 119311441748167) (lf 9371927876426256826426) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023669) (lf 1130491476795719692) (lf 2023669) (lf 2023669))) (node (node (lf 102265051635858) (lf 7084252369413516525592) (lf 6125039693076896153626) (lf 102265051635858)) (node (lf 14161584323) (lf 1053965465221333032) (lf 14161584323) (lf 14161584323)) (node (lf 9224362949183415074970) (lf 1144019866925072448) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227913) (lf 1130531059885998102) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3342667) (lf 1130517867088445482) (lf 13221666949)) (node (lf 88253503491431971867082756) (lf 1035911485232824344) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1053962173398221003) (lf 94566053871660) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 131407277777063) (lf 116556286427220) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2214731785) (lf 83571943997464) (lf 1103512766159634536) (lf 2214731785)) (node (lf 1433771) (lf 918820093944234012) (lf 1433771) (lf 1433771)) (node (lf 1080987069898670284) (lf 1035926877187637300) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 827437) (lf 139646433427556) (lf 827437) (lf 827437))) (node (node (lf 963853893275631750) (lf 112159246352456) (lf 8781623031379431981064) (lf 963853893275631750)) (node (lf 8120508441) (lf 1008911876090232872) (lf 8120508441) (lf 8120508441)) (node (lf 9076798001593970114710) (lf 954868679756546112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007253) (lf 1103503963892465676) (lf 2007253) (lf 2007253))) (node (node (lf 88521223348365) (lf 83570937102360) (lf 7969741125347505913888) (lf 88521223348365)) (node (lf 117111747289221) (lf 6862999537914772619308) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332690001951) (lf 116556286296136) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211543) (lf 1103500666297057306) (lf 3211543) (lf 3211543)))) (node (node (node (lf 79791760533807327459983364) (lf 3391835) (lf 1103490773510832196) (lf 79791760533807327459983364)) (node (lf 15503515811) (lf 85768618180636) (lf 15503515811) (lf 15503515811)) (node (lf 114912724033677) (lf 7896071253637961613364) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908841) (lf 1008923972329013334) (lf 1908841) (lf 1908841))) (node (node (lf 1812127763) (lf 1035913685262712860) (lf 6272568599774962565128) (lf 1812127763)) (node (lf 16174817425) (lf 1080949679992897564) (lf 16174817425) (lf 16174817425)) (node (lf 14430134419) (lf 8043645209526441345082) (lf 14430134419) (lf 14430134419)) (node (lf 132507192090799) (lf 1103469878763061256) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5972893705) (lf 116557293224020) (lf 8560172032700990390284) (lf 5972893705)) (node (lf 1126004372998078618) (lf 139646433034280) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 48933972287513) (lf 8265096213702441074752) (lf 48933972287513) (lf 48933972287513)) (node (lf 1693419988264484952) (lf 1130507970007253012) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6375858207) (lf 810731502521712664) (lf 8191327236412815376420) (lf 6375858207)) (node (lf 963883583311200390) (lf 7527109346167288709164) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1144037465621479638) (lf 123153356161096) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3244321) (lf 1103500666699710496) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204357) (lf 3178809) (lf 1103503965503078436) (lf 1204357)) (node (lf 123708011454617) (lf 918817891968155672) (lf 8560262132181328658494) (lf 123708011454617)) (node (lf 57729259970569) (lf 963864884029227052) (lf 57729259970569) (lf 57729259970569)) (node (lf 1013431976714698912) (lf 8634040108973627719756) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 112710479126669) (lf 3285391) (lf 1103512763877933126) (lf 112710479126669)) (node (lf 90068884532267570048622602) (lf 8633886960198017777692) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040730831) (lf 918833286741590068) (lf 16040730831) (lf 16040730831)) (node (lf 16108036326) (lf 1080983764853358682) (lf 16108036326) (lf 16108036326))) (node (node (lf 99516339626131) (lf 94567060668460) (lf 8560027915313891016712) (lf 99516339626131)) (node (lf 3557072917) (lf 94566053412904) (lf 3557072917) (lf 3557072917)) (node (lf 9002984002601856041108) (lf 8634031091878768312378) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584211049) (lf 1103503963624030216) (lf 7584211049) (lf 7584211049))) (node (node (lf 50031738724379) (lf 9060679780) (lf 8560009908611962896406) (lf 50031738724379)) (node (lf 1144019871287689390) (lf 1035945568885194792) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1558297154224209946) (lf 8634085138372831739968) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162371) (lf 1130496975025029142) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 1130522264866586662) (lf 2483134469)) (node (lf 15235063971) (lf 8265105198911463276568) (lf 8191327257303536304202) (lf 15235063971)) (node (lf 113813212455107) (lf 8634031084182186917932) (lf 113813212455107) (lf 113813212455107)) (node (lf 6778560549) (lf 8265105231896812109908) (lf 6778560549) (lf 6778560549))) (node (node (lf 81605370723245044590002182) (lf 3416479) (lf 1130531063778312272) (lf 81605370723245044590002182)) (node (lf 11611234469) (lf 864776898415689756) (lf 11611234469) (lf 11611234469)) (node (lf 101553310987325458780586000) (lf 8855401024664405458996) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1126030764498763978) (lf 8855491120846208843872) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 7822230220957683957892) (lf 1008908577555300359) (lf 7969876220142187741192) (lf 7822230220957683957892)) (node (lf 135251876954262) (lf 102259413696552) (lf 135251876954262) (lf 135251876954262)) (node (lf 135804250415303) (lf 1080966172667314234) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007219) (lf 1130494775330652172) (lf 2007219) (lf 2007219))) (node (node (lf 119859250946194) (lf 702645112806801432) (lf 7453232287984164061210) (lf 119859250946194)) (node (lf 15235342531) (lf 128649974808616) (lf 15235342531) (lf 15235342531)) (node (lf 14832853149) (lf 1008918473160097864) (lf 14832853149) (lf 14832853149)) (node (lf 3195149) (lf 1130491477735243802) (lf 3195149) (lf 3195149)))) (node (node (node (lf 188423) (lf 3342673) (lf 1103509463463952426) (lf 188423)) (node (lf 98967590576290) (lf 1080947481506611224) (lf 98967590576290) (lf 98967590576290)) (node (lf 44535388921925) (lf 1053936878858616876) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143526567) (lf 8855491114249139077204) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 10805715085) (lf 1008889888475185176) (lf 6124949611188743929864) (lf 10805715085)) (node (lf 11745452199) (lf 954848890963263516) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898670224) (lf 1144013269855141940) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 69826572574827) (lf 1144040757646000230) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1677910037) (lf 126452897726536) (lf 6272586616372495335436) (lf 1677910037)) (node (lf 11511308769137906745368) (lf 105561169854504) (lf 11511308769137906745368) (lf 11511308769137906745368)) (node (lf 66526426882133) (lf 105559827742784) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147495) (lf 1130534357749841932) (lf 8121147495) (lf 8121147495))) (node (node (lf 990879889489084556) (lf 7084324427007554584600) (lf 8560172043696106668064) (lf 990879889489084556)) (node (lf 116561454579844) (lf 7822230229749414133804) (lf 116561454579844) (lf 116561454579844)) (node (lf 105785658228184424664121374) (lf 1035945568885194824) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326231) (lf 1130534358689366042) (lf 3326231) (lf 3326231)))) (node (node (node (lf 684626317392527492) (lf 3539291) (lf 1130517868833275972) (lf 684626317392527492)) (node (lf 22542605918217) (lf 1144000075715117084) (lf 22542605918217) (lf 22542605918217)) (node (lf 990904631520952460) (lf 8486367063997741006900) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66528037642343) (lf 1144031961552814166) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161191059) (lf 1144000076319801372) (lf 8191029983444245594120) (lf 14161191059)) (node (lf 131954281660560) (lf 8855491083462813499420) (lf 131954281660560) (lf 131954281660560)) (node (lf 1744981) (lf 9371810782835944980538) (lf 1744981) (lf 1744981)) (node (lf 140203907735759) (lf 1103473177297993736) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88520954929289) (lf 1035945571099918422) (lf 8560262104693537964044) (lf 88520954929289)) (node (lf 69823350956091) (lf 1008918473160097832) (lf 69823350956091) (lf 69823350956091)) (node (lf 66526963769369) (lf 8855392024062220468288) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056379) (lf 1103492969312894996) (lf 2056379) (lf 2056379))) (node (node (lf 53330676293661) (lf 9371756720948718764056) (lf 7305793449980110340134) (lf 53330676293661)) (node (lf 8486466157489704943750) (lf 8633913990591875072044) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1843297) (lf 131948912345160) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 1130531060557086752) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3260711) (lf 1130496975964553252) (lf 90117)) (node (lf 87046201075363972919820304) (lf 8633913979596758794264) (lf 8560181054193896308774) (lf 87046201075363972919820304)) (node (lf 48933703852103) (lf 7822284272944942678060) (lf 48933703852103) (lf 48933703852103)) (node (lf 1585320401457315872) (lf 126451891093576) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 106507) (lf 3408225) (lf 1103509465208782916) (lf 106507)) (node (lf 2751766537) (lf 7822194192156302082076) (lf 2751766537) (lf 2751766537)) (node (lf 6376005711) (lf 918833285130944564) (lf 6376005711) (lf 6376005711)) (node (lf 66528037642341) (lf 9371999949413457674326) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7748434236364146507923) (lf 116557292929064) (lf 7969687068957837836296) (lf 7748434236364146507923)) (node (lf 1482931) (lf 837764092583575592) (lf 1482931) (lf 1482931)) (node (lf 1531272257522401300) (lf 102261292859450) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 140203773485263) (lf 1130507969201946632) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 119307817394313) (lf 119855828107354) (lf 7231979442191768993812) (lf 119307817394313)) (node (lf 11732696719620923834398) (lf 1144026463994478632) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123709622493337) (lf 963875880085143616) (lf 123709622493337) (lf 123709622493337)) (node (lf 69826438225983) (lf 1103503964429336596) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1597575) (lf 3440955) (lf 1130534359360454692) (lf 1597575)) (node (lf 1008911880453062800) (lf 1035911484024619032) (lf 8560199085085080240196) (lf 1008911880453062800)) (node (lf 99135754527523827993837576) (lf 1080958476085690412) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7181492323) (lf 1008918474770874444) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552966797) (lf 3424627) (lf 1130522267282505802) (lf 112711552966797)) (node (lf 129204227498147) (lf 8043618171436002656284) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714439) (lf 8265096207105371308084) (lf 16040714439) (lf 16040714439)) (node (lf 1925227) (lf 9371981937213971415130) (lf 1925227) (lf 1925227))) (node (node (lf 99516071190661) (lf 954862086109429812) (lf 7674593206973476683784) (lf 99516071190661)) (node (lf 1098977826827436180) (lf 954862082686615592) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48934106488855) (lf 963872582892437562) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175145169) (lf 1130534357481406472) (lf 16175145169) (lf 16175145169))) (node (node (lf 85232590831888008332066826) (lf 1080992562489983082) (lf 7305793441184017317910) (lf 85232590831888008332066826)) (node (lf 12953567392) (lf 1008926169741606952) (lf 12953567392) (lf 12953567392)) (node (lf 122610245066955) (lf 1144019866924908608) (lf 122610245066955) (lf 122610245066955)) (node (lf 3252619) (lf 1130514567211335702) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 1130534359494672422) (lf 10000343173)) (node (lf 15235113123) (lf 9371927857734559154200) (lf 8560289168072744091736) (lf 15235113123)) (node (lf 129207314784459) (lf 8634058105779951190060) (lf 129207314784459) (lf 129207314784459)) (node (lf 61029942616103) (lf 8265123246295321624660) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695879) (lf 3506559) (lf 1103509466550960216) (lf 1695879)) (node (lf 1433647) (lf 1035913683047874588) (lf 1433647) (lf 1433647)) (node (lf 123709085573325) (lf 8855419039062914973748) (lf 123709085573325) (lf 123709085573325)) (node (lf 876645) (lf 1080990361923141732) (lf 876645) (lf 876645))) (node (node (lf 10256777027746147745798) (lf 105562176553024) (lf 8560181037701221892104) (lf 10256777027746147745798)) (node (lf 8120705077) (lf 102262634922024) (lf 8120705077) (lf 8120705077)) (node (lf 118211661586583) (lf 9371981919621785370682) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056419) (lf 1103490769752735756) (lf 2056419) (lf 2056419))) (node (node (lf 18143888187405) (lf 918817891967893528) (lf 8560262112390119358490) (lf 18143888187405)) (node (lf 55530505183301) (lf 126451891093544) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832803997) (lf 1144026463994478664) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 1130496975293464602) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1368199) (lf 3490133) (lf 1130514569895690302) (lf 1368199)) (node (lf 1368103) (lf 864776894657396764) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 8043618184630142189620) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805189808295) (lf 8265123247394833252438) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14026940553) (lf 85770966990876) (lf 7969624018563054534664) (lf 14026940553)) (node (lf 16040583343) (lf 8634058096983858167836) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 8855491096656953032756) (lf 6107619411) (lf 6107619411)) (node (lf 110620845065368920025317422) (lf 1103458883646619656) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5972893719) (lf 112159246549068) (lf 8560027917512914272268) (lf 5972893719)) (node (lf 1414164371814563866) (lf 119852807815208) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66526426882121) (lf 7896125303430559924288) (lf 66526426882121) (lf 66526426882121)) (node (lf 17114783975) (lf 1130491477332590612) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228128799) (lf 7084360455804573614104) (lf 8560262115688654241824) (lf 4228128799)) (node (lf 98530627489893313900199942) (lf 8486313016404165951532) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140202833862871) (lf 119853479051336) (lf 140202833862871) (lf 140202833862871)) (node (lf 3375389) (lf 1130496975696117792) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548871) (lf 3244331) (lf 1130511269615927332) (lf 548871)) (node (lf 106113677893785) (lf 7822284261949826400280) (lf 8191327237512327004198) (lf 106113677893785)) (node (lf 48933166964745) (lf 864785693166534700) (lf 48933166964745) (lf 48933166964745)) (node (lf 123710025179345) (lf 1144042956669141064) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1155085) (lf 3391845) (lf 1103496271203270726) (lf 1155085)) (node (lf 1400875) (lf 8633850931400998748188) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 98962757976116) (lf 7449731147) (lf 7449731147)) (node (lf 66527500738601) (lf 1008926170010091610) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 46732801155093) (lf 126452897726504) (lf 7674566185375712411656) (lf 46732801155093)) (node (lf 1532083) (lf 954857684640038952) (lf 1532083) (lf 1532083)) (node (lf 121510330785941) (lf 1144016568389795898) (lf 121510330785941) (lf 121510330785941)) (node (lf 9372026984762366017742) (lf 1130512367248523272) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 972861642219094152) (lf 1053965467167572064) (lf 8191327227616722354196) (lf 972861642219094152)) (node (lf 12953575599) (lf 1053958868151468072) (lf 12953575599) (lf 12953575599)) (node (lf 119311374647448) (lf 963875881427320896) (lf 119311374647448) (lf 119311374647448)) (node (lf 140204310388927) (lf 1130488178931875862) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 873787397950718084) (lf 3244351) (lf 1103490771497566246) (lf 873787397950718084)) (node (lf 2885984291) (lf 918817893578801176) (lf 8560262135479863541828) (lf 2885984291)) (node (lf 58829979623499) (lf 918828888695078956) (lf 58829979623499) (lf 58829979623499)) (node (lf 15772442819) (lf 1035940072535146572) (lf 15772442819) (lf 15772442819))) (node (node (lf 918828892453732493) (lf 3408249) (lf 1130531063375659082) (lf 918828892453732493)) (node (lf 129205167022243) (lf 9371783744745506291740) (lf 129205167022243) (lf 129205167022243)) (node (lf 53331750412361) (lf 8855392017465150701620) (lf 53331750412361) (lf 53331750412361)) (node (lf 7181262891) (lf 1080983765390327898) (lf 7181262891) (lf 7181262891))) (node (node (lf 117108525670533) (lf 98965107015732) (lf 8781397851398063046664) (lf 117108525670533)) (node (lf 12013854871) (lf 98962757812264) (lf 12013854871) (lf 12013854871)) (node (lf 103367511432038939215151126) (lf 8634058113476532584506) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 811091) (lf 1103466580496564236) (lf 811091) (lf 811091))) (node (node (lf 120407060603027) (lf 139647037456504) (lf 8191246163922941165590) (lf 120407060603027)) (node (lf 5033746499) (lf 119854821228584) (lf 5033746499) (lf 5033746499)) (node (lf 9224371956933029675210) (lf 1053947873974894656) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3514795) (lf 1130522263792844822) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 3195211) (lf 1130512369530224682) (lf 11074117765)) (node (lf 55528357437477) (lf 1053925882802765848) (lf 55528357437477) (lf 55528357437477)) (node (lf 8634058124478226456770) (lf 1008900882584829996) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 108203214755541699262988326) (lf 1008922872817385556) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1140957193) (lf 810731504870522904) (lf 1103509466953613406) (lf 1140957193)) (node (lf 4228243495) (lf 918820092602056732) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 8634085131775761973300) (lf 123709085556881) (lf 123709085556881)) (node (lf 925773) (lf 1144042956669141092) (lf 925773) (lf 925773))) (node (node (lf 118207768879251) (lf 1053947874981527616) (lf 8560226073697495678984) (lf 118207768879251)) (node (lf 4362412057) (lf 954868679756480552) (lf 4362412057) (lf 4362412057)) (node (lf 9076798002144061571222) (lf 1080966173204283450) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1859763) (lf 1103496267310956556) (lf 1859763) (lf 1859763))) (node (node (lf 88521223397525) (lf 83569594925080) (lf 7231871362397781671968) (lf 88521223397525)) (node (lf 97926090784102505085681668) (lf 131949449314344) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690034775) (lf 1035944469373550664) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178773) (lf 1130512368456482842) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40134926016521) (lf 3424599) (lf 1130525565012131902) (lf 40134926016521)) (node (lf 10847144907794660253702) (lf 963856087935942684) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 112713566560397) (lf 864790089333997620) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076843046387410583718) (lf 9371927891819419615318) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1204243) (lf 954848891969896476) (lf 5682272789415183171592) (lf 1204243)) (node (lf 12953428113) (lf 8855446047466539712540) (lf 12953428113) (lf 12953428113)) (node (lf 14295916691) (lf 9372026952319524274228) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090855) (lf 1130485978969063432) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 5972893717) (lf 116557293060180) (lf 7453250294686092181516) (lf 5972893717)) (node (lf 105015911211163) (lf 128649974579240) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769429) (lf 918839885153534016) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023655) (lf 1130494775867523092) (lf 2023655) (lf 2023655))) (node (node (lf 6375596059) (lf 7896017195049270280216) (lf 8560172045895129923620) (lf 6375596059)) (node (lf 118211393151171) (lf 9371756731943835041836) (lf 118211393151171) (lf 118211393151171)) (node (lf 140202699612367) (lf 1144034160575987784) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522845) (lf 1130514567882424352) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548899) (lf 3473717) (lf 1130514568150859812) (lf 548899)) (node (lf 123708011454621) (lf 8633941001194523066392) (lf 8560262121186212380714) (lf 123708011454621)) (node (lf 44535120437257) (lf 9371810775139363586092) (lf 44535120437257) (lf 44535120437257)) (node (lf 123709622460577) (lf 8855392030659290234956) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 81000834017446539126980612) (lf 3162479) (lf 1130525565549002822) (lf 81000834017446539126980612)) (node (lf 58827831894059) (lf 7896017197248293535772) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 98964100153396) (lf 14027448523) (lf 14027448523)) (node (lf 62129453998121) (lf 1008926171352268890) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 86321931657363) (lf 139647037456424) (lf 6125057697579801018376) (lf 86321931657363)) (node (lf 12550824083) (lf 94564711235624) (lf 12550824083) (lf 12550824083)) (node (lf 121510330671253) (lf 918836586618650682) (lf 121510330671253) (lf 121510330671253)) (node (lf 9372026984762097385646) (lf 1130517864806744072) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 32437673631771) (lf 128651921014884) (lf 7305631311597431685142) (lf 32437673631771)) (node (lf 17114325179) (lf 981902372551442472) (lf 17114325179) (lf 17114325179)) (node (lf 52232909840411) (lf 981890279936835648) (lf 52232909840411) (lf 52232909840411)) (node (lf 1148555360443678910) (lf 1103473178237517846) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 1103496269055787046) (lf 2483101701)) (node (lf 11208532131) (lf 954846690597830680) (lf 8191327255104513048646) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 9371864818334892130348) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047258181) (lf 1080976068808933452) (lf 7047258181) (lf 7047258181))) (node (node (lf 385035) (lf 3506553) (lf 1103503968455868496) (lf 385035)) (node (lf 1053944578930204834) (lf 864776897073512476) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 62128917192781) (lf 963869283015376948) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407411962027) (lf 1080987063388242016) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7822122132367603810436) (lf 1144013270459334708) (lf 7305793433487435923464) (lf 7822122132367603810436)) (node (lf 104465551376534) (lf 98964099989544) (lf 104465551376534) (lf 104465551376534)) (node (lf 119311441748119) (lf 8634085135074296856634) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056437) (lf 1103472078054785036) (lf 2056437) (lf 2056437))) (node (node (lf 119857237680274) (lf 8264843990133075312664) (lf 7674566195271317061658) (lf 119857237680274)) (node (lf 15235326147) (lf 1080987063388209192) (lf 15235326147) (lf 15235326147)) (node (lf 15101305051) (lf 954875276826345544) (lf 15101305051) (lf 15101305051)) (node (lf 3260681) (lf 1103512760656707606) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221798021) (lf 3178833) (lf 1103500667370799146) (lf 13221798021)) (node (lf 88255274378863047984037892) (lf 8855491081263790243864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053962173263995074) (lf 1144008871808630828) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 135805324288199) (lf 1144030862041186388) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5435957257) (lf 954846692946640920) (lf 5534653800828964536328) (lf 5435957257)) (node (lf 1433767) (lf 954848889621086236) (lf 1433767) (lf 1433767)) (node (lf 1008921229322190992) (lf 1053941275965554740) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 630829) (lf 1053968764695822438) (lf 630829) (lf 630829))) (node (node (lf 1253401) (lf 116557292929096) (lf 8560289124092278980616) (lf 1253401)) (node (lf 1405158271601672216) (lf 105559827677224) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 1777753) (lf 963875879145504832) (lf 1777753) (lf 1777753)) (node (lf 2007221) (lf 1130525561656688652) (lf 2007221) (lf 2007221))) (node (node (lf 121506840682645) (lf 1143997876691861528) (lf 8781397864592202580000) (lf 121506840682645)) (node (lf 116561924366530) (lf 7084360466799689891884) (lf 116561924366530) (lf 116561924366530)) (node (lf 69825364451415) (lf 981902372551442504) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227927) (lf 1130522264061280282) (lf 3227927) (lf 3227927)))) (node (node (node (lf 79791760605864921497911300) (lf 3440987) (lf 1130512371275055172) (lf 79791760605864921497911300)) (node (lf 15503581351) (lf 1053928081825529884) (lf 15503581351) (lf 15503581351)) (node (lf 990906280989769924) (lf 8043645206227906461748) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 66527500755045) (lf 1053959967663226966) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10134659219) (lf 1053928081825431559) (lf 7231799291609604079624) (lf 10134659219)) (node (lf 105564794618000) (lf 85769960849436) (lf 105564794618000) (lf 105564794618000)) (node (lf 14698569923) (lf 864793389747929146) (lf 14698569923) (lf 14698569923)) (node (lf 140203907735783) (lf 1130491476527284232) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 88520954929301) (lf 1144030862645379156) (lf 7674737324360576057356) (lf 88520954929301)) (node (lf 1126004372998013082) (lf 954875276826345512) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66526426865689) (lf 954868680830386240) (lf 66526426865689) (lf 66526426865689)) (node (lf 2089211) (lf 1103489670777962516) (lf 2089211) (lf 2089211))) (node (node (lf 1318945) (lf 8633886957998994522136) (lf 8560262117887677497380) (lf 1318945)) (node (lf 1035941177349128326) (lf 7822257251347178405932) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1144037465621479630) (lf 1144037459110920264) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3277089) (lf 1103503965234642976) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335429) (lf 3227961) (lf 1130525563267301412) (lf 1335429)) (node (lf 123708011454609) (lf 954846689523990552) (lf 7674737355146901635140) (lf 123708011454609)) (node (lf 57730333810761) (lf 981879282807144492) (lf 57730333810761) (lf 57730333810761)) (node (lf 1013431976446263456) (lf 963882478497087564) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 112711552868493) (lf 3309935) (lf 1130534361642156102) (lf 112711552868493)) (node (lf 90068884532267569981440010) (lf 8855247889082935050268) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 8633995059783214399540) (lf 13893198023) (lf 13893198023)) (node (lf 16108036326) (lf 119854821310554) (lf 16108036326) (lf 16108036326))) (node (node (lf 117110136283283) (lf 837768495797583924) (lf 6272640657369000624136) (lf 117110136283283)) (node (lf 1387137825643986964) (lf 1144008871808172072) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9003002017000365523092) (lf 954865383637680186) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856913489) (lf 1130525561388253192) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 50029859659795) (lf 8053882891) (lf 6272640665065582018582) (lf 50029859659795)) (node (lf 1581121) (lf 1053959967663112232) (lf 1581121) (lf 1581121)) (node (lf 1558295504352788506) (lf 1008911877701107776) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3187075) (lf 1130507970141470742) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 1103503965637296166) (lf 4630618117)) (node (lf 11476983971) (lf 8634040080386325397528) (lf 8560262138778398425162) (lf 11476983971)) (node (lf 120410416455883) (lf 954857687056285740) (lf 120410416455883) (lf 120410416455883)) (node (lf 13134550210374361710628) (lf 963886875201421396) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1187975) (lf 3359103) (lf 1103512764549021776) (lf 1187975)) (node (lf 11611234445) (lf 918820090991411228) (lf 11611234445) (lf 11611234445)) (node (lf 101553901283135817486237712) (lf 963869284357554228) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1126030764498763946) (lf 1053965466160939104) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 7822230220957885309060) (lf 1053944574500093959) (lf 8560172030501967134728) (lf 7822230220957885309060)) (node (lf 135252682260630) (lf 963872580610506792) (lf 135252682260630) (lf 135252682260630)) (node (lf 119311441649815) (lf 102262635266106) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056439) (lf 1103475376589717516) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 774702701744554008) (lf 7674593216869081333786) (lf 1286173)) (node (lf 14161633475) (lf 131948912345128) (lf 14161633475) (lf 14161633475)) (node (lf 15101305045) (lf 112156897542216) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 1103472078994309146) (lf 3244301) (lf 3244301)))) (node (node (node (lf 319495) (lf 3375445) (lf 1130531061228175402) (lf 319495)) (node (lf 94569074278532) (lf 1143997876692516888) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436448843) (lf 9371999926323713490988) (lf 5436448843) (lf 5436448843)) (node (lf 127008828350631) (lf 1053958869091172436) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187981) (lf 1035911486239457304) (lf 7231754255613330292744) (lf 1187981)) (node (lf 12819226795) (lf 8265105201110486532124) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898653840) (lf 8634112153373526245428) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 69826572574823) (lf 1080992561483350122) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 18143619768329) (lf 128651921014856) (lf 6125039685380314759180) (lf 18143619768329)) (node (lf 1531963) (lf 1144019866924613672) (lf 1531963) (lf 1531963)) (node (lf 48934106603545) (lf 1053947873035092032) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147479) (lf 1103464382010146836) (lf 8121147479) (lf 8121147479))) (node (node (lf 990878240020267148) (lf 7822194189957278826520) (lf 8191246169420499304480) (lf 990878240020267148)) (node (lf 954875284410613892) (lf 7896017206044386557996) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123710025195735) (lf 1053959967663112264) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162395) (lf 1103472079396962336) (lf 3162395) (lf 3162395)))) (node (node (node (lf 684626317392527492) (lf 3162463) (lf 1103500669115629636) (lf 684626317392527492)) (node (lf 57727112241189) (lf 6641602571436743295004) (lf 57727112241189) (lf 57727112241189)) (node (lf 990906280989720716) (lf 8633941016587685855284) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 62129454243881) (lf 1035945570093285462) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10403111059) (lf 98965106622504) (lf 8559964864919107715080) (lf 10403111059)) (node (lf 131954281644176) (lf 1053928082765594652) (lf 131954281644176) (lf 131954281644176)) (node (lf 48933972369477) (lf 918836583665827898) (lf 48933972369477) (lf 48933972369477)) (node (lf 140203907735727) (lf 1130494775062216712) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 119307817394327) (lf 117656804851798) (lf 5903633724897170210836) (lf 119307817394327)) (node (lf 69823216705583) (lf 112156897542184) (lf 69823216705583) (lf 69823216705583)) (node (lf 66526426767385) (lf 954868682172563520) (lf 66526426767385) (lf 66526426767385)) (node (lf 2056413) (lf 1130514567077117972) (lf 2056413) (lf 2056413))) (node (node (lf 53330676293657) (lf 837753098406936600) (lf 7674728331454972461094) (lf 53330676293657)) (node (lf 44535120453701) (lf 837764096744439852) (lf 44535120453701) (lf 44535120453701)) (node (lf 53332690018385) (lf 8053882952) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260709) (lf 1130534359092019232) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 1103486373316771876) (lf 155653)) (node (lf 87046201075363972919787536) (lf 8855274908481676066840) (lf 7969903258232626429990) (lf 87046201075363972919787536)) (node (lf 57729796874311) (lf 7896071249239915102252) (lf 57729796874311) (lf 57729796874311)) (node (lf 12986944728738332016672) (lf 1144040757645852744) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 221195) (lf 3440993) (lf 1103512763743715396) (lf 221195)) (node (lf 7046766629) (lf 7895981168451274506268) (lf 7046766629) (lf 7046766629)) (node (lf 7449747535) (lf 954862082686779444) (lf 7449747535) (lf 7449747535)) (node (lf 62129454227529) (lf 1080981566367072342) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1220629) (lf 117656804573224) (lf 6125039683181291503624) (lf 1220629)) (node (lf 12550840499) (lf 864785690750451752) (lf 12550840499) (lf 12550840499)) (node (lf 119311307530437) (lf 1035930175722291258) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203773485231) (lf 1103489669972656136) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 720660063086346376) (lf 1144034161180262490) (lf 8191246162823429537812) (lf 720660063086346376)) (node (lf 11732696719070832476190) (lf 963886874261880872) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123159866687700) (lf 8486466149786613104704) (lf 123159866687700) (lf 123159866687700)) (node (lf 1720444884563640414) (lf 1103509461987557396) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1335443) (lf 3506491) (lf 1130496976098770982) (lf 1335443)) (node (lf 1008911880453030032) (lf 1053925882802536472) (lf 7969930296323065118788) (lf 1008911880453030032)) (node (lf 1663051) (lf 94566053642284) (lf 1663051) (lf 1663051)) (node (lf 15772475619) (lf 1053954470105088076) (lf 15772475619) (lf 15772475619))) (node (node (lf 774704907479523460) (lf 3506547) (lf 1103503968053215306) (lf 774704907479523460)) (node (lf 129205167038635) (lf 8264979100320919928860) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040845519) (lf 954862083760619572) (lf 16040845519) (lf 16040845519)) (node (lf 7449960547) (lf 8855491117547673960538) (lf 7449960547) (lf 7449960547))) (node (node (lf 117108257235077) (lf 963869285364187188) (lf 7969741112153366380552) (lf 117108257235077)) (node (lf 134152566636692) (lf 963869282075574312) (lf 134152566636692) (lf 134152566636692)) (node (lf 47834326425623) (lf 9371909862027747311674) (lf 47834326425623) (lf 47834326425623)) (node (lf 132507124957392) (lf 1103463281961631756) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 85232590957989897477251082) (lf 128651921129578) (lf 7674728322658879438870) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 119853479051304) (lf 1597507) (lf 1597507)) (node (lf 122610245066907) (lf 1035933475465379904) (lf 122610245066907) (lf 122610245066907)) (node (lf 3285391) (lf 1103496267982045206) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 1130507971483648042) (lf 11074084997)) (node (lf 8338730055520019054755) (lf 1008889886126374936) (lf 8781650096957661364312) (lf 8338730055520019054755)) (node (lf 120410416439491) (lf 981879284820557868) (lf 120410416439491) (lf 120410416439491)) (node (lf 57731273252903) (lf 8634058127770183745620) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695919) (lf 3539327) (lf 1130531064315183192) (lf 1695919)) (node (lf 3154468903) (lf 1053928081825792028) (lf 3154468903) (lf 3154468903)) (node (lf 132505178595533) (lf 981883682867068980) (lf 132505178595533) (lf 132505178595533)) (node (lf 876621) (lf 126451891093604) (lf 876621) (lf 876621))) (node (node (lf 10256777031044749778950) (lf 963875882433953856) (lf 7674755336560062316552) (lf 10256777031044749778950)) (node (lf 3557105689) (lf 1144016568389681192) (lf 3557105689) (lf 3557105689)) (node (lf 122609976533143) (lf 8855491099955487916090) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056403) (lf 1130512367516958732) (lf 2056403) (lf 2056403))) (node (node (lf 1279039888305635348) (lf 954846689523728408) (lf 8560289133987883630618) (lf 1279039888305635348)) (node (lf 55531042054213) (lf 1080992560946429992) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832738461) (lf 963886874261880904) (lf 14832738461) (lf 14832738461)) (node (lf 3260687) (lf 1130507970409906202) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1630343) (lf 3539285) (lf 1130517868430622782) (lf 1630343)) (node (lf 10846892702916925472774) (lf 85766739132444) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 114912724082885) (lf 837768493448773684) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870068535266394310) (lf 981902373222563926) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1319057) (lf 774704900767711239) (lf 8559919828922833928200) (lf 1319057)) (node (lf 12953444525) (lf 981870488727535644) (lf 12953444525) (lf 12953444525)) (node (lf 14430150867) (lf 1053941276905127988) (lf 14430150867) (lf 14430150867)) (node (lf 110621361578709332567638062) (lf 1130480481410842632) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 18143619751945) (lf 112159246712908) (lf 7231871351402665394188) (lf 18143619751945)) (node (lf 1414162721943142426) (lf 123151745351720) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 48934106505241) (lf 918839883811356736) (lf 48934106505241) (lf 48934106505241)) (node (lf 17114783959) (lf 1103472078591655956) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375612447) (lf 810731500642664472) (lf 7674593222366639472676) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 8633886968994110799916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140202833862863) (lf 1035947767908483144) (lf 140202833862863) (lf 140202833862863)) (node (lf 3391773) (lf 1130507970812559392) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548875) (lf 3309867) (lf 1103490771363348516) (lf 548875)) (node (lf 123705863938201) (lf 7896071238244798824472) (lf 8560262118987189125158) (lf 123705863938201)) (node (lf 57729259986953) (lf 8633941012189639344172) (lf 57729259986953) (lf 57729259986953)) (node (lf 123710025179297) (lf 131949449314376) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 42334217805837) (lf 3457381) (lf 1130517868967493702) (lf 42334217805837)) (node (lf 58827026571307) (lf 774704905868115996) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989319) (lf 1035926877187407924) (lf 6375989319) (lf 6375989319)) (node (lf 57731139051561) (lf 8486511200076538052698) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 46732801187861) (lf 128649974317063) (lf 7969714090555602108424) (lf 46732801187861)) (node (lf 1466531) (lf 963864884028997672) (lf 1466531) (lf 1466531)) (node (lf 117112149942421) (lf 8043699252721969889338) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372026984762366017710) (lf 1103492968507588616) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 972865490711134344) (lf 123154362990688) (lf 8560262109091584475156) (lf 972865490711134344)) (node (lf 17114341567) (lf 1080980466318344232) (lf 17114341567) (lf 17114341567)) (node (lf 123159866687640) (lf 9371909865326282195008) (lf 123159866687640) (lf 123159866687640)) (node (lf 140204310257855) (lf 1103469879702585366) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1089541) (lf 3277119) (lf 1130512369261789222) (lf 1089541)) (node (lf 2886000675) (lf 918817894920978456) (lf 8781695121958818873412) (lf 2886000675)) (node (lf 58829979639883) (lf 8633995055385167888428) (lf 58829979639883) (lf 58829979639883)) (node (lf 15772442787) (lf 8855491109851092566092) (lf 15772442787) (lf 15772442787))) (node (node (lf 253969) (lf 3424633) (lf 1103512764146368586) (lf 253969)) (node (lf 837765199746654370) (lf 864776895194464284) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 53331750395977) (lf 954862085102796852) (lf 53331750395977) (lf 53331750395977)) (node (lf 61030076604459) (lf 9372026973210245202010) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117110136348821) (lf 1035926879402246196) (lf 7969759126551875895304) (lf 117110136348821)) (node (lf 12819161239) (lf 1035926877187244072) (lf 12819161239) (lf 12819161239)) (node (lf 103367511432038939215052822) (lf 8855419042361449857082) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 679987) (lf 1130488178260787212) (lf 679987) (lf 679987))) (node (node (lf 120409073885339) (lf 702645107438092312) (lf 8191327228716233981974) (lf 120409073885339)) (node (lf 13356277955) (lf 1144034160575987752) (lf 13356277955) (lf 13356277955)) (node (lf 9224371956933029675162) (lf 9371999937318829768768) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178761) (lf 1130525562327777302) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3244363) (lf 1130514568553513002) (lf 13221601413)) (node (lf 55528894308389) (lf 1080947480969642008) (lf 55528894308389) (lf 55528894308389)) (node (lf 981897982156300482) (lf 1053936877919043628) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 128108608643239) (lf 1053958868151599188) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 2214731789) (lf 837753102634795032) (lf 1130531064717836382) (lf 2214731789)) (node (lf 7449468967) (lf 8486421093999130017820) (lf 7449468967) (lf 7449468967)) (node (lf 132505178579089) (lf 8855446060660679245876) (lf 132505178579089) (lf 132505178579089)) (node (lf 925741) (lf 131949449314404) (lf 925741) (lf 925741))) (node (node (lf 14429659287) (lf 105562176946240) (lf 8191327221019652587528) (lf 14429659287)) (node (lf 8120705065) (lf 963875879145439272) (lf 8120705065) (lf 8120705065)) (node (lf 9076770979996205891734) (lf 9372026955618059157562) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1728691) (lf 1130517865075179532) (lf 1728691) (lf 1728691))) (node (node (lf 88521223397517) (lf 1053925882802274328) (lf 7453232291282698944544) (lf 88521223397517)) (node (lf 97926681079912863791333380) (lf 1144046255204073512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69825498701915) (lf 1053958868151468104) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277077) (lf 1130514567479771162) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40134926082057) (lf 3490135) (lf 1130531062570352702) (lf 40134926082057)) (node (lf 10847144907794593103878) (lf 981870486713860124) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793849485) (lf 7527136372163099492404) (lf 121509793849485) (lf 121509793849485)) (node (lf 9076870068535266164902) (lf 1008923970986836054) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1543675923) (lf 963856091224653852) (lf 5903633718300100444168) (lf 1543675923)) (node (lf 16174817453) (lf 1008892086491807772) (lf 16174817453) (lf 16174817453)) (node (lf 14698602707) (lf 1144013269855305780) (lf 14698602707) (lf 14698602707)) (node (lf 140203907735787) (lf 1103466580228128776) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2214797321) (lf 1035944471588290644) (lf 7674611223571009454092) (lf 2214797321)) (node (lf 102816351084699) (lf 131948912115752) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287332377) (lf 9371864829330008408128) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023639) (lf 1130496974890811412) (lf 2023639) (lf 2023639))) (node (node (lf 4228112407) (lf 8043591147639215128600) (lf 8560181053094384680996) (lf 4228112407)) (node (lf 127008023044291) (lf 7084387488397454164012) (lf 127008023044291) (lf 127008023044291)) (node (lf 140202699579599) (lf 123152013983816) (lf 140202699579599) (lf 140202699579599)) (node (lf 3178785) (lf 1103496268653133856) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506485) (lf 1103496268921569316) (lf 77978150488493595035746308)) (node (lf 106113677861009) (lf 864774699392434200) (lf 8781695107665167712298) (lf 106113677861009)) (node (lf 57730333745221) (lf 918828887084433452) (lf 57730333745221) (lf 57730333745221)) (node (lf 1013431976714764496) (lf 954875279242330188) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 112709673787525) (lf 3211631) (lf 1103509465343000646) (lf 112709673787525)) (node (lf 90067113590792198824411146) (lf 8043591149838238384156) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14027448519) (lf 7822338320538517733428) (lf 14027448519) (lf 14027448519)) (node (lf 66527500509225) (lf 9371954915616207143002) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 99516071190675) (lf 810742499986800684) (lf 7674584199774221926408) (lf 99516071190675)) (node (lf 1482805) (lf 1053936877918584872) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 9371864826031473524794) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9372022478413690945710) (lf 1103500665089097736) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 50029859676187) (lf 131950455947364) (lf 7969714098252183502870) (lf 50029859676187)) (node (lf 140200551866543) (lf 1008923970718318632) (lf 140200551866543) (lf 140200551866543)) (node (lf 1558297154224275530) (lf 9371927879724791709760) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1148555360443547838) (lf 1130494776001740822) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 1130517866820010022) (lf 4630585349)) (node (lf 11476967587) (lf 8634031073187070640152) (lf 8560262136579375169606) (lf 11476967587)) (node (lf 99740291233317385855918090) (lf 7896161321232462676012) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7047258149) (lf 1144026463994839116) (lf 7047258149) (lf 7047258149))) (node (node (lf 385055) (lf 3187075) (lf 1130525566220091472) (lf 385055)) (node (lf 1053944579064422562) (lf 8633941003393546321948) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62128917192777) (lf 8486466143189543338036) (lf 62128917192777) (lf 62128917192777)) (node (lf 131407411765419) (lf 123153356193888) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7822230220957885309074) (lf 954865384644313146) (lf 7453367386077380771848) (lf 7822230220957885309074)) (node (lf 135252682358950) (lf 1144013269854748712) (lf 135252682358950) (lf 135252682358950)) (node (lf 122610110881991) (lf 9371954898024021098554) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007267) (lf 1130493675819008012) (lf 2007267) (lf 2007267))) (node (node (lf 119859250954395) (lf 702645111464624152) (lf 6272640667264605274138) (lf 119859250954395)) (node (lf 13624729795) (lf 123153356161064) (lf 13624729795) (lf 13624729795)) (node (lf 14832853205) (lf 963882476215304264) (lf 14832853205) (lf 14832853205)) (node (lf 3326217) (lf 1130534358420930582) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3211601) (lf 1130522265135022122) (lf 1105927)) (node (lf 99517413499043) (lf 1053925883742339096) (lf 99517413499043) (lf 99517413499043)) (node (lf 1053962173398212802) (lf 1035922480349102124) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 128108608413863) (lf 8855473099850629562452) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436088337) (lf 963853892201398296) (lf 5682227753418909384712) (lf 5436088337)) (node (lf 1564847) (lf 8634031075386093895708) (lf 1564847) (lf 1564847)) (node (lf 1080978823360118928) (lf 1080962874132430900) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1957999) (lf 9371999958209550696550) (lf 1957999) (lf 1957999))) (node (node (lf 18143619768341) (lf 117656804573256) (lf 8781695088973470040072) (lf 18143619768341)) (node (lf 1405189058732654616) (lf 1035933474257109032) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 53332287348821) (lf 981890277923422272) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 1103509461450686476) (lf 2023543) (lf 2023543))) (node (node (lf 720662262378037388) (lf 6641602569237720039448) (lf 7305793446681575456800) (lf 720662262378037388)) (node (lf 954875284410613892) (lf 810742495758942252) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69825364451359) (lf 1008923970718318664) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277079) (lf 1130525562596212762) (lf 3277079) (lf 3277079)))) (node (node (node (lf 79791760605869319544422404) (lf 3473755) (lf 1103492972534120516) (lf 79791760605869319544422404)) (node (lf 1035923583015338118) (lf 1080949679992406044) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936861435992506508) (lf 8265006135112823734324) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 57731273498697) (lf 1080981565830103126) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10403094675) (lf 1053928083772227612) (lf 7305586267904576503816) (lf 10403094675)) (node (lf 131954281660588) (lf 1144000075715608604) (lf 131954281660588) (lf 131954281660588)) (node (lf 14698569875) (lf 8633941019886220738618) (lf 14698569875) (lf 14698569875)) (node (lf 132507192058063) (lf 1103472077786349576) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84122774184073) (lf 981902375571374166) (lf 8560181039900245147660) (lf 84122774184073)) (node (lf 1126002723126591642) (lf 963882476215304232) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66526963769417) (lf 8486457142587358347328) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056427) (lf 1103490770289606676) (lf 2056427) (lf 2056427))) (node (node (lf 35736342732825) (lf 8855247886883911794712) (lf 8560289139485441769508) (lf 35736342732825)) (node (lf 1035945575395639430) (lf 8043618180232095678508) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1144037465621446862) (lf 126450683117640) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3326241) (lf 1130525562998865952) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 1103509463061299236) (lf 1597573)) (node (lf 864779649611399312) (lf 963853888912949272) (lf 7969885260326791331908) (lf 864779649611399312)) (node (lf 48933703852041) (lf 1008900880974020652) (lf 48933703852041) (lf 48933703852041)) (node (lf 1013430876934635680) (lf 981896877006602316) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 95118293049477) (lf 3482023) (lf 1103496271471706186) (lf 95118293049477)) (node (lf 102816082665643) (lf 810733702887145500) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 8855355988668131672116) (lf 14966972619) (lf 14966972619)) (node (lf 1908966) (lf 1144034160576069722) (lf 1908966) (lf 1908966))) (node (node (lf 86321931657349) (lf 864790093561856052) (lf 7231871349203642138632) (lf 86321931657349)) (node (lf 99517816152213) (lf 864790088797028392) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834291348) (lf 8043744288718243676218) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192074449) (lf 1103509461182251016) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 50031738740763) (lf 126452897874022) (lf 7453232285785140805654) (lf 50031738740763)) (node (lf 4362592289) (lf 1080981565829988392) (lf 4362592289) (lf 4362592289)) (node (lf 12765570287405265141786) (lf 1053947873035321408) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195139) (lf 1103489670912180246) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 1130525563401519142) (lf 2483200005)) (node (lf 12013854883) (lf 963853891194765336) (lf 8191327260602071187536) (lf 12013854883)) (node (lf 129206509478091) (lf 8634040091381441675308) (lf 129206509478091) (lf 129206509478091)) (node (lf 1892455) (lf 8634040113371674230868) (lf 1892455) (lf 1892455))) (node (node (lf 1433745) (lf 3383707) (lf 1130534362313244752) (lf 1433745)) (node (lf 95119232770189) (lf 981870486714122268) (lf 95119232770189) (lf 95119232770189)) (node (lf 101553901350691461298487312) (lf 9371909858729212428340) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1126030764498567338) (lf 9371999954911015813216) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1237015) (lf 1053944576446644282) (lf 7674737322161552801800) (lf 1237015)) (node (lf 1107989973884518550) (lf 981886979388424232) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 135804250415255) (lf 1144016568390025274) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023651) (lf 1130496974353940492) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236565) (lf 810731499300388888) (lf 8781397861293667696666) (lf 18143888236565)) (node (lf 15235375299) (lf 8053882920) (lf 15235375299) (lf 15235375299)) (node (lf 15101305037) (lf 1053954470104891464) (lf 15101305037) (lf 15101305037)) (node (lf 3326221) (lf 1130493676758532122) (lf 3326221) (lf 3326221)))) (node (node (node (lf 581639) (lf 3391829) (lf 1130534359763107882) (lf 581639)) (node (lf 98967120789636) (lf 774704900767809564) (lf 98967120789636) (lf 98967120789636)) (node (lf 44535388921869) (lf 1080958476622889004) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805726941383) (lf 9371999948313946046548) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14026940557) (lf 1053925882802143243) (lf 7305541231908302716936) (lf 14026940557)) (node (lf 16040452267) (lf 963856090218020892) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 8855473082258443518004) (lf 1728595) (lf 1728595)) (node (lf 69826438324327) (lf 9372026982006338224234) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 2214797335) (lf 9060679752) (lf 6272613637970259607564) (lf 2214797335)) (node (lf 34638576050203) (lf 112155286896680) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348809) (lf 1080969471201968192) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800679) (lf 1130485979774369812) (lf 8523800679) (lf 8523800679))) (node (node (lf 990879889489035404) (lf 774702705502683160) (lf 8560181050895361425440) (lf 990879889489035404)) (node (lf 116561924366468) (lf 8043591158634331406380) (lf 116561924366468) (lf 116561924366468)) (node (lf 123710025195727) (lf 117655797940296) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195163) (lf 1130493677161185312) (lf 3195163) (lf 3195163)))) (node (node (node (lf 79174032212100) (lf 3277151) (lf 1130522266879852612) (lf 79174032212100)) (node (lf 2751782921) (lf 6862963500321660567580) (lf 2751782921) (lf 2751782921)) (node (lf 1695823) (lf 8855301945472603127860) (lf 1695823) (lf 1695823)) (node (lf 66527500755017) (lf 9371981935014948159574) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14161207443) (lf 105562176487464) (lf 5903651732698609958920) (lf 14161207443)) (node (lf 1466419) (lf 9371999917527620468764) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 954865381221662778) (lf 48933972254741) (lf 48933972254741)) (node (lf 140203773485287) (lf 1103475376321282056) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 119307280507017) (lf 1144031962157006934) (lf 7969669061156398088212) (lf 119307280507017)) (node (lf 69823216705567) (lf 1053954470104891432) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709622509781) (lf 9371900858127027437632) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007261) (lf 1103496267847827476) (lf 2007261) (lf 2007261))) (node (node (lf 87045020344130017658339344) (lf 7527109335172172431384) (lf 7969876236634862157862) (lf 87045020344130017658339344)) (node (lf 48933166964805) (lf 9371783753541599313964) (lf 48933166964805) (lf 48933166964805)) (node (lf 53332689952801) (lf 139646433263688) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162407) (lf 1103473179177041956) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 1130507971080994852) (lf 286725)) (node (lf 87046201075363972785569808) (lf 864774696171208728) (lf 7969930279830390702118) (lf 87046201075363972785569808)) (node (lf 44535120453641) (lf 8043645201829859950636) (lf 44535120453641) (lf 44535120453641)) (node (lf 1585320401054597152) (lf 1080992560946430024) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 352267) (lf 3490145) (lf 1130534361507938372) (lf 352267)) (node (lf 57727112224777) (lf 8043555121041219354652) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302214727) (lf 963869282075738164) (lf 5302214727) (lf 5302214727)) (node (lf 62129454227497) (lf 9372026971011221946454) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 29139004497941) (lf 123154362794024) (lf 7231844327605877866504) (lf 29139004497941)) (node (lf 12148170915) (lf 94562832187432) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530389) (lf 1053944574500208698) (lf 119311307530389) (lf 119311307530389)) (node (lf 140203773452495) (lf 1130511267736879112) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7969714099905612644488) (lf 123154362826848) (lf 7969930269934786052116) (lf 7969714099905612644488)) (node (lf 12953575611) (lf 1008922871206674472) (lf 12953575611) (lf 12953575611)) (node (lf 1008925627905638552) (lf 8634040102376557953088) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1720444884563640382) (lf 1130534358286712852) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1597587) (lf 3522875) (lf 1130507971215212582) (lf 1597587)) (node (lf 1335331) (lf 83570937364504) (lf 8560226106682844512324) (lf 1335331)) (node (lf 50033081294923) (lf 8043699245025388494892) (lf 50033081294923) (lf 50033081294923)) (node (lf 15504007363) (lf 1080976068271964236) (lf 15504007363) (lf 15504007363))) (node (node (lf 918820095555379332) (lf 3252619) (lf 1130525565817438282) (lf 918820095555379332)) (node (lf 102816082649251) (lf 8633913981795782049820) (lf 102816082649251) (lf 102816082649251)) (node (lf 8781650092566125297862) (lf 8486457135990288580660) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449960523) (lf 1053962167626055770) (lf 7449960523) (lf 7449960523))) (node (node (lf 117110136316053) (lf 981883683873701940) (lf 8191102041038283653128) (lf 117110136316053)) (node (lf 12819259559) (lf 981883680853491752) (lf 12819259559) (lf 12819259559)) (node (lf 52232641372183) (lf 8265123232001670463546) (lf 52232641372183) (lf 52232641372183)) (node (lf 974931) (lf 1130484879725854732) (lf 974931) (lf 974931))) (node (node (lf 85232590957989897410068490) (lf 1144042957273284714) (lf 7674737329858134196246) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 1053962166686400552) (lf 4765294659) (lf 4765294659)) (node (lf 122610245001371) (lf 9371981922920320254016) (lf 122610245001371) (lf 122610245001371)) (node (lf 3318163) (lf 1130517865746268182) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 3457353) (lf 1103489672254357546) (lf 13221568645)) (node (lf 1351717) (lf 8634085116382599184408) (lf 8781695132953935151192) (lf 1351717)) (node (lf 129207314800843) (lf 1008900881242652716) (lf 129207314800843) (lf 129207314800843)) (node (lf 61029808136231) (lf 1008922871475208276) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 113261375783046) (lf 702645113813434392) (lf 1103512765085892696) (lf 113261375783046)) (node (lf 4228243499) (lf 85769960620060) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353743) (lf 9371927873127721943092) (lf 132506252353743) (lf 132506252353743)) (node (lf 876589) (lf 1080992560946430052) (lf 876589) (lf 876589))) (node (node (lf 10256777031044682629126) (lf 981890280943468608) (lf 7969903241739952013320) (lf 10256777031044682629126)) (node (lf 8120606761) (lf 105557948629032) (lf 8120606761) (lf 8120606761)) (node (lf 9076798002144061571270) (lf 1053944575440011322) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056371) (lf 1103492968776024076) (lf 2056371) (lf 2056371))) (node (node (lf 1279039888305635340) (lf 963853888912687128) (lf 8560027928508030550048) (lf 1279039888305635340)) (node (lf 46734143692805) (lf 128650914381864) (lf 46734143692805) (lf 46734143692805)) (node (lf 8265136760400524181660) (lf 1008922871206674504) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3293455) (lf 1103489671180615706) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122313) (lf 3359063) (lf 1103500668712976446) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 918820090991149084) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301387) (lf 8633913994989921583156) (lf 121510062301387) (lf 121510062301387)) (node (lf 9076870068535266394278) (lf 8634058128869695373398) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14027071633) (lf 774704900767711243) (lf 6124985639985762959368) (lf 14027071633)) (node (lf 16174669997) (lf 1008892085149630492) (lf 16174669997) (lf 16174669997)) (node (lf 14698586323) (lf 9371999930721760002100) (lf 14698586323) (lf 14698586323)) (node (lf 110621361578709332299202606) (lf 1103463281693196296) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 2214797333) (lf 963886877550231636) (lf 7674593209172499939340) (lf 2214797333)) (node (lf 105015911276715) (lf 6711476264) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526426882073) (lf 8633995066380284166208) (lf 66526426882073) (lf 66526426882073)) (node (lf 2089207) (lf 1130493676355878932) (lf 2089207) (lf 2089207))) (node (node (lf 2080595991) (lf 7527082313574408159256) (lf 8560036937906308562980) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 8855247897879028072492) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 122610245099727) (lf 1053962166686400584) (lf 122610245099727) (lf 122610245099727)) (node (lf 3440925) (lf 1103489671583268896) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 286739) (lf 3375413) (lf 1130512369127571492) (lf 286739)) (node (lf 106113677893777) (lf 8265006119719660945432) (lf 8781695105466144456742) (lf 106113677893777)) (node (lf 48933703852101) (lf 8855301941074556616748) (lf 48933703852101) (lf 48933703852101)) (node (lf 123710025113761) (lf 1144046255204073544) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 80999653353768227677749252) (lf 3457383) (lf 1103500669249847366) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 7084360458003596869660) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 1053941275965325364) (lf 7449731143) (lf 7449731143)) (node (lf 66528037642313) (lf 8634085152666482901082) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 83417800140907063963435012) (lf 128651921014824) (lf 8191075019440519381000) (lf 83417800140907063963435012)) (node (lf 1466515) (lf 981879282806915112) (lf 1466515) (lf 1466515)) (node (lf 121510599237781) (lf 8486421110491804434490) (lf 121510599237781) (lf 121510599237781)) (node (lf 8855513644349823500462) (lf 1130514566271811592) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 972865490711117960) (lf 1144037459715145824) (lf 6125012669280108625942) (lf 972865490711117960)) (node (lf 140200686117039) (lf 116556286296104) (lf 140200686117039) (lf 140200686117039)) (node (lf 123159866671256) (lf 981890278594658368) (lf 123159866671256) (lf 123159866671256)) (node (lf 140203773386943) (lf 1130491477466808342) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 872488965) (lf 3350935) (lf 1103492970520854566) (lf 872488965)) (node (lf 3422871587) (lf 7896161310237346398232) (lf 7969930297422576746566) (lf 3422871587)) (node (lf 58829979607107) (lf 8855355984270085161004) (lf 58829979607107) (lf 58829979607107)) (node (lf 1053968771877191842) (lf 1053954471044661324) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 385041) (lf 3449251) (lf 1130534361910591562) (lf 385041)) (node (lf 1053937981860438178) (lf 7896071240443822080028) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 62127843418185) (lf 8043744285419708792884) (lf 62127843418185) (lf 62127843418185)) (node (lf 13355938164155175485482) (lf 1144034160576233562) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 117110136283269) (lf 1053941277911760948) (lf 8560054936911655288840) (lf 117110136283269)) (node (lf 16577454231) (lf 1053941275965161512) (lf 16577454231) (lf 16577454231)) (node (lf 122610110882003) (lf 981886981401952314) (lf 122610110882003) (lf 122610110882003)) (node (lf 1666396739890462770) (lf 1103469879031496716) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 120409073868947) (lf 6346382606463792283672) (lf 8560262110191096102934) (lf 120409073868947)) (node (lf 13624713411) (lf 123152013983784) (lf 13624713411) (lf 13624713411)) (node (lf 9224371956933029609626) (lf 1080969471739166784) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211529) (lf 1103509462121775126) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3293515) (lf 1103496269324222506) (lf 11074183301)) (node (lf 55528894341157) (lf 83570937593880) (lf 55528894341157) (lf 55528894341157)) (node (lf 1053955576194228418) (lf 1080958476085919788) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 131407277777095) (lf 1080980466318475348) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5435957261) (lf 864774700399067160) (lf 1130534363252768862) (lf 5435957261)) (node (lf 7449600047) (lf 8633995046589074866204) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353681) (lf 1008905280631341108) (lf 132506252353681) (lf 132506252353681)) (node (lf 827469) (lf 1144046255204073572) (lf 827469) (lf 827469))) (node (node (lf 14429642899) (lf 1144019867529101376) (lf 8560262102494514708488) (lf 14429642899)) (node (lf 8120705049) (lf 981890277923356712) (lf 8120705049) (lf 8120705049)) (node (lf 9076798002144061472918) (lf 918839882200711232) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9224480056518695862450) (lf 1103500665357533196) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 86322065875085) (lf 1080947480969150488) (lf 7674593220167616217120) (lf 86322065875085)) (node (lf 117111747289283) (lf 139646433427496) (lf 117111747289283) (lf 117111747289283)) (node (lf 69825498701911) (lf 1080980466318344264) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162391) (lf 1130517866014703642) (lf 3162391) (lf 3162391)))) (node (node (node (lf 79790579942186610048679940) (lf 3359067) (lf 1130534361105285182) (lf 79790579942186610048679940)) (node (lf 11745419427) (lf 1008892084880736284) (lf 11745419427) (lf 11745419427)) (node (lf 121510062301381) (lf 7822284277342989189172) (lf 121510062301381) (lf 121510062301381)) (node (lf 9076870067985174806694) (lf 8634085150467459645526) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1812111379) (lf 85770967482396) (lf 6124994647185017716744) (lf 1812111379)) (node (lf 16174653585) (lf 1053928081826021404) (lf 16174653585) (lf 16174653585)) (node (lf 14430134467) (lf 864793387868880954) (lf 14430134467) (lf 14430134467)) (node (lf 132507192090831) (lf 1130488177992351752) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5972959257) (lf 1053958870097805396) (lf 7969876222341210996748) (lf 5972959257)) (node (lf 1126004372998078634) (lf 8053653544) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66526426865737) (lf 7896161332227578953792) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121032793) (lf 1103486372243030036) (lf 8121032793) (lf 8121032793))) (node (node (lf 6375596055) (lf 8264952076524132401176) (lf 8560226089090658467876) (lf 6375596055)) (node (lf 127008023109831) (lf 837764093523214380) (lf 127008023109831) (lf 127008023109831)) (node (lf 1008928926708973774) (lf 1053965465221333064) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211553) (lf 1130517866417356832) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 1103500666968145956) (lf 1106053)) (node (lf 123705863905425) (lf 9371810764144247308312) (lf 8560172060188781084734) (lf 123705863905425)) (node (lf 48933166948361) (lf 954857684640268332) (lf 48933166948361) (lf 48933166948361)) (node (lf 1013431976714764448) (lf 963882477154910284) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 95118293082253) (lf 3244399) (lf 1130531063107223622) (lf 95118293082253)) (node (lf 90068884478223274941366282) (lf 810733701544968220) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 7896125296833490157620) (lf 14966989007) (lf 14966989007)) (node (lf 16108036326) (lf 1053962166686482522) (lf 16108036326) (lf 16108036326))) (node (node (lf 117108257235091) (lf 94567060504620) (lf 7969732104954111623176) (lf 117108257235091)) (node (lf 3557187605) (lf 1080958476085461032) (lf 3557187605) (lf 3557187605)) (node (lf 9003002018649834406036) (lf 7896161328929044070458) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1974385) (lf 1130522262853320712) (lf 1974385) (lf 1974385))) (node (node (lf 50029725442067) (lf 8053882887) (lf 8191075027137100775446) (lf 50029725442067)) (node (lf 17114325167) (lf 117654455762984) (lf 17114325167) (lf 17114325167)) (node (lf 1558297154224275482) (lf 1008911876358930496) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1148555359906676926) (lf 1103475377260806166) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1103500667102363686) (lf 1409392645)) (node (lf 12013838499) (lf 954846691940007960) (lf 8560289158177139441734) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 8265096202707324796972) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 57731139018789) (lf 8043744303011894837332) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647199) (lf 3219847) (lf 1103509466014089296) (lf 647199)) (node (lf 1417261) (lf 8855301932278463594524) (lf 1417261) (lf 1417261)) (node (lf 53331750363153) (lf 8634040095779488186420) (lf 53331750363153) (lf 53331750363153)) (node (lf 129207851638955) (lf 1144037459110953056) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7822230218758660702340) (lf 963872583899070522) (lf 7674728314962298044424) (lf 7822230218758660702340)) (node (lf 135252682358934) (lf 864793387331960872) (lf 135252682358934) (lf 135252682358934)) (node (lf 122610110881943) (lf 1053944574500438074) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007251) (lf 1103473177566429196) (lf 2007251) (lf 2007251))) (node (node (lf 981886983818403986) (lf 8633778871607937433624) (lf 7231871359099246788634) (lf 981886983818403986)) (node (lf 14161600707) (lf 126450683117608) (lf 14161600707) (lf 14161600707)) (node (lf 14832853197) (lf 981896874993221704) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 1103469879971020826) (lf 3178765) (lf 3178765)))) (node (node (node (lf 73735) (lf 3244369) (lf 1130525563669954602) (lf 73735)) (node (lf 99517413499013) (lf 9371999915328597213208) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 8855491092258906521644) (lf 1679437) (lf 1679437)) (node (lf 131407143526599) (lf 1035944470581657684) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9731940489) (lf 981868290710913048) (lf 5903588682303826657288) (lf 9731940489)) (node (lf 1958063) (lf 8855392004271011168284) (lf 1958063) (lf 1958063)) (node (lf 8855446076609906966672) (lf 98964100382772) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856929895) (lf 1080990362460094566) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 13745439023113) (lf 9060515912) (lf 8559964867118130970636) (lf 13745439023113)) (node (lf 1405189058732556312) (lf 1053947873035026472) (lf 1405189058732556312) (lf 1405189058732556312)) (node (lf 48934106603593) (lf 1008911876090298432) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523817079) (lf 1103512759985618956) (lf 8523817079) (lf 8523817079))) (node (node (lf 990879889489084564) (lf 6862963498122637312024) (lf 7674728328156437577760) (lf 990879889489084564)) (node (lf 112163408068740) (lf 7527082324569524437036) (lf 112163408068740) (lf 112163408068740)) (node (lf 105784551419033653416149022) (lf 117654455763016) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293463) (lf 1130531060154433562) (lf 3293463) (lf 3293463)))) (node (node (node (lf 79791760605869320014209030) (lf 3490139) (lf 1103496271069052996) (lf 79791760605869320014209030)) (node (lf 2751782949) (lf 85769960357916) (lf 2751782949) (lf 2751782949)) (node (lf 990906280989769868) (lf 864790091213045812) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 57731273498665) (lf 117655798054998) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 12013707411) (lf 85770967646236) (lf 7969669054559328321544) (lf 12013707411)) (node (lf 131953073684624) (lf 8634112140179386712092) (lf 131953073684624) (lf 131953073684624)) (node (lf 8043744303020015894674) (lf 864793391090106426) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192058031) (lf 1130493675550572552) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 119307280507029) (lf 1008923973335646294) (lf 8191327223218675843084) (lf 119307280507029)) (node (lf 1564735) (lf 981896874993221672) (lf 1564735) (lf 1564735)) (node (lf 53332287234073) (lf 8634031095177303195712) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056411) (lf 1130512368053829652) (lf 2056411) (lf 2056411))) (node (node (lf 53328528777241) (lf 810731503863889944) (lf 8781695104366632828964) (lf 53328528777241)) (node (lf 1035945575865442438) (lf 8264979109117012951084) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1144036915530088654) (lf 128649974808648) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3178789) (lf 1103509462792863776) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1130531060825522212) (lf 1204359)) (node (lf 1008894837687255184) (lf 1008889885857742872) (lf 8560181070686570725444) (lf 1008894837687255184)) (node (lf 57729796874249) (lf 94564711465004) (lf 57729796874249) (lf 57729796874249)) (node (lf 1859683) (lf 1008918473428697164) (lf 1859683) (lf 1859683))) (node (node (lf 112710479093893) (lf 3359091) (lf 1130517869235929162) (lf 112710479093893)) (node (lf 129204361732267) (lf 837755297430192156) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714443) (lf 918833288083767348) (lf 16040714443) (lf 16040714443)) (node (lf 16108036326) (lf 8634112174264247173210) (lf 16108036326) (lf 16108036326))) (node (node (lf 99516339658901) (lf 98965106786356) (lf 7305658325498614562824) (lf 99516339658901)) (node (lf 134152566751396) (lf 98960878764072) (lf 134152566751396) (lf 134152566751396)) (node (lf 1761367) (lf 8265105217603160948794) (lf 1761367) (lf 1761367)) (node (lf 16175194345) (lf 1130531058946473992) (lf 16175194345) (lf 16175194345))) (node (node (lf 50031738707987) (lf 1144040758250029158) (lf 7674593214670058078230) (lf 50031738707987)) (node (lf 175926223028256) (lf 117655797940264) (lf 175926223028256) (lf 175926223028256)) (node (lf 122610379350219) (lf 1080969471202197568) (lf 122610379350219) (lf 122610379350219)) (node (lf 3219847) (lf 1103490770423824406) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 1103509463195516966) (lf 4630814725)) (node (lf 15235080355) (lf 8265123213309972791320) (lf 8560262142076933308496) (lf 15235080355)) (node (lf 120410282221763) (lf 963864886311043116) (lf 120410282221763) (lf 120410282221763)) (node (lf 57731273482311) (lf 8855401042256591503444) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1695889) (lf 3408255) (lf 1103503968992739416) (lf 1695889)) (node (lf 11611185293) (lf 1008892084880998428) (lf 11611185293) (lf 11611185293)) (node (lf 101553901350691461298454544) (lf 981883681524891700) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1126029114627145898) (lf 1080987063925211232) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 10256524826167014998022) (lf 102263642062906) (lf 7969885227341442498568) (lf 10256524826167014998022)) (node (lf 4362510377) (lf 102261292744744) (lf 4362510377) (lf 4362510377)) (node (lf 122609976631495) (lf 8634112156672061128762) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023635) (lf 1130507969470382092) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236557) (lf 864774695634141208) (lf 8191246166121964421146) (lf 18143888236557)) (node (lf 1613893) (lf 139646433263656) (lf 1613893) (lf 1613893)) (node (lf 15101304989) (lf 1080976068271767624) (lf 15101304989) (lf 15101304989)) (node (lf 3162383) (lf 1130494776270176282) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122439) (lf 3424597) (lf 1130511271360757822) (lf 1122439)) (node (lf 810742502000967812) (lf 810733698323644444) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5167996997) (lf 1144008871808794668) (lf 5167996997) (lf 5167996997)) (node (lf 135805726941351) (lf 1080980466855444564) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 10805715081) (lf 83571944390680) (lf 7453115184498247565320) (lf 10805715081)) (node (lf 12819226791) (lf 981870487385358364) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 1035926878395613236) (lf 5839167571) (lf 5839167571)) (node (lf 69826438324271) (lf 1144042956669255786) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1677910025) (lf 139647037456456) (lf 7305631306099873546252) (lf 1677910025)) (node (lf 1414164371814629418) (lf 116553870278696) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526963769431) (lf 105561169920064) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800663) (lf 1130488178797658132) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214846491) (lf 8633850929201975492632) (lf 8560199065293870940192) (lf 2214846491)) (node (lf 1630279) (lf 8264952087519248678956) (lf 1630279) (lf 1630279)) (node (lf 140202833862875) (lf 1144031961552699464) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244315) (lf 1130494776672829472) (lf 3244315) (lf 3244315)))) (node (node (node (lf 83572078723204) (lf 3318163) (lf 1103503967650562116) (lf 83572078723204)) (node (lf 7046766631) (lf 7084324429206577840156) (lf 7046766631) (lf 7046766631)) (node (lf 5436465227) (lf 864790092555223092) (lf 5436465227) (lf 5436465227)) (node (lf 66527500754985) (lf 8855491115348650704982) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 12013756563) (lf 9060286504) (lf 6125012661583527231496) (lf 12013756563)) (node (lf 3959857203) (lf 1080949680529866780) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522516036) (lf 963872580610621498) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 131407411994831) (lf 1130496974085505032) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 119307817394325) (lf 1035947770123173978) (lf 8191029990041315360788) (lf 119307817394325)) (node (lf 11732417495893935505438) (lf 1080976068271767592) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 119311441764505) (lf 8043744292016778559552) (lf 119311441764505) (lf 119311441764505)) (node (lf 16779215068) (lf 1130517865612050452) (lf 16779215068) (lf 16779215068))) (node (node (lf 87046200935750735069642768) (lf 8043618169236979400728) (lf 7674737338654227218470) (lf 87046200935750735069642768)) (node (lf 57729259987013) (lf 864785691287486508) (lf 57729259987013) (lf 57729259987013)) (node (lf 53332287299617) (lf 1053968763756265544) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211559) (lf 1130494776941264932) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p41626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4dc43e8879f0f3a021c3d290bd26c64dcc01992671e454dce3bb8775002a0e9422990af07520f5c8435371805a012412883191f0d4d8e115808708e211a484390af007e0ea400a47a5a64a0b7c3bc87730f4a0e6c1cc47a5a64a0b7c9918ffb263a0cb47da815d00b24c1409f87cf0f361fb406a93731fb200049b1936d00c64d4c9b89087009a1f543d288410e8e1ccc18f87770ee608140fe85f90bfe17f40dd81bd2192433c7c385110be617c4250849d027211f428f909b215e00941d582750c7a0fa29b9c7790ee64d3c1cc81bb073607f29b8d3510eea3c8c2098b6b0d862d9a9a9d36d264a018c811800126c60a0c9a95325a6da408c8218277264a4db481190430452016c0009363262a0b5415d905d010e0b149b882651002229c9a687c3018e11f405c537180024c8c7fd80d101aa3c8c85e804124cd4dbe23e80c6a6db000415f9314a68b4d143fe536b83ce04fa9b4c1cd269d4d9645a87fca687017c03c4001a62a4d94160931526463fec16a8f59056e1de43b9839907364da400081bb037e4d3c7ec4001819a4c7404181fd0fda1fbc3cd879f0f9e1ee40478001000a00b401b802f027e3e1c79193431f694da60a9816702da3e1c791804f00fd4d9e45b87dca6cb4c5416a87790eea1dcc15c82b50036009411d904307324c0c811931526460adc3a3873307360c7c13b8f5900723fec066931d01061dec7ec81d9037e023c52f87b906321e7c7c387ef0262054c0fe5363a62a1de43b980bd05d60e6298ad323262949f622b87770eea1dcc957846b08d2426c84390bd00ba12041d383fb26ae433c24e85f30bee17e428f927ca6c322d441d5357890201740f580b90f7e1f0c3cd87a310a620fc25c85cb07c54d563ee88b70f814c567fd9357262a4d529abcffb269a054c0b3816d1f0e3c8c958c04325614cd699a87c6a6ab4c9c82e9355065a410c162822d00b63fec98e87790ee64d5c05e80c907320e6c0fe80e10fda3c8c3cd827d0ffa09929abd32720ba4d541969043058a016c7fd931d269a021c9ab82d526bf1de43b98399018e0e6c23e935d83fa4d6e05c9359a62e1fb29abd3551ff64d343bd80cd01a23d647918041265202940eb807b82ea01ea9aacffb263a4d343bc87730e8e1cec7da805902ba0ce416f839907364c1409f87cf0f361fb498a81fd019203340688f5926a73c8c9a8c04100f94c560dd934f1fb24c540df80db1eb14d3e3bc877703694d363a3873b269701840318338a6931f5444c8802a68f1f3c9a2c8b50f594d0e0ba807ea683035485e533f82f201ea99ec46908a14c1607580f126094cee3fb933984564cde18c803d04a14cd613293338f4e2012998c399265f0b7c19c532d900a02e43d387c6a6571de43b98260a6531de43bb9318a64f1de43ba82db0561098616a839884b3096400d8260a64b4c747fd93238ef21dcc990c2d5263f0e841cc531d8ef21ddc0ef81e11fb24c647da531b845a099298cc0fb03714c5e45a87bea62b06ec0de81bf1f0e3d64989c04901494c463bb8775091a1224987d09b255e42ba986c06305be08cc13a530b808e01f2984c7570f0e495692a8770a60f011c93353059fb24c0e3bc877703714c062508614a5ff1bcc3c952fd8eda05341868336a58315d425a868f258108f611e823f0e9d083e2e2820e8f571eac45952fb8ea21dfa97cc14d06714bde3ac867d0ee14bd60cc81c4a5e71d5c3c452f1823e4bb63a992eca5df1d841f08528a5db0c0c19052e3a5c6180a975c23700554ba642f8500a5cf012c12d52e58c024b8e42e88b911054b863a884e50afe170c0908516a5bf1d44182812706414b762708500a5b716dc3bf48a391461cba3f3c7e710bf22bc42f486f90de22f43f152d990ee222441252d790b64b5645e886ea5a721bc45e88a8a5a303941794867917a219a967c77906e20dcc18882ae902322bc40852cd85e20ba406352cb84860b74157420f841e02640ec52c98e861cd492e52c785b60ab2962c2d9055d4b0e2db844308e54b063b892bf8c02136e45688af1109134626880bf09b54af62ab92bb89be13fa95cc019004e0f5295bc37106ea4ad611a92b385b60aba958c0e100f101fe02f807ea4e70ed493952af89360ed422a52ad8ea60c7a955d2ab2292101489f52aba54e452c204913c86eb1de41ba52a98ee61dfa10fc0bf043d4a9e20d840322854a9642092a391321f52950c305063d4a7e061802a846f08dc11c874e8a931da42a4806509360fca94ec06509360fc294dc49d08a94a6639282d7252f1294063529581f213da949c5bd08ed4a4639e87490a9545fe8c5917f0a46461225ec47f09794a3e06f805f030601ea946c17f0b1d4a2e0b9928981e604ca943c5bd08f54a1605d8222a507017c940c0e100f949fe02f807ca4fb0f8c25c927b907649e645a8852a4ef045412a802aa4eb0b5c3895273893611322a7c54f0e7e1522938c77b0c3949be78785931e35498e1d79262a4db1254935c065075a0fca934c49509b1499e02f80e300f9499630784970be5498e23284930899498624a83f0a4bf1d1439b925d8b8a1dfa92dc23b0559222e45c888aa4b31d1439b92578b7a1dfa92ac8a924a722f445d525189d213ac015524f8b96138c2ca524da49a157c2b18d56a49b354c2ba8d80a497362c6cd855d1abd492625784b51c45) (q (ReplayFast.packedGroup 6 0xcd2a04c3010eea0d2c6ad47bd90b220bc3de53fba6620c043b9877900da09849fccc8f1ebe1d1c39d8fc527f205dc19b53f98ee61dd43bc93f8a6631d1c39d8fd326563f14998940b27f60be4a00c2d306694cc6a008fd71fa61d1c39d8fc528160cd402b82d3280e4cc4a04817100e1502e7e9877b0ee61dd43bc80e901ca3f3c7dc861d0bfe34cc75e83791b3150263d888a710ae1eb445a889305a6018c6478f5f05f20bcc38b87230e3e3f3c7ec82cf090a12fc37185f90bfe18f47dc8275046608ec11181d105814cc606480d326620be2a03c02f00663cb4a02cfbd2807036c15f82f2a8030a2418053fb884210747eb93318e463f3a647c10506024cc4647833f068e4feca0083191f7a1dec0eb877515f64f4c9d4c0db057e4ea2a00c7470e7605ec9ffd323066d4fee082877b0e661dd43a285171cb636ac0868afb0416075a647c1050e8e1ccc19093310ef61dd43a28ce527f6145c7e98ca90ade323a9fec2190c394fee3ba830119ca0d3463d877319ce1d5c3bb8cc10e8e1cec2a993fb1faa4ffc2f8814d27fa0cda9ffc7750ee6339c3bb8cc127f6154c3ab860d07464ff664783770d2a495497953fb8b9a174c6658581196d4fe652b8a0306f2284a9fbc23b05b20ad29f9d3f3020e042c56a53f3946a04344db5331820a4ac4180877526620d149e6c34714a94cc63ba892f13e605a40b38eef1f72037c04052b18e661d1c1904fab8e761d142a8817b0a8d1e9605c87a500e12ec60b983a297371c8438847ab8f56218a487c597117e21c645c887086030c0409e87470e764ac419b48ad915e22b2180c3010eea1ddc5d387731792243c39987470e762e6c5978321063e013c7d592b127d20cdc0b980f3267e27340a88eef02e23f4c29b8fd50b9a2ec4109857d25154ac699183009f571dd4180877916821dcc5e48b5706f24c8c7b1cfc526523e6a5cdc3010eea1de45a0877317921ddc5cd8f8b037206d400c80f51ec627341058b5706f24c8c7cd4f639eba05ac0b48fab251e3baa5cdc77517363d8c4e64b9ba6520c043bd87330eea1d140bd81731fa6145c5e38b8b0ab205345cd4f638eea0d245e343018eea1de45a0877317920c041bb837927ed0c063ba877916821dec39987770e8e0c047dc932927aa4c0c0da8f8f1ec600640ee92b127f20c8445f8b2f260b22e417f882106c14ac63ba890f139a4f340ab8ef286031dd495889cd06021de45a087330e8e4fe445f88b9104221c4982810506424fd459753058eee1dd45d3877317924c140a68b9b09c6174c2cb52b186021dd4487815302ce05b498293291ebe4ac477753059f164f547ae490d90da2224461485d91722172180d3f30ef21dcc180839b027a1d1c39d9330860307843ba815d139a4fe445f88b910421dd43bc8b41121a0d8418082ff26094fe63bb8775174e1dcc5e4877b178e4bcc2e485cd0ba62ec45cd85810c2d4fde1d18b56a7eb0bfc1b053f3a7d23f129c8c05b0eea1de498d826527223f0a9f8c77907314fbe3af85cf0f114fb6831848b20dd4fae0129302a7d34ca43a3873b066d4f9e07a81b8a7cb1ddc3bc802f00623cfc7b880f5039e06da989c0d926253c9e0ad81571ec64da479353e38ee61dd417184990e3a1c4245dc8bd11764bca9f0cfc30d5a3f3299fc0df267d49be9378eeea7bf12cc215909ea7bb03c49db53db8932031a9ecc3ab00294f5e021807ea7ab03d498153d3a7a64f5479381bd1e594f560e181bf1ebd4f4e7b18fb903823cc29e8cfeb03c23e8a9dad3b51f16077c7c753cf9fc6077c0f08fc326523e62403c8b5100d4f3606b8078a797011403f53c98eee1dd482692af20954f1e3bb877508a211a422b802f01214f16116864704d94f0e02d931b04d6191c82553c181724d8c98d53bf9f323db477f93bd82ae04fa9ddc7f12773229c3d853b780b202e49b68146903f22f440f44698eee1dd495784511e8a11a484653b583c2079c7dc53b3a062191c84453b1916e1ee29d7d035267a3ce29d6c7770eea3efc7e68647255e3f2a9d5d08d270e42d29d4c04b01494e9e45b8808a6c74d8c400538789424e1a9d2c1df037e02e404893a38f7e22d43db53a1809a02a29cfc7790eea1dcc6a186d91a7d4e763bd80410086076a3cdc02f262e01cc13387ad00261e6c41d83e4a67b124c99e538d8916123c84447a7a73a4e3c40293170f4e3c3c421938ca73b1de43bb87751f7e40c435683ab1a7e3a7c1f2819d0f53211405c87a90f914c5e3fe88050f361e9c3d68843262d1e8e3d187c301714e6e05c87bf0f861e6c3d187ad107e4c5e98b8072a73302e41f287c3272f229c41f5395900a21fc421539380b601748165391844e0ad29c7c22d04cd4e361d583e4a67b1ddc3ba933ca7170eac29383e8a70f1ddc3b99386a713009415a53878a8a17da9c2d2af21254e0e3e9813ea70303c49ba537f808a499a9bec005027d4dee022927ea6f3124c0635377a6da02e29bad35301714dce45387d2a6e3018c03e536d8fa64d8e45387c2a6a71f14951813ea63b4c747ea81ef1f154c760f381eb1f594c5e00483e4a62b02140438fc2a6270744989530586a604fc40c87f7916a1f3a3d2d3170f591e7e3bc877504760ad2000d315056e00049b6902305764174115932526a60cb47da805926463fec98e815d260a04fc3e7879b0fee) (ReplayFast.packedGroup 6 0x2140ce8593091a52b43bb849f08a21dec22a83af08f60184a4b54ad80ae418c84f80d3065a40c416294ab845a09f4a54d3350171529e03087770ee61dd4a5184990e3a4134822845105c61c44a52c4cd018d528e030877b0eee1dd4a51849f08a2528422a9045075e0b8ca4b847aa94706443bd87730eea1de48269063213e0b6c79382b1073240c413e941305da4c8c0ec847714ea186453784b314cd52762c9819d010a1dcc3ba877906ba5274a398f2705ba0ad4113823529424224a4f8495173552863bc877505ba0ad40148777093e1152a4fc0570ee61dd4844909f2062404c25180d309060b2c13c87150c7a4cb2a4ec35d0b2606640ce808500ae1ddc3ba83df091a5254a4c84a901ce126438e904d290e1144065802f018e115c04882c3282152662468593010a1dec3bb87752926127c228845508ae0e941d7847b29320364a4d80c705ba4142a49c0570eea1de4826909f1e4e0b740699492a92b12341ef8593010a015c3bb87730eea525425484990e3a41347f1948708a203440178457274a0b0ca4287108e3b12643a1873b0ee61dd479382dd0e221c5438e866aa92b12342c980850ef61ddc3ba8779292a127c228845508ae00a41d283af08f6022ca4c949b290e0b7415a549b810a4d5e069840726ad5266161949781b6031aa4ac0570eea1de47f5904d213e034479382dd29270ad42039031046a0b2c8099491817209e401987c3277201caa47c7730eea1c44a138721211952363a2873b07be15443bb8773208a3e6482b905d0a4e1e0c735548b9ea64cf485a54899eb24cf485e5443a0d6419479f85932885521e82b8f3d20a2164c99e904ca90b1c84828548386ba069aa40d09b1fd24e3424281bf08d151fe1ae94518d5a513ca28547d9f5a164c7d1547ba8f60b1c1649061284e41baa3dcf27208a412ca139424a8f34f24245905ca8e35094a3854778ee61dd438894270e42424c241908ca61f1ddc3ba930ea8eb1ddc3ba906120d64abc2c99062a8e74f242c99056a8e34114164906ea8df1154a2d83af20bd51b67f181bd1ed951ae22b84b8a8d3055c0a0546785e60dfe1cd837ea8cb006c13a54638e8a172439d83df0aa21ddc3b987791a6234942c985271f455186180945fa7c23f62a2ec6ad086d50961639424a8b71f0c453883f074a00a402b840128420f92a2cc7770eea215c42c88a7105e20fc3e483e501720e941d582c728af11548265455a62a3f0c7e782c724f317f493c5453a772215a54fc1bf153d514614c86d30865509e3b98775284d513e163835d0022004c0d3842f05354e6e02b939aa89b149c9db544b82b603c44539382a893056c5d8544782b64fe29c6d38d2136121c85754458f7e02e2a21d33d20c5510698a8fc3045a4cb2a1fc407097d50f61ae8d26a87706fc2fe8a6ea87350e416682cf204d50e682182cb20dd50de0b69430a70b4e1485354238c8e508aa1ac6ad1a554cb69968266914322e4450872ea867057c9fc543180ae09e4019806ea85f0d741bf542d8a3e17e42f8542ba0ba503481154298bfa149c68f54278cc21c52a12c2cf20b9508e20083e4a84318f413a541f8bfa12fa988c491262150769b1826aa8373fe438f8ffa9fbb3f8ca068fdca6b302e49ac8204a8330adc17954178e3e1c32a0ac2d70e29503611a940c908b20bc42254138eea1de415d82b0a8234e8c05c535586ba02e49aa81a0a4f302e425f92790f7d503e16b8724a81b1dd43bc82b9056550269dd81fca803015c7ef8f3901a207f401794010fe54ffe02b80cb27fd500603888990f654ffe047807127f74ee43dd53f981e204fa9e6c35d05294cc627185cb0b2d4cae04382949ebf1bd43a1873b1ebd4a063bd87770ef20b4c17980db036a3f4e98180f503b90c061be93290e8e1cec9ff83009ebf199424a87249ebb0b4415a4f278eea1de49fb430186020df40338c8fa6524f540c24821917220825d8c05701a207840fe813f14834dcc3f84a038eee1de40da877b260603d40ee808b2652280a180c37d26521dec3bb877927aa06d40ee808b0602280e7938f5d02ca3e3a180c74706fa0c0439993d506421dd49e689f291bb0b7c1cc437d991e3d7c1be879f80be010c940437d86021ddc39d87730eea1d14777805726560e6c1be838b26464d347dc828304fa0a24068816d1f7a3efc7eb8233065a09d47c593b50c7a19543288fcb1fb2123c3cf818d11ba3f542a88527028a399c3e788b50fda3a0c2e6820491bb015c3bb877311ba147c2c081450be61f5424b88991f9e210420383e691bb034402b87770ee617c42fb85f90c1612741028fcf1f9a1fc420383ab114e20fc1f2479f8eee1dcc3ba8a5711ba29043cf8fc3059202e43df87c3116a229c3f687d3040a05142fc85cd112f147c2f88fd486fb1d1c39d83370e8e1ceca00932b191e3d7c5d880f300c23f1402b83010eee1dcc3ba8779112e295c50188dd06f60df4a0583a305060a240728fbd1fae0544063804f0466147c23e929f07d609d41d28fcb0c7a19441f48fd9107e1e0c4538fd50f86499405c80d31f9d225e99587470e760cd4180806d191e3d7c5d880f300c23f1402b8283051205c47de8fd71fa60544119851f0a6e14ec13a8fd51f9618f4328848d07ce3f6441f82cf0f06229c44b86e8a6574cc49fd932b28124fe2a05c7470e76))) (q (ReplayFast.packedGroup 6 0x7ac0428057296a52dc82682c901721f0c45387d3100252bc03194bb20c652f6196932328fa511c7f554bba15e0d743c180c701ca52e684f877b0ee61de430c8feb1a6b17f469a54af859252bc81854b780ae1dd43bc8f27056a40c40108029044e08d4166901304f24cb431e83f3276552d62c9909f01a60234857931103d6021402b84a707be066c82682c901721f0c3e288a711321f4c400882d266a51d4a59d4af20620cb4a19947ca95f015c13e931aa66b164c857835d03d60b243ccc7830709066e0468593215e4c440f5808500ae1dd43bc8f27056a40c41138235059a404c05c8279266902363bb8775011a066c957849f08a211548498457074a0ebc84084010f3242d4a52c2d7274152669dc880aa743127c3bb877508aa008c3b994a50e211e6616b848101a61dcc3ba87110e2a1c5c31e84bb24f6527a0cdc2d728ae0b5c04690b503364e8482b879903d2077ca57906a8f331dcc3ba87150c7a0234853847f01a6021402b949920d61e64a4b9093284e193c81e90cd058a08b4a56c2812659525e23f80570756525aa4cc7730eea1c5431e847f01a6021402b82c701721f043e188b7114e1f74404883f1002513ca4f9093284e193c81e94992199527e02b9497880e0f929d0c7750ee61c443bc82b1056a0084148c2ef018d066e04690a7216a128c84983ab080e4e84835819b20ae0a449e0c1df295d0a463bc8773080e023485383ab08fe0a4402b87750f320f9431e870d0e3e43341448b388f33429c23f80d3010a015c41f8841114e22643e187d501720b1481e9323065a3fd4a23947c83371de485a80d3010a015c3ba8f27056a40f41138235203609e401980730f5a22d43cc80150336065c9e053a1811a128c8498407075602fc23f80d30522021402b87730eea07a4a489057058e02e43df87c10f8622d445b88a710a6202441f83e50c7a1c3438b84bb08ae10ac22c845d053242047a982b72741524602b87750ef23c9c15a903d046a0b2ca48901a811b0b5c046542188a2115422b83a529354d5e42984ba811b1dcc3ba94ad011929863bb8775284102363bd87770eea29849ab87730eea2984388808d0b261de4831946387324f8e9a692cc94c30a440468a610b2607ac042877b0e761de43a284a3093e422483193e30aa251f4a3185270b9a347c991861894c3164c3bb87730eea1de45308711292e528422a904500464b341cc54978ee61dd43bc9063209a0e6417682b094c306443bd87750ef2127c831904d1e4e0ad48188235202609e4a0993231e923fac0ec81bf14c102363b98775295a0232a10c45500465292046c77b0eee1dd4046849f26af525c228408da6ae0b1ca10859303d60a4404280570ee61dd4a3e909f01e2034c24180b90f7e1f043e188b5116e229c42987dd101220fc40081a1293e427c24180d3018602fc2519089080e02ac0468294a6af164c0f580850eee1dd43d09357093e008c22a54218ee61dd4a569420a94b1ddc3ba94a508a1508603082910ef61ddc3ba9357058e508424f845108aa031ca58c3af01b611eaa10c59303d6021402b87730eea427c069848301721efc3e188b5114e214c41f88012842527e38887150e2e18f4a4a9089284e193c81890ab29330a049c754958906034c02b8407097e172c1f35421810a164c84f80d303d6015c24180b90f86229c41f87c1116e20243ee87bf116a214c3d68061017e128c844840701560a5404681a101d6004400283e300e2147c0a981508157015c1138013045a0f94a109030811b06ec3bd82b7011a0294055804d08e5023684f84830ef61dcc3bc84771e92023468a85cd09714d5e2c981eb010a1e84a5093c9293252523d0c7750ef2427c82684831e4e0ad4a498227046a527a148c19d0332067c148935729620b8c3d0906aa9633eb43b987790f4241ac1cc839b289252be9918ff4a6af0b5c9ab54a78046031a9abd35728af12643b9877517354d5ea2b80850ef61ddc3ba94a7093e114422a8457074a0ebc23d808b295e0b0c171944326ae51d2a57c775294e1ddc24f84510ef6525e22a83af08f6008ca4b54a7a8ae164c148819f03321dcc3bc947d20c60b8c1cc839b289252769918feaa8af164c3bb87750ef20d74a4e80210046030406182b528ad0a460cf8199033a1dcc3ba806105221e8483582e3065a40f4a5693d984fa1dcc17187790732015c3ba90b501a64f04a5390a6a78342d4042847f27b2415c16293c0a7b342d421281910ef6504c9918f5308ee076422e8a668f4302143b987750ef20d7482b8f2705ba528415a903d214e089c11a82cb203609e401987a1295a42d23d0c0570ee61dd4069847f265a02e431e87c10e2a22dc251879d27b2424a148c0610ee61dd4a4e829128ea0b8c3d094ad89322e6a3d0c77900c25274148947505c61dcc1cc8593033a02143ba87a127c6529e24f94a3818e0bc438853e3a13e120ca5647a180c252742c9819929450a46030949d0b26067c0cc819d010a015c3bb877507be1234a5394af095212649f1944320c6032c017845108aa115c1d280910f761ee445388b70f421f0400a829101714f8e24c87430e761dcc3ba82e327c61c54196866aa95f06740cc859300c252741ef848d294e02143bd87770eea52b424f845108aa115c1d283af08f6022ca5782c305c6526ca2154af8eea) (q (ReplayFast.packedGroup 6 0x15c16780b90f8222dc3ce87bf116a1edc0cd808500ae1dd43bc82d128260ac415a8f53056e089c0178381a966023c2148203832e00520cdc08d03360e046a187990406034406580d328860b7ca1d4203811a4c4404281eb0702066c6a187991daa0b2402b80b90f86229c3e9883f0f7e22d442987ed05a6348410187a320ca50ec1968d2582da4fe47d347a39a421dd43bb92af0ef61dcc3bc87a31a9234d402b87770eea101c37486d7275d1ba620380570eee1dd4692420385a6348404281eb0592015c05c87bf116a1fb43b987790332080c832839928760e6ca2d420385a6015c05c87bf116a1fb43ba8777255e41bc02b80b90f7e22d43f688530f86229c41f82d304061ddc3ba84070dd2342c9d7c4bf0976172c22b83e3074a114a685c7730eea2d1636b8e0a8dd3015c05c87bf116a1fb442987c3114e20fc10187c710fe226c37442039a421dcc3bc85cd0f4641941cc943b0736080a3ccc1eb010a0d7416987990196034ca4487830ee61de45a2806b1a151e6616387989a4b527c1f383a50b9651ac2294799a622015c05c87c5113220b43cc8d249a9b02fc17c4d438702066c0468d4d1a864ebc06580d305aa510a9d7c08d03360e046a68d430eee1dd40628455075e0e94161931103d6021402b80b90f86229c41f82d5011a3b5402b9475204e508c82f4d438eee1dd40628455075e0e94161873b255e1d0c337931103d6021402b87730ef20d74a1080b90196034c23494890f06350c32393aea8430b0c0f587c5113220b43cc87c5113220b43e188a7107e4c4402b909b210e0e1420085d307c535360cd8d4d2842034406580d3288650ee69093231fdd50860469311010a07ac1c08d4d1daa0b2402b80b90f86229c400883f0f7e22d442987ed0e761dd43bb819b255e1d0c337877b0ee61de469094210f4650ec6a18d490dae526c69ad06126463fa430c8d34a937101c323941f204e4c8c7ef543b810a07ac164805701721efc45a87ed033250eca3947a38eea1ddc95787730ef217343d1906107324c8c1cd8fe9290f05b41025421a8424232a1dc7bf116a1fb4a1d906fa0c241bc99185fd1fd151ce3b98779204e0e64991839b1fbe516e0b681fca8771f1c43f889b0592191c3744d218eee1dd469054218592015c9e29034a0df1dcc3bc906107324c8c1cd82031fd13536046873b0eea1ddc0cd92af0e8619bc1c081eb010a1dcc3bc835d058e50843c18d431a921b5c6a68a612876034c837543b8f064c4402b80b90f8a2264416838494c3124c5305421a842032c0699488a8430b1c692d31100ae02e43df87c30f8a22d4453889910a620fc41687750eee4abc84d9311070a1e8c85e8d21892603a4a5384548f47015c20387770eea174c2e683e309720e9422b845287031dd43bb819b255e023498881eb010a1cec3b987790e8a0e0476a87a31e4e51cc82282df073252d4196839b26463e642a88fe301e2149ca2493b70332348436f8d248f471e8c16887a3011a0e0476a819b03221dec3bb87750ef252d415a8029046a1154249942128720b347ff903528264c8c79c861903b23f7c141943aa8431ddc3ba8779056a00a4229845708aa124c11a82b1056e4abc98881eb010a015c05c87bf116a1edca57506fa06a191c8464af78eea1b6436d939f03322bda76ac00120dd1e8e3ba877703364abc046931103d6021402b905d204a0b34a1094b50f463b52a10c38105aa411276ac801059a09f49e1438187020b4c1c082d103361ddc3ba8381018a11541d2845108ae0b0c046947320ba526c76a80cb290d0e060cd808d262207ac04280570eee1dd4a5a838100c63c9ca3994250172508493184932092516c22a54219e4e50943bb877520a24cd405f9420a96f1de43b98d0aa66b3c9c8288407262202140f58057284a02e43e3887f11361f1444c882d0f7e22d4429905d0f061ba431e80630eee1dd413a80290706114c1cd845705f21c5c25d46e9a66a1ba2a5ac7750ef2032406580d3290e0ad401080c70926504c7a64381811a0ddca1c87750eee066c957931103d6021402b877901721efc45a87b707023b5415882b5056e00a411a845508a6124c22b94afa82652bca59c02f012552be7a68f391e8a3cd4203864704f24e6a76ac783011a4c4404281eb06ee50e402b80b90f8e21fc44d873b0eea1ddc0cd92af0e8619bc3b99473204a191c76a93358d821b9a1c0c0850eee1dd43bc905d05620ad415b8029046a114c811845724fa00cc0498f588337164c0cd94b703360b4c1bb940a83374cd40468593215e4c440f5808500ae066c82682c9070252cc831949d01721f0c45387d3100252f4a57549d81a25272a59d04d0ee61de41ae878312823d2607480c6870302342c990af033641341649335262207ac04280570ee61de405f8381017203440658feb1e924c8c831835d0f0652cc17b8b45057e0a0c80954b3892a42243b987790e463d7c85586411a850e060468593215e066c82682c9266a07ac02b87c3114e1f4c40083812966418a1c0c7c710fe226c3e28899105a42bc164931103d60d743c183810736125484480bf215e0be438b87230dce1904855419b8b26066c06594131e914cd60468593262207ac0428057213e034ca5a82c301721f1444c882d05a2413499a94b785aa418aa5ac593213e034c04690af2622) (ReplayFast.packedGroup 6 0xb1c04281e900ae02e43e188a7107e1f0445b884b10121f741ae808d0eee1dcc821943f015617dc2f9851f28fe51441f1547f8816101c851860b213d5146404808500261aa414d40ab88520b1c04281e900ae02e43e088b70fba20244259043287e514403187c3114e20fc1ae808d018a125c84f840701560a5415b80bf018a02140f4805701721f1444c882d28cd51f62fc84bea8a3410c1ef8429058e02140f4805701721f0445b884b10121f74a1f9031276608b413e932ca87f0d7416381e9010a5142821c429058e02140f4805701721efc45a8853011a1ddc3b9877520860b4ca3e90af094a1c44a2b85f30e2e427c2fc943ea8fb018c21482c7010a07a402b80b90f86229c41f87c1116e20243ee87bf116a214c1ae808d0eee1dcca2793af080e525c69f83e30c7a115c215845d0a3e519414c85f7056e02fc25280a91eb1410e1ef808d0e861cec3b98775208642bc252947985ae1c4438a946b8e3e19aa821c429058e02140f4805701721f0c453883f0f8222dc40487dd0f7e22d4429835d011a1ddc3b9944f20864e3c9d785f70be60b5c28f90bd07c6182c20590c8a087015c3bb8773080e34fc1f1842b0a3e0a6c2fb822d094a410a9d7c0570eee1dcc3ba938f0bee17cc28f83e307d2102c31e8715217a182c864538f892e129485e4d3f80ae1ddc3b9840707c650b425c442983d2023404287770eea1de4214849d08aa00a469f8f5d271d4e869fd8092a71f10949e4848f09024174a5290509a7f1ddc24e877508aa00a43bc8f5d0eee1dcc24e85f30bf21dd422a83af074a114422b842500ae4f248248d3f080220ec41f88b5114e214c3e184b90172414416193a1284910a60468429275e4e3c247938d28f201941688f44a71f4ebc16781e9011a021402b87770ee602e43df87c30f8a22d4453889910a620fc3e9882d271e3c9c826838320964e1c2508f990bee03c428f85350282058482a43839e4e0eac1c18d3ea8b712fca1683e29a7f015c3bb87730bee17cc28f83e30816101c69f438385a60eac79382cf00ae1ddc3b980bf092e4144203949707c6147c2f885f9097e1c5c36d82f907360e0a9c7d3af059e07a40468203271d50ae02b87770ee640b49c384a11f2a17dc078851f0a6a05040b09038870340e430590348407021402b80b9011a1dd43bc82d1281a1f1c15882b5056e008411382031e8a0e048444f458ef61ddc3b984a10bee17cc063853501d2039430e43818f8222dc3ce87bf116a1edc0428057201e3d1401983808407021402b80b90f8222dc3ce87bf116a1edca158033288640c479c83ab0405510e02b864704f24cb2a15c7c1116e1e743df88b50f6e021402b90131e6a0eac01782038406023a9c7c2cf010a07a402b80b90f86229c41f87770ee64134812942320964e1c250938f1f31508e02b87770ee60eac32383e9292e147c8289421892e17da9d7c08d08520ddc3a3873b20ba3c9c9d79413a71a4f069c3833ca75f41747938377287207a404280570e3a02e29c7c5f701e2147c9db471d8f86229c400905d1e4e410c1bb943900ae50ac13c822904c910a60f480850eee1dcc3ba84a50be617e42148f2705c2509c388871520961c7438b8651271e416c41d840d116a214c25f94848e3b4ebc844904b08fe1c7484653af87be121c240904d0e3a427a9c7c7770ee612942fb851f0be6015c3ba880b07560fa41f1863d0816101c38a82dd1a7f4144305905490170f7c826871d292510a63bb8773094a17dc2f9877b0e861cec3ba82d70e221c54390871f0cd6019429a861d03370394063408d8eee1dd4046819b08524abc849880b1a7e0e1483593c120df433c164848f010a015c05c87c3114e1f4c837903d26460cb4840cff5288e3eb2837c2c9091e1e8a1c2cd3f010a07a41ae83849a7f032c069948a870b1dd43bb92af1a7e433c849848f0592015c05c87bf116a1f0c453883f100241bc03187c5113220b43e088b71012214c1698d21216a4204a4f863d04ea089c14d86dd0709420616487770eea0e9400984530536115ca5b86d9097541be86782c92126015c9e2903c901702340cd90cf0eea1ddc21492af2126123c042905720de1e6483581e9101541be0cd905708520b44a5a4d3f8eea1ddc95790930802101c84092632169202e3ba8777255e424c16894911a42101c85a4429811a066c86780850e861cec3ba8779214e10a406480d10196034c7fa8f53216a4c8c83587c720ae1ab41ae893d10160b4c0638495212641bc33290cd0c8234fa837c2d30eea1de43918b4105ee0a0c15f901a90171dcc3ba87791a92032c7a987c720ae034c85a80af219e40f4116829b1016229c400906f0db6190c6a2931d8e464332837c0af00ae1dd43bc938f00d6341a6a1c66f1a6b191c69f47c785a2504a214c08d0336433c853848b010a064402b842920d61e6482b82c90f8e40f4991832d1fea05b498e938128f91f1e046819b219e1e6482b82c90f47021402b93231fea077ca554799810a015c3ba87791e4e0b6c81e82b5059a089c11a901b04f20994402887f0f8e4f0405c4429811a066c867848b010a015c0f482cf01721f0445b87dd1012212c2148f2728fe415a214c08d0336433c245808503d2015c16780b90f8222dc404903d0852415c356835d045a0a6a214c19b011a433c245808503d2)))) (q (q (ReplayFast.packedGroup 6 0x1ddc04687730be617e42fb851f010a015c1d583e3107620fc45a88a70fda214c3e184bf097210ac101819d033202e43d3c2c3059a51ca101c7170ee61dd43bc8d490db61f520cfc0ab011a12840cf9061094a3b5423e808500ae4c8c7f481df02da080c793832d20961ee47d04203811a12840cf80ab20c24c8c7f481df094a3b5424e847d010a015c81682cd04fa080c05c93632785067e055808d092e067c83284a51daa11f4042805726463fbc0ef816d0f4e3c9c19690511f4e1ee616493808f4f067c0468497015641949918fef03be129476a849d08fa021402b9035059a191c13e8203265a08b4828419f815602342528ed50f720b2424e847d010a064402b87a7033e418c991832d276a3e8c0af9380833f067c055808d094a3b543dc84071a1d067e3d3808d093a031405587730ef206640cf8d0520c60e64991832d07363faca248fa29a0b11f404280ab011a129476a87b90592015c0ce80b90f86229c41f87bf116a214c20387770ee60eaca4b83e30a3e17c42fc84bf0db6342a3d3c0ab011a129476a87b90592101c24e84a108fa02140c8805700ce1d0c39d866f1a0a345481893b304fa1e9a68ac08d094a02ac76a8d0f8eea1de43568d069a0b02ac04684a51daa1ee4164847d018a021402b819d033202e43df87c3116a229c3f68801278a51ca3eac779273e35023dcc08d093a11f405f80c50156015c3b987790f723c9c826904507560e64991832d07363f8c9e78f9902be03c4a24813f037606fca3687cf0faa3cf402488b51132029c429884108ae34fa3dcc0ab011a129476a849d0942125c23e80c5010a015c3a1873b0cde341468a8d0f0f721f1c822902526460b34a1193cf0f511ee60558f3f0f724c8c0ef8f309a1f1dec045845d08ee343a68ac7730eea1de482693b320c60ac49cf839905da3502687c7730eea1de46888d150dba343a682c0ab011a129476a847d017e0314061808500ae06740cc8d0508521ee43e39045204a4c8c1668fe302da4d7a3dcc0ab011a129476a849d08fa3cf43dc8f389a0b02ac04684a51daa127423e904d20621ee61668202885300bc1d5845d01221eec3dc88a7116e20fc42a8d3e815702343bb87470e761dcc1bb80ab019203440698429153e504c682926527823fa2682c3770b921d1c39d93ab06792a7e24b84a1211910a604680ab01a2032c069927d1a860d7406487770e861cec3b987750ef20f7c21485f3282611a469a94890cde4cf42288fef206a11ac3068647153e3412a09c063294d10a6046849d085149f63bb87731e9a49947984d3587be1ddc3a1873b0ee61dd43bc84690cde49f49328feb1ff63f7c3568d34a4fb427c85e86ad032d350e3bb8773168249947f187c71e612d067a687c720a12aae82e87c71eb111a63a1873b0ee61dd4a3c44298156034c065808d0eea1de424b938f213e3d343e3905106ba1ab468387750ef201ac5a044278fba2024425943e832f0f7c3a1873b0eea1de46a19034815702343bb877308520d74055849d0be6065c213842d0eee1dd4046849d08aa1dcc2f9802328ae11a2554c6c7052911a63ba8777093a1144957842503221dec3a1873b0ee61de4987866f090a11a4846808b24ca1324a4081d915522bdc5554427832e1ddc0468773015612742f9842906ba0b1c2478481084e10b43bb8775093a11540119456953f102c200907c884f1ddc3ba808d093a11541d7877308a202140c8877b0ef2421c93e9489217a10049328ffb03b22a7a0cbc777011a1dcc055849d0be617dc28f877508aa0ebc1d2845108ae10a416381e9010a015c05c87bf0f8622d44538853107e1f4c2138197085a50aa9e3c413097110b63bb877508aa0ebc011845105a6348406380db250d065e05587770eea023424e8455075e4abc3b985f308a2115c1d285f70a3e10a4163808503d2015c05c87bf116a214c3e188a7107e109c83980350f8222dc3ce87b70bf208b4a4580151f42065c29b93c72122107425c442780ae34fc1f1840b080241f43059078815702340559451084e42240329387085a0b4c7a2493d85c2509a216c3770e8e1cec19e4427811a10a405594510eee1dcc23e85f306ba1dd43bc848b08fe109c2168d11127a504ca3590bd0996529e16980c6a8d70b84a4754138eea1de449e847d06ee1d1c39d941328af1d0c39d87730eea0b5c38887151e8a51aaa28c3df090e12049c6909f21470b5ca2b40ab88520b1c0f4808d010a015c3bb877301721f043e188b7114e1f74404884b0fa602aca28943f21124e1c2508fa30bee03c428f8535028205848515451815610a4163808503d2015c05c87c3114e1f4c3df88b510a602343bb8773208617dc28f90c929265144a4594a5a1124e1c7d154938eee1dcc2f985f9293543263bb8773208617dc28f80572136524c29a80f102820584864549b85a61dcc3ba948f284e1c4438b871f097e107c84b54518eee02343b990430bee147c21482c7010a07a402b80b90f86229c3e987c1116e20241ae942b045a0a6c215948b29260b5ca285493a1364e1c7da548b83d202149ee5451a086015c05c87bf116a214ca28948b213652460328f44a917015c3b987750e221c54390871f0c7a52b485c54518eee1dcc82185f30bf217dc3ba84bd09721c5c20e8711219214d484d50438942129484d40ab8852) (q (ReplayFast.packedGroup 6 0x2140c880570ef61ddc252849909463dac51f90351fde423413e927b17460b145a0808b037e07645364ba3a83a02e251fd40b264612947b584990ef61864251808d0eee28fc849902d17463fa27b5c1eb03be3fd251fc4070932502c991877b094a186439d87470ef20b543b9839906720e6c04680570eee41cc81e8fdf0bfa05b451f8205029a1fc473188a70a421ec481c807102ee00c47b55073880e1264252940b269a4c8c02b90731fea4f640b6827d037e01dc7a987ad0f8e22d482b87fd27670b1498d50738932502c991877b094a186424f877905aa1dcc1cc808d010a1ddc83982c527824ecc7f58ba38bfa09f45d153b387564ecca4b53c18ee61dd43bc863d0c8a1c3438f82ed0562416a9d9c77905aa1dcc1cc839b26460234042883b107a22d445b87ad0fda212c218845d273e50343e38f35286e3cc29cfcfe3212317f4a435073880e015c05c87bf0f8622d44538853107e2004839949f002609b2839c6d526460b543b987750c7a1914386941b0e2e507a5cdc7730eea0b5c5cd4abd8eee11f43b985f3011a06443bd938d211a4cf493192650c16076483994812122105c55e538588fa1ddc3b9877508d20b5c38892af0e4242d4244909ea6c742d482b80e920f149f61ae86ab1a5549ee3b987750c7a1914386871f2171425e36c8853097d421e45b884aa0f30b4406350278eee1dd4241847f2709403e168819a9f631ddc3a1873b0ee61dd43bc9093213619bc3c18ea31a623aa44c286d706ba3ab482582d11eb13e5613e805701721efc45a87ad00e6001c9964f598eea1de414882b09a935174218904508ba1f1c79f41a58f8222dc40487dd03d20214987871d289e1f0445b884b0fba07a423e80bf011a0214987871d08620d7422b845908ba06948438f59037634d602680a69a1702343bb87730ef2424c816909b0f0634c41ae904b281a403c13c8bac901740943e38f388fab0d7468047a78f063a8a225c4a90ef6186404687770ef2433c7fd871d0bfa50f2161cf3f0f8e41120cfc0570f821f0c45b88a70fba20fc05583e2832b0654322903d0a4e3e520cad0cd0a4e3ec2055c1e9011a021400883ab034e0d74405408d811a02ac0ca80c901a2034c16182d526463fbc24b844a832b1e9c3ea81950eee02343b9819f0be617dc05581971a1603a4a094d0b8ef6423429a861c8f4f342c046819f1a2a0b543d34d0b9a161b540ca80ab0eee1dd48308d35255e4fb2685c7d50eee02343b9819f0be617dc0558ed50ef61dcc3ba846905ae065c29a87110e4218723eac0ab033e02343bb87730bee17cc0ca87d51a7e3b542428f270952147c042877b05a6342c991832d1a1e350630e853520963e8416493dc9a1702ac0cf808d0eee1dcc2fb85f3032a1f5469f8ed5090a51ec6854d3f8e761dcc3ba874505c224f438a90610ca2425c1969323083e15347f4816d051216044e047d5895202340cf80ab0faa3b542428d151a6b50e46854d158eee1dcc2f985f70ef61d1c39d93230c3a14dc19c4d0b832a02343bb8773033e17dc28f80ab010a015c83093870a6a3e6c83480f103ce058405c936d02811f560cf808d08d20b5ca4847b981721efc3e188b5114e1eb441f807100120f8a161c7770ee60b0a1c0c3a507561f5484f42c3a0ca49947f2420385c2080a0cac3df0eee02343b9819f0be617dc055808500ae1cec3a28195085a0b0c0cb83811daa4e3468282c91a1e02e468590630f72427a685c6ad1a15343e0c881df276a0cb47f24d0b87560b4c031851f00ae1dec3e087c3116e229c425883f08660f8c1f48457080218f413a801b0052504c074861d20f215f41ea4d059e4e1ddc3b985f30bee1cec3a29051208a1ee6305832d0a990e0616987730eea1de4388872128c64192161c19505a61ddc0468773033e17cc2168f270bf217dc28f80ab010a015c240840704063b541619063209a4c8c1648feb065a077c9ee8fa2858702ac02b819f011a1ddc3b985f70a3e17cc2fc819505a6101c1018ed5090202143ba877907560f8c41d883f116a229c42987c30972117421582c30172067468342c39e4e0b2479e80db2825080e24087730eea1c4438a87170c7a1ee20cac3df033e02ac046808500ae11a476a848f04060b0c1c0883f114e1f0c05c81df032a065c7f58fe5154f0b54a1d41978eee1dcc932932320c9065605583df033e11a476a848f010a080c1618057011a0e0441f88a70f8602e40ca819d03be20ec45a87b703221dec3bb87730eea1de42128d351a86022c01780910856065c553926503b10e0624783df0eee1dcc2fb851f0be6015c1c083a507561f549d9947f07cd1f563bb877508a90b0e16182cd206a1e9e074844ba69a031a1c0c48f0eee1dcc2fb851f0be6015c1f183e90816191c1c0420381560f7c0cf84691daa123c3bb808d0ee617cc2fc85f70a3e021402b84070406112c3d386471a0a409c16493230172077c7ef47a780ae067c04687770ee617dc28f85f30bf202ac1ef84691daa101c101844b091e1cec3a1866f010a0f9c3ea883b033a066445a80b90fda1e9a682c3df0eee1dd43bc93b30c8e115481280291eb91f56247939f0f730f9c93d84be8897123c1ef87770eea1efc3e188b5114e214c41f84b907c60f9c22b83a508964eca101c40701560f7c0cf84691daa123c39d87430cde) (ReplayFast.packedGroup 6 0x127c055806d065a0ddc9918d0f00ae1f0c45387d3034a3fac7d1815b01e2149c0a041a58f86229c41f87c1116e212c20380ab00da1dcc1698779065a0e6405f8063011a021402b87750756525c1f184310c7a149c22b845d0e1a519479482ed0151064e3a2873b07be1544254877b0c321ddc7f18f990bfa149c73140ab832602ac0f4819f09424182055c19300da3c9c0559471011a021402b87770eea02e43e088b71096069410fd04520c23b5495790630d5a116c21a41a580da3c9c0559471010a015c05c8193095202343bb87730eea1de40d2821f052a0d746958d310d5a1b6436e8d2d1a521c9432a9093093a422214ad0570942412a10fcf270eee1dcc3ba87790f0634c4754835d0d4e4f220c9c0ab00da3c9c046808500ae1ddc3ba8779080e087c0f48d0f033e411476a849d20c60eac3568d491a5621340c988a708522b8c3d88f3f03a23dc4018816900e1087e0368f27015651c4046808500ae02e410f87c1116e212c14a906b1daa127483183ab1a910a560368f27015651c4042805701721f1444c882d0f8222dc40487dd043e02fc169808d0f420d740d3800f052a0adca3347a19e4e415c24e83838f8a226441687c3114e20fc3df88b510a63c9c38e83832099087e20380ab00da0b4c031808d010a015c05c87bf0f8622d445387ad107e087c76a87a10fc218f413a8233200e00cc14180728fc3015c05c87c3114e20fc3df88b50f5a101c031939b293e0a0c1d28009074e401c038905f0466014c0b4802b01e63dc23d0c5c907be1ddc39d87730eea1d142a88f9b0a4e10de73383e70dba39aa10fc4a907be17242538407017e02343bb87790faa12a403682d3266902ae0368f27011a1ddc3ba8779094a127c251819f01564184825927d2111067e0f481eb20d502ae252806d1e4e021402b80ab01723a540428057015602e4203849f094a01b41698f2700c602343b987751a2a3ce40cf82c720c60eac3d0870d0e2e1c7c8368289043e22d441d87db10920f8c21b851f0a4e14841498f9b20d2069c0bd80eb02a1087e02b87ad10a601dc03984bf02a605a401785f91ee23cfc0e8821e8f430eac1638407011a021402b863d0ca2525c836883b107a0a2445a88b70f5a1f744258073086e001414981a6833f01b4793808500ae02ac05c808d094a345479c8407093e12a416987770ee61dd482287a10756067c38687170e3e416c14487e10bf221ec3d688b510763f7243dc05700ee01cc0a98169005e087c7b681d11e791f860428057097e215c42c8853114e20bc45a87b10fc221ec03985d9000a0dec0d34d1589521dec0f985fd0c3234520cfc4071e4e015c31e8651292e416c41d8289116a1eb403b807302da057c0b88169005a00bc01a8f391f3241547b68f3d20920744288928a8157101c24f84a500da0b4c793808d010a015c3b987750f7e1f0405588b5116e18f43d688530fba1c3438b871f097e067c8359057219a0d7414481a7000a01ca0cfc7730eea127c055863d0e1a1c7c3e188a7107e101c04680570eee3ffc0cf906320da0eac1448fdd9fba0f8a0cfc08d0eee1dcc3bc819f06ba173c6984fff8ee61dd424f80ab0c7a1c3438f8407011a1ddc822905b033e0a247eec5cf17593ce67f282c71fc53a5683582c720ad34563bb87730eea1de46938e951d1e0a4c1bd904481571f0c453883f0f8222dc3ee9497293e02ac831406d8e8e1ceca05833900da11f43cc87a308d24e1c9c247a385aa0004988848f09164eac690938d270e429a3ccc47d0952120468a902680db502c16a934d0f3201b43d18f4920691e8e036879928160b549a693230f46077c7a48fee8f47502c3cc8f390f46000279cc77905aa3a463b983990eea28fa036c7990ef2502c16a877307324c8c046877b0eee1dd42548d150c3201b47ef903d0bfa3a5474793e30e223a4436c800080db4c8c7b5877905aa1dcc1cc83770eea01b4746ced5147f4f8c3884799a8164c8c746879903be3dac24b8fee8f333a34a058a3f0002021479c8799206a1254816426580ae099279cce8d281628fc00082d5264602340c8877b0eee3f7481a8fdf1a4240c41d5907305924094a0687c71ffe3ce40ec8283037e29b27eeca3f281640e40004e8da8160b549a693231d1a3f740ef8f6b1e8a3fa27eece8d0952502c51f80010e761d1c3bc82d50ee60e6419c839b2646023404280570ef61ddc3ba87a3205a3f7c9c3816d0c3240f42fe8e951d1e081436f935a8f4702143ccc057059a02e43df87c3116a229c3d68801174609960b6827d00de001c132406d859a021402b80b90f86229c4008ba309521dcc16a877907320e6c991877b0c3201b43d1879920ad2e8e991805704fa099498d82291fb901b60428057059a02e43df88b510a61fb404687770ee61dd42fe8e951d1e081436e86d9174601b4a0f4e8da81628fc000932300ae101c74680b503be3f7c323827d262e09aa746c73b147e1d0c1ef866f080e502c000877905aa1dcc1cc839b2646023481c8fdf02da3a3424e9031075641cc16490250f8e3ce40df9400a0e7502c9918fdf05aa05b451f8001017e4d34046808500ae02e49af87c1037e22dc79c884b0f8e51748124e8d9fbe12a43bd87770ee61dd430c903d0bfa3a5474786dd1d1940e60428057059a191c13e8ba2947f502c16a9323011a))) (q (ReplayFast.packedGroup 6 0x17ca055c47d0eee1dcc240848508fe409c98785f3127a10b4844401180da02ac00881e91a1e4c8c0cb819e802302ac03682d31e4e018c042805700220584991832d0896523c0008429059202e43e188a70fa63d2421b444b810a015c0d28383059202e43e188a70fa610dc24a887a886f015c6928fee82c30044055806d05a63c9c031808d010a015c0a3948f28f602e43e188a70fa6112c0b084370851112e7a49064886f0e1422d44299e9241420a3ca9f028e06941c18429070a0a52214d065092a41821c2c7770ee61de41ae87831a610e0e0a390bd092a426a0d2d051092a412a0a3c49909464232008c0ab00da0b4c793808d010a1ddc3b983df00220ddc1968147070200041c180f1034a10dc2fb8d050a3e0b249db43818ef23a420a3c01100da0cb499180ab1e4e02340428057028e00041c181a5086e125c24e9051213e0b241c041a587be1cec3a285c90aa206921c1c01100da0b4c19680ab1e4e023404280571f4e3e6469082c91f460e0605c87cf210e1f020d2c0850eee1dcc3ba80f10a4e399c73586df276d051e1ef80850ef61ddc39d87750e8a129424c821f0c3215448288fa7085203c42938e6705264eda008c0ab00da0b4c793808d010a015c3bb8773028e0e04a3880b90f821f0c45b88a7109620fc22581a500220e142f9842d070651fc1d587cf275d0696042805700da3c9c16980ab028e0e04a3880b900c602343bb87730ef206941ae8d310f06116e06380e921790e0602b87730eea1c4438a8b9b0e3e521431e9065070242e4163840d2731051e055806d1e4e021402b8147043e51c405c845b20ca125c835445b8f8222dc42580ab043e01b4793808d010a1e841c28497093a4e3c3e7909e843f129424c90b4828f02ac03682d31e4e02340428057028e51c405c87c1116e212c10f844ba08a419476a8d210f9e418a10fc08500ae02e43e088b710121f7404687770eea1de40d2835d1a56069c0078aa8834b02ac03682d31e4e02343bb87730eea1c7482887831a423aa4353904c828f1ddc3ba8779093e126484f906524fa4142055c06d05a6018c055814703d2066c6874147815612a40368f27010a1dec3bb8773028e0ddc991832d043e0694225800108b617dc2f9851f1a81116e042805720ae1f84164937688971ddc3b9893d212617dc69f85f2843f051c03687730156023404280570eee1dd420387b1034a087c000906f059217cc05c85f90f7e22d46f390971bd5087e3bc82d31d2106960a3806d0ee60b4c3bc832d07320e6c991837701563c9c3ba845b1d19051e055806d05a6018c0428057028e51ec05c87bf0f8622d445388530fa6069410f816120d63d14830416185a63c9c031808d0eee1dcc3ba8779052a17dc2f990c9085a05841ae8d2b0d5a3d1484441618a3e015c82585450a6a3e6482a80f102c2050214ac7770eea1de48499057219e4abc1ae9435214d087e49e9493212506960428057015601b4169814728f602e43e088b710961efc45a88531e4e02343bb8775052a069410f4295815601b41698063127a526c2fe819b1fd1051e055806d1e4e023404280570eee1dcc2038147052a51c405c87c1116e212c00890451daa41ac3e785f3085a418a008c7c3114e20fc3e088b710961f740368f27011a021402b87770ee60e142fb85f30a3e10b41f183830022520a1c2c08d010a433c82b83850f9e429a14ac40700da3c9c101829520d5080e20380570eee1dcc2fb85f30a3e17e41014295811a1ddc3bc87d520ad051e055806d05a63c9c031808d010a015c3bb8775028e51c405c87c1116e212c0d290451daa1f3ca379062834b02ac03682d300c6066c3e2889910fa17240368f27011a1ddc3b9877908961e0c69885d906ba17f47f14147880e02ac03682d31e4e018c046808500ae1dcc3ba87110e2e051c0d2819b1fc906962e48d1524f1051e03682d301561dcc3ba87150c7a1c4438b8f2700c6066c203808d010a015c3bb8779028e1f547f14147a8b2507a055c06d05a63c9c04280570ee61de4055837726460e64687839b065a051c0d2800108b60a5416480b90f86229c3e987e1094221ee7d094471fd11f8602b908088b7021402b87e1059202e43df87c3116a229c3f687d32866116a3f0c057273e3f8c7cc944b0fe1069602b84a50946424c7d08fe902be17f49fc8193948208120a3c0ab00da1dcc1698779065a0e641cd83772646343c793808d010a015c3bb8407034a00040c98437093a1ec416480b90f7e1f043e188b5116e229c3f6884b107e1f4c0a3851f0be217e43e78feb1f46056c10247cf875651720a3c3e300220eac0a38fa28f6301b43b982d30ef20cb41cc839b06ee4c8c6878f2700ae3f8c7cc815b01e24fe45d887cf037606fc45a8f3d0f5a4ea403b8283200510de83790568327101c1ef808d010a015c39d87450b92064c2a882c901721efc3e188b5114e1fb441f84370a4e116e8488f8e886f1ddc3b98775086d069620380ab00da1dcc1698779065a0e641cd83772646343c02b84a5034a3fd47d6815b01e24fe45d887cf037606fc45a8f530f5a4ea403b8283203506963a280ab00da1dcc196873b07be12942a884a926461dec30c83771a1e3c9c046808500ae1ddc3ba8193034a02e421482931d523a3c2e78e6688531ddc3b987791a62349c2e78d1c834b) (q (ReplayFast.packedGroup 6 0x1e6a046c0111fb23efc32383df0e761d0c33782cf01a612a423e80570ee601b42538fd50f06268405c87bf0f8622d44538853107e1ba2035c0110ef61ddc3bc82d72146193c0358fc520ca4d3c0dc801f01ea02ac0088f631f8a1ddc3bc81b901ea3dc40ab93e500ae11f424f84a50946418c835906107561762035d0a305ae00443bd87770ef201ac36f806b05ae02341018469032a01947a2902684071dd43b982d70e220044031893d28264b347e580e505de4a020cac7750ee60b5c03587110e3e1c5431e90a30c9e004402b87470e7611a40328f451eb201b419e93291f7e3f5c1658281288102363ba877305ae1c44851864f07be12042038469040600440368f2700c61c5c327805728264b3407282ef25023f54a2a8fb880d70234851864f00221ddc39d87730ef21d1423e849f094a128c036819500d63f3c10f909f265206e40448fa70aa203ac2938e6b1a3a0dec9db41958022129403684a308fa428c32782d700ae1ddc3bc842d1f96021c1639329037202e47d080eb01ea1f0c7bb88a702ae4e0a035c011094a01b424f847d2146193c16b87770ef201ac1618fcd214e021c163842880d74fa404481951e4e101c00884a500da11f405f90a30c9e0b5c02b87730eea3f0c163806b00d202e422b845908ba18f43df8fc91e5a1c3445a804d01521c7c3d682ed1fae501ca02828700e5065600884a500da127c23e90a30c9e0b5c3bb8779032a40c41618fcd214e0b2c0438428832b0044252806d08fa0b5c3bb87750ef210bc99481b9004a0ad40ca82c7059640920cac3ab0112101c851864f05ae015c3b9877500d202e431e87c30e1a229c38f883f032a0f8a217c011094a01b423e90a30c9e0b5c3b987751f7e0b2c034863d0c8a1c3438f8fd6811b428c32782d700221dec3bb8779011a3f14832934f0372007c07a80ab00223d8c7e287770ef206e407a8f7102ae4f94180805708fa127c25284a320c641ac2179060811b428c32782d700221dec3bb87790896023436fcfcf0d4f4d3c0dc801f01ea02ae35380c6811b428c327844b00221dec3bb8779011a02ac49e8fcb269e06e4a0980f50d4d02ae3ba87772146193c2258469255e0194046877305ae1c4438f87150c7a02ac16380870022015ca2b80c700da409c07280b90f7e22d442986df206242ac20f8f948dbf1c7c38b90a30c9e1b540088301085612f425d841f219a17f4a0d408d8eea1dcc16b90a30c9e112c38887170e2a18f405582c7010e004402b877707be12042038469040601b405c808d0f7e1f0c45a88a710a620fca4a84bb214e115c228464f8022034406580d31fde3d349b48fce88970044252806d0946127c23e80ab058e021c85182d700ae1ddc3bc80b90f86229c3e9864f08963f3c10f932903723e9c07580f50a4e51a47bf464f8022015c3bb87791f964ca40dc8fa101d603d49de8f768897004402b87770ef202347e690a7265206e47d180eb01ea149ca348f7a88534ca40dc8fa301d65132055d0a305ae00443bd87770ef2112c2148f2720a23f0c055934f037203d432794130d4f036c07281dc8c9f00447e193291f321ddc3bc81b901ea3db40ab80310602015c24f84a509460b0c82b842d085f10bc2ecc4070a4e01c41f1845ba6c21eb221bc0110eee1dd43bc8fc502c24112214c44b05ae00443b98775085211a438a871100ca0f7c31e864f1eb24f24828902520b6022423f82cb083e3d140368f948853112c16b8011093e12942518429085a0b0c03682cb086d112e06580d3168110de044847d05ae004402b80b90f86229c41f808d1f9e087c93d932927163e9a216c0110eee1dd43bc8fcb02c2412a214c0110eee1dd43bc8fbf02c24092161c0110eee1dd43bc8fcd209a05869c481b8811b0044180842b00d501b60f681f11f5a4ca47ea406b8112101c02b87730eea01a405c863d0f7e1c3445a871726ad01a602b80890f52525a008c0690022034c06580d1016202b405780c9011a021402b82d526462a9c7f78feb1e621f1c9a680c71fc6125424c8fe900021f3c42688a70fa620045d18fdf065a50cc7c7406980d2023400880cb01a610dc0b087770eea01b479f8ed5267a418c3568ba700d210dc76a808d0022032c06981611e7e4cf483186ad0eee1dd40358de6828f191c74f406d8eee1de4046842d00d3023400880cb01a610dc0b080d10eee1dcc5558d43058601b40318f2705a63f8c82b84290f0612540a3948d0896290c0348bac8897415c3bb87731f5605ec735852120a901b600880cb101603440698d43086e2aac04687770ee601b42258fb100ca4d8c3c18bad002202343bb877300d637aa225c7770e861cec3b983df0c8e19bc4bf8ea30f064d8a036c08d0022032c069843702c21ddc3a1873b0ee61dd424a866f1a16191c74f8ea308961b643c1840d263a01b2225c7771bc905863bb87430e761dcc3ba877920ca42f45a0835d070a34ac69890b50d5a1b7484f8d29255e12740b0866e886f428c00880d3019602343bb877920ca2d04216c35d167a004404687770ef201ac680429581ce031a036c7770ee61dd47568ea50dba3a82008c06d00c63c9c169801108fa02ac0cb948f26220a5476a848b1e92058214ad311011a0a547a28abc832f02ac23e82d307be121c24681611a422e6c9c641618eee1dcc85a909f085a) (ReplayFast.packedGroup 6 0xdf20cbc0b90f86229c40093c4832b038406340b3a13e03547f540aba0ca03547f2406b80223bcc06a8f1280d31014a0f40118ee61de4034806b01560b7c1cc839b065a004499193b5016612741c14011832a01a405587730ef20b7c196839907363c9c9918383002202cc2528000832b01a4055832d00d64c8c9da40b791321f32008c06b00220c049e786ad27a102ce3bb8779037203ac9a781bb265201ac059944903de3fd2059cf8f03ca3eb2055c06b016e02b405a806900221ddc3a3873b0ee64c8c059833926523efc7dc81e51faa4e1c7e5808d0002065421486470156147c20382c30bed0236252846880d701a4046828d043e1dcc3bc82df065a0e641cd8f270eee4c8c0cb934f037201ac1c181bb01d6127c10182c90001065e0468069051a087c16f8d2126461dcc3bc832d07323c9c03187750eee4abc008830100ae3f2c98a8fc31f163f3c0cb815f080e0e0405c82c905263f6413294a28703015c3df87c3116a229c3d687d326fa01c2146c06901a2034c553421f811a02ce3ba8777255e01a400880570e8e1cec16a93231a420ce49948fbf1f963ee47e7827d080e05b403b87ad116a1ff49c882c5059a3f0ca508fd8811b01a400883010eee1dcc3bc808d1e4e0b7c1cc839b065a087c327949d01664d3c0dc81bb01d64c8c85182030d5a000210fc069011a0b7c1968f27043e1ddc3bc8381037203ac9a781bb00d24f543b983990736004418080670ef64c8c1c18a03191e080c0ee82c905260a3400089ff13ae428c25280a305da18644fe8a0527be28021c0c77900d21dcc1cc801106021dd40ca8fc305264c8c8518a3f04cb3f3c7dc8f8b0ef61cec3bc8745094a128c7ea85510c3250a47e5421f811a087c035c7770ef206e4075934f037601a43b982df065a0e641cd8f2700c6015c99183831406080c05f847d010e4d7c05c806b1f1d087e034808d05be0cb479380111f9a065498a8f8b02be1dcc034877907320e6c00880570eee4c8c8518fb91f9e11fc05c87bf0f8622d445387ed0fa608140a285f90bfa225a046c7470e7602340d280b381a201a400893231f7102363a3873b011a02cc0d2d329067102ce03480b300223f347df82c5059a3f0c7ec9323281a1f1c99390a31f723ef479682b71f9e05b4019943108ba4e82046c0690022015c3a3873b05aa4c8c19c93291f9a3efc7dc8089011a02e423e879907021e8a046c7bf0f8622d445387ad10020992036c47d090e24f4830406b80ae4d4a034c0110602015c3bb87750ef201ac0348fc51ec63b540dc93e5004e03d47b8815700da021c16486ad20c64abc22a906108fa124c24e864f20ca41ac20381ef0f4901b6034843705a24112034c06b0ef61ddc3ba808d00d23c9c1698383034a0654254845108aa52c4a094069811a00443bb87750ef201a403692af08aa3f2c01381b880db01a40359439011a1d1c39d821f00220c0402b87731f963f647df8fcd032a0194044848b281a1f1c1688f591e8a3ef4796806d1faa08a413c80cb0f064cb436b8bcc80d301ac046801100ae1ddc3b9877500d217dc28f842d084a114422a8457004e0e941d793031f923f649d680350802123c1f4883b116a20e41e680110d860c02216c08d0eee1dcc03485f70a3e01aca1c87470e76087c214c3df271a004402b8fd91f7e3f340ca8647075650341f48fbd108608a413c887f100a099a034c73b00d61d0c1ef866f2872023400880570eee1dcc3ba806d00d2109422a8027074a0ebc9818fc91fb23f549d68401091e1e0c1f289a1107e229c3e180b90196193c99e8f2c80d31cec035808d0e8e01a410f873b0e860f7c33780110ee63f3c7ec8fbf1faa065407487830c8e0b444cf80c680d301ac008806d28721d1c39d821f01a60f7c9c680111fb23efc7e6864700d10e0e3bd87770ef21a9a0cac01128c102360468195018a01ac79393e90349080e7cc94491fc5069600883011f9e3f6469093e0832b004404682c300da031403583010eee1dd43bc9439032a0e0c21493290372009407580f5056a06943568203255e348484642038406193c24a908888533f3c24a8fca8587031400883010eee1dd43bc8497271e12747e7909f03721ab401282b520a1065639d806b0e860f7c337808d018a00443b98745032a348485e8fcf206a42d432393290f063e9c2a885271cf90656008806d00d650e43a3873b032a087e994833c832b11f4062801106021dd43bc8fd91f7e3f349f08089281a1f1c15a8fbd1e5a089c0659442811b01ac008808d058601b410f8f27284a4fa40ca421f80220234161806d00d650e410f42c3818a030c008830120863d1424e842d0d5a422210fc0d308fa031402b87770eea1de40ca93290372009407580f5056a080c21292af27923e847bb808702ae4dd2101c47d00220c0402b8203010e02e43e188a70fa6087c3568fa3277a3dea10fc0571f6a4ef47c3420388fa031402b80670586022405c936d277d0656069847d018a004418080570eee1dd43bc8fcb1fb24abc9f08fcd281a1f1c15880891f7a3cb415b80b9006611749d18092811b1d1c39d806b011a4ca419b408d80220c047ec808d1e4e1aa47e1408d80223f64167840707be034c23e83010eee1d0c39d87730cde3efc32380ab27c212747ea808d0f4d02ae0088057281a1f1c7de8f2d04f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1f6044805b00221dd43bc82d721463c4c035847f01721f0c453880100fa09b4113822d056a3bfa03ec2d700221dcc3ba863d0e1a1c5438f84a31e3e1914785400fa8163c9c146940b001e01f4055410397ba3114059c343180d02ae00881031e0501f6a05800f01563c9ca38807d0166040e07280630e8e1cec19b8179010102ce1ae82d303d23c9c98a806300221ddc3b98f0f1e46122c3279265084e3d1445b8f0b0f8220a41d5843700223c4c3ba87791e461ab424580e505a60dfc17982b70532203443f884f086612c4683407d801e502c793806300221d1c39d8eff00fa502c7938f3d00223bfc826800f0ef61ccc3a381a720060c7c1618043273a011c7b6904908f2070418c8461152102ae007940b00c600443a3873b01563c3c081807d808201f2055d40b001e02ac059810300820b0a081c10301ca0b4c7938063034e0b0417b82c3003609d47af80c6858703949b841a780c61d1c39d804500f902ce1ae80b306ba040c0088f1f01ca1ddc3bc9413094a49bc59e8d2f050a0d1c1a88ef718c627fc9d4811f2561040e16987730eea1944a0b40b38022428c78980e50ef61ddc3bc8ee508ee1174686830124dd02ae851940b05a6003c793806300221dec77f90510156006c021804500824e7402382751eda400c23b8f3d2092194422e81c120b618dc56540ab80223c9c77f80630e8e1cec03ed33f066d01b60a4810280d308cc12d400fa816018c00887430e760b4c007806900da3c0c055806d20c6502c793904500d23b5435680111e0603847f2806326a211a2036c069001e502c169806300221d0c39d806d1e1e01f4055cf4501561c8c33282750036499a03ec00f00da0b0c0088f0f01c2502c03490af1e4e41340f49471262a427c0598485017201f40d342c380b20174a5241a781c20b4c3e087c5116e2264404882d279a0e14a0c407d9e4e41340088f0f00c608ac809804500f901b6034800f28160b4c793931500c61d0c39d806d01c2069c16183831e8a02ac391842e870702c40708f2728e20b4c03180ab0e2e112c3568427116e2254371863d0705112e9a08ffa8587038479380630585069ea058f27262a003c034806d05a6018c0d38f4501c20b4c22587230155112e03187430e7610be3328383870609d20d3d40b1e4e4c54007806900da03840f4947100c6069c1ae80ab0e4a10bc21b84a100fa195400e83f2886f1dd43bc938d0172017449d86ad213510be1ae80e105a6018c3e087c5116e2264404882d070a0bcc15b8299279a08ac03e80450d5a408a1c2c1e9073650ba0d3cf2728e20b4c031905d20a2122c0d3904b01561c94217865504e9069e07087770ee601741d580b90f7e1f0c45a88a710a620fc055871728b63c9c03183fb034d02ae07082d307460be2036c1e91e4e51c4169806300221dd43bc8f231dfe122c356835d1276109c45b87c1017210a40354069801e502c169806300221dcc3ba90a3094a1a9c38887150e2e1c7c31e80691e06418c03690650156418483680e100ba0eac20283e5107622d442984bb08b2112a034d40b05a61dcc3ba800f094a1c5431e87110e3e1c5c35390a31e4e4c543bb81e900d2413484f80b3211242ac163805d0902101405c87bf0f8622d44538853107e12fca1683e680d307a4a0582d30ee61dd400784a50e2a18f4388871f0d4e428c793931500d20384180c4a52825069e9859048833f067c7f780cf1e61067e06a80cd1e9901a60088eff00d63c4c7858f1f058e11fc02e83ab080a4e62007d40b1e4e4c5403180110eee1dd40cf800f1e06418c8228fe520d60384244859300d23b54a3886ad13020c0483087cf109622dc3e080b9019a4d4479f4069a0d612240088f0301c23f94793806321461a9c83280ab20c234542fe805d075602e43e087c5116e2264425887d0862175c22c85270a42417c7cd9069008e05f403c400fa8163c9c3b98779001e3fac853904d06ba01a4857878307460e7467c406980223c3c07090a71fd6018c3bd87770e761de43a290a30d4e186484f94b90bfa349c2e98d1f0a8e15440be8079008601049ce93d31549003ea058f27001e0e8c0348ff520ae0d741ce85d880d3164c034835d070a17641ce8ffa80d31ddc3b9905d1fc61e0c1ce8d94801f067ca0582d31e4e4c543bb8779214610dc07086a70d521aac36f83a305e60be415b87170e3e01a400780d51fc63fd41ae85931a5e33c41a68b3c80d31ddc3bc8fef216a41442c9835d073a33c2007c0b90f86229c41f87c1116e20243ee87bf116a214c3bc800f1fea415c866909306ba513c202839d19ee0f9433f8b36801f164c0078fe3209601a482d400f86ba4f3400781a68dbf0b1c79c905720a2164c68a46ab85a611f424394768d531dec30c877900ba412c849908d1fd20d742fe89388d4f128c49e443780223bfc1ae84368c9f004477f926f070a3c6a2ecc7770eea1de46788cf50b261ab48674469a0ca418c3bd87751e7e11dc0ec845d037e2b3a225d30b20bd10de3bd861900221ddc3bc926f1e363c4c77985fd1a4d10be07083cc885b03a424a80c6885303a41f4c497018d0f360108383803601f21c0d41101250c060088f0307be01943bb877528ea01f40218041273a4f4c57142c39fc603349a88f3c851b3f347e186ab06f9099625180c6843f17f47474203a8be) (q (ReplayFast.packedGroup 6 0xf6077803c91271d942f185aa91231c0c2d6488f8b7e1dfa446c6ed085d222603080c68c1f183c11148878b821dfa43fc39910fb0c2c1ba42398a3a1d2c11c832104b921ee16a842890ef4974054486d826604ec07b92ac90d71bbc063486380a60f52087d3b10fdd00f601e8319021d216640283d8906f129441b485385c64a5a428c6a9269209aa401c8030d5520de3c78836909b0bfc1af484b8bfe07fa424c02907ad211e11b825a907f1fdc3e5483b8f7e4d5a41bc2e30e2520d622b84ba905f14441ec425f846e097a416d3b900e520ae3b285ac9007200c36f835290531aac9a486a8904f0b8c063481d8fee1aa240dc0d724fd205e07881df0f764dcc09f480d83be06f4018819690170eb41ec480982d201ba402c3b307621d3a400c06f268e1aa23fec7650bc616b219dc79d0c010cce199874106751fe69ca83e48703020c1c045498a92152a3f9c12324ed1fb606993c68fd7120ca0f47e9811251723f2c05d27891f8604193fe8fbb19c495547db8ef24ada3eac0e504451f4e926924a82ab07840aa442d80ca10b23e7c481293d1f3604194b28f931074953407380ae01ca037c05700dd01d602b807480e3015c038407780ae01da049c08301250a5e0438296834702140d143e580ba0f92047c083011d10ce044843287c701741f143e780ba0f9a134c05b04d109b602d826c84cf016c133426b80b609aa0a0c0590281050e02c8142828b01640a2413f80b204fa218c089086110d604484348123020c048429b810e0a6a03cc77300f101ee030807a8f8f22bc45147c5915e21aa3e1c8b90fc91f06453881a8f7f22d4a2247b1916a224a3d4c8b510911e9e41b88348f4b20dc41347a3906e205a3d0c8370fd51e7644488868f37222443b4799911221b23cbc88910c51e5644487e88f2722744484791913a223a399c89d108d1cbe44e888c8d7322f435c471d905e2162374c87f11351b7e44c881c8d7f22643f94015916e005235ec8b70ff11aee452872e8d73227c39740158f3a00520cbc0d100ae065a355c05b27651aa6078805926d5051e0ef81468d4f1dcc97f464f80ca49822ecc0e324d10c8e3a983228baf1dd435d427580c609d22d8c7730f2d16be3b9879286e31de41b845ad8ee61e422d5c7730f29145e3a885168a431ddc2d6451d8eea1afa28dc7770b5d14663bb85b08a2b1ddc2d543f380ca0fca040c05f01010546030815089631d4428e44698ea21462225c7510a2910de3a8851a885f1dd435e44278eea1ae2190c75306410c963a9832486e71de41b9436f8ef20dba1fac06507e90fde03283f687e301941f84001884a00021fcc75325410e161da929c8707011c947401180223c6a1bfc0111e2d0df60088f0e863f0044783430180223bfa14cc0111ded0a4e0088ef2851b0044775421f80223b92101c0111ddd06960088f028343004478f419f8082035c9a14197a81201ba0a3c08501de06f40d040b98c5600aa046ca4103f901f603283f880f31bb43cb406b8596016c0f4942f26362004453882a80031d1c39d81a5001e4c8c16a877b0e8e1cec3b987750ef24d3419c839900d60384000940d0f8e4c9c0d381d905da006c03d828d27a601e456786cb15f101e63a38733063e01e42158a9115a20d1c53340798eee2a54536834715c900060358779001e0b543b9873b0e8e0ce41cc934d26461dec3a1807d00f202e49c3808d0cde0004214847706fa1dec0ec80e10eee1dcc3ba807b27a62b8c57e8acf15ee2be417686d3151502e6991837d1ed61dec0ec80e1269a0b5404487330eee1d1c3ba807b06424f4c54c8ae314e623cc2c9903d1fea415c7a982c5068a03349af407da69a03849a84079801e1cec3a38339269a4c8c16a877b0eee1d0c0ec8079270e0234337800104061ab48128fe31e7a412c0df864715c210a42158477159901e63bd800f2646076403580e10e761d1c19c934d00f23ee47ea82031e5a428c23b8fcf0c3217f422e8ac900f64f4a03cc00f26463dac03580e1269a0b5404480c708fa01e47ef8ff51fc63cc402d82c50b261ab499290a30946067c7f78fe9017211741d587c9086220bc4284079801e4c8c7b5806b269a01e4007873b0e8e0ce416a934d00d60384063877b2646076404487770ef201f435693252146128c0cf939300f64f4c551828f05262a1c9af82c102a64f2a03dc04300f501f63bb90251e7a06fc536827726f6400a03cc2d501c2031c23e93231ed602242c9842b207a415c7a9805b058a06fc06693a526be00b40a9807880d71de400782d50ee60e649a6932300221dec3bb8eef1de63bec035940d0f8e4c9c77b81d91dca0c0417682eb04ee06fc0638a7914da29d493786d9094a3c8a035c0111df6016c777800f26463bcc0ef82d5269a022477f82c505320c0406d807d018e000423e814708523d1403581971e15051e007800100223bec99182d50eee1d0c39d877524de087c2168f0b0cde051a10fc0111e363bcc3bd87770eea3c4c30c821e8603003c99180111de63bbc16a877b0eea07647728301037e49bc2148f1308ee1174567429980223bbc77981df05310c060088ef306fa1dec3bb877503b23b940df8ae2858722d43ed429980223bec77f82c50d5a01f4791428d8ef6499c23b415581da055409f400fa7d2003a0d3c7750ef23d72055c0452505) (ReplayFast.packedGroup 6 0x422626f92eea103101c209906d23f141ce2db88f2a0df1704479506d8046005c1ec506b80ca017c8349237083e4502834c407080a454a832c06500c2017c8a0815f2355290e1d38a42a0bf030c03280610bea417c2f9506380ca0184272854ca0c30194030805f229a43e42919140a0bf13b42a64fff82c643b248bc16d02d2057c8bd433b8f120cec46148eb80ca018c379866c918f23ac46349159ffe2454124824d122d4176031806107260c2c19e505b8b6a1dfa82bc2ed04b54156031806106060ce2828c4df25de18044338880a09b018c030838d0665412e3d98841080e0f8c004c00900e11ade35a86b70cc920b6185837084cf08a41668266897312e44168856a09319547b150458dfe1894332504381ca0e84111821d0c1a062a81ec1e3073a4d72427c7670b5d16962d281b88dc710cc37186e9109d21de43b80a4a07303640e680a4877b0ef43a7503581760ebc028802aa06305cc0a8502d8b6e10ec51f502786960d04599421b8436132c30c50258d8a1b0c713502383b24f9c5364fc385d6031a32bc5e30ffa224c3b9857d1f86185419484e50ea2151c225926d0cae1d3a80dc6250e521c9c53985d7084a0a2c2ca92d906bd401e26582111fc528ce8038a33136a042c5694a33820e0434519500793e22a5c0848ca4918f231c469810d119523ae80388e9021623aa803c109020e248a7ffcfff121209244954fff849e092c47d4ffb8ef21dfa7fac6f31fdf1d8c2d64feb8eb21dc27f4c4e51fcb1db43a74fdd829a1db47ee4fe38b7e18627efc767071a16aa7eec4ed0a2a3a342a84fd98eae1dc27ebc1d903ae01240544fd5888611e27e7c76d0a8d3f362e685949f9700bc1c04fc990ce14aa7e2c21907451a9e3b186a69f8713942f187650a953efe2e284769407280c2d84fb98daa1e1a7dac5bb0afa349a7d8c4df0ab614023d1c7a310c93eb6017806e9f5729e41604fa781560c927d1c5e30c2d3e862e685969f3713b428c4f99805e01c49fd87cc9f2b082c1d14f8f8f5614027c5c7c711813e1e16c823b04e93dfe20c82870c6e2d9a7bdc2d31ec53dde5c48b7307862d7a7b8c14d09ca112c2a5854d094249aa120c24104861d3a7b6c74f04860dd27b5d24f0abe172c43888830c053d8e11982749ebf022424487be9eb346e423091b69ea709e411482509e9b0dac0d84d0589460fda553c2d10572258e11a82ac92a3009c79e9251026522ee45d88a8833b01840ce445b89da341221ac43512a20f144b1443587920f044ab429b88b60f8a0cec0650a9d002e24586ad0592033c22e80910f6e201c3d48433086a002c0098aa7033a0a6a7a4d3fb011d1b9635686e49e8b0b6c0634f3f80a600aa79ec6270ed61d3a79cc48f0c820f921e6c0c5017e0f3413a4e8d89363a32798c1e126ee051217dc0db01510bd617d80bd05e9229e45383a29e5b0e1c185836e9e53171405181dc9e4f3c9c7948b330d0e335a794c6910d062caa793cce916621a2c66a4f23894a49d278fcf0f0b9e216c92987849e3708642dd8e669e2f21ec30e4f13808649fa787c4df0aaa1402779c4df1de53c2e26f85550b9e4b8c2804f078aaa3c0e2e78effa7de3bee3018ef78f3a230a779c55527de140442f88c09ddf047c1904eeb8d161dc2772c12706413b562dd877e9d5316ec2254ea389da148209dc0f5036104d609d801902693a861bb93ee9d3f1f0c4414e958eee3a462dc877e9d1f139c2254e8d876a0fca733c61d0c2e21ec1d143dd80a20f5a1e9c3d3003a0f72235c46b075e0f52731c5cd0c0537962da84e70a2d16762e9859c9b2b0de41b14d498eee1dfa6a1c7750efd3506182832298c7028c6314d3f860a0c82698c14d1a5f1db42a84d2d86063492695c76d066d34a642f85029a4f139428b4d258eda34860a683369a3f0a941ba4d1d84260e8a68ac5b708861452687c5b91a09343642e85cf11061802685c76d029a15fc2a54d05835a14822ccc5cd0b3134062cd8cf989c233c69748872825704ac21b4c8f8ad6140427f8105077e318e0ee847b03e612a4303429185ce0a425d8c7730b5a2eb6398877e974f1bec37c80c704222e8e267861897371bec06342118422031a5a0c12d06452cf60908516839304340e44b37903e1f8a57bc2a50bad2b96152836e95c30c141b74acd85fe0d92564c235055d2af60fc81c69557125c554c4cf018d166e270859a954f022424587be954b03640634aa38b6e1462087c1fd021e023a54fc45108aa0ebc943460f81ce183a1f4c0e707d12a5601b8059019a2a1c0aa8a8b8fee1eda543c1c3011d29e63a9825c94e718942134a6d8b7e0772521c03508020f9422dc45b00e1290616b872109321c3a51fc5e709da1452502c0fb0361280e2f78a018eca16ba4ffc0ff060a06c24fec0e113af011c93f49a189da16cc2ed8514930303d40e581b092ff096412d8307064100ee067803b08c6024a0dac1b1036a040428a482f80a220ba49ec08500b60b2c0f494a892771ce43bf40b98c5a02e232ec6570cba1d3a49cc62f0e9d23ce3a9877e917b170497d48b98b861dfa45bc5c5015122d63b385ac915f178c30a43b987720edc3a748a783a61dfa163c087058e4d52452c5bd08e5228e206864500ea4d14133489f900a0f5244ec49507e5226e37c85ac91330e740cb489789460fca44ac3032559))) (q (ReplayFast.packedGroup 6 0xcda798c0591e6126ce29d814d1f96042c08689b29f973df47c08f831eca3e147738483050a106c25c4aeb9f96043457386c915d53f2e7928f6900b63f2a9d9ccc90d9233329d7c64524a94eb61a18e50a7570d0c72d53a597120d1c72853a38ad215ac56353a18d823b329cfc5690ad637ea9cdcab9068e298a9cccb53068e36829cac5690ad61b0c6fd53939b562d5e1a38b56a6bf1b0c9af539195de1b2457c538f83ee284247ac10d0a061f9c0e248ef91de1b0c47a538d821a4e2c3f38502a71707e40e25181821a46029c4c55d1c794e1e6b986c31aed29a65349385887616dc3bb8bad26ee4d6c3bb93f7140a1dfc39c833c8d6b16c42d587630d694e0e9b886c915dd4df600c81b0a6ef02f415a802503614dae07a8138a6c715a42b585551bb94d7e3608d9e95af15b448b4a69857616dc21d843f0eee06bc1b6836b05421dfc9af898b005603a401680c908ae0adc23d805100a6011c07282ef0d423fdc793936301261eec9dc936926d64ddc5348ad90d222b5a9bbc10703863fb47788fdb050e107c03a536b8d423fdc086936b26e31b049b6c6c315e14dae5778ac50d122bea9b4cf831efa17f47b053639e963d442fe8f2e9fef3fdc86585fd216d4d7e398806100c60cf27e5cf831efa3dbc7b48ee70906033c0f882cb1f954d7636086c31d6542fe72386c31c913fce66486c31995262e14e80c6930f261c361898a8bf742fc2fd85ff1fe54d6e16d8f4d003e031a9a9c6c10d86393a8c3ce590d9239324b7cca50d8632a24b5c96f0d8625aa8c0d181230e17f48c5534186862bea4d1c3431b39265676d86c91d91264e4c986c10d8626524c9c9930d92268a932c2dd0e2136566338d9519cd46c663d86c318ed42fe7f885fd217d408e1a68b2e99c715a42b58c92925f24bc66986c119a924be36486c319c524ae49586c3125d12e606984b88dc7122c37148a38b7e408a43bc77910ed0b1e14088a283d307a4163489982da2262825c0d32095426e9a6909a9e3f1d7c78f4f718afe3dc2702c4a91c0920260188808a2f7016c93250b9881a42e2813d17b23613fa61a790269fab16dc7ea4f538ea23fa2543c0331ea5203616a819a806f00dc543459d89c616720b2c16510191fae06a87ea8fd3122c3f447e585921f923f0c02f0fc14b2e2dc9352a4c316d49a0443188fe10c284bcfb5212d496e01b9260a13f171484f46578eca195a22dc5b908b5055602c81548f9b032c3e6481b8082206a359c6b325950b6616c925aa6af014c1eb535585a20aba9a9c1ad0a354d4625282dd018d4d261098fe2a68306b4988533f86160cd27d8c10b1f611ee61c6884e85370ddc427400d804a006412e40038f72000c006829aa67b1dac19c93358e9619aa135c15f04fa03b40189335027e02d4056826b268a01ba99ac03104fa1f5c95193330f6609ac0578808a65b1d3419c470f860a0dc235ac49f05ba1ad438750e9894a1e3c2f95025809e04e2716d0251c5a1b2c3648e249c5b409476386cf1c5940963609024922f245c87b815921d14ca62dd85168ec31d843ad875f1db14c9e07480e50c353d263428f489c0b101c9364b459bfe2d147024dff8db61b646ff467b8cf619e43488b688cf72dbc33d8e028fbb08c43ee532586ea0ae43ed4a07a64a31ac1a48a06a64b0d0c1a789e48f9308c48a587c9229d433e6458dc9021a2b02118d0cf04614c8e0868ef2a63b1db42a28338a2e33d246fd869116cd3d26349868f17792d761e483c516b9395e72b83c91c5516968b8913b005e3d22080c1010b494c6e0be819e811b057407881bf019a023298bc04301e605d40995315846a096a988c4e70a410e06067848507014c3e3a78805261718a401552558eae49543c252ff875a193a218c3a908b210c2962c23b25893d260658f4900dd4ba606f8080a5c705b4068806e811b07841ce808d027d4ade45a8398a56318ac22084269133078c44c43318cd20cc4332470d8e1a35c42ac8d9a8e1b15542af8d7a8e171c2c062870ca5570b4c13a52a7809a02928bed0e902be45f2950c55b0ac2159c725529d81c2020294bd29712d2157c4b352978ad615644bb48b78176005c45b80a4a51f17140ee52818b8210da93ec4e109fd49ee2d381b2a4f318443bf52778386043e066810ea4df13dc3a7509780c201942a780c31bca425c2f9414183de149c0a0526da4da104c20c9230a4db486c20f921ea4d716dc23b526980ca005c0108a79201949860e19260a4cb021c1168014a4c30334048524b8b86349a1eac023002e16ec1ea5107a20e442c1fd9108a173101485c51d7803e005c09c858302611eae3d58770a3ab102420a9132a36346c490e8421243d46c620b8419246945ee200840d081648aa8a2c41320e1433e2058407081a48fa7b8c76d1ee10f562de83d4a19b450c1fe913a86fb008c00b875107b10006000837ca193451423090e0905b06b44164961886a25841e1896aa0bb1d9c82e50bda3aa101c8eb42318462107420f9234846348bc2109230845f08c411786b8a1730ffc89b49918cfa1a244c850b58e921cf42a650af8ea64972336c8f703f22532334c66d0e7a19a2855c1e12361429e3ab8784a147110c213509f814611ea475c76311d5426e00f925d0365425e3b29062a1270c6431d50918f3a3c3c301810503e60612846c45707b5) (q (ReplayFast.packedGroup 6 0x3b0c33886649ce7127c3884af98aa615642a38e748e33461c92c8af9132a4e0c92c810d273201543ab84e10d9239cc280885b0f2e494c96a88b30b363f640c8871906e20ddc3c34e738aa615642a38e7295f33a9457c8edb09c239fc280885b25aa166c0c8834306e20e1c6d44e7f8aa615642a38e7e9f0724bc7c1935326ba1b049b6810d26ee1b0c2b58ecf27363a627c1d1871f964f849f28ae315fa2bec7c18aeea7cb043436489951d2e33c476553e19dba3a9457c8edb19e334cc270856b19e13e0e3ab856b0d063e0a9a0d34115694f761c986b4a7b311540118f44a7a30ddc0c88370a75b15a49cdccf91a654e663648e96a7271d7436d8784a71b1b0c65f500f8d863362729c0e905f138de6d6834114ad2be657c810d1cb1380636c86dd1c01245e2e685cf1c6d0db6001842505da4f74262849f06da16f43928671122e403c72950238abe15d46e2500fa01e408c361834325a70cfc5de50238d864e62807d3cf1b3236ac6bb8dad132636427c1c77109c24f62729c671204625bc4c386c3197e33644c98cd69a6713847e6499389c23f342b592d31fb1245e3b3889a8fbb13fc29483fb0c011f4e01583130b5313c43a7436d893e10e426280bf01860bb43bc82bb08f60efc5d6836d0c2a18643bf87250aa607cc10e87390ce205fc2c083d9003206cc1b88377279216a41cf88311066217445693cf0d861f4c7288fd91ca51f4e28184ff021a4f422d4d393270e16a43e4c6c3156516a608686c31f06363c6d185d31b050db615d847b05da4abc212822306da403c2d493688e1b1f743e445a9877e1c3436193ad1a660c4c3e9837106ee4f8c4c985a88fa7064407d87d30aa615542b5854f1ced1f4e9c68adf09c21f4c2cd470da70e460c189939b06e203ec48b85530e1a15ac2a78d8aa7370ddc9f1939a922f064448b5369a79e4e4a807c2bb08f60efc4b790bf27c6403c8d850bf9982332c6728ce709c215ac519cfcd0fa74b5c27f436d857611ec17682a1255e00ac0d98051008e0db43bc877f0e4a1cdc39c87310e6a1a741b8866f06ee0cb42a887d3030a25ac3618a3326d24f84723436d8ef21dfc39287370e721cc439a869d06e219bc1968d2f0b0a0db25d6cbad1135262e079833892d723bc4b590bf15d60d0c4c553e389e2053c69753c386863a9a9cdd18327364f0c9c350bfa17e36629f0c5a91a66264e1a18992a78704343618da31de6360a807d00f27854f7e02983d8a7bb000c22a802305214f669698fcca7a733046658ce51ed632da9e8c4e115bd4f3e19f8343178d4f2681191b10d86335c9e2c34d16554f0e54e9181869a297a680d2d30ee1245e48b939a95af0d0c6bb436d92de2b5c1b647d3830a1f4a505c6c31ae526c63618d96922f04343618d011b1d1f4e2c687d3122e282c4d89181141d4f0696a8880a77f2044439500f8d8632fc6648cd7196607e47b55007869a2ca256bc6c3030a332456b89f09f87132454f486f9b2e2acc6d18d731b1e166443781c89a532eb42d549878d863322001c43f087616dc00193bf130e34a26a2c2db200e3d124c3d3c301460b4483c82b50996261a69bcd450d9234da694d3c5087616dc05193bf201e3f0c9e193c120f203940748f2908f604149e483bf03220a2c9e7935326ba4ddc6948acca79f1b0c3608d38a79b1b0c69d53c9877e0644145899519ea3f2c9e48acc9a5315ac6948822a793208c42f9187278f15ac2814cf5868633d2807c1d92786403a9e2d3c1125d408e63d902319c9261e00d89869f874efc21d8fc2939b0d241a389cc9f873f0c9e1c02101820ad27e1c2d11f854f0621d93bf1eba008414853bf8b6e06b492f85209edf3dbc72853bd87c219229dbc6230dba1aba0f8c6c303e14ed61bc8d3a8d4b1a943c24eff8b9e15541bc81f91dfd4ece1e292bca6fb338c658400380064df29d5c79711663f626ffcdff1c0d4e8609e852a9a9316dc6a4538591661dc29bec5b70a421cdc6a453778d864e829b5c5571c1139d636186c11ce949962b485551bb542fe55a8d87264636b27f9c6c31edf0d0c6b94f5b86862ad24c9caf3264639da4c5cafb26463a024b5cdad06863b7a1b6c18519962b5c4f9400380060db2477d3ab1aed16a61a18ed08007000c9c242cb95fe043472f41f18d823b3a02acecb0d923b72001c43b0006264c2db8ff2800716a43bb85b70efe42fc21d84c90c2a186417781f30aa60dac0c8898b043a015402f806100c601948eb896b02a623bc47a810d1f063dbc7ad8f691eea3b9c7be81f10596123429380d30802000a2d4c7770b6e1dfc39885a90876086c4c5806100ca15444c984c90c2a186410c858aa17f10ec85f9264a6b70d345985265a6ee06c400f9078a17f16dc21d892b1fe7262c26580e50c3134ce1a18eb495d73aec534c3431b310db653482bb06da10ec9bb935b0b6e10fc575926508ca42fc7f9937d26d60bb469991838d863ad41a18d969a6739245748ebd1d6234cc6f78d99021a0f141bc9182a4cb4df44c350bfa6ba3f2e75886c91d712bae21d937726b626ce3b385aa930f0f6423d436d94d216dc3bb836b0efe1cc42d590bf14d210ec1b6898701d2262a1b6c7350e620a841b5836d035e29a415d85b7087610fc22b82b708f6261c4c5802b206a00b4029804705de499435093b315d63e1c33283f11366) (ReplayFast.packedGroup 6 0x26de0fc91e0934f17043a88ffa83e307c463d496f88aa124c23d406d822e01b243ad38f15651e4e9e78daa8b3b07e44db44db8c06136c3b8429b9eb636aa14ac5cf1cc907c66658a9903f24f4a0b0c019036504ae34186851c1101562e083d10255000e00192af05361714051805502c21e4c0dc81db03b207cc43a820d02fe05cc2a781f126a610947248e451c7a3dac72d41f1a55e028c2e287930372076c0ec887502e605fc2a7820d041624bc2ce8295014617143c981b903b604140f886c10d864d7c9ae8e751a720de47794875826e006c7ae4793804a009c15a80c508a90a5605189950f2621d4451820d052921d62128a6926d91e4e05187930f2b084c4514793814610943ca88750f26028c2b58cdb134e0d241058a5690eb3b7466d8eb88f271b2475846b59b5e0cfc5e546af86a227e22cec6af0b8a2ec20b0c2ed02c225bc74c93831cb50db61a68b2282c3000c14d80a300aa1ad4176879302c20db42ce8874969f0d0c1a38b4e99a30d0c1a38b5a8b3b028c21293871b2e1672578c33f179d21d621280a30d6a05843c98d950d863ad47e68ed086db028c35a81610f26109443a836d201e336c4c34ad79902336c63a487581461ad40b086c319ad1ad62e28fc309921864062820d056a006c01281b9026e076a0b0c16105da1e4c05184250d6a21d4534c3431b5a336c6cc46b585da1e4c6d58ea70516109435a8ede90c3007412e46b59a8e3aec1bc8d3325b221320b0c2ed0f26028c2e2842518f620946728fc315e203140b04599804a06e21c4c1b903b5015614d800319a20e24534805510c216621c4ca6900aa0a741c49353191e1ad4051842519e61b0c3608eb319b63b3a534d37700a9269e27080a30b8a3ca40ec81050322140496b859a80ab16644ca89a700aa2b5a14ac3490b6101562cc8995134e0a740518c8f084a396414a805514d20d242d8820d1a423f8a2d8c3431425015666d8054852b0a542d84e59932a16649b689a7853a323c1c486b5134e39647228e5d26e239224d3c0a3191e1ad421287951fe6269c1a48ebc991f008c6474ebd814617142128eb11d72291c341820b03b206442cd8873115a3e0c7ec49a7934e1ad475e4ff399b62f227adc34114a93466277802a99a3000c14d85990146171468c8cd105da3d6c85f93871fe60bb405184251b2f336c3618349068617146cb8a110992083430c53878d860d0c6d150bf9f9642fc9c1c6c31ca142fe17686c30b8a10946d08fcd1d6a132430c820d1fd2293a7e6c4e10b9a34cc439887110be220c9ca8d369f971b0c7684f5b9b2a1676361859c9b2b1b0c74d4cd180060a6c2e280a31a3216646688d951d4b396c1768e9986864e1a6cac0a30b8a4abc21284e11b2a3f0c2648439213e18541df855309fe0f6442d805125aa076c73fc1910b35365605184251a52365466d82ed15d536561768e7e9a5313842128ebb1dbe17347e6887310e2217c4418d291a6f180c28081f3020a3ca2694c5530ada155452a8fcb1d01334666885989a43124c26580c695e32bc40ec46b58b8a084c10d93791fc50a5614e80a30b8a127c22a8023075e427c14a836b0d690a5614a81d89a331de46948bad06d611549ec81db03b2009c00e8cf5841204da647c0c308a920966608825195116c61c985b098c7171445588b310ba1e74647459981461714212896f06da318c3618599125e336466b82ed18ee336c66484c90c3208341a789f099b713842e28d3310e621c442f8883191d318e1b68599125e17142128ce505da31ec41284c90c322bc6106892b869e27ca412cce519ce171466590bf0ad634cc67883bf10e204144418c628b3324ac49787790b8a2eb4148436da71a330214dc00306da0a2c212829b0b32209467986c30d82393c5788cdb1a7133ce36186c11d312096001836d0536166467993910b320a2c2128d3703322b34412879b0b36461a679c00306da0a6c2cc8795a7323a922ccc5990d864e942cc86c30f2a33cc538834715e533ce212828b0d86336c69d82ed068633ca3cace9b0b3b0d0c1768d8e8b331e4c145842519a233d468c8e5d15aa066456688250f2a1e6c2ce85991c7a39242de84c90c3218540f9858127e6071267accd1051633d457d82ed1eb533d62128cdb1a8e0bb467a4cdb8332166c96c8acc99a33a9c43ac34305da36423c9c6af0b620b6c17692b68d5f127c16e938285370db4001829a86c71d8c337429ba7ee0a2c212896f125e0a6c35786c318ca32fc54b8cd90332166c43a88790f261e949db836306ca33441bb82fd0ed60cd2357c92f18ce330454c86af033221e43d28d9505da46c2357cc6719824e6c54c429b9fea336c3618c65197e2a5c66881990c46166c43a88790f261e9435783630daa0a6a66dcc6719a633946608a9919b6066427086210ce61d642cd887310f222b43e387a51fd60bf41b185590ae60ddc65b89f30ece34829cdc1990b354e0e15a802908a94dc63ab85cd258237329b6c3431b213f2e0a6854e9f0715ac2b78dee9cff0d0c6d64bc9868e2f22739c3371aeb03ec0d94af9868635d238cc0e709b10e261c486b486db0db414e8003255e10949ee8e730e3121861a1935e8e333e0c2de877924b21dfc39c87310e6a24bc38c86c126ee4d4c1459371021a1b0c57c8ecf1d32138428088610f2e1e4c45993b71fb2)))) (q (q (ReplayFast.packedGroup 6 0xc319887d0f9218d404587c90f4246c427087c9104a0d240e4821b185907263e48825185a16f430c861508aa154c24f87250ce23f64455885d09fe0d0c0e4820d1425022e55880030c6621f43e4808b19ca2bec7f19349041a0a6a045c87d0f9220941a485b10b7a022c30c820d139916c63e482ed12563f8c10685b0925724ec577482595323f8c9a4820d125631ea3d0ccc11d4e2b8c9a4936c8c6b339c57e8fe32692083471b4633800621f4319842526e218d48d887a11d621b4462447a18eae34cc2e6856b13261e6c43886711186220c3c28ebd0c0118d662186d11d2d18ce43e80030c660bb431a4633884a1144249849f0e4a0bb433886331d2e3b2c76489931d6118d643e842500062ac44d1882501464abc5158a691a5118ce2128453005200741d787a114562bac9af85cd15ae0974319863523d12b5e4c98a0a94574f0c6c849a3a6822a6243bc9a319a51aee2b483c509fd166e3bc925c84371f249a4821a862f0f14804400390fa0c5c3e48ab100061aec2cd47c989264e4235dce2f0b7a186422a80c5017e46041a186bb04260bca35dc21b0f91166e0018e7488ab323c22a8a9f003a036443b9039014a1ce41ba8d4506e1000e18b8ab110fa1aec00184510926355436286c30b363f8c1a4820d14551aee18b846d00071324001808b213e028c1d793df05810c5e43e8ad718a639d48c084250d86310418b86a58d8e311a18bc4e10eae34cc2e68cf10f360c5c46186a50d7531063638c409a6f1b0c7dc4b4f81aa40f256bc2ed1b622b5c69b8b4f25a5336e6c9833f17552d3e5a783431b2d2d3e43e84250116028c66d8b4e9a6f35544b5c34312d52b5e6d8887d084a11b40458ad7198a333c2708d330b9a21cc438885f1106338c69b4ad790fa109404580a3201e336c8038ad6a01f31cc593c34d164d36c6807938715e32bc46d84fcd869a2cd2558cab11f9a21f49c681bb1eba04349b88c2d04364e543688425271d4e567588e97084a4eb46fb5391899211429c6cfcd15624e347ae538f988631249d68c20a71b46c44d183430da230329b8cecb0da2316a5f2c6d117c92ac60dd808b05da3f3441887931f9a06ec04582ed15612ab655689a2a6bf1b3c7184fcda6be06ec43e937101163f3410d938d18a54b3e1a38b1a843716f4264821b1ff61864062873907424b3c1b781b3004a0aba7e6cfcd03764dc40459180a71b043436184250d8e310462393ad183d314e36186c718a54e0e06c80a49f9b4d7c9b881bb01161b0c7e653719c5e4d7c176937125a71b0c9698da0a6e30bb436183471f870d0c5a9421b88aa00742de8fc3043602929b4c7310e6a19927adc5bd1eb54d7e0dd846d011639d29aec3c319094d4e2e787848c9322c43c886488c47188c36e93bca6971b0c61c52d98aea32123eec79d0f321e5c3af84df0b9e1f727f9c30b1d9f1dac19c4e5d9e5a0e1c76e4cf58132076467a81da90fb397443e8f831fe63b3c8d8cec90da23162767d1b10b6e0d0c3688ecf18194b5e3b6814d0a9546c62db83431d9e36727f9c87d1fe646028c1c4c90c31460636190bf8d8e31427f9c6c310fa39747c185b71d9e3f361a18fb98d8e302a7c1ce751ebb2f943688cd29eb7132430a4edda58a4cfa767cf2d070e3fec9628731267d39d63618e749d7b12a475cc6d50e493ace10c861695232a643628a909d330d0c60643bd87760ef273ac6c717c139963388fb90e49397643e8e449cb3127c0634e459c5e30b2712c30b070e0dc2616ce250da21b3c6164e25989a1b4c7124e2f8d8a1b0c3638c2a9b5b187c3a74c9b88da2f943698c9a9b2f0d1c5a84d95892618620e3c343038d359e1a191808f4f1e9c0fc836f06ee0e7a6b2ca0b1d912ac66b28ab11b3935961a188309aab1b143618e2892d71b0c4b54d218f4e0e7a5d6cd2f1f9e05342c74b5786862d5a590c33f17012b7e1a38b4895a70d34590487d85da21f2565c493089d26ce1c989b292771b3c567487d90fa3654556893a957b15642b78dda955b1b0c5568ab18d9e359a556c6c30686282e3678e2e927721f46ca893b1b3a0d0c764493b927625ae3628d6492770d0c3628e2891eb1da433248ef8ef20c2c79e487d9b2a11b4418ccd30f431b3c64d43b5876a126c227459b8d861b14565446d8d8a1b0c64c41f18e6e3fea0e4cab3078a2ab20e3c33f1769022e0018d95011611b4160800d02c306cc43e408b80063654176842503e2132430c86151ff607cc2a9873906ea0dbc0c8816103660ddc01383d908f6022c0e493c911de282c1cf88310d861f0c0e38ad283934f249b487a1073e20c436187c310e207242cd8ade8f4323d42cd88790f4207243e448f59b1e2ac46aa83c511e907c600181f112760dd2437c7570eba3b120f8c7790006365417692af032205840d98027062611541b78bad06ee4f8c001842503e221bc8c18aea90df109400181f1004a25ac437825d0582022c55e8343130f0cfc53b486f84ba0b0404586c310dd07c60f8898703e2009412e82c1011646c46908abd83f22af41cf87c31061365621d85b71b2924ee3bc893a9b2b3fec39c873126960a4269cc6c3194934863618a96851b17042328493089613a42738454843f1dcc3b2874e811b080c0d28293043e02341464cf38d2a19f45db4a4583f207d45224bb18ed219ba52bc4930c29) (q (ReplayFast.packedGroup 6 0x3b2c72688771d2e4abc6698b35868e2ee243bc30b08b602cc76481ad23d2389443b445b88b61ce471749dd846a4b9a22dc9dd185a323c22d89dd966a02cc69b86c7069e27741a192f11ce92cd685f80b3861602ca575c34f12392ac63b4874f13bf189c98540b393be02cc9c886c315620d246248a469563277c05986c315d52ab6515802a93bf02cc3618ccb27c202cc3618ccb272236641a792d892d732c42b18c88921b0f3c21b472d80a60f5c357c02904b50e46486852a81674e44059855f0af215ac36186d1187a277c9708c3884371cb42cb40b3872202cc9c886c30d5e17344b586d1155a1d5c9708c3909c2086a556c6d1156125ae2e687570da230f4271821b84363bac58a46af92564b3a10dc8ab115221c4929821b0b2d179e3578b3488b70e1c79692c51f2a35121c8cd290d862f920f8c13d066502ce0598c2d1256310c2dc82a703e24e6a059cd29155a1db4059875109ca3db40d68e9881672ab49c88d29072202cc6634391991e06b4276845b0b720dc44b585190bce0e4400d80210052113c67a80c69d331b440814aad9d322ab2059c6d101653a669c886d10d863a62556cd29155a49846634afd9f9222a2556caad1a522bf4663c6d117b92bf63c093911a5206b42dc837106ee1b445ed8bd90abe3c0c57e9394955b34a49679261155a331a930c1ad06e21d44273926127361e347b64d299a524e44967934b23d24abc62152cf854e4dc25f5d2cf17d54dc63619370a7234e449ee53e78eda4be29f0c3051dde323c9f053e589de3cf29f0cf2d070e4b14534876d1a894f7662893d98d8e3b229e9c1051e1d0a9e15383930eca29a29e8c6f31fea21ec39253cf8bda16b2621c6d10d86310a9c8c6d10d863162153d3911062391415393ce981b1b4469b8c0ca79f0e4c3b389b3271f16bc37c85ee854f166c39c82a6a6971b449a542a7835a16e49c78c8f0fb60dd44b592c50036090c67a82a6a7231d4c9c853c990ce22a2758c3c9078a36fa352c6a51d614f0e3af84e30ba6243c3c44c8f804a323a9dec8710b2d4ede04f928e9c5f166c71753ad8322075a77dcefb0f114e9602780688e4f1c9c2cb483190621b0436386c3189d3db63bc8f6d12d54e6e2dc81ad1a1e39b67368518a733047404f81daa72b2fac7798bdaa723166c72251e9835a47a29c7c5eb0876146a132c06504c94e3601484f6a70f20141eb5381877201f29b6c5530a0148862a5854d094217ca8b7c3c1244a488422e916e8d671de435953638aba32129aac0bf0be94d062bb8dd09407031416e8a0294130d44504530f946a0d2c6bb421f89de087a96cceef148d4b4e1828eeea57f127422852bd89de1d3a959c49308a139fe2128e7ea55f173427083050ad646c443988c11ede4bcc0c883770e1d46c642f91b10a014a8608292eca3d31f6c1fc4d0d8ad2343495e51b1820a0c828c0c3c1095a15a4972927ca073127422750238eb61eac95e500789da311a7e6c4a90b9218027dcc23526a93e86270859681b3075c0ed80d901513dbe2708fa09d8f3b1c7524f1b8ad615bc2b98a1e9dbb4abc2a34ec78ada15c46f84ebd9d7a35c2671cce31926333c2b48cac99c73b1c67192d89d8f32242b78ca29d7b15d46a84a07940e324c51383411abd3a9e1a18347137d3a965248a270ad228da750c33f13a12d2e1a18347169539b624e85f49b23017c030818c945328a49b190231b210c46188836e854f008412282a7018d36c65149363195228dc9508e40945339b45148db09cdb38e472585631b8d28a62ac856f1ba9288e51489c11446289c33f93089c6f018402f818a9b6337c42ab8e709b2339042ae8dd09a8b0e1c0a883329a7312cc25a8c829a67157c6434d29825a0c82657ccaf198e172c65e4caf8b9e17346574cf185a2036c17b4ce79f9a3202660c31106e132a62bc855f0aea2872647c1a912d528e651c85670af6375251cca1f0ac628e2189c0bf0bdd0c461888313005525be4b784788d670dbc359874e98b70ebc2274c5798ae1b143638c3298af316c3698e3098a701649c0408b8242022a626c387267d31261c38f94988f19ac3338c4189460fc2534c30b14d130b61c38f2d0eda3b7257ec10503e6075a577c30b07260dc2571c30b07260dba519c4e114652ab618583930ece29a254cc387074521f60bf83a28d1f21f4341868f1bed21f676386891c0d20c641886cd0d923132418cec70da2315a236c46d10fa20c443e846d1aca21f454c846d05da2ab256bd2531d412ac61a489de953311b443e8c2c852b173414a492b8ea224aa236c87d08da3552534cedd06dd28ae3b589cd8c521d3a4d1c5d30b9a39c2495c5c31ff511b6495887d08d924ee3a4873f1275264e1a68b2492d70dd495983709257000c49589a705da38ba49dc2710cdd24ae4b5887d934e000a412c41b082a102490d47c98ba639b23d0c74b06dd0f762da84e707b918d62c18f1a8c671da43a743dd889637941d783dc8b631dac98744558b6a139c029804f086d086e9e892f28007000c10d8e4d08aa1b4461c44558006086c7528ca88437086c22a887d05da0ba41858f2d1c4a0e1c15792c5004a06cc2cd87310669115610d887d08a2114c062802905da0abc796421b8d86086a14dd2bf1fb1086e0018f6f1a72000e4d980028393093c1268b048117082c0ee40039562) (ReplayFast.packedGroup 6 0x7f606881fd277601c27d8c06500c6482c919945711861f744ae435f91b20d7c4d5876d0d56030c2fa897112f6511c032806328aa482c9199457117e424442e8fb111bd515e3aa87850c8e1dac4ce545586be1db42c2509180c2017c45f88c310ba42428dfc401244d263e46c898f0b9e17344ba506591c2173c46a435f8eda0d7a355c9ab0b9e25ea1abc5cf20ca173c1cd806500c6018402f91ab2282480413e833306ae0ddc1c3881927de24fc3fb9365117e1aa43558821159920a69a6877e86bf1d9c39888d9269a030c2fa88b900ca018c030805f003e26ac4bd895d0b9e1dac199899d06ee0e1c1f093ef127e06c48d59065228248048df88bf05fe09f4414882106bd513600f801728995146105818ca89f0434281544d831a062c1058138920f1db482a48d991b2241a99ec06300c23b2e3a5873d06711ae617f86b8931b01940318061267926260c281270b0925de031806112d30e84199492983a623ca46cc98d004251344c48ecb0eb20d1c1a8892911b20c0c772832127f625a40828977252e137c7c7cf8f0ee151361a3892928971dac82a54478a3e4a5c4b885551319511633082e0a8874bb412e504b8902412a7b6c0a31ed900de06680369d4716cc7514e7d8b7239f2747c5b51d1d40c607990308caf16ec32b4951805225429bac05926e908e615c8238a883104c01a8070a87f0bac17280c6a86b16cca1a543d80a2227aa1dc051257204ca384c7630e1216ba9edc0e727b54ef6455819927794ca62c1932897371be45cd47e789c2042428087e725e950e616b819aa86f0e3c0634eb38b063acaa1ac5df0c3150ce0fc8602a82b505439248bb91763f62591c2c105ca0ad24e2c9c506920d4459149c593d20d1c4e2542f8bae0b64337539ba04e44e49cd914ea85b053c2a693ed0a954d76962935ca857052419c40d781ae02a2a11c20928454d9e3a5873d066d4af69b387ae99eb1d5c67a465f8cbe1d3a8d1c21314d93a4e3b5866a9ceb139c27581b89c87014409b49a39346390c74944d38176030c2694cc1805606a46604d9786164f9a672c76d25791d863b08e7499530b0417382b493c733944f18d97234531b6636834d195131b66358347168d2c865908c9e95bf2b7c636542984664f9aa13c3031e7939ee73d85590ade354a751c5db1d45344636986c71a21509637585d68e531ca43c445a98ed216a22ccc59905594dfe3bf937f06fd508e0dc81d8a83f0de41b0541d892e17d2803c73f200d39f60d58e7c9fcb13b47f24fd39fa61dfaa05c0c52815506e16882d70bad506616882aca82f07ec8f05411a46e503616a82f2a81702fc179517da2fa05a40ac90f69fa73f4c0ec49d3875e00aa2f3c5e7068e0d244e9540985b60ad2a03c6ad052d50161dd844ca8031d3419053ff82a20ce267ac76119e94fee0a693e71a564fe616f827493c7365c4f1835116394fce1718714a7db12841f953e986063f929f0c37f215d4f761a6834f13a54e6e1ff913ea72b1dac962874e8dc71ab43715371968e32a61a18b1e947332a451c5241973e0cfc6c54b4d932631c45a5c34716990db65a5836d18dd03f619c80fd0e9d48de05e8398a0d348dc8349240a6bb1db42d4534b8a3a1bc41565341823200aa985cc1d0ad6305a973c307061200aa962c30d2589228e03180c1114548866128c4b0ad230ea29ec76d029a4882299c53d0a661d3a96cc4ed1dd54b3e9e492eea58b0c3c0154ec7a1f6149c8a142e185c209d250fca1f143615e46e34a1f8ae615ac50f4ea5a42648641ae91c29c9707340e7818e93270d0c4c94e438b9e39a248bc9171c852ca67638ea52682392a0e3c1c71651339e0e680fb0309263e4c789850b9625f2668c9730aaa25f2578cce719a22bc2957c76d09e20c3c3a7526189c6174c9774d5799c60d0c6ab525da1e635ea8f4c0a31f7d46960a683329fd31d3419a4ebd8b1e34c42c24d579aae357c6bd85691b35355e75e856f0ad6355a67fc56f19fd3a861bc835e9c8738e42e98e429d231dd47484ce599ca46947f48ea0a34b2d641a28a14a3473fa41a689bca1e72e3c19f8cac81ef03dc07c874ea17f02fc1124fc98412031a673cce719d93db62e284789e07453c3f091789dd716e428a4ecb920e19fc4c44ea78eea49726cbc3491d4d071e0e38d971b352ca66678b29069a31d2451c06107320cca108c211018e025c4514e7d89ea148273ac7591cf93996279844e9c5f0d0c5ea4c2d985a35e2512ca251ce9156e7328e2f0ae2156c6ee4a9fa5262a7c21c929a945f15bc2bd8a2e986b30d42b78559183130d661a8563182d3a5e3618abd957a37342b18e3c9cf735442b18d6e944b39ec51d855714493a1e3b486669cf715c42ad8dda9ceb38f451a85651b9939967208a370aca3742717ca270aae28f26a2d1a521e6101c8d14d298eae1d6c7434cf58eba39ea672cc7f1fd227da3c9c79319c9334e127824d1631332e0e58616998f0eb41fa4aa9898e2aa2647c6890d161a0c5b64c49878a3242621c757115622fc7328770987b1de44794c398ed6199a616c34319551a961e486a497cb03442438a42974f4d7464a492ba10e2152487c75f0ba6138c487878490ef02fc2fb46a5878a37021cac3950df616ba261c5bf174e16b222dc6d117d10a9e26584c3018d02ce05986a5125602cc22d8ec9054e))) (q (ReplayFast.packedGroup 6 0x71483089ab02b60d0c470894f02420ce462688db11f21d349dd8941238206644c241c591b207148328349135507164c785b5018617d427385210176018c030805f003e04840c681b1189a088a0abc00712fa041406185f502222364031806100be007c00b8cd112e604e409b8f0f10ba220c0c681f30396074c301898f265a1482003c0c30bea236400f8017000e04e409b81570b9e4184a238061235a018c905815300be063413e81cb03a247048bb80cb005e20020abc01f002e001c09b8139124a018402f897b068651444a240078222055c4c78007124a25ec4ba810500c6018402f83430692251446a8333189a04840c68377126e23b40f992f325ea1f0c45f400782ae263c06185f50222236405d806300c2017c00f9061038a001c4c1815b11be04840c688f70366088c1ab822f0a4647040cc8c4d127d08be03088f12359056e2b0815f2359001e0e2906111b201940318061003e005c2af9233241646b49d7815b037604c40d9815323821aa43eb9333068e214413480af000e20020adc1c502b60d1c471415b91b2157c03091ad20c20484117815b03c20d0c1a39449000a065a117c8d90abe018c9058061235a0194919852520c247840e581d1238245dc065822f0692235a117c55f0ebe3dac30184871102494c1178789068e24f20e2d06111b20184498855f235a0714474812128b1071649388d9003e06ec0d991c10332246c71287ca82af236406185f5003e005c27385b50a42055c1af9061038a24c42af866d026223a446d87cba50a26dc48e466d80c246b446381cb167a232a0e2d06109ce16d429088d900c207143e588f70cda231c0e591ad11be2cf60ad91e08f97007c00b81bb0f9604c2478c55d12b91f2e05d806100be063446d8222838b418427385b50a420644082806100be007c00b855f0f9606ec098818d03e6071474f86028f97018c905806524664ebc27385b50a42018400f87cb118e06c47f988f08f9701848d6801f002e04c40e581cf23c245dc0ad81e1005e0d0c1a3819686bf139c492897b0f9623b4463835e8f97139c49285b50a42007c00b81bb0f9604c2566c3431289055e27380c30bea16d429088d9003e005c2e7892502ae06ec098897b0f970d0c46d894482af139c2e788ed118e41941a486aa822304440ab88d90f96157c5668aeb8eda2512566c8d902221f2c2af8acd06862492566c157159a4a1446c81110f9615e42b58553003e005c6c88131212e234a566c1110f961cfc3b6893591b215e42af8553252e231c46a47cb82ae2364088855300c2017c3e592850eda25ec2b0818d11bd1f2e088873f15d619b62a988d9288e158446388de82231d9c59e851f02ae24d45668fb10b0a41ac0ab8935159a2cf4061851f0bea253446c806500c2017c08891db03f619b431f88de822313e40318acd00ca030c59e851f0bea41ac03091ab00be45040ab89351f6226ac39f80bb044a088c0bf815303764614451803101da04441998d0f0f960ddc4c187f70d524f0a835c935167a25743b583e113393ec6061851f0bea26ac46c894d0e7e02ec03280631f6248cc905897128ae230c3ce943311ee231c46f8225282d2cf649a8aea959b24d45668aeb8eda25ea566c93511b2147c3b386aa926b055c566893511b21db44a285cf0ece253a566c343126a23643b687672122249249ac15700c6018449a83430ed61d9c199892d12660ddc45d867d123d24d603180610ed61d9c1998949129e0ddc45d867d128523361a48aea9053175c1458acc86bf0d2446a4157919a055c3b687671052449c1af893520d60d1c59e506b930a257c271876b133e4b3c97b4b3d818617d459e88d8867722ec19d867120d52cf63aa946306ee22ec33888ff20d60cea49ac3471209233646c835f0eda157c2ba8954918f170c59e415791b20d7c3b688c702ae157c2bc929711b623520abc8c70ece449c1af8157119a236c1a488e0919b055c46381911052449c1af875500c6018446d833306ee0e1c3c48349117e4c1446648db80c2017c00f9463070e06c4105863f824206120abc8c70322030c3b687670bea20a489388d906be1d54030805f003e18fc3b5815728c60ddc1c38789036222fc1058821030a4fd408289371de624d20abc06500c6018402f801f002e04dc2c4920b235a4534919918b02ae4ebc46d463f92fa25cca3184df0eaa0ddc3b58387133e250417f93f5104622b43e287c70ee218fc29448c79c4a1db41af882901861d9c2fa873f0a4216d42dc9297118e007c00b8139224e2364030805f28c60ddc0c293bb03e6180c441888110ba494c979945512f9518e03180610665231e00f80170272231c2c4918aa8c3066499848298ece1db4414545591b2018402f858912e63c3c082810d030a082c47c53bb80c2017c00f8017277520a64c785c9224e0d7c39f88d900c6018402f801f002e0d241999065070e20a49ddc18b031a082c4c081390b6a1482414c7310e7e019475e85b51051449e3b39126a403137c294512791b21db449280c30bea24cc2e7912700c60194900805f228209f447d512791b21db449289330b9e030c2fa835f0abe018c030805f28aa449c9dd945f917651761bb8332a8b71484493545982be232aa2ad3af0ed624b29ddc40d123d4ebe32393ae86bf0d7c49850918b9e24ca1afc76706bd) (q (ReplayFast.packedGroup 6 0x151473b868d1bb915162b7868b1bad061e3a891271c8103762a9914101ba15142b7856b0ae645f40c389c0a2fb45043a98a6ca2b319cc5964a6d963e04345324187820a061c5b2454581ba154c8a087531666043453b810b13a204145b78569176a061e106818681bb154c8a0867101ba19dc345868d0d0e1512348c75314a2042c66f45718efa3f2406380db03b9151608287350e621d4c4ae8c931c063834085810d144e2b1c0c382090a8a15c447a866707de504a2b8c6f727b51516a0787250dea3f220c3c77d03ba206c0c740dd8aa64504082877d0ea21d4c06e85710ade15a42108f49149e335c75a8ecd021a2bcc1068a6d0c3a206c26483d31e0903766fd8553228204143be87510ea615ac33f86910ae603748ac8545144237b4867820d03ba206c0c351598aa61df43a88753144237b4867820d0c2d03763388553020a1df439a87310ea21d4c39b854d0a8e01845108ded1bea433c6fc85e10cca08340ee86f7018e037430e51418ea245048ac8e510d2a37228acc7510d161a346e851418ea22e245c7868916bd449e3a88e3b0d162e1271cc2170c392b6e3a8875315b632c40868e3891db1d443a9896711da04344924aaf8ea21d4c6b78c71021a2aba2a7c3ef0a9d43de3508e86a1eb18942eb5091854a0aac12d48b98ea222e2193c66f064e1d3a839c535070941ae09d8aa2a0cb1bf4332484980362122830d35d005541761c68fdf0f720e8c82dc4a528713fce22192ca9fd3129424e8a729f631d8c37e86669f17015c02c805d21e93dae0f381df21d901b6273830b035e01b276ec4e51d871db40a6854c9d3f1d443bb905a8723137c3af93ef0b9e15541c84e678b6616fc0d940d78082035a685c4e51a1536467da85bb0afa01442254a8b894a2a2a6a6c6252849348607a80f90a41346e2e18436914b13244524d0f8dd629ca668c77d03ad316e39f8fe880e7032c0394373851606441ae83731a351e1624a83f68e4f173492992d50e4e1e12626c61501ce185a5dbcbb71f6e070c7954bb7838206f4797467b80c2399a33cc6790cf51a16124824b19ad19e63428c4d177619e45db4c4d8ce61a0c5e046858cfe1a2c3488ec28cf719ec5b78bbd0d0a2f2a33dc67b1c1a2cf63468ecc8cf71a4c33d4acd806601c2545c2e30e21295e0ae816d02de43da4fcd3030efd0ab612082ac936f0dac0da41fd83be07f24d2c5bb25f5263e12092c6931b00bc03849858d9a1b2460f497d8926316a4a2c019128925d61c689f892e7021c0429158928b009c1eb419383c2064c09f40e381c60202425c0d51095250607d8150927f010c09b493d84b201a449bc303009e0c82496c2d71a9a49d2493c491090a1802491c6730c9524862218aa2923716cc2ef85209217177452b851491fb05340c648f98b96180a335c66b258a4f9a478c47f097523a6973802b022a0c82335c62707da19aa471c4df0ab24eac28048d78ece235a46dc30328524fea46bc3031dde2254976838d1dca013c19b928b0745233609692ec91033e2c3c44865893a1132428c74d0e82152a3e5cc3b189615b44f047c38ea6509a355c6250ccd19b622485148c7f1ddc8394605a5363b72292c05313a5121e2f492d886bf35542138d6485530fa424a8546853b0aa414e80b286af00c407781bd01a2068c95e80708563017c24e80c701be1872121c48707560f8a0adc2b1055a090c2134155a4b62a2c0aa4157800e0444061815b0ea2055c1af83570dda4aa42d685b50bdd0d5e0ab835713510d7e4d286c313310d5e364899885fb1bb42eb4157800e055c1a3904d068623f2117c5b52621056e0ab815b11b2018c030805f003e005c2c2818d031607cc082813904160ccc1bb822f05fa253419dc34711f90bf61a189711e1e09ae6908864845f2b344bd4157924a2364003815b12621d6c2af904d20ba246c088806300c20ce439c82fd0e9a0ccc1bb891f06ae22ac459882110ba1e741b08191045e247c46c891d269a055c25688871241055e0ab826b06750d5e3b892f70ce22634496433b80c2017ca19860511d207cc31f426b8b92172ca2d422f924a056c46c806100be161449193d30315056e003815b11964134466893082b741340ad88cf0686237a0adc349068225320abc5b50c02172c493400782b6055c003811111b208bc19d89330aa64cf4135433b80c60184a2e426b8b9e019403193ef1176230433888ad0cd624b497b891e845f0d1c46c8913068e173c2a9806500c60184199933d06ee4fbc45d88c10ce222b4335890b25ee23fa0adc157000e0444492815b12a907163128af682b7018c030805f0b0a16341a1894506660ce446d83770e9a056c1d0818482b716144be875711b2154c06185f50a1e14844c7833a82af25ec003815702a616320abc007018617d408888d90182018c03088df02ae04144d5893106660ce41bb874d06164fbc779893f073222fc4b888db10420484287852127ea23dc0cc898282af237c003855311b2018c030805f030a07cc4d586ab0c062204929945d27dd001e06185f511b2018402f80070316055c4bd88df0ac245f20abc06100be062c0ab88d50af245f20abc06100be062c03280630abe45f4470906520c248cc90591ad22fe4ebc1354007800e25f446c81570abe26aa0abc157000e25f449980c30bea044446c806300c2) (ReplayFast.packedGroup 6 0xf4c8044993857e202636889e082b30d040ac816902ce3e34778880906324f2c7ed480982d63fc43be87510ea632ec29b86190b1d1a0e56c810b021a26e22f3c6c919d103b677a80ed1f21151e203900c8907162c10c858487071d4c659868319710d060b5835f0bce0e0c2a38751090620240a9810b0682163c6bd8ad90c1a4d22404c48302d60d7c2f383830a8e0c643988739132605ec2c0818313ca202419c80e50e6a1cc439c87510e6e018c4f38f7b1a4a2eb4429866490133bd480a8f910512034c076c80901da4d1c0a149e780ca3dec1f7880d1a49279685b901d1f5e3c74076814301a64a8c3d9904b28824b6484a49938ea21d4c51b858f021a26e410989e28d23101c84a448382d60d7c2f383830a8e039424181830101120e1c18347069205ac1af85e70a8e1d4434890b71e3a034c40487ad0f6a1fdc38e91a31f5e05ec29b853b0b1e432c84a85f90906101c25f86c914411a461c1834706860d242f387390d221a245a9899313951a463a8875316be2d1c4e0820b14d9151e18c90c32162337c80b80ab1e2a0a240b4841f22fa2b6c4e0438382d60d7c2f380e50ea6279c5998cd70a8e0e0c2c081831926333c34690b71e3a12d4141827d080e33a480e903f212a1c94119944487071d443a98cad19ae2ccc07281f3020a1cc439c89e313ee0e840b48109153a27946958335199e0b4c44483830e4a0bb437a825917d21a44342867720390e0e07287531e4e33a417b90b71e3a12cc1c1909f193d279e3a989e71c8e4564364875320922caa8acc9f506a22cc2723d40f0e4a1d4c4f182ed04b203948ac901d1c8e020478e51598ea6278c1d080e50e7234ac44486f513d61a2c824c35113e127ae3a991591655151e3a990c30a8e3c9a4f3c0e50e621ce439b89e71a4a4be416a92d105f21c9403182912532128c69849e78e72264e1d08d248bcf0d7c0b587310e721d4c4f38cb31976179c592899313d61a2c63890c3074205ec19b4f4f8ea216124f3cabf0bce2d2c08689e7068e271c1058a6a93cf28f41058adc86bf0d7c4f383a11e9e2d2e920834316953d3e3a98cbb132631c24f3c35f13ce054c072816b0e621ce43a992d702f605e48588f1501a64ba418c9017157e096408682b7057e0cd47a782d30fc24124988c407211d4ba639887390ea60cd41699413164a11f414190171ef64124119825d0c7a423c0298a4320f54b5e3988739066d4a163a989e293cf1d4c2f389eb147a0d1c4e345e7957e1d4c0858cbb06a22c922b8c6cf13cd0d7e33880e502d6041439a87310e721d4c39b85e713c6349497c837705aa018c96882f90e3e2abc2c0869d044619542b88d310bda12742e48af123d222ec1af4aaf8e621d4c4f1873925f2018c692928515b64b5a2f3c5e70e3e1a822f3c3a101ca05ac39c8d251a562abc98887310b5e05ac3a9831925d24df42f38ceca6fb3c547908f010a6e1e0c78c53118ea602043508ef505da0962557c7310b5e1d4c0b48aaf1c8e1a841768259202e408480285370f064062723c16905060c644de4aaf8ea6179c52d49359c8e3e7c7ce80d3148523b6337869c82d705ac06e8aaf11da24d40a681050aa62b6c96b82150e621cdc2a5854d09421ce4692838b018d4b5e111814d01be062a56dc7310e721cdc104814d1a4a4be496b854d05be12840634935955e03740b58753157e4c1c49a820b038e15ac9204935957e2abc56d48ed955e154c39b8cdf11da24d44bd53078ea21d4c9be8ca095b72b6c2b58adca517169c2f751a381da050a723c7231f492e9e391901484d308a413c8268955f03740b582170aa61ce455792851a492bb6728824d171d2abe06e816b041a08643a98add13262aba27ec4fd174d03760b58553020a03740c7467b857e096206ec16b020a037433d4abf8ea21d4c5c28e41068e328233dc55303121df43a8928b0cf61f2e0a68a2881bb03742a981050efa13f440d81dd0f96187498390830aa604143be881b0d4207743e587230c391f2e3a8875319c604349d18aed0ade2afa0b5c16b0f9527a63a887531c8e2e1c1268ca293cb084c8d1819f1de11f2e2a9877d0ea21d4c4f28a3713ee237c08689b913c61f2c52489e90426296430e861707460b5455547cba62217e4527875105da1b443e549e98d92293a4f2c7510ea64ebc4f4856f13c94ebe3a88753138a15bc1a389c0a6bb0d1c4e55311949e1b2452c530585c64f6a97dc2130c2d3e8e1528f2c915f224c3fe88af1f460e3c9ed52d9a106014c8c54dc7882e107483b4abf9b8e043455f528b8ea205349458e40a59f11c41e94839a6c220e2048d3b101214b2e069944095bb1d4c56e52bd95e61b3c568529b8ea21d4c6e88c93252f0434563528b8ea239ec3a9925b068615bc65052858e621ce439b8cdf25ae4be42f082df018d496e3a887531cf647861a18c86974f1d443a98ba719492b7665d87511c82043456e51db8bda226a154ccdf0e621cdc15480c69c73133c71c51c19ca24e7c75a51ab8ade46aa8d6cded273e37222a3c725281e337c39887372532031c2518546a35715d4723518b8ea2202a8c2c6cf1b8145fe24b9298a2831b247064ad98ea21d4c6568a37020e2b62893c20b031d337e398873700c201942a64545821a337a0c3d05b0e49037606e84fd2281037606e81870a8a2e7c2b78b608a8b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c947b28f7d1ef2120401c80cf08ba024c143c7bd0975038e39287510ea60bbc1be83d313ae038c1ec8029004e0ebc53c91e90272462c8f4802908ae1c9404082e705da1c5c148847d0dea09d420482871526034c25d885727722b3403880311ec910263a887531e3a3c247738ef90c8a26fa143c7510ea642dc80a8f7d050e09965368b5e81c71d441e9837d0efa0bbc17380a11cb211da040c2ef02ce020413280e3216e41dc845840d13ae3c42071c08104ca1cd439887390e4219945f4908320e21024206907b1e0a038c40d817d16760ce25f4c75105de0b9c1be83d3098a031a5a8c75105822c949ef4b3b9f0e3dec1604a5f8e721d4439b85851d7a21ec692426594be0bbc17382650e490206040841902ce42dc200909514bf0b9c216408182ce1cd4398873905de2cec85b8f1d0e4202ac40d808114be199416090951f0e0ff456e90c2967710541ff81670e6a1cc439c8b3b21163c2484780e30e4202ac40d817d0cca0ce47c382c09677059c1738a5f085a3c42592c029003a3eaa52fc16705de0b9c93f804714be10b483b4a5f85ce059c177808124fe297c00d87310e72105421687252162511456ec17d0671297e21690b682cf0bbc254872502ce10441fd8413212a3c7493f8043003a3e14076851f1881059e52f881b02ce2b6c841841f1e092b6e026918a82cf12a40b38405083e3c2252fc4a90e4a1df43a882ef14be0f4c56c847705820df424f907894bf1df43a990831e82107c20d8f0520f602ac93f8081030640240218fe7050a07747b983190386297a56cc77d0ea20f4c029847715870ebc1ec4abf895211ec7a09071076a1f3422e907495271d4c537c15313c51b9616486e48d571bac3554a6394c6479c144911294c70a0c1429128937f372c561810d191926b64d689bf03f607dc53149bf96a207d453749ad939226fc0fc89ac81ff03fc0d84a918da22ffa535cb1d03922d4a51bc6cf182927de6e186cf1bf927ce20383fb227527be208922e8c67139431949ed89be156428049eb8b7e4aa24f3c151066d27961c68336939b1d043a58664938b19c4206926c937b1d0499a4993a2361ab489549758ec6189483248ad8ee61d8c4e6485f804e13cc0d88aa290571b2455b471b8416048479446838876177428a467b854a0b0406d80a682cb17a4415415587f234fc027909081bb157c06e40ed868203b40b283190cf6055455f467b82ca0c64076834102aa2d2c1a083a306ee05ac076816506321a0c1a3810d02aa04143be8a6b070e0e340ee8cd116762e8433d819127ea1d5c80a88230f4a208445688c518861dc43c3871b17391a0e0b2831901da0d043a8868302aa390233dc7530cf51a0e3418165063203b41a0816b020a1df43a9815515ba25ec6c581dd19a20e8c1c380db03220ddc16a8d23018e4fd4411885f0cf6405c73b877d0ea237742c283c50c32177493e8e6882ab04140a6818501c202ac93f881b1fb640547c880471e66402423181548d0705940768341020a1df419f8683021a29dc0ee8b9f124b053440d81848d071d443a990f28a6f02ac0c2416581da0d04082875302ca32ec49286830a6d24963a9816518fe1d4c66b86c919d21a46176845a8d071df43a9814d031206142c0881b199e07740fc8a9c8a6f1d443a98cad19ae324c1e28fe7029a27f40c242f38d9231f20b2c0ed068205941cd834d020a1cc439c87510ea62c941b68b2b25f20534169818501c2206c93f8b1f05e6011c1e282b71f3a3f9c54a8f4082cb03b41a0816b0efa1d4c0b286190d0614dc4928c7718ea2c7434586911fed249607083a305aa017c39c87371a6249fc00d93fb07de031a348c7310e721cdc97c8d310caa1a7229bc0e100be1df430c87530e6e32cc6388cb1074614dc1bb82d51fbe32f406388bb195e145422386c3196d1a0e3be834102ca186407681050ea2063c0c28571829a161229bc75319661a2c59243838da22c020b3cf1d0d2242da0b2c0ed068205ac082816502ce063c29b818482cf1ce469280e100be172439a87310ea60ddc16a816718ee214c06385ed0942320445d86710d1619944f5416785aa038402f81050efa1ce43a98387103649fc0ee801b0032011c0d893fb018e11ec5db8fe915210596076834102d604143a98c71074605940c48167030905961bb87530b9205ac082877d0706075c5498bb701b6059445d838d19790e0e1bb85c902d604143be8753070e0e345028cbd03ba22ec06d816482cf0b541bb8753124a17243a880e1018e059445d8cbd0bca16120b2c753124a19c40b240ed868203b40b48167253a3bc20b2d2990705056630c8ebc81db05641a0816b0efa1d4c39b80ed13e2278c4de83a30d160ddc4ba88bb0b9218644f785cd13da14543a989f10d8627cc221857081db05641a080ed068e0c64082877d0ea21d4c4e2810d135a07740cf867b1de903b60ac8347068204143be87510ea603b44e28259021a0afc0ee89ac81db00c40338159068e0d0c18c834102d63f6c80b901502ca03449718fbb01da1ecc4a085370d7e40642fe81e5040905661a081050efa1d4c0ac89f7149e0c6434181dd033e279c4f289932029279e082877d0ea627dc34181dd149e264c77a49e5868205643a989f7063227942098a2693cb1d4c4fb8751020a1df434181dd149e1b444f08f29057e) (q (ReplayFast.packedGroup 6 0x11fc3a887b50e3a12ec22b83d2826f11c417382ed056e1c5c1df80350fa21f5c15f9015082605b403893b90f6a215c09b87f9202104de15f816d00e21eb416190150576400400a87510ea60b9c38b88450e3a1fac80c849d026e0d5c22b909f0142130425d813924f617e42428f651f7640840a390e906ba40121abc73508a20d5c2eb871f203904de2c885a7026e3eea1abc44d24e6114401483a5201a353413a848107ca19147fe413783be1d443a9807106ae1eb43d98f6505861afc0248139026e06ec42581a3202e03c40bb8f908faf0adc17682e708e21f4401a83bf002a1df43a887530e2e11ec3eb8f4b1e66104c15c8a93164a01c43da871d0fd63d443ec84a50ff23d1c22685910b4e3cac0ec81df06ae409479247f988b223c23ecc7351eae175c2429039097611647a347d7802a0bb415b87170fae020420984010d3a1c7c80a90bb211618f415c904f1a9a0b24134c3b504d242723ebc0350fae405401d87bb277205b403847d7806a1d443a98a9300e21f843d781bb03864ec4812803b1ef91f4601a87531fb63fb4a0184131e5e00ec3dd93b914de01c2238c7230e421cd439884710cce1994321c063092a0a42238c72301021c8417386431ef609d480e902100522274806864108e1190e05a872301021c8417382ed0296500c15c8b25113a050c84190d1207e416484a83a7091e1f9432387f88287050c238ce0316d21a2c6fa426987521184371414ba03a40847fe864305022da205ac75107a61c8c04080150ea21d4c15b845708e22d4415c8f33005e1f343dd93b9081201c47b281531c8500560a582e7004a1cc439c80b501e60bb43a9833904ea18f44f1815301ea0054006802700321d4438b8269027e1f44019828303da0f643eb841317d11f5e7e388011f391f463a88f911f76405480686a90902101c52187d920121c7441a92b884d30b9c01287310e7202d4079833904ea1cd43918721085a19920f6c75305064dc4621414b8e621ce405a80f305da1d4c19b89e30226054c07a8015001a009c00c801f05de034c06880cb02963e347db8fed1fb61aa4391803305064a8c04087b300e9052e3be8751101a05fc11184c70c2a3d2c1ec849d08e6029a05ac75305da02d44f1413fa88a03ae32a8724816b05240758753001a00543e882e7003e0a440a58aed02a6009c00c8717016a405423e87310ea21cdc1ec9009082651043da871d097612fc22c85f92022161424e849b0aa102d639b80eb0ea6003400a87d105ce007c148814b15da11f40a987d7004e0064398875105de1c5c0198bff07b202d404089bf0e4a01c425187b50aa21c74a3e8584816b11f438f869d126a02d43d68acd2862510420390290caa41c205ac69d0c7a19c423e877d0e621fdc3d487b104d2310405a849b09420fbc32a8473205e226c81d902908b210c42098db50ba6370a05ac63d0e2e04fc05a81ef03da1b9c45d8c43080e4512621c7531bf62dbc1268c92988318f484290411486195484c4269a6ca09a249ac63d1f663e7449a94410caa1eb47c9936504f2099a5ffc01501d61d4c00687d105ce007c148814b15da054c01380191f4a2ffc3d6847d00ae1d441ec90771efe42dc38f869d217618f4521908b0936128432a909d216640cc0f782cd1ebd2ffe00a802700321d445669431010240cc1ec869d0caa41dc5f4c40121152bb60a982b7015a034c06880cb1efa3fb47a5817b05763e94827813f0fee4054141933a8297007c39887510e6e10b421484c70b0a052c2a847d18fa20052536d07b082642c23ebc01505da1f5a4f4c751098e28a23ebc7d725092106069841d097e514c03847d78aa61f460338149031518de2ff81c6802b0064177927f002909ee3a8875304f618dc2aa93628c6f09ec3a98a6d13d109ee13d89e90ab23ad41268bb484f71d442aa855f15d909b63a990b10bf6071a0b3c7310e720ce20a1c1430c86191484c4143a0821904815401585da0054788872301021c8c78e8753001a3bd400c80270ea20f64782863700b3356401fcdfb069a2d9a01bc80d066d005600c80270ea20f640b3803709520bb4177928502923ba402c8753001a3bd40a980eb003e009415b8f05007e050c78e87250c6e416c78c81ef027e1f449d886bd00763b8c15d8efd010e08ac00a8253074e09ec78494451df1050e782871f1e42121494281491dd2054c075869d0c7a09b478483a707ca20f442093b1254600ec354814302823b8c77685231e320734111860d1e2909b60a487310e7209b20b3c2ed00324a140a480270e621ce43a8816707b21a7478283fb1e1209b632a8338806f0bb400c928502923ba43a9800d1dea054c07580270ea23bc401b816707b21a7438f81e1027e3c1431e8f210fae0fec9998f090caa3be4166822904d900de77882ed05de4a140a980eb05ce1c5c01b80f301ea3ba477681e7027e1f6438e928502262fa406a801f26de12ea5f4c02700321d4422b83db014e3c142318ee2806f3bc406a84a90ea6003477a82ed05de0064013801f0ea20b9c38b8be9137e1c7c7908485006e215425d845707b63c1422c8bfe806f3c84773801f056e4e9c9d880371dc60aec77e82c904560a5c3568bff9e1a12740634be99de212a43be86191e3217f43a981c694db156466749bf803e4a623ded3b9081305a4038437d9eea) (ReplayFast.packedGroup 6 0xf4c83a90710936019414840098c7a4a147ab8f4302a6195479b827928624d1413340038062013400184a900120204209871f028e1a72004c00301a600c402682b9164a01dc17382ed0e2e01cc942815300ae00247a094410f6a1c7425d847d090249a40cd40098062013415c8b25000601cc176928500ae054c06987510ea61c5c029825d04663cdc0578f57090a202c25d8f4310ae191c9cb93b900121f3a057c031009a1d4c029825d000612a43be875105722c941ed84770042127c14840578ea2115c431845702a63cec06980570e2e3d0401a845928823d1c3d687b50e3a02bc38f849f1eaa113c6a68f7b112e3cdc7a1822d058a0b1a057d3611e76021c39a85d71eae1f641da848505923d447a184bf0f7e0e9c2e883e280e7000c2548031009a0ae45928753002a1df439a87510e6e0bb415b807308f602bc22e846320ea4a140a987e1037640940538f730bae1c7c0779082815f034c3a983e480e7034c3a8875300a60f6c22b83e4800700c402682b916a2000a009c0cb1f31000e018807705ce02bc00980031e961c847ab8491091e3d4493483e8800702bc00980b105da005403b804d152600c415c8b25056e01cc7cc87e108ae06ec00180b50e42183c07190ad09224292071c48b08c2421205ad07708c24272057c04d057200c43be871701021a74391871f0c7a35340a38f4b209e11ec85d8401059209a48454013806201340098f4b0e421cd43918f550e620b9c21686651ef6050a009c2ed15260adc0658f990062013415c8b250e6a0b9c176845700263d2c7a087230e4200d47aa85d71eae2b2c7a383a9250a054c03887ad26c23ce42168f428027115c018804d05722c9403b80150ea60bb415b871700e6000c057846120ee411c390908514de1ab4164802f0106015c03887e10f5a06ec40387a90f621efc30782970dca41fc00985d50fd102be3a88753213a1c8c854928502a61f840dd902501de3de2001c77d0ea21d4c39b903908a62b2c05380030a4206ec4c087e102d23df2039c02f05721cd415b86a31a9a175c7bd871f0e4240cc85b904f045a0b141408297293201ca053d03908a6000c0d88520809b00c403b805705de0b9c17682b705823ccc04180cb005e0134942815300e23e643f087ad0376029c80a8721016a183c8109009203211842489011092622247c881ef0f7e0b3c16690051ffa018c7a240a780623ccc02680cb05da4a140a982b71f32118c80484a9009a00c479980cb0ea20adc38b80e307a61c7c22b90210f9a1214143404d80620b043be875105de02043918ba70826101c804900d24d20f4c23b849b20f100c615f8137006201342098adb201101360188137015e0afc15d80770ea20b9c38b804d013a028c053871f1016052c80440a780ca12a40f48724809b00c40328137015e0afc15d807705ce1c5c05380a1009a40240a581e989462a920a5d0010e6a175c81083b5090a40441d48356814f00c40328137095201dc3be875105de0b9c053880b08e6126c5524031826e0afc00a87510ea64034203814b0e3e407401880ef1eca068e024813881df1d443a9929b219e1a2c1324031857e403438b82e705de005403b80af026e052c0189009074e00d420384810576400402b8739037607340e88fbb06ea3d94077840903d21ebc802917b263e3ff437c94128063101c24082bf0ea201341ad9011044e0f6c69a8023037607340e8905b1f763d9480c80ef0062164c0f587bd0fbe068a113c7510ea6115c05184bb0272215c7b293b9006210220a5c137057e40342038481015e0aec80087172042052c1ad90110d5a0eac1c08457044e12ea1c0c75107a50d6e026875108d5052e15f82bb2002408439a85d7026e40342038481095202bc03b82e705da1c5c80483a706ae40440a580631ffa191c5498a428297052c24e819a86af11643fc86ad044f215484384328297408439887530b5a40640a59005101a4c7c23684a682971d4c3c18af0826f02bc15f82bb200201dc17382b7202a2e9c39080b501024084164842d201a123c0a540af857e0aec800807705ce0adc05780b101a640545d38081026e10b40a5d0090e42408480e87350e621c5c8068665074e3ce4320814b107a210c0318275274e1ba41f4822726561b9c2d6901906b61e0c98f9004826f1d44967407785ce0bb403b80d101963f6ca018f2e80ef11c409b807701021c7c34e8357057e402480a8adb0a8d0d5e02b877d0ea20adc0a39009202a40841e9841d080e115c23b9017201a41cc32a880b20323ff41668f33005a0e040f28fda828f1df439a82b705722b642eb907708f6411c8428407059241c455f8655076a1edc8149075100e08b4a034077826e11c43a882e705da0adc03b901520ee500c15c805315263d2c592908d1f3101de09b80150ea21d4c17682b7028e0d5c03b8fe71e822a4c3f081bb038640947b943e594de3e6203bc75300a6097411980210ea20ae459283db08ae005417682b7152601dc8128f991e4a00c403887b50e3a0f9203bc751164a0f6c22b82b703761f8479b83e510ae4ee413e807687cb1c5c25d847d05210d5e3a887531fb64024799816d0fc206ec0e18f650587014409c4147826e1d4415f9009009a11ac09b82bf201201347ed816d002a1d443a987172022051c03880311eca04e405183d2828f))) (q (ReplayFast.packedGroup 6 0x1ce40c1817d1f1a0ce419b807310363f6c7b0877d058207747a68fb7176e1aa441f803c80730bb43a989e30e621ce4177881b24fe006c01c817d0672511459d864301d500e6176875313c600b401c817900ea03747f8403985de0bb43a989e324fe007400d881b00661cc439c818906722abca228b3b0c9e03aa019c2ef1e2500b60f982ed005a00cc942818505da000c019928502a600b477480b51e2201ec03180150e621ce417782e7066e00e402e8b3b04ea019c014847d07e50176138813e80731cc439c802d05da000c0199285066e054c77480b51e2201ec031801505de3c242408067167609c401c804f14f100e603d82ed000600cc59d8ee3016a3c4406a928502a600b4774805d00c607cc15b8ef5058200e40698291093a3fa478693f708ba0dac04988171dd9019e0f080d50ea21d4c15d81a3039e3bf40dd8eed010e03c4354937526e60b243f88f2103fe214c2fe8f188067017400a87510ea601bc03d807305da017401680b50aa6018c0f980150efa1cc439c875305de0b9c15b8717066e0ddc93f801b0082011c13a813f0066019c16081dd08f63d3405887250ce2034c2e48291093a3fa49fb839301c62edc95e88bb15e1038e7b983fb06f9034e3be87510e6e0562058c6f5052101ce02280b0805b02d402e807b00060b9c17682b700e604f42a9928502a605dc1968ee71e020e7407681e301a63bd4a0180b11dc600b493b40d39e021cc43a88753063231bc63f8b1d09be1d6c1428f1d0e3e3c842d78af10f062bf47ec40b580ba01ec00187350e620b9c17687230e4202d421686651ef62cec98d832d1e3a3c847848ef51e021904142839d16a902d603d86430e460204390807b00c6000c39a87310e721cdc17782e70cca09d400d833710f6154493f8f1d1e423ba47848f190c82149c6ec405d80f607cc17782ed016a4a1402e80b70e421c8c031873505ce0a442168331079901760f9877d0c3a01ec03180d301ba0cb402e40dd8ea21f2a02ec1f30efa187405a82ed0e2e419c858826d03c60354148847d0942129424e908f13fa431c850805d20f60b3c044845907f620ea069c0b505de07cc05bcf13031102d60f982ed250a02d40c6407d894601f2058c7530466097203ed4450cc200a403e407b83e602c417680031df202dc81b87310e721d4c177833900f601d47b480a7814e071a05bc7310e721d4c56e89e2816307cc3be87350e621ce417782ed02ce01840589285029a0a4405a83351e9e131c30c917f0942214c47640b580c20bb40019285052205340f987531e2a01d44f486371e2102c60b3806103e61d4c17782ed00f601cc942807501623e040e3814d0bfe0a444f48f7c816307cc0b382ed05de01cc03a928500c204f439887390ea6071c0a6833505220ddc05380b101da2d2c3918081190d02c639887510ea602c41b6875b09be0e44578889b0b9245fc29586710f324e12058c77d0e6a1cc43a8875301620e445788b9b1136431c24b849d094227f4239908f06c641ec3238e571d8902c63a8875324b9029e3a8875302d603742aa925c80eb01843be861d098e0a42039c75302fa278a037c181127d019e7a18f9f152a3dd2019cf4b1efa2a547d240098bca226a001c2ed250a1d4c3a88015001201bc04782bb00060bbc17382ed056e054c141806702f622240a6803303760734106805720a63e047e8822b266e00f405b87fa806711f414180330efa1c5c11185f9098e185425080a71a6a115c058807509721ebc35e8072816302c4420840b211502c698890b0814f07b46e38a6c80cf1d4c3a8808f00ce1df439887390e6e062c19b8339282602c4821822311364c7c0b08515088e1a0c22280a681631cc43a881cd041a21fc8ed8584811f07440d1406f80de1df404780090576000c00a87310e721d443a982ef05ce0bb40f680810e46187430c80b1034605dc0e78337067221fc2f2941281631df403782ed011e000c0f680810e4618640588067030a3df40308407052212847ba40b180120aec00187350ea60bb414181ed06320204595871f0bae1b0c597408f8ea601de17689e280df002403380150ea21d4c17689e300de068c0c789250b0901be176875313c6054c001828300120aec0198067056e06ec051806f00ee06140e7808f045602c47db8f8d0d52200495180d30f663fb403a8723010102c6141803325c61ebc35e825304a202d47c481df016102d60f080b1832e0d0c057c6cf1701023e7e08f971fc2034440040778ea215c2039d04f26723df2037c1bb05da1d4c4f18153038e000c1418009057600cc033873905ce392c0c6837500c2053414880571fe2414c03788992162419c3908429256d01be3be87310e6e034c2fd806f094a127425087ad0a324d942f885af065a40dc86387e5211d015e13d8b4b260d01367e18b2a8013002400182ed03d900c6291816a8013000c12382c1006600543be8751056e0204391871f0d3a18f40048f4b2176032c018903300c6195411d908b080241dc1e9845708ee1f344e987bb00a24ee47be8169009900c606580330ea21d4c13c822904ce1ffc9b293b10d7a1eb43e6808f150e094ca1884570376041c1e1815307a604d47b9400981021a7438f80030ea60bb40698407001200c45378033009b0a0c0374031880e104c3a882b70f5e4ec43e6845708ba) (q (ReplayFast.packedGroup 6 0x1b9e2bf8edc8dcb1e0467a46d78eca476a35fc08312e51af62728d9081fb0c3c07e46a389e6401a331c0f519cd197e47593d0871f0e3c50146498ea64fa2323c7771fc9156e3ab8760890312042ad46458b8a4e62321c30d145519063448cf2876f0eb41db84368c6f374c6f585cf1bc1184e1c292ff08ed17f602792ea891307840ae82048863122422c85fd086224ac3f6440b8b7a18720e7c73f265901ee0e7807b0816100c1fe9136839f073c3098417081e44f2309d21b083a44ca0e7c1cf243916762ce81f703f62ad22cec59d142517fe5c5868b1c9917ee26f8c628bab1dcc45c45d183323dba2d8c5eb1135169e26e93a103a1091613882448b2f16fc78b8d1c8b272bf43b8457b8b06231a2b9c5bd255115c63b38aef06160e4c739454989c24b742cb81052759151e2df92fa8a47148c497453987ea48d2298c5bb1d65148e7ae82ed097d13f62de918289ab179496641cf839e48ba260c77709ce115442344bf8f262d5c597834d18f512ee25d8ed70dba3b6a25dc6d90db63b4a25cced91dc21b5c76f44a38ed21532249c8e902464bb20f2c1e503c622ea248c0c70bd61c0c076448f8dfa29ca245c76727fd121628e842705ba1c4a240c4810ac628ba240c4810ace15cc6e244819436156450e44718b82112a235c4e70eee1d447da857d0bb63a8c4d08d9101ea06741d78549140a3f3c18585b11d19119617f831a826b0cdc19c82df026911463618c20886706f496e442d871a08a2214c38706163492204c5e909da34521f4c8db11290f9e9768895024601a20b4c1690ccd0f961bc93ee850f02e428e4285850e0a121f1ceb11b9e0f0c70943db939e1b244e543ab89be1d6c7c7438189ce110c835843686c31d8c2f287070b59086e97988bf104221c410d836086bf44dc22e913486830d041af8b7a86fb0ee41f8436f8036009409943639916320c1e48c8486bf3ddc1a083c116cd0d76094811913bd0d6e028885886832d747bb43318dda1ee2025c04f0096076a168c0f91a310b3e2b183e10c924bda163c3030f862ab2158c13b1f350abe07a81b285532dc43458dfc852f268c760428784fe298a142ca6304fa09dc88c42818ec61a7213dc443111909d6316817284db009400c825a844f04a411342698dda16ba07dc3871c4a03ec19b42678dd60712132c6f110d5094e1e8928084a324dc44a424186064ab46958257029e00aa11ec14d0b0208ac1388895047a13bc1f6854c847b08d4116423b8c4e0fb43324235809e01140c5422d80560454a21422b86064f9a114c303112a4bb49d28334844f095c6a041ff8b7618720f6c027003a04c20f5c1eb232e057c88741eb82da057487c41e9868e27d20e8c73f0e9a0cda0e7c07b082644fa0e6c0091c72031a0a3c063028d00e652b8038833715fc69341978e7a1d0415281791cfe0dd20cac019023203620bcc2a50a3905ce221851c82e3095c097832282d700ac92883cf1a3505a63a5873d066905663858713093e14720a5c43d14e5051e119808e828b157c2b58d6e828705ec0a8413f85a20be2053c2d1014d04de03280c6826b08f413a410b81d21dfc26a85bd09b1042624e928a820f196c331874e81df196432f40ed8b5a1cf421340eb861a24ec51540e3846a0ae415740dd84820ad2069c65504e902d695281448163149c1f340a785720bda04bc0e51111024e02f8194811f201479f408188ca25f203ec09703b901ee03d9139080e489203dc3fb0802452203acb29143e3c6c2bd8575146101ce95692ed00df013c09940678da21b3c619405da76a368202bc5390a621d3a01cc039221a057c8ca403982e23ffa01bc621124500ce6bd8ab9021a31fa018d2c51a5500b63b6854a802b00540168a83021629ea016c10702122f6200ac9db135e04344ea400385da000c01892850e621ce40198f15002a0ce49f38061052227a4016871f0efa1cd439887510d3a28a4980866e805b000c01880151df200cc78a80811e3a1dbc13f8b6e802b00c400180331e2a00b477887310e720bbc1738063002a0aa44f48889006d00560318033005a000c0188ef105da005417782e700ae09c409f803880af3c54942877d0e6a1ce43a887530e6e2cec7c38f7b011e3bf477a818b1dce2abc02b831911120cb430a820d12163c041b784a5093a06cc79085d71e1a3bb4356835d18cd00e60188003006600b477882ed007202c439240399e2a3c447848403250a1cc439b803906be3b9c0b9854d24b6377201cd2850ea21d4c28f852314523ba410681731dce4a6c2ac836c806700c400182ed250a00b477887310e7205fc0bd8ee70672018c148803901da147c02e80331e11017602e807d007b1a7439240338a3e3ba43a8803280731cc439c817b0672018c309849514bd00ce29385850c1a3c62018c033005a1d4c17689e3007a00c40bc80751ec2029c7f84031807a00e4176875313c600cc02f80150efa1cd4398873905de0b9c15b871703120ce419b807306ee0a4440d89d7079a0b0405886650ce21c8c23d80310446076c1b581b9263e17ac95b4031903600c43be87530c2a179415885c915e201bc18c80671f3a13f47d4406f9efa038c7ba40678ea60d0418c806720f6423c85888bb07f6324a033c52309fa41c2018d0171f2240340188f64807b0bb43a989e302a600cc01680150e62) (ReplayFast.packedGroup 6 0x25544a688d5068e4cf448e88ca929b2534135c57f04d6425a4a7c94f12ab16ec3db83471262232a4a7c94b0a3e25364fa8156929723642af875b00c6018446886950ee21b7419988a915ae23824a4d2d528c1251e0fa80c3209a17cc1124943825a2d043a68516919f4d3447988ce92634d34479491da69a018c03081cf0c9115262e6854891bf059c3bf48cf802e008412e416780c601840b34207874200e2100c207015a0802451c1f500c6017c00b802120ae0a123dbc5830eab07d4030805f0432063236ed04d03e914a60968d1a886b04b44f9426b824e1eda112c06500c601840e78d2e843b04b4a008d1a83eb09ac21a8225269a02ec032806300c2017c0e7933d20aa1924a258767114634fc467895d12f626741f085290b16237c096821d11ee07d4884815f232514a6112843520aa1d9c13588a3119e26aca25899d12ba018403181cf269a4cf4324897b07c234fc082875506660ddc18185530ea64b7c4a1817f12e21b7442d925310ce1e2429492790b92260c2d98618919f34fc08290550ece0184031944b039e4d3499e86490aa60d3c1a688c925be20ce467895f10662552467c8cf133e25e44b6899111c5233e97b88ab10ba0e7e48289ed120509ae21a8225269a018c03081cf267a4154324944b0ece228c135839f069e0d34464439f80ca018402f895d11be25ec4ce856507c244fc0af91a884d734fc082806100c60ccc1bb81cf269a4cf4324805f031a4b7c0f9839f12ba25ec4b884df0aae09ac280439f80c2018c0e7934d267a19241a6839f119e15bc2b18966919f25542ac8952873f018403181cf269a4cf4324839f120920ce4ac895311c619cc4ab439f83e60184031833306ee0c0c48184df236220cc1cf46dd89be4db221ac225086a24c41a688fa886b089419f834312210cee21a896112a50896112894d20aa0cec48e4225844a1dac4a442258e8202ec030805f0dba04443b68943119e08942c68038928702ec030805f1dde088c4c4818c8dbb2bac4a1894d0cfa1cc403180610ac61d9c199894f06ee22ec98485d30dba251c4a585b31a85287e85187491a2928762ac92ba8d03313c3698e268ceb19d43408ec50d1a380a340c6810cee37ea33acb6f177a19d45e147838f06452c8df923093eb049c97642dd85da1a8211cc1271c6e049c1928ee50e9a11a428b85c1061227d450e852504710ab6213851d05ba0ab211cc05304b608e471640dd85b6037250ec05320ad286e17689be94271b3c6814a039a1e109492747839c0a1e0c8a14a018da22fba4fac3071dc909e6310868d04f127ce2e184b093df2e6ca1b8a0093d30d1c589468f963e0d34635412b8d1e3b240958eda93cb0d8c65283c1193127762d985bb09ed276e3a88a29218526fe4df8c8f22e237e434a8bba937f26fc7068b3d179526fe7a491710d0e2dba4d8c86324411e4e1ff89ee8a4f48ac91a83fb247d07bea27810d0f6902d63c98ddc816307bc29380b5016102160428c528b47168c24e9404935f24dc157454d974a2efc5388b97167e02260cc93c2810f1db42a690b50e8a1d344c34083810e020c044916a931b494421b498799ca41824c0c76b12e525f608b846892e70c0c19b493f926a124a49bc7770e9e13d627a84f3005524d61dd87c292572c846b541938ab215ac5ca40f181e2064a492c175124703cc0a847338a1a4a52211c5ab0c2e4c1430a42798e5e1ccc3c8863b084609e4325490d82f2127c57b490b86863242478cec722a5079e47881df03ce4642478d0ab231d23ae7b590fd03c243aa474c62d0546175a463d2911d0d0da61b480fe8f931f2475b48b98b9a172c6ef4899a5863f3468a486ba45a4844356922290c715bc2b58c1c8a9713b42a5485f8e7a175a42bcc510d92317242ac04512fd212e07484d88977147c51c8df10ac2289a25cc4bb097121162de84c908ee036c41f4843947228f46ee85771ce121063a0874b0ccd20fe23b92a708e520f641e8e290da6314241ec6d10d9e30c241dcfe90bdd20d64c38ab8902f1d9c2ef85aa901b110c5394709872e1c223d1c7a325b9201e0fb856d0fcd1f663ec88aa900313940cd857f0dce045c1d6844a8fff1724a1947fb8ad64b723fccfa1278250ca10dc37904351e6e2e6821a8e5321e43cd87a511861ca23f1c37903324bd43f19253103e1ca23f6c027003a04e23f5c68b0d2a35623f4cb530d122d1a10dc19904351f96962876d265e00c23f0c0cb1f591f7e2728ea88fbb313410e86168fb3217496e47298e52507a3ebc6c919391f465bd86c916fd1f3e5de8da1067e335a3e5cadf06862b4a3dfc3431ad11ef64d88d988f771eec52686c314a51eee36486c114951ede08890628b3b16746cc8ae903ea291a3dac7a306351ec69ad8c7c8f5b356464583431bf51ce69c58b370e71059637681648e730de49fa40dd8e821ce43a3874d01b9117691c923d22ee453422e80128f5306c428c452989c6174c29447998eb6138c2e58771279214a23c9d1e11aa504964d18eae822f045c092802a891b155c3ee40fb861e03ea058c48d01611e3e3af93528f0710144f946338ea218ca21fc43f10bd1e063b389e4806f1d6401b46a38e921a8a32fc65f0d4d1dbe15d8cf084771da411d4761857a2772389c5c112191a0e2d986828e0f1e3c54546f98c4a3ec2374c0cb1319)))) (q (q (ReplayFast.packedGroup 6 0x233e3b988f308cf119c00382ef0d3a3fd43538d0f1a9a12747a244678dda03b423387249197378c6fd8d591bda0cec2b58773215e2b040cc88070ff228842e485cb1fea0fa46eb48b780b2117c45b88cb119e228c3d648cf8ee60672228c6d108a1232e26486ed25621ff439288b50bca0fc434e828111931894a1748b58dda22d245bc45f11220162451c6c305cd22463b988838006495a435c77311e61eb2432c45f00b2340c6848cef14022194003834f13f61b0c68386ed11d24ac42494865868631823d1c7a308c9210e36486d1184520ce3b990ae885b1d9c2164059800e417402c47b7868632123d0c0a30581016602c86c91aba1b2470687158d920d345b645a3800e0024148449185b61dcc0ad85a3131d07d644681f505f9117e248845f1b761c543aa877d800e3fd435386f30ec618946878d4d1fd249cc7a282ef285d1c566dd87150eab1b0c6de47158dda1a743aa87248cdb1b0c70445958da613661768c1e88bf1364367845e81db001c376872501da109c43d873d04d1117e50984911b92117c270c6c51bed117e6fd84e10dda1c5422f8df51fea343c353866d0b9210941bb86710b2a406c680445f88be19fc5b347159bf64e7c38a445f8dda13847f588ab10ba21c493e845f0b2a172445a4755800e1d9c427887b0b591c562ac8ded0ffa375a36ec34319051ac6003905c8d2700949c6466d92ea49cc24745a38e7e50142d1889089b31b3c6f144d38ee623ca25dc7630dfa16ba248c2871b7e1b246dd42878d961b3c6fc4095800e24840d78d1508860dac143842f10a6133404a926a87ab0a943d0817887970f2c1b589208797110c0b9842f0c4a20da1d5cd151fe61d242db844302e626dc28d43a79ba21a946fd439f800e13d4336802a86bf16cc2ef87490e7a1454358802086770d0c64543178e9e02e600380b885cf356c29183431c1109ae00385df0846008211cd2971ba1089610b9434838b1bf40e24207888e12420fac62b10c9059e25d884282af0e347ca413f910650ca088c3cf08e1039600381292681030e00380a305820b9c17785c503b6031c26291e9087a127421d80c31952350423640c3804a0a840dc40c181ca04fa05dc271187101965de83491655018e1af90da80c310048fd405fa1f605b48cc402382be057488840218bbe16b200fc5bb11e5005e1d383ca800f005c0108007119207d4031806100be030c48383330b1a081a00bc021000e23240fa806300c2017c061890706660e8401c89310b76162a003c157004619c400f88d9002e0084482855f0eb61dc4455885d03ea0194082839f024e41340034065803e005c010806100be03042c2818a803f0084011867102ae005c05d81050eaa154c3db89050756240a00bc16704d60084481890704d607d4031806100be007c00b8065027225a40c24065822223640ab856b004619c40fa806500c6018402f820b030a041411284dd0aa2172436e945f07a90896011867102ae15ac01085010f2e22cc7ec81f5209a244a011c02302af0084488402383ea019402f8023002e055c11282390eaa236419d83d927360c5a112c4d902af154c1128156862f008447f422580424bb436e890728960414093883282af154c0fa806500c60c5c0ab80bb0f6e08648eb8fe31a3a17241bb86dd267a3a4c83684d300ca017c4af899f0cfa1e0a0abc1570aa6019403185850dba518c99e822506ee3a4c2e483d509a722ec010864111fd0f560108912862f0c5c0fa806300c225a41ea431789a6184418b44d3a69a134c2e288de89b31d540fa806100be055ca2640c38042030a1eac06100be007c00b818523ae04e40abc26b02ad030e0618910867715d42b58952833b16f447940c391f60d2446440c1a69a242436788bd120102ee0fa806100be08640c240218176008439188a280430c5c0ce88d9018225740328063018612b44b285c1004209f48404021833a2364060895d062e030c25689650b8225c42b485c511ee16dc3be909b03ea02ec17688b700c6017c010912521fe43640e081bf21ce4a348824021833a2364060895d062e030c25689650b8225c42b485b700be09dc0109117128e1612010c1f501760bb400b802104b5030e0fa80bb05da018c02f80170042030c891827704b64452061c063002e0084141827d04b6479205dc19d11b203044ae80c30176018c26c89a9096a1a4c19d827d0d42482219dc0c112ba26a4349819d11b212d405d80c309b2017c350914a862f4d3446f419d862e06740608317135216f43658964862f03040fa83170b7a259436982ed12310c5e0fa80c112ba4d3401180171332233c17689a511e61dfc4b883d9122a0c5a0cec06300be005c01086a1050a24c412e40c186a207d40318061003e005c4a6819d018223444698695068e15bc8268333267a232c470837725da247445d81330b1617242a341678b021d52060c1f5129a067410c875500be01840c281670746030c0608023209a4cf444a944b070e24c455385b307aa16f4308844d0a3a1c540fa806500be005c010825b06761a7450d886b0f06256a0b3d34d23ae059c447419d833a25340fa806100be23542c28977031923560ce894d068e07d4032806300c2518c826822b039e34c41bb8933123e338c2e48695117506764a681f5129623542c7819d209a1db482f494d929e) (q (ReplayFast.packedGroup 6 0x73600381cc84cb001c13247a3800e4de2047c007011d149600385248dbb001c413416b800e05aa018c00700611a5e00393948c6b001c3e945e5800e45fa188c00706211686003943e8b37001ca1b451b800e3302270c0071f91130e00389d288a3001c97342a7800e0a9a1dac007258908460038210872b001c4a8433b800e3d12177c0070c690b9e0038aa48523001c5554239800e214a0cbc00710f504fe00392cc818f001c3f940b5800e031a015c007005500fe0039250800700fc26c8773016a37ec08486d10d86309400182e6821346146fd40b5800e00fc02c84d9016a1d941ca86d706761b4406382ef1c5d00fe05a819700b200fc28d8074807f016426c8197016a1d943a9803f0b361dcc3bf85b7021203b4228839304d104266f68ac11bc626cc2e487f903222bba076c00701d900fe01f80b5090e001c26c80ed8dae0a4205ac19709b201641da80ed016a28a43d181091be22b1c64982391e1e26cc42e85c9027d042636886c305ce38bc3768af7054a1d2c39e888d06ea04242d640ed876a136407684c30da21b0c60c88cf1bb5130e076877300b21d4c3bf85b7032e42bc18283b51452130c6f88ac71bd2172c3fc86d10d8606446128d1f1c11130e0cb8a2900b20c1426c80ed0ee61d4c3bf85b7076a130c44286d10d8613842d081f911f2306c4678de68b4330744678dee89c31dcc8578a81119e2b121dac0ed032e01643b987ad0ea642bc3bf85b709c103b62f280ed0d9e1b746e040ed8bca065c51484d900b220b434b80ed060a1d4c3b986cf1b8236e455d84c303f222141da848711f21dfc1528d1f1b6e1684446482d8d9e37041a78a188f471d9c1c989b3105a4e3a2f2c197145213646fd8ded1bae36ec3d68059060a130c44285e5158250cc2e486c5116a37da2f2c059060a0d3c7778a20832f13640cb8d590ece00241078a90832f136402c81970f4626cc2f2820f071d1e8e26c8059032e210c3d186d1112238ba421c19709b201643b9875324ae1e8e1da84870dda117c1528af703ea1cf42d647558726224a398c6cf14311c563a989ea832f13646fd834f14421eb40038dfb00b21dcc3a9830524ae36ec38a8dd7098621cc36986c50efe307c6fb85b3054a378c0fa819711360a4238ac0070eca1b5c2f18581072a2aa406382170c351a5e96980588cdb18ac10f45eb87262bbc2cac941066d146e1c98d2c89c328a46fd8d591bae37b456087ad1bc607e418288f90986221226cc0590a36210c27084d88a3701646fc89850d8237dc270c2a515c5136636186c91c0d130e26f855923610f264858d5c850f1b0c6ad427b8bbe246c732851a81db1b3c6da405980b20a1c07682070b6e1dcc479827b0cda1b0c291834716d509ee02c828701da09ec1038df70d8e136213dc059050e03b410383c90c7e228a103c007040e0a4413d43c980b203b431f87ac84f71bb4221827b2146056c39e82db04d103b607683639b921b3c6d94165876a1a5a076c0ed050e0594176848682cb16546dd40ed850e01641b183c901da0ed402c828706c60f240768165090d081e00380c5017e081a243c6d1146d0596376816500f216b442f829f256d059600385eb052103b66fd8dbb1ab237b456088d301da375c0b284e081db1d6c1a18c8b03f21dcc47984e1116a17242cf84db0ce203b21e4c0590ee616cc4798059050e117c3d683b58d9e1d521b1c0590792130c38a85b90ee623cc3bf873706c617a424383b517590d8e1e98a290b0a0d8c83d47159bf635641a78a2125e20cea261c28700b21dcc44780070bbe1cc4261469789c236ea1e4c0590b720f4c143816508be28a42c2886b0b560d8c83d8d4286c70e9c1e483630686353a2d5c7531a85117e376835f8ece00820dac1b50a350a1e1af914106be016422f85ab050e17ac00386d1287e308a143c45f050e0d7c02c85b70d86381c95487371a2916ae22f835f0e2a3572233c6cf1a9d0a1e22f82871b7d117e364835f80b237e422f85b706be1b046fb92a90886102424785850cf21a5c4ed435f9bf2177c2db86c11bee110c1af8d150a3605cc39f925f136e16aa22fc2871b750cc63a9830306f9083e003829080b3232c02c88b71b910166233845f00b2083c003833114521b5c17889ee8663001c2a984c90b7a22bc30e82190901093e2e280992845083e46588df041e119c46588d5085a093c02c8467119610b41988598849f37ec6128c930472093c3d144d5800e13547ef459999160d1c5b3420f88be016423388cb041d0e3e3688c24841f083c198c33108a1083e00387730b8a1dfc39892c9183e23443638df70dda0bf42d68427071e12740638599041d23565008d0291a3001c3b985c50efe1cc400492cc91970164176846690cb0ddc9fa446790ca372423388b78da2305a233c8651aa2117c45b80588007000c233877e916f37446e486c31b9a233c3db486580b2219445b88cb11a2235446c88df9bc61b4460d48d991b22a4436884511502307437681990ff217242e585ad0eca306246ccd59183e37b456081990ff217242e58dd70eca16b437686c71bed234622f88cb11a123564d886d111a74e7c6f648d191a22a443b990af0da238bc61248d18ee642bc3d648cb916e219402c845f1196234436182e70006119c3618d4305cd234646588cf0d8638246ad834d16d5) (ReplayFast.packedGroup 6 0x29945b183790f350a4613892f102a6025c3b583310b0a182c18187530ce234fc1fc8493100202d4091835b108602ac03484f327361c3c1ba82b70b2a0cb43b0845d01ce063211dc6711d2618a434a421780ae023404b854f042e1a3a04bc7730eee17c404b421786061d4c3b58671042e09c424986270772199210bc3030ea61dac33886690cce0ee43148492812f161430587770b2a4302046c54f06061d4c02b87e90ed626fc04b808d0b7608ec37986f50dee085c093858305224ca419284b10e8a1152046c09700ae26fc11d86f30dea023416bc5b30bed023611d80570a9e025c4df86f30dee182c3f4821725e20d3418182d70c1a23cc3bb934f064221dc44a818102ee08e4a01808c85af240c1e9834120fa23ca148c3030ea61dac338833511aa17dc1cc88950eee1a8c16b82908477025c4df854f06061d4c02b876b0ce208ec47f868f0fd619941c2837d001e065c39240978a9e0c0c3a9876b137e025c2dd868f024e160c99483250962240c3a284eb1092023a0bdc12f11b1025e4df8ff505521d5c2a783030ea6015c3f4876b0c1614ec2c592f1012e1b5437a86f70dd619840bd877b0b660c84091811502ee0b1c19b84dd06ee1e1c1a688c10a9a46c436185fe82f726fc37b86f506061dac0bd83370dba1c8430c417b82f62e8c05a4661860634fc1fc817f022a198499240978a9e015c29d89bf1fea0c0c3b586710476184413988ff187a025a3f5c2710d2b189c249468b8246096a29dc9bf264e14ec37a86f7016914ee4df80570ed619c411d82730a75112e2e0868b0a2e112c1e781168d171704274803f022e0f4425846898c521d2431381170a2d025e1cc80b5066e133c04b86188b2b0aa443d86950d120a545d74371861616541b84661816a399c5d1460b920a182c34586479bae15646e4460b96c215645af453b8ce24c9c39284c7016908ee33486670c4e193c392405780ae153c11d868f0dce198411540578fd2015c29d854f0ea60c0c11d82171a4a4f9c87486590c8d14ee02b87e90a9e08ec29d82710cc22eb427787ea847719c411d854f0c1609c43f5c4930d1f085c3f4460b8a9e1fa429dc22b042d0aa615486950a75153e3f4834d06861a3c3448b2a8a771a245df42918bfa34fa02bc7e900ae160410b40578fd21dac02b823d042f0d341a789cb0d12270202bc9bf00ae1bdc37a89e3016a085c04988fc80af26fc338829100ae182c39240578fd60c0c3a98671137e0a442c0876b0a9e09cc29d83370fba015c3bc92b68a7719c4308853b11ea1d0c479454f8ce2153c14846118c221c923f5c2910b02278a3eec7490cb615422a7c76b0cd2210429d8338852326fc3388291137e19c49938725098e02d4338876b0a9e08f4181823b04e6231c743814f0c521f742df80728fbb1f7407292ec8a9f26fc33889e30a9e0a4614882730fd51f7e35e87de8fd719a4420931c8fd31fac3f442918ce20a44392454f8ce2053446387250a9e09cc26780b4920b1a54344856f1711240e33884c91eb6061c20547df87ae1f7a480c7490a863a4a47fc4c70e490156090805484bf139c12f48fb9a6e367247bc11d0769086e2e9821a91c33f7c25287b88dbb085c36e48df80e60dbc0a780868847178c21148d9823600aa135c5b304d505a6139816885af1ddc35187c282d31dac16a82d702d12356187942a8a2b0d3c5a9445589d6051a222c5dd0a2a1a0c9a48445088e2b2a12fc7510eee115412f48d387723a4a07ec0fd27fd23461bc85cf1df51ed626f810d0f6a1402467c3bf1131232e18192ed018e4ab245bc4ef0f5922d607a8132915f00fc08840578b16015c47a48a3889205e244dc7770b6623ca243c6d1090e18fc5ea48938afa1f7a448c219081510ce7b784331cc5152e2ed854a8817132420548558416047c19282ed10aa063a43dc6370b9a174c6ea486b8e8a23ca2cbc7750339151e10985970a8d1c0637f87010169126e37f9045093629ca06bc121041607740eb80d726320612233c7670b6204fa001c6b108ce37ec00187730d9e22f46e0485f80a600fa233c0030ee6217c23383430d1d20ee41d8ff490bf217c6ac4467800627d4001846714421dcc45e87308cff19fc6fa485f8d9e22f46a7446782a6281c2338dfb00061dcc47985c12309119e0a98a0710be000c3b988f30b820d3c233485f869e3562427c6ed0e491ede2dd84d28df71bec427449184d216b424881f48ce70a2c0b945ed89ca1eb2211c4230b5915ee3b187d30e9d118e37e846289b3094c0154463a5620fc44ba4459817a088a0b5c5ed0169018e03190c908b2118c86f415fa29e057c8d7405580aa05aa1b1c0a307110a1e16080db05f104062e1857b0242160c10686170202075a0d9c36f064503ee345867316d1016671280fb0365000e35880031aa237443db84d90006372402c86d10d86305c4678dcc80b30d8c001c0031ab2136402c8767072609a41434007800e2632429c00726a1021e00380869087001c4d7482d800e24da27ac00709e9108e0038422904f001c4c34801800e24fa3fcc00712f91fce00388008bfb001c2fe4117800e045a3f2c0070fc9124e00384928b2f001c2cb4187800e061a11ec007047908b6003822c8483001c12042d1800e0b423e9c00713bd1eb60038ab086bb001c1ae466b800e19aa163c007058d))) (q (ReplayFast.packedGroup 6 0x2ac383891b1f8a3dec16a80e311ae12e43859215241e45544bbc27d100525c625c870b248d246e1cd86a1015628a42c2914f02a60c547bd920d04fa246c15c8fb88e0f1a841aad3a9137e06840a9839b0ea60c5446b92ed04a20c0c0b4876b06aa045442c86df0f6625b47e28971031a1c1c19680bb12be19a24b8c1a106061d4c128876b10b24bb408a8177067209c44af819d24f21e0c084496d945216149159179229e4b2c374923f204e259e24a884a811b0c0c3b5808c92cb1e7c192496187724a7c1be495f86061d4c19883b9253d03de3a980f69173162c240837e880f0a2413e9203080e482243dc27d241d0fee1fd91228c6f21ec31b88b91be525760ce8e2c92b7000c4fb43fba23a0fec88f48178d82205a194c321065206124acc27d00c30184209840723f1018603091fe92af459c209916492ab436c87083fb21b9254e89691510d5a451a388cb450e21231e4c99120840b03441024783918e1e0a4a8c401234d25361ac86df0f664b8c3f0894c929f01440298324881b107c2069172929b4584203915e8aef409c86644518a220f3c22845658aca15dc2ae8a3c8acb29242b28e7090834f5c9e583248c4f1d2c313884081ef4bb4039876b01ed252e3618a4e8e23380470747078e0e1c4430d494781c20c94091927e8933126442544ad895a38ca436c4a107e210fc2f748178d862eea384d2ad0642013c94445db8cb60ce22a5c54b1bb637342aa8dee8a97152c93285571cdd152e9c48e4888d7376c6e68e0b1de637ba227c86d06490d866ff8e0a84f71db42c0814d0a95072e13d8d7281033ed444989a11d46176c2358081039507362de87670c2a073213dc5591b0500863b385b306c2177c01081b5093e113c13d802703610d861c98816844b0d8438482a7044a02d24a1c4c9153e3d6a4a0c30b087e0ed230ecf3d0fa61a5a265c7590eb63612052d313014a132c30e49078d9236a2104c9ff120d01f6104807c88e315fc27284708d8b1b145f8491399fa158c68b47c9922632842af8ca28c8f1f2432348758a9a1872157c2af06e9114622883208cbb2ee43648bc48aa319742a840c181821e82125d09f098647a20e4c1c914d6092c5e947dd896a387a3a6cd1117f111463a684508ceb1cf43ee423b8e8208ea211c765084503ee07d86748f33157c3cc478185da24f205dc62901751cce26492868e27170c4a1467d87621cca2f2c3030f010d9e05f85e481bb0d9c06e466b89d21c4a1c4c0412739069e0d382c0808300649a7877b0ef21ddc0208043071108f63b4823c845b08b412e447f8eda19aa1abc47f06ad18d63bc8634859f19f416748638ea60b1a039c30300e50dce1bb837289831d4426043818b6e0e023dec863244107ee2ce86c303f6291443a87bc83f72acc4da81fb15cd218e98588630aea30da436c05110d924fe096924a845f36646bb8f0f1b0d04ee28c844f027608ba49bc75302e24e1a499c75309ca3ed435e811b0f5921063148840843f189c10f49319c161b0c6fe491f8eee13b43d6491d824e50049944451860e05ec12984509237484c401920c923304842e181d68397072c30d42fb857e0bea24cc49709323fba48ac10d13d9244e2b58559196124465d9855f1739242e0c780f303191c4624c87108bff4b744f68e6a852b0a542ff490986d2241e09d8320920b4ab4192812908a1240e22880e5064123ee60688fa91ff4ab4190806f84da01ba0d9c307036523d628c8de491b3236460a86c51841236636386d31b7917b63a885ec918f271485c9133082244f2448c57f09ca17040888877822e066a421c451108305ec19047eb8b0622423f4d27d19851f262b1856f1c751ea6338865e8f370f04713478797721b1c58946fb8c2a1d9c2dd85830399025e3b3839315c63e1c04b461781ee04ca23bc09b08ed077627081dc89e313c436e4615872e1bea26bd2530f1d05fe30c817f0c29065e1d18617032e1872154c34719b902f605e80c509ad064e0c982a8899f133c26388888e1f0ccc37bcf8705c2175a0a2c1451b0215646b846dd8eda50b2351c04703151a5639e81348d1f173ca1944cd899a131405a4223817e088a33fc5bb0ea23fec08046618ef2067232cc343196919061a18ce08a2b0d4428a460d8052007412d40a9803202a2305cb350d8e27a22ffc7c91d1508be117849d0a3117d66648347175d13ae5cb83471965015e02b80fb8c8203ec320867f16cd12c60ad842e80af26fc02b84b10ed60e1c17684eb14d115360c4818d0086499a258c057137e04fc02b89bf05da19c43b584b10a9a131472245958312063408e927e83ff160c10c81fe8a9f06144eb84368a9b19c44df80570e4a14ee37a813e8a33139c2da87a901ea1462279c6c3162913ae338849b027d12c66a686ab05da0b6222ed3670cc9019622e835100ca272a22ed35d13e111563a8877709ce1d3a1ffc751007e1a5a1cacbbf068e3362154cb850abe2e1a148c917214d012600d825706460124654423b8e9a0cac2a84217803a0e5204bc303067a2504387408d86720c0c0a880f30641015e2a7830300ae3b943474057811a015c4df82170de61bd42fa8057011a025c2a78303042e1d4c4df86f30dee1dac37a83310d1e08ec077865904e24bc42c2860b0fd20a441a68493055220142798595246648a41ff8b3916ca) (q (ReplayFast.packedGroup 6 0xbb495a8585022a05dc05380830d7e0c740318d050daa1d4c00593a500e2154c1bb804f02a60e6c18a87831586000442288f3113e18243c5941508fa016c02b800500c209fc169405b80b600149848c56814f1d4c035858500160bb49d2872500e3132493c877725660002031c06b00160bb42c293a5009e1d4c031853b0cd2184430c84a104b600a41f840638e4249e433483850001018688f84052245016e894912f2222439487d88f1058a03347984005880e25341ac8005005e20643fb840d20d2455c0a091748017017c44a92ed00d61e04005805b206225a202dc3a3070e2422005c00b00d60bb40278325063a045408282e915921e04391871f0ea601c40bb903107460ddc19788d700c20e140008331077212842fe80a70c364a54514846b0b22254c13e805a80c301ac176807102ee40c41d1832f0016013c192811505d22b243c093a90e461c7c0a9871707361d4c06585f927fa186c39992710b66029c95f808513ba0e94030827d00c637046de8db31b6a15644a94061815a0184463810b224902b605680cf03be47348e591d3239e0d5c8e440cfa37246dc8de91b506ae46ea065c2ed0f021c7c3a98a2906fe02143a488ec810b013c4234071863a01ac17687db0016013c19282e915921e049d487230e3e054c38b839b12d206340428585070a17e4399800111e6029c2d9807104fa018c6de8c1519f62aec6db828f03324402038c1e700e2018603091cd2396474c8ad91cf23920ea40658356810b01ac176804f064a1e049d4818d0b0a1ccc042889b0d5e114a053cb6b0d8e2c1a042c06b031a1614391871f000223cc30484a7027d01c646380631b79018606882050fe24ee43748071006a4592005c06b05da013c19287810e461c7c03083850002002c4794083831a029c2c2400ba7520e1423a8001063a0454027810500d60bb41748ac902a61c5c1cd8753062a235c7968209001605dc81883a306ee0cbc1dc895f046e0df494a89dd09421644514805b01e2254c031846f1c21016e89291fd23a2481c90284312415002e1c2808302a60e6c19c83330ed60e841fb818d08fa16142fc800b01e2016c475812b01aa0b3487690fd2216033c04240d591d6435c86a90d321c2035404240f184fa200c1a986df0f661f848b4841322d9002e005910521b243bc87f80cd01e1002e0f389570016472c20991ce8017032c01782050fe21fd49b9871d05ae1aa40df919b233e4684005919c85af46e48dd8f590979018603582ed009e0c9408a878127521c8c38f8153062a01ec2c2887d02ee0184053d34f1cce23ca030c0610bf23e2c1d082ed05d22b241cd86bf014e23ac4aa812b220e0b3423e813e859b03349ac412b858a0b3489840a780c209f40538803019603448ae406b80d6017e05589648047008c02f410b957a3a049b58e5a80c301841fd406b80d60b5c512810b0d4204ac0af8a55147628d426f875b25423e3a0afc70702bd0b5e085835505ae0d6c44a42d79f8a086446b82d505ee02fc99382d7032d0d6e035810b11ae4bb4082835b00d61a84085854b06aa054c3b5830304a20e6c18a8069025608a419c8215842a453a237d16f1c4238c47798e1886ab225446b8355021601ac09586a10076063c08281a106b606741e9846f157a2652237c70b248e038c1b0435b8e1604ac350854b248e12e42ad8771115621741b080e3077e140c8c3435584ae095431e810b00d604ac350803b031e0c7448581a102a61d4c3b5880112be0d6c2378abd06a911be8a791e3246a48ec5f2922a889f0fd43c143258d5e0f62085c94b00d62652058d2ed060624f40bb833880d71d4c03580b101564ab419287470e821d2c021861681c748ac8a7939b08261e1491f40b18d42038c035858b0902015c22780b106fe11bc001914f06fe1d4c915939b082648fc24a810a88df06741e9444f81c601ac24080570b161a84058800308de113c240858b229e48ac9cd841312ce48fa237c0030ea6126402983d307b20eb4386846f255112668a7922b2736104c91f84990f091226013801d0265041e209864f247d02c6128806b00e6009c1ec806b00e6009c35080e30902162c02b80b10e160fd4923939b0e2102c631e84810b16015c383815f235e0dfc3a992ed060601cc04680f701f2041c9b3923527360ddc05888bb126101ae0358947015601ae035889485a70d4c401881921e220748804215a56a0cb43d740a792b20d4c36f87b3014e35149658950814f1b7c3d987c10fe220643fb84890d5242f496591b280d7038c02b86a10d5a00ee10c85851452453c10a815307364ea41d080a715c248649098209238600ec17b82d3241a09f4035403b945216148bc914f03421d4c15b825700761dfc1ec83d308de0eb422b870d00251ab6071891b12ba063c02780e30d42054c02b839b062a28a48a786ad262a01a43d7d21312ee4832356c18f056e038c02b86a11452453c027831d0342054c3a993a9057245e4909803b07b20f4c42c8ac3075a115c91d80130ed61ab43868a41248d00ee5149179229e25b491587af276200ec3e6923f08ae13424aec0e31297161448dc0570d4206844ae40e3912a02ac071894b0e0e12042c586a1137e057a383c3030e11038e35080e3042a08645148585137e0e840538ae104123a949e640e3937e054c350839b062a) (ReplayFast.packedGroup 6 0x1d4c2728237112a0944976811b000a1db41818141070e0e2c0018aa7015a38b20a0cf7b06690426002830304a24bb444a875327ca0424095c22b022a08cc0154109823e0c0c3138f52819f1e0c067870c81630014176889525da0c0c3b682290742042447f876d112a02c447e411f86061d4c2c788de82131db4083c75309ca021207bc9bf034103c649f807506fd03462728528819f1444a1d4063818a02fc17b400b8016018c2108415083644da066d39b204e47542bb40c78eea1894037c5a9116e00aa029c7750c4a18ca005c0630016105c207914a801744ec20e9226800b00147d3800a800b002c002811f27ad002e0298005001623342c54053800a01bc0298005014a0f4c424812d0e26217c28b406f818e151c03793e08197453c91591c323c600d40b681fc818f047c893408d878a3432029c053000a10d4005848127c1014e3a98005086a002c240837f00a61dfa031c063011a1044209914e811b452420c923e80a7014c00285bf09a2002c21a848101e200142df84d10b72000c31b85f1247a016c02b86a10199016e7068dc1096637c2029c05b000a002c02980050b161634228812d0b86084c0eb8753128a4c0c447405380b60014063808d025a1c4c0298516811b0014005808c818f016c00280a58b8617141e9405b814a016c002800b000a162c096886b1a350236240808c814b016c002800b043a151c6d8808d86fe23ca02dc0050016170c2df858700b5002e105811f0015016e02d82ed112a00142e185bf10aa36c42dc877b0ea60234136860d09ee0944163405ba5da225400288550b7e17142dc85c30ef61d4c08c812903a6229c17682d505e21c7c391860d262a096c27b80a7046e114c140805b0ca60fd202dc5f100f6129c31b805b111207aa046c0fb01c60332029c74509d2014c45e83d680e31bac464401fa4564e6c083914e800b00144fa8841003d017e8f1815d235d00ee4a783af1085007e44a803b0eea00143a9801f1a86017c28485131a7e0c843a0874b06120c1c29282ed0559017e00f800500761dd44d289f500e21634052805f1a9a04bc176931480e3007c002803b0eea26944fa858d00be04bc176869d262a353200fc03b000a27d497682510d42007c288807104a226fc49e872d04b64c54046859704ea18b466380cd0a3a498c3864071800a144408d877513ea1d4c12a8ed5137e031c292806f09a20f5c8a780b9075a08c40bc85190199007e002803b0d421dd44fa8071127a023400f80a593ea1634067407186060944976803b0eea00144fa875304aa3b5403880cf0c4a085c1ff403b800a03442dd803b01ee4ab201dc03b0196001406881090106014c2dd872d12fe029474f89428213032c068803b27521ccc72240f78e8e23ca068c0d1255a1d1c00288bd00763912078c6a1137e018c8a78413247d034600289f50b1a01bc1bf88bd00761cb4078800513ea163401d805f01a2033a078c00513ea1634037837f117a00ec30693570d3a00ec00289f50b1a017c068c12f00d20232065c03b106101be03781668107014c288897e807722541768005010600ec3a9869b01f6032a041c2ed0076095c12a800513ea1a6c04180cf01f6331c078870d01a21342078c00302ce1c2c06ad2470e220d82067c9f501f6033a068c3cf1085033e74780cd00de038a066c00302ce18dc2f892428197068476a40c7879e05ea041c00500e327d42c6403b84aa0bb416e89bf034200ea037ca390ac9017ea008468807700144fa875325da0c0c10b817a800b017c44a806f010601c401d8707000a0e845538d4d1ef60cca037c03b018e020c002870707460ddc03786d50dd61bb43908d050b16120401c870d144501be01d82ed010601bc00240c78106032c0d9803b000a0bb495683f90e3e506406340cb810600ec00282ed0e3e01be0378d3f06422a9c063c74b0bad020e44a803b25da0454091800505da0bc41329315014d00ee01d889480e300141828d3f009e04cc07a909106e900ee01d800502aa3cb2035c1590bad00ee350803b09021c1c0358483000a1dd44df914f02be0f6c13e920d07423dec9b380f6807701ac35089bf007501ae038806b0e0e00e43508481137e453c8f191af03c20e6c9d49179005e020c136807281070adc12b810f037e070c8e188b5231901ae03886a1000a2a9c46b818f009e242c035806904b600a4316808328360564053406b954e013c12a82e500d602b6053927502b218ac94f406b809e0c743ba875300d61872038c6a10b1616140058115009e3f141bb8aa7000a165c3a989bf00e20f4c2c285530eea49e405386d51a0a1e0c4ad93090211029e05c85d680e3002c0278aa70c4a01c4034825b0052020e3b58c4680e31dd406387c300d7189406383bb0a390016002889480c748ac912841f2271018602883d880b71cc45104005a5da01ac002831d05da23fa002c05f112a0014976400b86520e8a002c06b009e001481882ed001601a4199400b8742001618e8115009e002c0a9806b07361d4c17683a305d200140c688d700b60184514806314824fcc252861a80c71c942678a2880c30c5407d821480b70cbc19682e905e20184333874300b5018637a888880b719a405d8960800b01ac17883a30b0a018c053800500b6127c2cd93f280b701ac176884511b1001603593a90746))))) (q (q (q (ReplayFast.packedGroup 6 0x214005876706061dcc7a984e5047e0b849fc85ae810b002c3b383030ee64bb406786d7112a0ce438484e5041e1d4c04240cfa5da002c3b383030ee61d4c1838895009e095419c8699029e1c247a98657017218bc1dc88bd27ae000c26880ce860f4bb4005876706061dcc44a804f06721c24272841881e74f2c18a400b8ece002c18185ea80174bb43b383030ee61d4c0058895009e03cc09986170e1203e419c81350277193432f40f3809e18543b383030ee61d4c08d88bd27fe03cc7b1823302763fd410b929f0f6e17ba097c2c5060e350a079c12f02361dcc3a980b911e6142c3a7400ba5da1d9c3b98753001612240798895009e185c31280ab1c5a15cc2c48db100c20daa079d2ed00160dbc3b3830301e64fe40a8c923066d03ce976876706061dcc3a9815101f203cc09a41518ece0c0c9ff400b8ea61dcc18192ed0016085c208812f07862252005d2ed0ece0c0c3b9875302a2002c4918134801713a428693d7001510663a98846882310b417a4151a5da046c0a885070ece0c0c3b9875302690c9695c8324840f081c03c436b800626fc350801e860f1bb4183888c80ff01fc34e80fb08210b863a982e0817b02f472942e181de0b820eac1d506d616ba005c69f0006033444e800b0005105e1d489d1173e15845da44158ee615ea209c115024600aa208c00314521614071440f8f1a168a206cb0d13da2c2a203cd6b1b5610ac6c941ab846e24e206cc5b909a5012e02580d8832b16e40d58194880b1c1438180b487fb1d4c74841f79aaa359206ac05701aa0ff4202868714ee2e3c5da89d10ada2ed44e88bab03ee1f9a202caf31d6a3a6c7288807149d100e53886cf14cd0ff65a18d4b0d0e34ea1fdc6cd0d922c4a1fbcbb90d9e2df21ddc3bb17761b2c5bd43db82e24ab41e1c25510850eee36787d0875b1b0c5e343a9875215e42af89c687532e542b389c8830f183c0c343a7978e1b1c58c40798d3a1bb4392940b01d2503403c437d96222c3c586946116050dd63b187fd0bc615421afc12f0bd908961af82250dfa00821b0c17706410d6e2de8d4286b30a941574357a6ee26521aac5bd0b02108a1a9c78300050cc625787dc865f07ac1d3405d80ba3b42196ce771ca23c3c75a413b82760ef428c43298006163c1f980cc840b000c2c784d107e60812192c80524dd0c7609788af02f500de1f08036862b0334001430984ca175a053caa7014d0c1e2cf85ac85fb1bb426484c5060e0bf439e85ef0b590c1e96380798bde01e217dc3991a550b5e6c685591af90b4e3848ece859b15c457781af00e50b1e2528484858b1bb424842ad855a1b343688d9e855b303c3648c0a852f1b3c3688c2885030f7447a427f9aaa3b2213acd55141508c636786d1180108b62e486d5143d077e52a8a590db2296a065c0cb10ad074e0ef89b8836734143c2872482df3a340e980290365058e1dc929f2701017e02f816302de4662114c5bf0b55079e0f381fd1d9906ce31581b2843b46b48d591c0842b1b4462f42098aae3942102c209104a08149138403243d08262938793244a101490e4205881e0ff491841fd8d921b3c71941eb83d639441e083c51c5107ae1e183c51c29016e924805a83cf1b2c3648e2883bf29240fc8a1483a70fcc44b8e8d018a12c20e1c775117906ce9a5842682db02ac01141678eca1c0c9e7415f9f963b7a0aec4410a39056601f8616828339b42904125888e28fa078c67500dd036e06d86cd0d961b2461540db8d021b3c3688c2e81ab2bfc72f8eab1a9629644038ebe81971b343688ecc8107268c14b81250b963a22002c00501562594002c0050ea6020c44a82510196084c2df8d1d07163f4c06d82fb016a0a9c2f093488197001404188cd25e203c406a82ed000a1db4114838704a20c0c04188cd0ea62164976811925e222540dd839b00ea163c0a08069010a0ce42768543120206e406680fb1252032a0a0c0050eda0354976830304a222543a9825b00d2021434e83390a861c7c49d40d584a20c0c002876d010623343a9889501aa216412a92f10d6204ac41393e5028103561288303000a1db404188cd0ea6216421692ed25e22254114808500d24c541c587490672150c3508e9300d603520a0c3b90c56035638580750b1e1a8433c80cd01a903c62c780f08257241412a8257120502b63cd8e4e810702b409580ad000a020c07b412b85da03da08fc57d112620143ef40ad800a1db418180ad025608641d0811f0452224c0ce8936825702b400287531daa047c2c088fc823f1db4181825125da22543a986170e120ce47bd8675025617842d041078afa224c1d687de815b02b4002810705da020e1748747255a0c849d4804f0ef61ddc39d87750e8a1834095893d000229842298605010611ea083c0ad01ef1a8407b40ad912a041c12a80050eda0c0c12892ed0ea602b4168811f11b61c2409a411f86061d4c9f2876d045a042408f4107800a094497688950eda041c095c30300d208ac47f40b1902e1972056d06f000a1db4181825125da22543a980ad077202c409588db27da163c30b8709252104ae002889525da094405680b106061db43a983b90256042618187530c2e1c242ed40b186061db43a983b909ca046c2fe40ad84a24bb444a80050212236c08f80b109a22254002810911b64bb434f80cf0eda) (q (ReplayFast.packedGroup 6 0x63e1a38bd2831b05141a6819280430db45a6802115e106265ec92bb17b505fe8d292fd2555022e2e1808a81af170c06b40a981521e520bec2130b7e3f5a0a3c219029a051c2c0879f031905de186824482eb160c29881ff11ea50820b3c4e50afe14f2098cfb50d7a13942be81ed0dba04c20b1d3f728120cd209aca050269051e10c8581029a06220a1cf2d1c4a3e1c6ba8332827707a44e7412f9d5a49f4730412d8fd232aa079c4af1a723222077c96b0aea34ca073c7690c69037e5b9927d16ed036e4eb80df0311036672a8e3f07c2373a06acf8704de0a1a068c5b71a4102f6264817e814f00245c885591741025e00493dd16b600249ee8351142d01e62b7927c80df1b3c3688b0880971d3468886c480472c4c3698b7a80434eac50e400b8eea0c5a004c7530ee60c0c00480210046002c5778ae30352012c11382a10fa601bc3b3839325e20dc2025c393097602ca024c11906061d4c12a80e5011e24d47b6400b801220cc00480d90012008400580490ea60c0c10f812a8093002c011802100124bc43b383030ee61d4c0258ff50baa1df418985ef0b1201249a184a1092e000c44f807a8097002c011800925e21d9c18187730ea6225412a804b0b124bb4a1e80e50d4201e203fc9cb069a284203cc7530ee60ee4079404b919a0022005c00900160654025800900420c0c3a9891f02524bb2025c00925e2002c0ca8303112a4bb4094804a8017008400483030ee61d4c005821f01b63fd437992ed06ba0394138823e80170c0c004800b00421d4c976811902521054349825b1129002e09685c3168209b40054021801220cc010404b80d2122a010c89500124bc43b38303009618547b192ed02324ffc36b820f0041012e44a800925e21d9c18187730ea61a6401192ed025a50f40108255000a4f2c05e80e507720d4a010c0211c89008e38a80088043225400492f10ece0c0c3b9875300420e4c5778ae3012e0a9415586b104d206a47c387550cda023c28d80e501a21a643b08045004642fc194402395c60e4c3b381d518b61aca010c89500121d9c01088330b561bb42dc85ad154e07d2010c0090ea63a9c00483fd112a008c12a800925da04a409681190e2a02e401040238ea6002444a92ed025a1d9c3b98303287a04a434c871525e2183401181670409008e00492f100fd008600492f10ece0c0c3b98753104e0c9403f400b8372012a004c7670ee6002c004839315de0fe469f857115c64cfc0d78233024602147c3400980160c0c3a980230012008410f88cb04563fd40a68773112a01e4034864d046a14bc324402180160fa4004c30300161dcc004802125da045409192ad04aa021418187670016008c004802125da049c09180a7255a134c7fa87730ea6171c18985ef10da4dec24b800310b2161403d40a79fea103c353402180460024379800b0c2a1d9c3b98753112a183401085b1044a130400193df07e21614075825b0246011405a818f01ce01ea03cc6f3060602ec34583208043008c0058009112a18343798ff50ee61d4c01085ef094203ac24940218012002c44a860d060609b43a9891d09ee22b4249400980461854181800b0ece1dcc3a9800925da049c08a8123255a3d8c12a833902c605dc0ba8021014e18fc03c40a780161d9c18186151ec60ce40ba81770ee61d4c06a867d100a06aa03cd43d01a9008637680a68013002400588d700f24e42004c00b11ae008c004889504da1d9c18186151ec60ce401089630ea6081c097407991f60d343c386d109e500863b385df08be09ac010814309f90026011800b11ae1d9c18187730ea62254136860d001203bc27b8079035503be4fa800a8013183413683030ece1dcc3a98009039a0b140d5891d09ed00263b387530ee60c0c00493810c2a3d8c19c860d04da160c0be84f70d3a000c9ef823703561e0c17e82c481ab1a7418a40c58eb6164a011c00b06061d4c01180c5043e232c06a40c58046002c3b98895018a0354976825504ae045404240d5912a008c00580d504e2183424940d580461a8437c8830818b2254011800b0ece0c0c3b98753018a4bb412a8257022a1a8406a80ab12c204ec18a800b25da049c077858482771d4c0a340ef912a03140058773033a008c12a8801091e38b206ad2ed022a095c12a876706061dcc3a987d311a6104a062c89500161d9c3b992ed024e048c20c92950c1a2252042c4f510c5008e00583e900161d9c18187730ea6008c34c8895261a08cc0558f6312e603140a4808f27020d8418a402380161d9c18187730ea6235419c92ed024605dc0ba8699112a008c12a8163011e0c52011c8d705e9002e0118aef00160c0c3b992ed01ea02141af82cc810b2b8c57783930ece0c0c7c3833d1aea17a44d9402380161d9c18187730ea6021416980d500464bb417084d3255a095c077813b0c2d03be3b98f530a26143c32d864d01e5035618187730ea61ee47ef85e50a8203ba011c2d30ea60c0c005808504e20b8444a8257018e4bb405587670ee60c1c30b813302121c243a4864d27c60dd42f4822101aa008c3dd430784e21d4c181821f02f50b8616992ed274a2252169c08506060b4c0058085112a0c1c12a87530606087c0bd92ec847f192429f8bb0819f189437e90f6810b002c1818085019e2254119930d11fe4bb42448240819f) (ReplayFast.packedGroup 6 0xacc0d7889525da0c9c2c5848107110c9e15981af0d4201dc44a825504ae210c11783cf057e1cca16ec76b06061d4c039870901f23b3c19b82730ca2195432683270ef248dc17c42d78eea24d453942b380ee0acc0d7823d912a08f446d42b3835e0014350869d00ee06bc44d92ed024e0414004805711960a44135ce97040b08143ab86c30f5609aa102c2050f561d6c3618e8285231dd449a8d0e84d70ed46bb834d1715029e00482d7069a029a0d7c2dd00ee1a8403dc6c3097e0bf41b8407780ee00140d7876d00f601dc18192ad04aa4bb4148869d00ea163c13542938eda0c0c956825525da12243848241261a0ce2148c303255a013c3a988cd02361a74063884106be088414986c30b3906be03b800500f601dc0d785891b620c0c95692ed0d3a1dac135c38910820dfc024822e81a336c402b80971fb222ac42e830300e61c2406888bb06ee4aac19940d1820a172406883b5122d08be36782b2835f01dc002807706064ab4976804f04aa210c466807b0ea606bc34e82170b1a21041bf41af87520d441a6826b141d01ee03b8303255a0954976804f00121d4c03d88db1a4a08ac139800511960b44477839880f701dc9768115024e4bc418192ad04aa013c08280090ea61a8402b88cb0d3a1dac3e98005105a01ec0b2c1af01a71d5c3ad8d8d069a2e8203dd2f125da049c18192ad04aa1d4c3b5804f022a1f4c41680090b0a28a446583d30b8e4dfc1178981066a4c5c13980d306fe01ec49a8d0f02c908be3a980051ff609820d7c18d0ee21b0c45588a911662174929879d040a0ed414886d5256208bc0d78e3c876b4b744f68b93069a35fa102c5ff1afa0d345c841d5845e0d341fb40778d4201dc350805703aa07341e4869d01da0bb40decc6d038e0db46ab8af1078a3f6436188ab116612fc445885d10e21e7431286eb214601e435d93c70e56041431d82470632030c59381bc80630534170823500620ed498693e6839b05342bf86e70d3a08141f6830d076a073408b86a283ab1a8402b81d505da0f2e6368b4d034f069c1b643c987261a820eac6a100ae1d4434e83930b824aa41768b4d038e0754578875b0ee2173c92a88a911761b5443383770b4e0f0e1cf83ab8d8612fa1cfc7750c4a23a495883ff022e094a1c9c2ed06e104ee364813b06a20d24598438986061d4c3b5870900e63b3c07c864d01560dfc3a7431183262d340e3836d0eb617ec3b8412f83261b2431c8d290ee222ac459812d90ba21c43ce812f062204b2058c0b1068e24ba188c34706210dd65e4852286e31b3c11f42cd859a0d0c18c85031af10bee36483c8829f053c17d407d8b86048403e436b92463b3a1a9c333246e0d4a0b0c2a5012a05821b1c7770ea2139c21f8643022e13621b0c361068624ba1b0c6c3120d0d4e0cf8398867b170402283cf08820af423c42c789da233a14ec683016905160a286c30d920a7465c8c7d199a2a6c2918cab257607e41df860711f212a49618cc2853b0d0c55b8d89122a35e20a2c14506861f22113c6c90d9e1efc11341a98c4a35343758d0f03520a7421e84e0835317140d442ab87b201849db414b8e02052a151c2c7084d0a7e05185c501821e8479481d9053e0a8c72980f505f23efc81a847a830706040c18f2883530c5c0d482aa865316e473e839e835306a408981d6864b171494781d9022606e2155d2b10bae0aac015432180c649d218bc11d276d064e0c983470f910c565fa8bf717fa15245f942e1805221820bec2e10a3502a60be80a903710c4e22188f4851b160c0ff828d11e90c465c68ba9176610cc53a43078b6e3fec39a87371a2a428c252813e860b1b44582422da61208b445d41bd98ea31bc63981bd151d0bf63ba888285c30aac188418997aa2f641e2818885b716dc2218d490e6a428c3788265099a11da169c6c90da22f9a167c4c90b7a0bc441f843b027d0256221817907aa1d2404a41bd8ad61fec7b781bd1cc50b36661807919550abe221884480f30f1403c41559a7e055418282ae8537173c14d429791c62e220bbc89502ed047e3ba83030eda1d4c08f417782ee0d0c14b93c482ef22540bb829718ee0d1c5a942c59ac635b44718d60852f225414b42b3856628245a442b3869e0d344e1429782ee1b3c3e5428f992a320c0d38c96850f0434137c7d91fb109ae2af8a0c820f041c37342698ece168a103c6250d2d0706176815c833f0b6c1844177833e22540aec177044e05720cfc19f068e0bb4011419f912a0bb4037889505da067a0d3c3c5040d067e36886cf17ad05de1a383ba82bb33543658c9882230bfc3da40818afa0202013c02709e1011e3148176808b18ac0ae404189d2044200ad3430712067c022801b034e1d1c02183230ef61d1402384371ece00543ba87790566400c8058777003a25bc22990131e6a11840208fbd03822b3c1478aa0848b17141b14095812a0f2c1d5423f8f9624aa11bc75b059d08ce14b86cf0b9a309a113c6cf0fad08962df84450169087e0bc890d089901be5f086d31931008e0378022840f15bc81142058dce19549f341f59226156467f41ed95f2329a025cc9b27ea012a06ac0d5255507a65aa834718f10756926834301dd0736272857f0ff104c62dd8f71026106be724868f15a906ae3ad87590cb2132a0cec6411b4d06560a685810315))) (q (ReplayFast.packedGroup 6 0x1e0c70786c11c1500de0a682eb006e0e842d081d107de3b0a01bc14d016e23f2018c00300420bb417582b901621c0487a4027806205dc23885c107a2009a018c6e707da15fc0a6800d046a00ac00fc27108fd004e001807705da015c0188193002605dc2c286b113b643148f980570efe16dc09740138062064c0a9800300ee0bb415b805705c2057422b858527be02ac15f914f003e004c8bc403180060bb40218177003b17043a8877f0e8a03dc00e92828043000c17680370042082c0bf83870b420574051902d06490086018803700a2000c176805702ee05fc358838707160bac99085a1205a00842a986c900c2021c7f588ab116618e4096402180420f3447e4031806e014400182ed00ae091c01885530d92021e03086211fd622ac445863b010e0d1c64883c51955021e5b683c5171900de028807700060bb402b8a290b0a030401b820b02ae1b242ad877105d601840ae88b11152165431087a11e521e449298867124a021c7c38284806f014451480770b0a015c06091f300060bb4358855b0ee222ac458885d0f221b24030809b068e09dc64880371971030602885851452054c0018077056e015c17083f527be1ac491a922b018206ec05582bf01c63c0a060c0570ab628a43b888ab10ba000c17686c9013603641a38c48813729d45988b9d122a2e32028c0510dce342c0d793ed05c205da028c751000601dc02b80510116170c40d81a10efd0146021875100060bb402b81770b824aa42ad86c900a21dc445888a90f22494c43380610c42021c1a38c91197233ac1f0862324c209e42918cc3077e3e8c1c04087979a2e745b68bb307c24fbc2e7864b06ee14b413181f080c30aa45e0405181de0d1c48840438ea201dc02b80ab0342221c020c1c1000500860a693e7039e214476193ed07d604da00ec04304a5000e4f1807700ae000c010814d003a1604636804106da15bc1e290c32456026c030805100520fb4043409b81b6062a020c6bd0b76009e23f82710fe50076010800300ee015c01383710d8612fc00e81450379007602b81c700ee000c0108c6d0aea009c1b686c3097e0dc404d88ab1fb22bc406781c508120104139801c81370f142ba888b10ba1b2435d85030e5618ec18c87b080831b0c25f804112ea1bf429a8fee80831dcc636802706da0f140e38575029a015c861922b0d8612fc31292af13fa0b0c0c54027838e31b42ba80570ea213942bf90c50c861b3c448823e8043008403d8021000601dc32f8af1169a1d6c02b81c70abe173c3b89255117622a436a837710ce169c013836d07860e4a013c0570eb61dc445488670ed6137c90080c507be04f422e4021969a000c03b8057004231b411381a70b7a1dac2c180410d12311c138844a80432d3402b8c6d034e000c02b8b4d0eb6071c2af82270ee222a4433925300ee0084578878f0b9e4fbc36a83770b4e0e7c1b04021844e1dac058849b08c5000e03b8003004205342c08031004e01e42df820d10e901e60bb80d50815009e00180210b0200c4013807906e1009e001802104f6160403b80570262009c113835501820bec06e816b013604e497b409b8ade026a0b5c1ed033a15bc7ec8139a3e61b24455885d059903761e2809a818340940558194804302fc5a68003018201dc02b8c6d0366158c1f092350b060db41e28269004103560c38f5a818306ac001807700ae2d3463685630ee222ac42e8227017e0f84060836d078a2872060c583008214e205fc1e906860d34596409b8d9230b2001c0570182000c97081c706e20db4051856b013603b45788fd91156318c445885d0e5631b41e2863b278e091c08280c28137000c02b80c125c20dc4051836d0376054c03b82b700f20b84018818318da4f7c1e285a5069a0d1c1794079853e1e840bf80d501ba4f9a00ec0a300f2007400c81b90c8901e62e280bf049e044c0ee401da5c205ac130909f0f463db2001c0c100ae071c1b881af06da15ac0018c6d078a03b45788fd90d8622ac25f888b10ba01e435d85030e5618ec18c817f06ee08b4807400381820dc40d7836d18da0f140e3856b00ee015c36184bf0d92000c5788fd91156217428182b3021a1ec2001c1af029a1db411180d5234a4f9c46a81cf072e0c34001801d0faa0be472980e1017e06141f980610f05000e0d7814d005604e422092b1106e10141308d310136000c2ec8474844706bc0a6800d05c24f7c81280ab0007061422c82230e32000a130c80b07b20ec4698400380061e0c74682e708e906be2e08f708183030402b81c7169a157c0d58771115621741b693b318d9030602b81c7169a157c0d5877106e20304454886724a601dc1d58261028b1854266884e8183015c1b881450b8a028c188875102423ca40ed80c1001a27e20a2c0570356071c5a6855f06e21dc4459879d1156217405881af02890ace6b3882a84c32bc43c793ef0b9e1b541bb88e92562169c08b8253005605249b3870e84270efc3a891f30c7614146d641af83860dc203bc1af000a01da073c5bf042623cc15f93d503b101de03b82b3035e0c9c34e86a1112a095412b92ed001200ec0738119045e132412540e786061d4c38484891a563b3c3f2864d01ce0e6201dc89504aa1d4c44985bb134a00ec7fd8261001d0c9e0d78753056601dc4208327119a22e444743278d3a) (q (ReplayFast.packedGroup 6 0x3f7a025c0130006015c0ab804b0a8e347416a855306ee019c9a485c911761b445f5406781d202d426382f68097004c0ab820b0006015c36880751f2a2a6417482f106ee00d402587bd0da22fac05a80750d863f6445d9309115608cc36a882110ba21c42e292c9062a019c7c18071887a12c2033c347109a2c5414583088097000c0098075006a0bc47ca82e9016a0ddc1058a9902ae015c74a87370e6a019c03885b91fb222ec45585c91042148477581910876111c025406780ea1b0c033837504ca428a01ac20b15323a7c01a80d680eb1b4436482d3068e2c5a038c6d10f7901b67ec88b30f3a22a4929875727de173c3c7837b09b618044938b4e806b170c105812103ae022c18b866b1036061498c838702fa02ca009c013000600d40368351060901b636889d8806b000c1a7834d0da226ea009c013000600d4023c3e7045500d600180350da2063c5824035800600d2016c88b10ba13fc281872b2125005e00b81af11220c3413893e6802f13942bf89f50ea205343b6810702ee097c11a81670ee6211a009c017005a4bc400480130006015c023806d0d861b243688071181a0ab46018c05182629fc157866109be15646038bed0ee2174c9de407180120d3458d8b0d162e297458a8661055e2c0c10d8b0e80db00b497883030012000c02b818d0ee222ac45488b310ba219c3ce86d100da300c6048c0518263c3c2e784df020a136c295832303e604f429b406d869a2c6c5868b110d1e2972023c9f5002f015c1e5800304b2004c00b804700da160c37d844b08163d6c03c801b004a4e0c34e807112863fa42fb406d969a1d6c02b8c6d0ac61dc402380130006071c03680bf0d3a18841f082370f321b5474c81c711661e74455888b04b21ddc27386c30da212fc03a90a3113207243a5873d042501b60e38b4d0eb6015c3b888ab10e2005c0018047002601b436186d1097e280c081406d8ed617043a88071061e052403688d5066e09cc954839880eb0d0c2918bdf14f61ffc68a40718ea21ddc273836300e223bc321811680e31d443bb84e706c6094c185861c808f004c0018057024219ac00b867f04b22d34636803503921b0c25f8047017e1a741fa806187c247b2023c76b03520106687838500e100d61a1834d0705005e00182d306860ab2009c00304620d34011400380ee000c02b8753112a004c01a8003000a08bc0098003112a1d4c03b8057002e00d60239256805b002406940178006001402b807700064bb444a825500c2005c0098105001200b444d826a805b015c03b800325da225412a80611196045497880170026013c0828009017200b444d829102aa506c2ad80350d9e1dc416288ab069a21741a080de806b0f4c0048057014e39ec0fa834d06f20d041cc9216805b1b2436783bb069a35a200bc01300061d4c03b8057123a21040d092570006004c48e8005045d004e00180050006004c44a807700ae005c02090af2796068200bc0a10006004c04b889504aa4bb4027830300ee015c020801702661c2424480f9006a09041bb80750b1e22ec2e4802c806b08846d885890d8616748f1401788ae088444a825525da013c181875300ae13e4421831d079e1b0c2ce8ff923b221042c691110a3e1db401a83b9077a47748ef8401048620e400b40a180061dd405090af008102860098003112a0954976804f0ea601040438133091203e404d829301a1026e3ba8206810f095419e8842808308bc009c003000a000c44a92ed024e4bc412a8105001201dc02b88cb00c2021c009800325da049c02b8077112a0954030818d022a013c082800900820814042c7770109021e31f816480c3045402783030ea6236c16887ad008f02ac0d0404180ae000c004889525da049c0208757020a236c0c686c30f560752020c6c326bd004e00192ed022a225402780b911960c0c3a9877519ca049c97881050012015c47980131a920592009c00325da049c08a8895009e02e446583030ea61dd4672818d00124bc412a810500ae171c042855b0ee222cc3ce86cf058a0d342018b7917061a3c5ba400380060bb409d800300ee004c023876b008205dc17282eb04320e8c2de9259053a0bbc2d082a7093618642508239093a2a7c4e6866526d211cc050874310b1011e00182ed008e0572028c3d30b7e00c440d81a10efe420c80e8f1d05060d02023c00300260bb410c83a3071a0ddc17280570b7a065c2d082a70aa618642e48f23093a22ec94982bb0d8610bc1ba40418006004c17282ed05c20afc177802102b900c62df87951fa61cdc1124021854e4f7c9434013800601dc17680210ed6004c1058031008e10a402087a1062e3ca423f811304e24fdc125849b1095011e018807700060bb4009802100ae00dc0c98585008e171402140478b0a064c1e984d1245648fc1a083e3068e03cc1474043a18a430c3bf403784161d4438d808b024201f42e1809d0576011c01f80071036153c4a283d7034218741db832b1379007e00f825c804f082c3a8808b0242246404e82bd28864fac7968e750c85004e010800300ee004c0188037004e34948d285a107de2734252823a804f0bac21486b1004e05343b582ed06ee4c842d083ef0936010c0c2881b24fe006c59140438aa6053402b87ed030220bc0218d3127c6073c0d193f70581010e2e484971176) (ReplayFast.packedGroup 6 0x1b3c2a994610a46327c1898cc4805b01e401f812d005a00ce1d580ed0ece00cc2d8820e80671d9c37685ad107617bc24b869d109d00b603c83ab006601e4578812d007e03e4001802d0616099c1528d1f15ca06440d6837719b64f0c5a58d9727f64c34046c0290c5a1e8410f402d806601e4096803f01f200b403ec37100ab053416d8055246e0e6416f8ecb033d01560a68d2b234a4d9c186830f016e1bdc1228d0f023a130a016c07915e2071c01f800316961d7c02a833f168604bc17f8379117e20849fa8ea103220a2c6a68bc30c42228426f84e3171e00b45d5405580f22d2c001803315e204b40e3803f01f21b3c11f800d1af6155402a80ff23d2110c6c94055895202346af400d8b8a028c090807d0186076c0068e7504ca23a402a403380f200fc09681c700660eac1858003106a2bc407c826715ca02546cb801ba7f64c3400d802502c219ea04acae506ee347c0c882a516964f0c9f788c50d9e1e9c11f80951b2500ce03c83ab000601e441a8af1025a071c01f8135027a1b3c11f82db02820cfc67b8d7b0066364c23293bf0ba105065ac8b43171e2eac0fc810d0b9a1f8a04bc141067e33dc04b8d7a82832d645a18b8f06f24c8a09ec0f9007e01e40968af1038e1b3c11f813905b6059a09cc751000620d45a58139067e33dc09d8d9309ce00da09dc2ff0ebe0664271890f28c21b5443988790f8e1e9430f88288273173c3af8b59168604bc0fc8379117e3bec438855328c20c4c5d54135838e20d4578824d06322d645a1873903322eac099c2db06e104b6001812d08b504be5ac83e5168504b603c80bf800602e63688b19067e304203cc03f00061a4401f80f9000601e410582ed15320ba4178813f27220994258843d107900d6176803480f300fc07c800305da02fc35880790d8602e41c380590da23164183883c8173334c05c86d1272220f45468c5f17f630ec09680f508ca3154409880f102a18843ae872f25aa1ae43ce863b0ba213741df84fb1132311207acd0f1a9a10f416c82f10676469205cccd30da22a345fd8c3f1876025e17f812e80f31ac403c89a7107901e603c81cd0dce4e44089816e80f308543a88cd304b201e42739391006e20f203cc9a30be247d434e805b8ed601049c840378eea110c03c89211a1e1d2c39e8134804f009c3508036807f000c2f3803f000604da01fc13301f2082c54c80f900ee04cc01f81570416000c36481fd06ae2f2c75f8ee11cbe352c05185c501823ca412682ff03b2041407a831b032202e440792d5103e3dbc1b286731d5500fe105808b12321c6c04e805b007e025c73a405b8242000c68d86a11092016c268944323120c648f74133800604cc09bc6c90d6904ce03b80030d6204cc36481fd06ae2f2c75f8aff1dc2397c1658fa3049a352c232880f102a4b5440f87971e1e3a143b685d11d56110c2768aa301a206444324133800601dc07c87510d621b240fe835717961dd47d1824d0266139c4908381062610fc50283d10afe250404d869500f104ce6a582ff0b823b8457f8ebf1d5606642e68133101e0c6c082819b0d4217c48fa91c5001a06da099c5c125aa1c9c99886d51d0a23a4958887682630e1c02cc1430ed60162097c5550f6904b661d810d1519041e3468c9281f3278c07c82ed020e000c22d41178ce203ec089c76b1a9a0b64355410781f2278c176800302060d1440441038da22c6207fd09f23d20efc2128a3281f3000c07c86c919d20d1452c40f9800603ce3648bca81af0c0c06b92ed01aa095444a40ef870a1ada074cef3073a3c2a06fc89506060884384816c81bb1d743af8b9881b7139432187f281af0c0c06c80d7064609b49ff930d13cd0366181889525da04a408c806927fd035e1b780d582a24fe44c593fe81a71b5440640d19242281407f8336819f17c40419242818b1b6c78f40c184160c5a050c4d107a6161405040bf8da2312a05bc30b061e3db40518fd5088223dc12240b5870a184c23c40b389ae216a053c56909be173c97740a1865e28a402d9224805b16d4016409785423cb202dc05b1d7e12b470640799a2a428c0b9935510a501de00180ca80eb386c1f08e2a809733b46678c7f19760f94634402d89ce0502009cced19764f0c662400380260014001802d0da2012c4ea83511601012e1a38349137500b600980050026000c02b804b005a09640bb86d100ea1fac0a382cf00ee13545f54077986a3f6403c88ab10ba0622036c58306260a32016c04b0026000c03686d10d622fac3de86d10006015c7ec88ab10e201dc214802d00f22f745ec8a7b17be17445e84079868e2c2c587828714b900b602b800300ee10a47ec88b30f3a22ac36886c304b205dc276802d1f0608b4490837701fe3492016c34716162c5458888cf005901de7ec88ab10ba1b440c48347081a2c2c0868a5c80db000c00b86d100da01e41a38bdb0abe2f7a036c0130096000c12c8177134e1b4400b815300ae025c03b8beb1fb201b4455887106fa0d1c5ee8bdb17be51845e840978026000c03a86d10d86005c12c817700ae139c2338beb0eae3f6445888a91166494c3ce8097068e3e0c2438bdb17be110c687889917c60efc1f08278812f2c545888b0d0886343c68a878f0d3a507475c40799622157c586406d951229f44738a8511ca01b203bc8e10bde)))) (q (q (ReplayFast.packedGroup 6 0x74c8f14011919a0042010c00d008e22549768105001200b4181800300424bc44658127008a016403bc6c300ed01663158058808b1b0c367807700f2011421f8e351c3638540748e22808b01145688e351c3a385471180951a250116553804480f3366c6c58ab91af633dc6b58f0f087e216c4a48d9280ef3b7c72d8e811b5603a475d4021801a011c44a825525da0414009802d0606002400180d50e76008402a8077215e01b6367806c80ef00349768105112a095418180d50e7a1cfc12b8709116a01dc68f932480ef000c006800900aa36c42c486c30d9e01b403b81fb261e3a0476f8f0b1d7501de00680090ea6000c37b8037066617c4041923724164d0c13e914c80430034023889504aa0c0c97680d50e7600b400188cd0042002403b8bb516b22f3c53b8b9f0d8602dc5e340218012008403bc6cf117a01b6516834b1ad5016e33b806c808f00340278047001a013c9788003005a004c02d800900f234fc08286d100ed01e63688c11151a312c62f8c3f18763bfc5fd405ba5e2002496f805b0da230445468c4b18be30fc5fd837903f21b942e78efb0aba309203bcc111896317c61f80e91875013e016804e807f1b0c01f406d9b4a0d2c5284055976a2d645e78b8f01d22e7a027c00302061b44608834b13c100864d68bb516b22f3c06e8417173e23445a14013805a003400180130042012e3648daf17960d2c52c402186061d4c02392ed11960454091889509de236c05580f70f59004e4df80128023225418180ab0ed600243a9862708aa05ec2f880830022085a009c02d001a0c0c004800300264bc4466889525da04642c48db1009e041402a82f502560954010876b06d6021405585f10106033c0088651009224d416b924502be48e40ef86d9080e0d2c5e34013801a0024016800325da0414036804b001a01dc0168003112a02ac3b5825725da0c0c3a980130342085c1ed861701be1b0c3128a548027225412b92ed0012004c16e404b801a01dc9768105001200b4001804b00db049c364805480b3228c1ac40559dc236bc75f8e5f01d23a12025c00d112a095418192ed01aa1cf400180090d8600fc49682b90bad00fe52a8bc7069636aa019d2ed001900be44a800c805b00140064021919a36c42c480090d32035c39e80cf12e211241518328802707f40438356801b003400987670006008422d85a30006179c010c013001a0084134800300261ac409b40218006004c35880b8802700840018013005a0dc4009800d00421b0c29182fd0006004c2f3402d85da179a010c00308b6004e0108013001a01ec0018013026d008600180b90027003407c800304322a6401682ed05de0b941758021137e1a840178013057e00c2017c2ed005d008607c800d005a000c17282ef05da26fc350802f00260b849d4802103f900be12680f2805b003407c821915320e6c2fc815300060964669802d1a3a040416a80671fc6006c38b82f1027e08e42ee849d0f2a02a4452809f1036115c1ec8299111e00f40ad83a520224084800863d05921b8a00dc1bb137e1a8403182f7238e006c04980c90132080422b911922c61fbc0178090805b03e4006800300ee051c0168033272100b6669825904322a64025802d0ed60104361803e8097086454c858303fe14c424b81750bee01b41ee403f8216351c57d8e810222396a016c69d0027004c00dc32f07a647aa009d01d203e495a006c003002600340838b32801b004c00689bf0f5203ea006c01301f2000c00d802d001a0c2c01f814d25c2365c4df8d2b05be02fc04680ed04e900fe009802d137e0eac019c67101f61dac6a680ef1a1d0036016801b001a02fc07c8013137e1b0c36784bf00aa08fa006c003005a004c01f802d00062d2c36486b500662bc40e385cf0ebe006c00980f916b22d0c1bc82ff0d861b3c3188881097e08fc26f800d171d00ce05f802d803603e41058a990059006e00980f90066012c02c89bf003602fa02cc04b00662bc40018835002602e401f81c716960c2c00180c316b1012e01983ab01f2004c02589bf000600cc41a8af10ce203ec37581131a9a02ec09a828b007e2d645a182ff1d42208c40884650d9e043411f8891171d012e01983ab000600cc5788835038e2d2c09b80bf026a025c09c8370807f0cfc3468d5e8067004c50d802d002600cc72e876b01f500ce1c3805900ee04fc2238d0f01f500b600989bf05da004c4df811700060e9c346838e802701e401f812d006601e4016812d007e03e4001804b00fa0c2c009808d075503b626691e9213e11b424e83af09c20aaa046c30b1a4a365c13382a51a3e4fec98681ad0119004e1d58d1f15ca06440d68377002501f603c83ab00f2012c07c80ed025a01f401f40ed800601e40168c7f15e231a41bc804b025a071c01f80f90d9e327c05180ed001a0eaa076ccbb195a03a4783810503e64a3a025c07915e2000c016803f025a03e454e804b061603b400dc3ab061634946cb8267003503b663f81c71976030e1d580b7854a2b943d38377118a4fba025c0790756000c03c81c7005a2bc46348a9d18fe04b401f804b195a02540998cc4812b0de42e685d103321ca2025c00300f2071c0168af1009603e468586e70afe12842f981c30501012e63f8c6906f22a740fc8cbb00961d7c2e78f07117e3bec65688710d86) (q (ReplayFast.packedGroup 6 0x5a4031809300ce44640ff91ef083a394400d87b515e5005e01186b1002d008e00087ce802f005c12c800119ae314473b8bbd0d3a3b1407d8dfb049206cc030401780021a6c12c8cd718a22ef44df8ec51da23b3412486db064247da009c6d50db22034764400f96260d1c5f0400d802e2ef2001c0030002166400180011bf5000e000800d0bea000c00680010d6200da001c00d00020e540068001006e00340018001005d000e006800f000600040328429004603d4009402380460d1c03740138006000400680650852003c0b7869d002600fc2ba804524be04fc1b38bac808b015c7ec88b30f3a22ac438885d0eda00040228c65152e174465f84ed045a0ddc0684045868e2cfc5388033289e0b1c5d2403f97120d1c652403b84de363a001c00f001a0004001876b007600dc12c8177005e0c1c020403b8ed6000401b80650076082c54c8020807700043b5803702620086020802e8007000400680370aea015c34e80210b0a4314861800325b60f4c915803986820d1c4f240038be2490c0018347195d00de026834d068e31da010c751001a015c2ba855b0ee222cc3ce88a924a622ac438800100ca0964007803502ee269c01084e7006e00be3058f828043008414a8601214e12a436a803c804339e457a8d3d28c23a72007c00d001e0004008cbbb068e3352006c0011d6a008401c800119ae00bc010833f068a00440008c510d0a005c6d0800d09da10a469d80151ca2087401d8af30b7204fc09293d880770bfc628810d0da607bc2328e29077e20543ce8899272100563bb87510b6a0052006c0011da231444cb899b1cee00ec728848d001a1b4c4618ec51c521e3c069939080770004628875109ce00d43698e29134e00dc9c840118042004401cc00119ae0cfc3588da0802300bc000802104b2335c6288e9b0d0a005c768833f0b9a36840088e51043a4604714803908524e4409f82e90dde01c2019c10d006500e62f8858523e100460008ed11d3600d4579801118a21b4c71489a71a7604ec9c8403399f21742017c00f00023b32016c1b1124100860008bbc8023059c73b400f80220fec1a38001001d005e66b8345149d005606d8f708027000400b806480231c5c065400f8d9a2f82006c5690b9e12340539051118621a43e284b709561e3c9f7885d110a1b847878603021a40f2005c6011dee4e4a001cbbf0b9a2e92000c00d0022000411e800d00024bc400887530006003c00992ed1196225400a8291001607da00ac00d0022000c0fe875306b60d5a009c00f00220034001802f272209b4306876b06061d4c3ba86250e9e27746a1400f801a00040088003005e003c00981f725da4bc43a9800b8b7a4ea40054013800600340048011000200bc00786990cf20eb47bd870b097221ec0559154801f4bb4093875306b607f434e80fb03660cbc1e9921f0d9e01d46e0400ba4ae132405e8777153d0006008800d060600243a9800300161dac0098001119a2254976811902520d7448f80150256095406384ef27ca0fb447780e702c606e49e583010406003c139833505c619ba007c3990422003c0d28439075e0dcc352831e802b4bb41ae8129023222543b5830300121d4c306931504b601a47678335000a00842df876b0bfa14cc2a1854101d60b8c665887e8003004c0058011001a0c0c004800125da225412b80150e12122469587e5000a4fc444a825725da095416883030e12001424487e51d9e01cc3b58753021203c40a784a30c123fea00ac009000a00ea000c01300160044006830311fe1dac1818fb51266139435e80530afa02049eb88950c1a01a43028000802700b4001803f00161dac008800d06061d4c3ba862501fa09cc138801325da046409480d901ca021449a82d702f21bfc1084013801a0c0c005876b0eea1d4c31280fd04e21d4c181874f04a20564976400b802200343a98003000a002c44a824700261a741d6805b111e0684070801480431de4a084013801a0084005c00d00260c0c005829311fd002e006801100260014004803b0022002c00980810afa1af42728fb5001a1db444a860d083201a430293d70001002e009876d00220034181803311fe1d4c7da811b09ca1af4005403386060a4c44a8171010e047a009c011001a1d4c001802d0026233406b873b24ae01b4057402184520042009c0110066004c001800d06061d4c010889504aa035439d925703ed0086001939080271dd4019802d002200341818009009e225412a80d50e7a1bdc00989a511361c240aa83528027000c0254011801a00243a9802d008e4bb444a825704aa00441688013119634b411588db11de2372009c00d06060044023889504ae1d4c12a8013018e00b4001803e80270034023889504aa095c976801105a21db401683030ea6000c01082930232004a010c00d008e225412a825725da0044168876d005a0c0c3a980030236004e005803e8023003402392ed020a004c004802d0006008400888cb024e017a008c0210ed60034023889504aa095c9768105005a0c0c0048753000602ac00885891b6201541bf804505120afc871803902320124047832f227100e61108709116a443401c9103037e26e2022c003001a011c976889504aa008400885891b620024016810500260114072805f852201da022c89506060884384838900be) (ReplayFast.packedGroup 5 0x1c10c86b1007a2a6417781470042168400c800f05da26fc00080190d4200741d1837705d60b94006803101460afc028400d802222ec006876b09360d5a008c5c90ba600942d98d95036900363af87891176006c579400b80020032003c001002e001c009800300021ac401f800d007a0064970820b05da1a844df8011096a002c00a83d309a2489c01c81ea802b05a421480c1003e11fc3d0827100460ad2005c0010032004425a89bf0d420034970801d043a002c2e4801507a61344913815d03d500562e28f29020a00547ee80259d3632fc1a38ba4801721bc25a92c100163b12008c0111d9900862758e76800f000400b8013000600043588007001a00f400c85851452007401f820b05da1a844df802524560f0401380a1015a008470b402781461714794909f016a153449280cc800f001c00980030002003401a89bf004d001e00080070d62005a003c001002e004c0dd8003056e00041cd800d007a1a7407d8153041600640038585145200748f1802501c648ac40d83c722f2043c0f281e103c639dc1c88eb4804b029402140078002000c00980190d3a0bb4006871b0116001c268881b0052212422740198b3237ea003c001001a004c10580031232022c40d81210cc602742e1871b05da001c01583b305ca1dbc0358e2c8027000400b800305da00040098017806e1f3a00ac5cd25ca4b72009c01300021ac401f8017002a003400e803d085226fc10e8001001a13b43b686a10066079c1ab8af30b6e110c068843f124200b41588369004a00649fd809b19ae04347c240158002005400640178002004c01f86b1002e00ba01fc5f51d6900be0988001007a0874017403d872a3b42017c001003a00cc0178cd68067057402280b0805f3a6c69d803315e5007601f8e50802f1ac4009800102ce0036032800c8027000400980370bea0044358839509d6173c2cc87572581004e0008e770f9e3ad47668cd715e61ac4768802f003a394400b86cb021a38a41968013016500760008ecd0d960074714402f800239dc57981311d3634ec09d835680470bac0a585a080430a6c19884b31b75005e75a8cd715e63944762810d0189003e32382088007000400b80370046000c0a380030046005c007802111c204fa010c21904b205dc27e85c900021fac32384c91532015c1ca92550daa00f43b58020801f000400b800f0d9a0042011c00100ca005a00dc4df117e230442e87c50a0242242a24017800600040118017028e003200bc0170ed6000c01182590002335c6288e77001a086454c801b00824f6200dc00104322a6469d82ff177a314412483451bf60e6c2fc86a1137e))) (q (ReplayFast.packedGroup 3 0x1c0058009001a003c97688cb020a0064008889b002a015c1a680131b4600ec6b94015913600245798e771d360054330805904fd0056768805d011234ea007c00d000600240038001002e041400880150002000c004800d002e04140038019001e1d4c3698e290b7a350c9c84011977a015c00840198002006400d801580ae005200dced11cee368472880e91d6900665a98b97175e2efc0748b88802f4bb40014015869a368c6c188e31ae5004e1a681ca80232e5c5df82971779003e6058b13069a3142006c0030606001c772800b8002002c5de8a4f06963682005c51500fd001e00280038002005c00080030016) (q (ReplayFast.packedGroup 1 0x14696822b04e60e62005c00100060c0c3a9800927ca001c11588cb07cd0026000800307d2001a000c00300024bc4003c0070015000600183030002) (ReplayFast.packedGroup 0 0x180010012002c3bc8773000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41626 : (runProg 6 (evenMask 217) (s41626,get4 s41626 0) p41626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h69 h79 h84 h88 h91 h94 h100 h114 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have good : Claims4 f s41626 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,Z6354,(R u1 Z3 1)⟩,⟨Z781,Z4819,Z7615,Z781⟩,⟨Z1822,Z5236,Z1822,Z1822⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5699 u100 100),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3758,Z6620,(R (R Z192 u84 84) u100 100)⟩,⟨Z980,(R Z4925 u100 100),Z980,Z980⟩,⟨(R u7 Z1984 7),Z5351,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2676,(R Z5812 u124 124),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z431 65),(R Z4146 u84 84),Z6767,(R u65 Z431 65)⟩,⟨(R u57 Z1254 57),(R Z5057 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5524 u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2864,Z5994,Z2864,Z2864⟩⟩,⟨⟨Z587,Z4633,Z7078,Z587⟩,⟨Z1577,(R (R Z5146 u84 84) u124 124),Z1577,Z1577⟩,⟨Z2275,Z5618,Z2275,Z2275⟩,⟨Z3211,Z6154,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3591,Z6398,(R u65 Z26 65)⟩,⟨(R Z807 u79 79),(R (R Z4843 u100 100) u114 114),Z7804,(R Z807 u79 79)⟩,⟨Z1838,(R Z5254 u100 100),Z1838,Z1838⟩,⟨(R u57 Z2509 57),Z5734,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z292,Z3835,Z6658,Z292⟩,⟨Z1054,Z4968,Z1054,Z1054⟩,⟨(R u71 Z2021 71),Z5373,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z2718 u84 84) u100 100) u114 114) u124 124),Z5829,(R (R (R (R Z2718 u84 84) u100 100) u114 114) u124 124),(R (R (R (R Z2718 u84 84) u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z479,Z4270,Z6812,Z479⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5077 u84 84),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2194,Z5555,Z2194,Z2194⟩,⟨(R u88 Z2914 88),Z6026,(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨Z620,Z4707,Z7226,Z620⟩,⟨(R u88 Z1640 88),(R Z5164 u84 84),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2330,(R (R Z5641 u114 114) u124 124),Z2330,Z2330⟩,⟨Z3321,Z6208,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,Z6446,(R u65 Z62 65)⟩,⟨(R u65 Z854 65),Z4879,Z7846,(R u65 Z854 65)⟩,⟨Z1903,(R Z5286 u114 114),Z1903,Z1903⟩,⟨Z2619,(R Z5759 u124 124),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z328 71),Z3883,Z6692,(R u71 Z328 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z4996 u100 100) u114 114),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2056,Z5393,Z2056,Z2056⟩,⟨(R u62 (R u54 Z2774 54) 62),(R Z5852 u124 124),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨Z515,Z4418,Z6866,Z515⟩,⟨(R u28 Z1406 28),(R Z5111 u84 84),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2228,Z5578,Z2228,Z2228⟩,⟨(R u121 Z2957 121),Z6070,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z657,(R (R Z4756 u84 84) u100 100),Z7392,Z657⟩,⟨Z1723,(R Z5184 u84 84),Z1723,Z1723⟩,⟨(R u126 Z2391 126),(R (R Z5661 u100 100) u124 124),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3384,Z6246,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3712,Z6576,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z916 u84 84) u114 114),(R Z4907 u84 84),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨Z1931,(R Z5328 u100 100),Z1931,Z1931⟩,⟨Z2658,Z5787,Z2658,Z2658⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4046,Z6726,(R u88 (R u71 Z366 71) 88)⟩,⟨(R u71 Z1174 71),Z5031,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),Z5411,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2843,(R Z5872 u124 124),Z2843,Z2843⟩⟩,⟨⟨Z555,Z4514,Z6941,Z555⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5129 u84 84) u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2249,Z5598,Z2249,Z2249⟩,⟨(R u57 Z3032 57),Z6110,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4782 u124 124),Z7483,(R u7 Z710 7)⟩,⟨Z1773,(R Z5202 u114 114),Z1773,Z1773⟩,⟨Z2432,(R Z5680 u100 100),Z2432,Z2432⟩,⟨Z3449,Z6302,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3519,Z6370,(R u1 Z7 1)⟩,⟨Z795,Z4827,Z7625,Z795⟩,⟨Z1826,Z5240,Z1826,Z1826⟩,⟨Z2481,(R (R Z5703 u100 100) u124 124),Z2481,Z2481⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3763,Z6632,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z990 28),Z4930,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1992 7),(R Z5356 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2680,(R Z5816 u124 124),Z2680,Z2680⟩⟩,⟨⟨Z453,(R (R Z4166 u84 84) u114 114),Z6786,Z453⟩,⟨(R u121 Z1271 121),(R Z5062 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2167,(R (R Z5530 u100 100) u124 124),Z2167,Z2167⟩,⟨Z2869,Z6002,Z2869,Z2869⟩⟩,⟨⟨(R Z595 u92 92),Z4654,Z7165,(R Z595 u92 92)⟩,⟨Z1583,(R (R Z5151 u84 84) u114 114),Z1583,Z1583⟩,⟨(R Z2291 u124 124),Z5622,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6170,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3608,Z6418,(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R Z4848 u100 100),Z7812,(R u1 Z814 1)⟩,⟨Z1876,Z5261,Z1876,Z1876⟩,⟨(R u121 Z2548 121),(R (R Z5741 u114 114) u124 124),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z296 u69 69),Z3858,Z6666,(R Z296 u69 69)⟩,⟨Z1064,Z4976,Z1064,Z1064⟩,⟨Z2030,Z5378,Z2030,Z2030⟩,⟨(R u54 Z2723 54),Z5834,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z483,Z4286,Z6816,Z483⟩,⟨(R u91 Z1379 91),(R Z5081 u84 84),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2210,Z5561,Z2210,Z2210⟩,⟨(R u57 Z2941 57),Z6036,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z631,(R Z4722 u124 124),Z7274,Z631⟩,⟨(R u1 Z1666 1),(R Z5169 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2339,Z5647,Z2339,Z2339⟩,⟨Z3328,Z6218,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,Z6464,(R u65 Z66 65)⟩,⟨Z875,(R Z4887 u124 124),Z875,Z875⟩,⟨Z1914,Z5294,Z1914,Z1914⟩,⟨Z2634,Z5770,Z2634,Z2634⟩⟩,⟨⟨Z334,(R Z3978 u84 84),Z6700,Z334⟩,⟨(R u7 Z1145 7),Z5005,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2070,(R Z5397 u114 114),Z2070,Z2070⟩,⟨(R u62 (R u54 Z2783 54) 62),(R (R Z5858 u114 114) u124 124),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u91 Z522 91),Z4450,Z6874,(R u91 Z522 91)⟩,⟨(R u28 Z1410 28),(R Z5116 u84 84),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2237,Z5583,Z2237,Z2237⟩,⟨(R u121 Z2961 121),Z6080,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4761 u84 84),Z7411,(R (R Z677 u30 30) u46 46)⟩,⟨Z1729,(R Z5189 u84 84),Z1729,Z1729⟩,⟨Z2401,(R (R Z5666 u100 100) u114 114),Z2401,Z2401⟩,⟨Z3390,Z6264,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z158,Z3718,Z6588,Z158⟩,⟨(R Z941 u27 27),(R Z4911 u84 84),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1954,(R Z5338 u124 124),Z1954,Z1954⟩,⟨Z2662,(R Z5794 u124 124),Z2662,Z2662⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z4058,Z6744,(R u88 (R u71 Z370 71) 88)⟩,⟨(R u88 Z1217 88),Z5038,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u121 Z2117 121),(R Z5415 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2851,Z5962,Z2851,Z2851⟩⟩,⟨⟨(R u28 Z560 28),Z4562,Z6974,(R u28 Z560 28)⟩,⟨Z1485,(R (R Z5133 u84 84) u100 100),Z1485,Z1485⟩,⟨Z2253,Z5605,Z2253,Z2253⟩,⟨(R u121 Z3058 121),Z6118,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4789,Z7543,(R u7 Z719 7)⟩,⟨Z1791,(R Z5206 u124 124),Z1791,Z1791⟩,⟨Z2439,(R (R Z5685 u100 100) u124 124),Z2439,Z2439⟩,⟨Z3456,Z6324,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,Z6378,(R u1 Z16 1)⟩,⟨Z799,(R Z4832 u114 114),Z7665,Z799⟩,⟨Z1830,(R Z5245 u124 124),Z1830,Z1830⟩,⟨Z2491,Z5713,Z2491,Z2491⟩⟩,⟨⟨Z269,Z3806,Z6640,Z269⟩,⟨Z1034,Z4941,Z1034,Z1034⟩,⟨(R u7 Z1997 7),(R Z5360 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2684,Z5820,Z2684,Z2684⟩⟩,⟨⟨Z462,(R (R Z4182 u84 84) u124 124),Z6791,Z462⟩,⟨(R u121 Z1279 121),(R Z5066 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,Z5538,Z2177,Z2177⟩,⟨Z2875,Z6010,Z2875,Z2875⟩⟩,⟨⟨Z599,(R Z4674 u114 114),Z7189,Z599⟩,⟨(R u91 Z1590 91),(R Z5156 u84 84),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2295,Z5628,Z2295,Z2295⟩,⟨(R Z3258 u128 128),Z6178,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,Z6428,(R u1 Z37 1)⟩,⟨(R u1 Z827 1),Z4861,Z7825,(R u1 Z827 1)⟩,⟨Z1893,(R Z5266 u124 124),Z1893,Z1893⟩,⟨(R u54 Z2561 54),Z5749,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u7 Z306 7),Z3862,Z6674,(R u7 Z306 7)⟩,⟨(R Z1073 u69 69),Z4983,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2043,Z5383,Z2043,Z2043⟩,⟨Z2757,(R Z5839 u114 114),Z2757,Z2757⟩⟩,⟨⟨Z487,(R Z4306 u124 124),Z6828,Z487⟩,⟨(R u91 Z1387 91),(R Z5085 u84 84),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2217,Z5565,Z2217,Z2217⟩,⟨(R u121 Z2949 121),Z6044,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4738,Z7294,(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1694 65),(R Z5174 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2346,(R Z5652 u124 124),Z2346,Z2346⟩,⟨Z3353,Z6228,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,Z6476,(R u65 Z70 65)⟩,⟨Z885,(R Z4896 u124 124),Z885,Z885⟩,⟨(R Z1921 u69 69),(R (R Z5301 u114 114) u124 124),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2646,(R (R Z5777 u114 114) u124 124),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z339 7),(R Z4002 u100 100),Z6710,(R u7 Z339 7)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R Z5010 u124 124),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R Z2077 u100 100),(R Z5403 u114 114),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z5862 u114 114) u124 124),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4470 u100 100),Z6880,(R Z541 u79 79)⟩,⟨(R u28 Z1414 28),(R Z5120 u84 84),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2241,(R Z5588 u100 100),Z2241,Z2241⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6090,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z689,(R (R Z4766 u84 84) u124 124),Z7419,Z689⟩,⟨Z1756,Z5194,Z1756,Z1756⟩,⟨Z2408,(R (R Z5670 u100 100) u124 124),Z2408,Z2408⟩,⟨Z3424,Z6278,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z163,Z3735,Z6602,Z163⟩,⟨(R u91 Z958 91),(R (R Z4915 u84 84) u114 114),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1963,Z5343,Z1963,Z1963⟩,⟨Z2666,(R Z5800 u124 124),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z398 1),Z4102,Z6752,(R u1 Z398 1)⟩,⟨(R u88 Z1228 88),(R Z5044 u114 114),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u121 Z2125 121),Z5513,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2855,Z5970,Z2855,Z2855⟩⟩,⟨⟨(R u28 Z566 28),(R Z4582 u124 124),Z7014,(R u28 Z566 28)⟩,⟨(R Z1496 u94 94),(R (R Z5137 u84 84) u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2257,Z5610,Z2257,Z2257⟩,⟨(R (R Z3092 u58 58) u64 64),Z6136,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4793 u114 114),Z7561,(R u7 Z725 7)⟩,⟨(R Z1813 u100 100),Z5224,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2450 u79 79),(R (R Z5691 u100 100) u124 124),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3471,Z6334,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3581,Z6390,(R u65 Z21 65)⟩,⟨Z803,(R Z4838 u100 100),Z7792,Z803⟩,⟨Z1834,(R Z5249 u100 100),Z1834,Z1834⟩,⟨(R Z2504 u128 128),Z5721,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z288,Z3823,Z6650,Z288⟩,⟨Z1047,Z4948,Z1047,Z1047⟩,⟨(R u71 Z2013 71),(R Z5367 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u124 124),(R Z5825 u114 114),(R (R (R Z2714 u84 84) u114 114) u124 124),(R (R (R Z2714 u84 84) u114 114) u124 124)⟩⟩,⟨⟨Z472,(R Z4246 u124 124),Z6804,Z472⟩,⟨(R u28 Z1302 28),(R (R Z5071 u84 84) u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2186,Z5547,Z2186,Z2186⟩,⟨(R u54 Z2879 54),Z6018,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨Z609,(R (R Z4686 u114 114) u124 124),Z7200,Z609⟩,⟨(R Z1603 u79 79),(R Z5160 u84 84),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5634,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3317,Z6188,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,Z6436,(R u1 Z41 1)⟩,⟨(R u65 Z847 65),Z4869,Z7837,(R u65 Z847 65)⟩,⟨Z1898,Z5273,Z1898,Z1898⟩,⟨(R u54 Z2579 54),Z5754,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z317 7),Z3875,Z6684,(R u7 Z317 7)⟩,⟨(R u88 Z1103 88),(R Z4989 u124 124),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2052,Z5387,Z2052,Z2052⟩,⟨(R Z2766 u118 118),Z5847,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨Z491,Z4393,Z6859,Z491⟩,⟨(R (R u91 Z1391 91) u92 92),(R (R Z5103 u84 84) u100 100),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2223,(R Z5574 u114 114),Z2223,Z2223⟩,⟨(R u121 Z2953 121),Z6052,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4749 u124 124),Z7326,(R (R Z651 u69 69) u79 79)⟩,⟨(R u65 Z1701 65),(R (R Z5179 u84 84) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2384 126),(R Z5656 u100 100),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3373,Z6236,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3696,Z6486,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z912 u84 84) u114 114),(R Z4901 u124 124),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z1925,(R Z5308 u124 124),Z1925,Z1925⟩,⟨Z2652,Z5783,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z362 71),Z4022,Z6718,(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R Z5019 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u100 100),(R Z5407 u114 114),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2827,(R Z5868 u124 124),Z2827,Z2827⟩⟩,⟨⟨(R u28 Z549 28),(R Z4494 u100 100),Z6920,(R u28 Z549 28)⟩,⟨(R u28 Z1420 28),(R (R Z5125 u84 84) u124 124),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨Z2245,(R (R Z5592 u100 100) u114 114),Z2245,Z2245⟩,⟨(R u57 Z3020 57),Z6100,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z702 u94 94),Z4771,Z7466,(R Z702 u94 94)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5198,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2425,(R Z5675 u100 100),Z2425,Z2425⟩,⟨Z3430,Z6292,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3741,Z6612,(R Z188 u84 84)⟩,⟨Z973,(R Z4920 u84 84),Z973,Z973⟩,⟨(R Z1975 u118 118),Z5347,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2671,(R Z5806 u114 114),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z422 65),Z4118,Z6761,(R u65 Z422 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5051,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2136,Z5520,Z2136,Z2136⟩,⟨Z2859,Z5978,Z2859,Z2859⟩⟩,⟨⟨Z577,Z4602,Z7032,Z577⟩,⟨Z1557,(R Z5141 u84 84),Z1557,Z1557⟩,⟨Z2261,Z5614,Z2261,Z2261⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6146,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z774,Z4798,Z7605,Z774⟩,⟨Z1817,Z5231,Z1817,Z1817⟩,⟨Z2454,(R (R Z5695 u100 100) u114 114),Z2454,Z2454⟩,⟨Z3489,Z6344,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,Z6356,(R u1 Z4 1)⟩,⟨Z782,Z4822,Z7616,Z782⟩,⟨Z1823,Z5237,Z1823,Z1823⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5700 u100 100) u124 124),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3759,Z6622,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z984 28),Z4927,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1986 7),(R Z5352 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2677,Z5813,Z2677,Z2677⟩⟩,⟨⟨Z436,(R Z4150 u84 84),Z6775,Z436⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5059 u84 84),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5526 u100 100) u114 114),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2865,Z5996,Z2865,Z2865⟩⟩,⟨⟨Z590,(R Z4642 u124 124),Z7137,Z590⟩,⟨(R Z1578 u27 27),(R Z5147 u84 84),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2281,(R Z5619 u114 114),Z2281,Z2281⟩,⟨Z3231,Z6158,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3593,Z6400,(R u65 Z27 65)⟩,⟨(R Z808 u79 79),(R Z4844 u100 100),Z7806,(R Z808 u79 79)⟩,⟨Z1842,(R Z5255 u100 100),Z1842,Z1842⟩,⟨(R u57 Z2518 57),(R Z5736 u124 124),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z293,Z3837,Z6660,Z293⟩,⟨Z1056,Z4971,Z1056,Z1056⟩,⟨(R u71 Z2022 71),Z5375,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2719,Z5831,Z2719,Z2719⟩⟩,⟨⟨Z480,Z4274,Z6813,Z480⟩,⟨(R Z1339 u94 94),(R Z5078 u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2198,(R Z5557 u124 124),Z2198,Z2198⟩,⟨(R u88 Z2923 88),Z6028,(R u88 Z2923 88),(R u88 Z2923 88)⟩⟩,⟨⟨Z621,Z4710,Z7265,Z621⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5165 u84 84),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2332,(R Z5642 u114 114),Z2332,Z2332⟩,⟨Z3322,Z6212,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,Z6448,(R u65 Z63 65)⟩,⟨(R u65 Z856 65),Z4882,Z7849,(R u65 Z856 65)⟩,⟨Z1905,Z5288,Z1905,Z1905⟩,⟨Z2620,Z5761,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z329 71),Z3885,Z6694,(R u71 Z329 71)⟩,⟨Z1129,(R Z4997 u100 100),Z1129,Z1129⟩,⟨Z2058,Z5394,Z2058,Z2058⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z5854 u114 114),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4422 u100 100),Z6867,(R Z517 u27 27)⟩,⟨(R u28 Z1407 28),(R (R Z5113 u84 84) u124 124),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2230,Z5580,Z2230,Z2230⟩,⟨(R u121 Z2958 121),Z6074,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z663,(R Z4757 u84 84),Z7393,Z663⟩,⟨Z1724,(R (R Z5185 u84 84) u124 124),Z1724,Z1724⟩,⟨(R u126 Z2393 126),(R Z5662 u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3385,Z6248,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3713,Z6580,(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R Z4908 u84 84),Z917,Z917⟩,⟨Z1937,Z5332,Z1937,Z1937⟩,⟨Z2659,Z5789,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z367 71),(R Z4050 u84 84),Z6727,(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),Z5032,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),Z5412,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2848,Z5954,Z2848,Z2848⟩⟩,⟨⟨(R u28 Z556 28),(R Z4530 u114 114),Z6957,(R u28 Z556 28)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5130 u84 84) u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2250,Z5599,Z2250,Z2250⟩,⟨(R u121 Z3055 121),Z6112,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4786,Z7484,(R u7 Z713 7)⟩,⟨Z1787,Z5203,Z1787,Z1787⟩,⟨Z2433,(R (R Z5681 u100 100) u114 114),Z2433,Z2433⟩,⟨Z3451,Z6304,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3521,Z6372,(R u1 Z11 1)⟩,⟨Z796,Z4828,Z7627,Z796⟩,⟨Z1827,(R Z5241 u114 114),Z1827,Z1827⟩,⟨Z2485,(R Z5704 u100 100),Z2485,Z2485⟩⟩,⟨⟨Z247,Z3776,Z6634,Z247⟩,⟨Z1023,Z4933,Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R (R Z5357 u100 100) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2681,(R Z5817 u114 114),Z2681,Z2681⟩⟩,⟨⟨Z456,(R Z4170 u84 84),Z6788,Z456⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5063 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2169,(R Z5531 u100 100),Z2169,Z2169⟩,⟨Z2872,Z6004,Z2872,Z2872⟩⟩,⟨⟨(R Z596 u92 92),Z4658,Z7167,(R Z596 u92 92)⟩,⟨(R u91 Z1584 91),(R Z5153 u84 84),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5623 u124 124),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3255,Z6172,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3609,Z6422,(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z817 1),(R Z4853 u114 114),Z7813,(R u1 Z817 1)⟩,⟨Z1879,(R Z5262 u114 114),Z1879,Z1879⟩,⟨(R u121 Z2550 121),(R Z5745 u124 124),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z297 u69 69),Z3859,Z6668,(R Z297 u69 69)⟩,⟨Z1067,Z4978,Z1067,Z1067⟩,⟨Z2035,Z5379,Z2035,Z2035⟩,⟨(R u54 Z2729 54),(R Z5835 u124 124),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z484,(R Z4290 u114 114),Z6817,Z484⟩,⟨(R u91 Z1381 91),(R (R Z5082 u84 84) u114 114),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2212,Z5562,Z2212,Z2212⟩,⟨(R u57 Z2945 57),Z6038,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z632,(R Z4730 u124 124),Z7275,Z632⟩,⟨(R u1 Z1672 1),(R (R Z5170 u84 84) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2342,(R Z5648 u124 124),Z2342,Z2342⟩,⟨Z3337,Z6220,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,Z6468,(R u65 Z67 65)⟩,⟨Z877,(R Z4890 u114 114),Z877,Z877⟩,⟨Z1918,(R Z5296 u124 124),Z1918,Z1918⟩,⟨Z2637,(R Z5772 u124 124),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z335 7),Z3986,Z6702,(R u7 Z335 7)⟩,⟨(R u7 Z1146 7),(R Z5006 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,Z5399,Z2071,Z2071⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z5859 u114 114),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z523,Z4454,Z6876,Z523⟩,⟨(R u28 Z1411 28),(R Z5117 u84 84),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨Z2238,(R Z5584 u124 124),Z2238,Z2238⟩,⟨(R u121 Z2962 121),Z6082,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z679,(R (R Z4762 u84 84) u114 114),Z7415,Z679⟩,⟨Z1734,(R (R Z5190 u84 84) u124 124),Z1734,Z1734⟩,⟨Z2402,(R Z5667 u100 100),Z2402,Z2402⟩,⟨Z3412,Z6268,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z160,Z3719,Z6592,Z160⟩,⟨(R Z942 u27 27),(R Z4912 u84 84),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1957,(R Z5340 u100 100),Z1957,Z1957⟩,⟨Z2663,Z5795,Z2663,Z2663⟩⟩,⟨⟨Z387,Z4082,Z6748,Z387⟩,⟨(R u88 Z1222 88),Z5039,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u121 Z2119 121),Z5416,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2852,Z5964,Z2852,Z2852⟩⟩,⟨⟨(R u28 Z562 28),(R Z4566 u114 114),Z6976,(R u28 Z562 28)⟩,⟨Z1487,(R (R Z5134 u84 84) u100 100),Z1487,Z1487⟩,⟨Z2254,(R Z5606 u124 124),Z2254,Z2254⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6120,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4790,Z7544,(R u7 Z720 7)⟩,⟨Z1802,Z5207,Z1802,Z1802⟩,⟨Z2441,(R Z5686 u100 100),Z2441,Z2441⟩,⟨Z3458,Z6328,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3568,Z6380,(R u1 Z17 1)⟩,⟨Z800,Z4834,Z7683,Z800⟩,⟨Z1831,Z5246,Z1831,Z1831⟩,⟨Z2498,Z5714,Z2498,Z2498⟩⟩,⟨⟨Z270,Z3818,Z6644,Z270⟩,⟨Z1038,Z4943,Z1038,Z1038⟩,⟨(R u71 Z2007 71),(R (R Z5361 u100 100) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2685,(R Z5821 u124 124),Z2685,Z2685⟩⟩,⟨⟨Z467,(R Z4186 u84 84),Z6793,Z467⟩,⟨(R u121 Z1280 121),(R (R Z5067 u84 84) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2180,(R Z5540 u124 124),Z2180,Z2180⟩,⟨Z2876,Z6012,Z2876,Z2876⟩⟩,⟨⟨Z602,(R Z4678 u114 114),Z7195,Z602⟩,⟨(R u91 Z1592 91),(R Z5157 u84 84),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2310,(R Z5630 u124 124),Z2310,Z2310⟩,⟨(R Z3259 u128 128),Z6182,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,Z6430,(R u1 Z38 1)⟩,⟨(R u65 Z840 65),(R Z4862 u114 114),Z7827,(R u65 Z840 65)⟩,⟨Z1894,Z5267,Z1894,Z1894⟩,⟨(R u54 Z2572 54),(R Z5750 u124 124),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u7 Z309 7),Z3863,Z6678,(R u7 Z309 7)⟩,⟨(R Z1074 u69 69),(R Z4985 u114 114),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2044,(R Z5384 u114 114),Z2044,Z2044⟩,⟨Z2758,(R Z5840 u114 114),Z2758,Z2758⟩⟩,⟨⟨Z488,Z4310,Z6856,Z488⟩,⟨(R (R u91 Z1388 91) u92 92),(R (R Z5086 u84 84) u124 124),(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨Z2219,Z5568,Z2219,Z2219⟩,⟨(R u121 Z2950 121),Z6046,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4744,Z7302,(R (R Z647 u69 69) u79 79)⟩,⟨(R u65 Z1695 65),(R Z5175 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2377 126),(R Z5653 u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3355,Z6230,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,Z6478,(R u65 Z71 65)⟩,⟨Z887,Z4898,Z887,Z887⟩,⟨(R Z1922 u69 69),(R Z5302 u114 114),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2647,(R Z5778 u114 114),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z341 7),Z4010,Z6714,(R u7 Z341 7)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5015 u114 114),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R Z2078 u100 100),(R Z5404 u114 114),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z5864 u124 124),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z546,(R Z4474 u100 100),Z6881,Z546⟩,⟨(R u28 (R Z1415 u27 27) 28),(R (R Z5121 u84 84) u114 114),(R u28 (R Z1415 u27 27) 28),(R u28 (R Z1415 u27 27) 28)⟩,⟨Z2242,(R Z5589 u100 100),Z2242,Z2242⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6092,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z691,(R Z4767 u84 84),Z7422,Z691⟩,⟨(R (R Z1759 u100 100) u114 114),Z5195,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2413,(R Z5672 u100 100),Z2413,Z2413⟩,⟨Z3425,Z6280,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z164,Z3737,Z6604,Z164⟩,⟨(R u91 Z961 91),(R Z4917 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1971 u118 118),Z5344,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2668,(R Z5803 u114 114),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z415 65),Z4105,Z6756,(R u65 Z415 65)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R (R Z5045 u114 114) u124 124),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u121 Z2126 121),(R Z5515 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2856,Z5972,Z2856,Z2856⟩⟩,⟨⟨Z573,Z4586,Z7017,Z573⟩,⟨(R Z1497 u94 94),(R Z5138 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2258,(R Z5611 u114 114),Z2258,Z2258⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6138,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z758,Z4795,Z7562,Z758⟩,⟨(R Z1814 u100 100),Z5225,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2451 u79 79),(R Z5692 u100 100),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3472,Z6338,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3583,Z6392,(R u65 Z22 65)⟩,⟨Z804,(R Z4839 u100 100),Z7798,Z804⟩,⟨Z1835,(R Z5250 u100 100),Z1835,Z1835⟩,⟨(R Z2505 u128 128),(R Z5723 u124 124),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z289,Z3824,Z6652,Z289⟩,⟨Z1049,Z4949,Z1049,Z1049⟩,⟨(R u71 Z2016 71),Z5369,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R Z5826 u114 114) u124 124),(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩⟩,⟨⟨Z476,Z4258,Z6806,Z476⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5072 u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2187,(R Z5549 u124 124),Z2187,Z2187⟩,⟨Z2884,Z6020,Z2884,Z2884⟩⟩,⟨⟨Z612,(R (R Z4687 u114 114) u124 124),Z7215,Z612⟩,⟨Z1606,(R Z5161 u84 84),Z1606,Z1606⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5636 u124 124),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3318,Z6200,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z6438,(R u1 Z42 1)⟩,⟨(R u65 Z849 65),Z4872,Z7838,(R u65 Z849 65)⟩,⟨Z1899,(R Z5275 u124 124),Z1899,Z1899⟩,⟨(R Z2584 u58 58),(R Z5755 u114 114),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z319 71),Z3880,Z6686,(R u71 Z319 71)⟩,⟨(R u88 Z1105 88),(R Z4991 u100 100),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2053,(R Z5388 u124 124),Z2053,Z2053⟩,⟨(R Z2767 u118 118),(R Z5848 u124 124),(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨Z492,Z4405,Z6861,Z492⟩,⟨(R (R u91 Z1392 91) u92 92),(R Z5106 u84 84),(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨Z2224,(R (R Z5575 u114 114) u124 124),Z2224,Z2224⟩,⟨(R u121 Z2954 121),Z6054,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z652,(R Z4751 u84 84),Z7327,Z652⟩,⟨(R u65 Z1703 65),(R (R Z5180 u84 84) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2386 126),(R (R Z5657 u100 100) u114 114),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3375,Z6238,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3707,Z6488,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z913 u84 84) u114 114),(R Z4903 u124 124),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u54 Z1927 54),Z5309,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2655,(R Z5784 u124 124),Z2655,Z2655⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z4030,Z6723,(R u88 (R u71 Z363 71) 88)⟩,⟨(R u71 Z1169 71),Z5022,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2082 u100 100),Z5408,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2830,(R Z5869 u124 124),Z2830,Z2830⟩⟩,⟨⟨Z551,(R Z4498 u100 100),Z6933,Z551⟩,⟨Z1447,(R Z5126 u84 84),Z1447,Z1447⟩,⟨Z2246,(R Z5594 u100 100),Z2246,Z2246⟩,⟨(R u57 Z3021 57),Z6102,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4774,Z7471,(R Z703 u94 94)⟩,⟨(R Z1763 u114 114),Z5199,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2428,(R Z5676 u100 100),Z2428,Z2428⟩,⟨Z3441,Z6294,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3750,Z6614,(R Z189 u100 100)⟩,⟨Z974,Z4921,Z974,Z974⟩,⟨(R Z1976 u118 118),Z5348,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2673,(R Z5809 u124 124),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z424 65),(R Z4126 u84 84),Z6762,(R u65 Z424 65)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R Z5052 u124 124),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2138,(R Z5521 u100 100),Z2138,Z2138⟩,⟨Z2860,Z5980,Z2860,Z2860⟩⟩,⟨⟨Z579,(R Z4614 u124 124),Z7038,Z579⟩,⟨Z1568,(R (R Z5142 u84 84) u114 114),Z1568,Z1568⟩,⟨Z2262,(R Z5615 u124 124),Z2262,Z2262⟩,⟨(R u126 Z3198 126),Z6148,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z777,(R Z4814 u100 100),Z7607,Z777⟩,⟨Z1819,(R Z5233 u124 124),Z1819,Z1819⟩,⟨Z2459,(R (R (R Z5696 u100 100) u114 114) u124 124),Z2459,Z2459⟩,⟨Z3493,Z6348,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,Z6366,(R u1 Z5 1)⟩,⟨Z783,Z4823,Z7619,Z783⟩,⟨Z1824,Z5238,Z1824,Z1824⟩,⟨(R Z2479 u64 64),(R Z5701 u100 100),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3760,Z6626,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z985 28),Z4928,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1987 7),(R Z5353 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2678,(R Z5814 u124 124),Z2678,Z2678⟩⟩,⟨⟨Z440,(R Z4154 u84 84),Z6780,Z440⟩,⟨(R u121 Z1268 121),(R Z5060 u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2164,(R Z5527 u100 100),Z2164,Z2164⟩,⟨Z2866,Z5998,Z2866,Z2866⟩⟩,⟨⟨(R Z593 u92 92),Z4646,Z7155,(R Z593 u92 92)⟩,⟨(R Z1579 u27 27),(R Z5148 u84 84),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R Z2289 u100 100) u124 124),Z5620,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6162,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,Z6404,(R u65 Z31 65)⟩,⟨(R Z809 u79 79),(R Z4845 u100 100),Z7808,(R Z809 u79 79)⟩,⟨Z1871,(R (R Z5256 u100 100) u124 124),Z1871,Z1871⟩,⟨(R u121 Z2544 121),(R Z5739 u114 114),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z294 u69 69),Z3840,Z6662,(R Z294 u69 69)⟩,⟨Z1058,Z4972,Z1058,Z1058⟩,⟨(R u71 Z2023 71),(R Z5376 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u54 Z2720 54),Z5832,(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨Z481,Z4278,Z6814,Z481⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5079 u84 84),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2204,Z5558,Z2204,Z2204⟩,⟨(R (R Z2925 u118 118) u128 128),Z6030,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z623,(R Z4714 u124 124),Z7267,Z623⟩,⟨Z1659,(R (R Z5166 u84 84) u114 114),Z1659,Z1659⟩,⟨Z2334,(R Z5645 u124 124),Z2334,Z2334⟩,⟨Z3324,Z6214,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,Z6460,(R u65 Z64 65)⟩,⟨Z859,(R Z4883 u114 114),Z7850,Z859⟩,⟨Z1908,(R Z5290 u124 124),Z1908,Z1908⟩,⟨Z2623,Z5764,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z332 71),Z3886,Z6696,(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R Z4998 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2059,(R Z5395 u124 124),Z2059,Z2059⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z5855 u114 114) u124 124),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R Z518 u27 27),Z4434,Z6869,(R Z518 u27 27)⟩,⟨(R u28 Z1408 28),(R Z5114 u84 84),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2233,Z5581,Z2233,Z2233⟩,⟨(R u121 Z2959 121),Z6076,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4758 u84 84),Z7395,(R (R Z675 u30 30) u46 46)⟩,⟨Z1726,(R Z5187 u84 84),Z1726,Z1726⟩,⟨(R u126 Z2394 126),(R Z5663 u100 100),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3386,Z6260,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3715,Z6584,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z938 u27 27),(R (R Z4909 u84 84) u100 100),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1951,(R Z5334 u114 114),Z1951,Z1951⟩,⟨Z2660,(R Z5790 u114 114),Z2660,Z2660⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),Z4053,Z6729,(R u88 (R u71 Z368 71) 88)⟩,⟨(R u88 Z1210 88),(R Z5034 u124 124),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u121 Z2112 121),(R Z5413 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2849,Z5956,Z2849,Z2849⟩⟩,⟨⟨Z557,(R Z4546 u124 124),Z6963,Z557⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5131 u84 84) u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2251,(R Z5602 u114 114),Z2251,Z2251⟩,⟨(R u121 Z3056 121),Z6114,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4787 u100 100),Z7496,(R u7 Z714 7)⟩,⟨Z1788,Z5204,Z1788,Z1788⟩,⟨Z2435,(R Z5682 u100 100),Z2435,Z2435⟩,⟨Z3452,Z6316,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3524,Z6374,(R u1 Z14 1)⟩,⟨Z797,Z4829,Z7628,Z797⟩,⟨Z1828,Z5243,Z1828,Z1828⟩,⟨Z2487,(R (R Z5705 u100 100) u124 124),Z2487,Z2487⟩⟩,⟨⟨Z267,Z3780,Z6636,Z267⟩,⟨Z1027,(R Z4935 u124 124),Z1027,Z1027⟩,⟨(R u7 Z1995 7),(R Z5358 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2682,Z5818,Z2682,Z2682⟩⟩,⟨⟨Z459,(R Z4173 u84 84),Z6789,Z459⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5064 u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2171,Z5534,Z2171,Z2171⟩,⟨Z2873,Z6006,Z2873,Z2873⟩⟩,⟨⟨(R Z597 u92 92),(R Z4666 u124 124),Z7168,(R Z597 u92 92)⟩,⟨(R u91 Z1586 91),(R Z5154 u84 84),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2293 u100 100) u124 124),Z5624,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3256,Z6174,Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z35,Z3610,Z6424,Z35⟩,⟨(R u1 Z823 1),(R Z4857 u124 124),Z7817,(R u1 Z823 1)⟩,⟨Z1885,Z5264,Z1885,Z1885⟩,⟨(R u121 Z2551 121),Z5747,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3860,Z6670,(R u7 Z304 7)⟩,⟨(R Z1070 u69 69),(R Z4979 u100 100),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2041,(R Z5380 u124 124),Z2041,Z2041⟩,⟨Z2735,Z5836,Z2735,Z2735⟩⟩,⟨⟨Z485,Z4294,Z6825,Z485⟩,⟨(R u91 Z1384 91),(R Z5083 u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2214,Z5563,Z2214,Z2214⟩,⟨(R u57 Z2947 57),Z6040,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z635,(R Z4733 u84 84),Z7287,Z635⟩,⟨(R u65 Z1689 65),(R Z5171 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2344,Z5649,Z2344,Z2344⟩,⟨Z3351,Z6224,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,Z6472,(R u65 Z68 65)⟩,⟨Z879,(R Z4891 u114 114),Z879,Z879⟩,⟨(R Z1919 u69 69),(R Z5299 u114 114),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2643,(R Z5775 u114 114),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z336 7),Z3994,Z6704,(R u7 Z336 7)⟩,⟨(R u7 Z1148 7),Z5007,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2072,Z5400,Z2072,Z2072⟩,⟨(R u62 (R u54 Z2787 54) 62),(R (R Z5860 u114 114) u124 124),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4462 u124 124),Z6878,(R u91 Z529 91)⟩,⟨(R u28 Z1412 28),(R Z5118 u84 84),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2239,Z5585,Z2239,Z2239⟩,⟨(R u121 Z2963 121),Z6084,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z680,(R Z4764 u84 84),Z7417,Z680⟩,⟨Z1735,(R Z5191 u84 84),Z1735,Z1735⟩,⟨Z2404,(R Z5668 u100 100),Z2404,Z2404⟩,⟨Z3417,Z6272,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z161,Z3722,Z6596,Z161⟩,⟨(R Z943 u27 27),(R Z4913 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1959,Z5341,Z1959,Z1959⟩,⟨Z2664,(R Z5796 u114 114),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z389 1),Z4086,Z6749,(R u1 Z389 1)⟩,⟨(R u88 Z1223 88),(R Z5040 u124 124),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u121 Z2121 121),(R Z5417 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2853,Z5966,Z2853,Z2853⟩⟩,⟨⟨(R u28 Z563 28),Z4570,Z6977,(R u28 Z563 28)⟩,⟨Z1490,(R (R Z5135 u84 84) u100 100),Z1490,Z1490⟩,⟨Z2255,Z5607,Z2255,Z2255⟩,⟨(R u121 (R u91 Z3060 91) 121),Z6124,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4791,Z7550,(R u7 Z722 7)⟩,⟨Z1805,Z5222,Z1805,Z1805⟩,⟨Z2444,(R (R Z5687 u100 100) u114 114),Z2444,Z2444⟩,⟨Z3469,Z6330,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3569,Z6382,(R u1 Z18 1)⟩,⟨Z801,(R Z4836 u124 124),Z7687,Z801⟩,⟨Z1832,(R Z5247 u100 100),Z1832,Z1832⟩,⟨(R Z2501 u128 128),(R Z5715 u124 124),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z286,Z3820,Z6646,Z286⟩,⟨Z1044,Z4944,Z1044,Z1044⟩,⟨(R u71 Z2010 71),Z5363,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2686,Z5822,Z2686,Z2686⟩⟩,⟨⟨Z469,Z4190,Z6801,Z469⟩,⟨Z1288,(R Z5069 u84 84),Z1288,Z1288⟩,⟨Z2183,Z5541,Z2183,Z2183⟩,⟨Z2877,Z6014,Z2877,Z2877⟩⟩,⟨⟨Z603,(R Z4682 u114 114),Z7198,Z603⟩,⟨Z1594,(R Z5158 u84 84),Z1594,Z1594⟩,⟨(R (R Z2316 u46 46) u61 61),Z5631,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R Z3260 u128 128),Z6184,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,Z6432,(R u1 Z39 1)⟩,⟨(R u65 Z843 65),Z4864,Z7828,(R u65 Z843 65)⟩,⟨Z1895,Z5268,Z1895,Z1895⟩,⟨(R u54 Z2573 54),(R Z5752 u124 124),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u7 Z314 7),Z3866,Z6680,(R u7 Z314 7)⟩,⟨(R Z1075 u69 69),Z4987,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2047,Z5385,Z2047,Z2047⟩,⟨Z2761,(R (R Z5841 u114 114) u124 124),Z2761,Z2761⟩⟩,⟨⟨Z489,Z4382,Z6857,Z489⟩,⟨(R (R u91 Z1389 91) u92 92),(R Z5087 u84 84),(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨Z2220,Z5571,Z2220,Z2220⟩,⟨(R u121 Z2951 121),Z6048,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4745 u114 114),Z7320,(R (R Z649 u69 69) u79 79)⟩,⟨(R u65 Z1698 65),(R (R Z5176 u84 84) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2380 126),(R Z5654 u100 100),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3359,Z6232,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3690,Z6480,Z88⟩,⟨Z895,(R Z4899 u124 124),Z895,Z895⟩,⟨(R Z1923 u69 69),(R Z5305 u124 124),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2649,Z5780,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z343 7),Z4014,Z6715,(R u7 Z343 7)⟩,⟨(R u88 (R u71 Z1163 71) 88),Z5017,(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R Z2079 u100 100),(R Z5405 u114 114),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2825,Z5865,Z2825,Z2825⟩⟩,⟨⟨Z547,(R Z4478 u100 100),Z6883,Z547⟩,⟨(R u28 (R Z1417 u27 27) 28),(R Z5122 u84 84),(R u28 (R Z1417 u27 27) 28),(R u28 (R Z1417 u27 27) 28)⟩,⟨Z2243,(R Z5590 u100 100),Z2243,Z2243⟩,⟨Z3018,Z6094,Z3018,Z3018⟩⟩,⟨⟨(R Z699 u94 94),Z4768,Z7461,(R Z699 u94 94)⟩,⟨(R Z1760 u100 100),(R Z5196 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2417,(R Z5673 u100 100),Z2417,Z2417⟩,⟨Z3427,Z6284,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z165,Z3738,Z6606,Z165⟩,⟨(R Z966 u84 84),(R Z4918 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1973 u118 118),Z5345,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2669,(R Z5804 u114 114),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z418 65),Z4106,Z6757,(R u65 Z418 65)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R Z5046 u114 114),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R u121 Z2128 121),Z5517,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2857,Z5974,Z2857,Z2857⟩⟩,⟨⟨Z574,Z4590,Z7020,Z574⟩,⟨(R Z1498 u94 94),(R Z5139 u84 84),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2259,Z5612,Z2259,Z2259⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6142,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z770,Z4796,Z7564,Z770⟩,⟨(R Z1815 u100 100),Z5227,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2452 u79 79),(R (R Z5693 u100 100) u114 114),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3475,Z6340,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,Z6394,(R u65 Z23 65)⟩,⟨(R Z805 u79 79),(R Z4840 u100 100),Z7799,(R Z805 u79 79)⟩,⟨Z1836,(R Z5251 u100 100),Z1836,Z1836⟩,⟨(R Z2506 u128 128),(R Z5730 u124 124),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z290,Z3830,Z6654,Z290⟩,⟨Z1051,(R Z4950 u124 124),Z1051,Z1051⟩,⟨(R u71 Z2018 71),Z5370,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z2716 u84 84) u100 100) u114 114) u124 124),(R Z5827 u114 114),(R (R (R (R Z2716 u84 84) u100 100) u114 114) u124 124),(R (R (R (R Z2716 u84 84) u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z477,Z4262,Z6810,Z477⟩,⟨Z1322,(R Z5075 u84 84),Z1322,Z1322⟩,⟨Z2188,Z5551,Z2188,Z2188⟩,⟨Z2910,Z6022,Z2910,Z2910⟩⟩,⟨⟨Z615,(R Z4702 u124 124),Z7221,Z615⟩,⟨(R u28 Z1612 28),(R Z5162 u84 84),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2321 u61 61),(R Z5639 u114 114),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3319,Z6202,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,Z6440,(R u1 Z43 1)⟩,⟨(R u65 Z851 65),(R Z4874 u124 124),Z7843,(R u65 Z851 65)⟩,⟨Z1900,Z5281,Z1900,Z1900⟩,⟨Z2613,Z5757,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z321 71),Z3881,Z6688,(R u71 Z321 71)⟩,⟨Z1108,(R Z4994 u100 100),Z1108,Z1108⟩,⟨Z2054,Z5389,Z2054,Z2054⟩,⟨(R Z2769 u118 118),Z5849,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨Z493,Z4406,Z6864,Z493⟩,⟨(R u91 Z1393 91),(R Z5107 u84 84),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2225,(R Z5576 u114 114),Z2225,Z2225⟩,⟨(R u121 Z2955 121),Z6056,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z653,(R Z4752 u84 84),Z7331,Z653⟩,⟨(R u65 Z1704 65),(R (R (R Z5181 u84 84) u114 114) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2388 126),(R Z5659 u100 100),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3380,Z6240,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3708,Z6492,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z914 u84 84) u114 114),(R Z4904 u84 84),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1928,(R Z5310 u124 124),Z1928,Z1928⟩,⟨Z2656,Z5785,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z364 71),Z4035,Z6724,(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R Z5027 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z5409,Z2083,Z2083⟩,⟨Z2836,Z5870,Z2836,Z2836⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4506 u100 100) u124 124),Z6934,(R u28 Z552 28)⟩,⟨Z1461,(R (R Z5127 u84 84) u100 100),Z1461,Z1461⟩,⟨Z2247,(R Z5595 u100 100),Z2247,Z2247⟩,⟨(R u57 Z3029 57),Z6104,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4778 u114 114),Z7472,(R Z704 u94 94)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5200,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2429,(R (R Z5678 u100 100) u124 124),Z2429,Z2429⟩,⟨Z3443,Z6296,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3754,Z6616,(R (R Z190 u84 84) u100 100)⟩,⟨(R u28 Z978 28),Z4923,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1977,Z5349,Z1977,Z1977⟩,⟨Z2674,Z5810,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z428 65),(R Z4138 u84 84),Z6764,(R u65 Z428 65)⟩,⟨Z1235,Z5053,Z1235,Z1235⟩,⟨Z2151,(R Z5522 u100 100),Z2151,Z2151⟩,⟨Z2862,Z5982,Z2862,Z2862⟩⟩,⟨⟨Z581,Z4618,Z7049,Z581⟩,⟨Z1569,(R Z5144 u84 84),Z1569,Z1569⟩,⟨Z2269,Z5616,Z2269,Z2269⟩,⟨(R u126 Z3205 126),Z6150,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z779,Z4815,Z7608,Z779⟩,⟨Z1820,Z5234,Z1820,Z1820⟩,⟨Z2463,(R (R Z5697 u100 100) u114 114),Z2463,Z2463⟩,⟨Z3498,Z6350,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,Z6368,(R u1 Z6 1)⟩,⟨Z784,(R Z4826 u100 100),Z7623,Z784⟩,⟨Z1825,Z5239,Z1825,Z1825⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5702 u100 100),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3762,Z6628,(R u7 (R u1 Z206 1) 7)⟩,⟨Z986,Z4929,Z986,Z986⟩,⟨(R u7 Z1990 7),(R Z5354 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2679,Z5815,Z2679,Z2679⟩⟩,⟨⟨Z452,(R Z4162 u84 84),Z6785,Z452⟩,⟨(R u121 Z1270 121),(R (R Z5061 u84 84) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2166,(R Z5528 u100 100),Z2166,Z2166⟩,⟨Z2868,Z6000,Z2868,Z2868⟩⟩,⟨⟨Z594,(R Z4650 u114 114),Z7163,Z594⟩,⟨(R u91 Z1580 91),(R Z5150 u84 84),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2290 u100 100),Z5621,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6168,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,Z6416,(R u65 Z32 65)⟩,⟨Z811,(R (R Z4847 u100 100) u124 124),Z7810,Z811⟩,⟨Z1873,Z5260,Z1873,Z1873⟩,⟨(R u121 Z2547 121),(R Z5740 u114 114),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z295 u69 69),Z3854,Z6664,(R Z295 u69 69)⟩,⟨Z1060,Z4975,Z1060,Z1060⟩,⟨Z2024,Z5377,Z2024,Z2024⟩,⟨(R u54 Z2722 54),(R Z5833 u124 124),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z482,Z4282,Z6815,Z482⟩,⟨(R u91 Z1378 91),(R Z5080 u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2207,Z5559,Z2207,Z2207⟩,⟨(R u57 Z2940 57),Z6032,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z625,Z4718,Z7273,Z625⟩,⟨(R u1 Z1663 1),(R Z5168 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2336,Z5646,Z2336,Z2336⟩,⟨Z3326,Z6216,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3656,Z6462,(R u65 Z65 65)⟩,⟨Z864,Z4885,Z7851,Z864⟩,⟨Z1911,(R Z5292 u114 114),Z1911,Z1911⟩,⟨Z2632,(R Z5768 u114 114),Z2632,Z2632⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z3974,Z6698,(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u7 Z1143 7),(R (R Z5000 u100 100) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2064,Z5396,Z2064,Z2064⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z5857 u114 114),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R Z519 u27 27),Z4438,Z6870,(R Z519 u27 27)⟩,⟨(R u28 Z1409 28),(R (R Z5115 u84 84) u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2236,(R Z5582 u124 124),Z2236,Z2236⟩,⟨(R u121 Z2960 121),Z6078,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4759 u84 84),Z7409,(R (R Z676 u30 30) u46 46)⟩,⟨Z1727,(R (R Z5188 u84 84) u124 124),Z1727,Z1727⟩,⟨Z2396,(R Z5665 u100 100),Z2396,Z2396⟩,⟨Z3388,Z6262,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z141,Z3716,Z6586,Z141⟩,⟨Z940,(R Z4910 u84 84),Z940,Z940⟩,⟨Z1952,Z5336,Z1952,Z1952⟩,⟨Z2661,Z5792,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z369 71),Z4055,Z6735,(R u71 Z369 71)⟩,⟨(R u88 Z1212 88),(R Z5036 u114 114),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u121 Z2115 121),Z5414,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2850,Z5958,Z2850,Z2850⟩⟩,⟨⟨(R u28 Z558 28),Z4554,Z6966,(R u28 Z558 28)⟩,⟨Z1484,(R (R (R Z5132 u84 84) u100 100) u114 114),Z1484,Z1484⟩,⟨Z2252,Z5604,Z2252,Z2252⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6116,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4788,Z7499,(R u7 Z716 7)⟩,⟨Z1790,Z5205,Z1790,Z1790⟩,⟨Z2438,(R Z5683 u100 100),Z2438,Z2438⟩,⟨Z3454,Z6318,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3563,Z6376,(R u1 Z15 1)⟩,⟨Z798,Z4831,Z7632,Z798⟩,⟨Z1829,Z5244,Z1829,Z1829⟩,⟨Z2489,(R Z5706 u100 100),Z2489,Z2489⟩⟩,⟨⟨Z268,Z3789,Z6638,Z268⟩,⟨Z1032,Z4939,Z1032,Z1032⟩,⟨(R u7 Z1996 7),(R Z5359 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2683,Z5819,Z2683,Z2683⟩⟩,⟨⟨Z461,(R Z4174 u84 84),Z6790,Z461⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5065 u84 84),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2175,Z5537,Z2175,Z2175⟩,⟨Z2874,Z6008,Z2874,Z2874⟩⟩,⟨⟨(R Z598 u92 92),Z4670,Z7175,(R Z598 u92 92)⟩,⟨Z1588,(R (R Z5155 u84 84) u124 124),Z1588,Z1588⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z5626 u114 114),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3257,Z6176,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,Z6426,(R u1 Z36 1)⟩,⟨(R u1 Z825 1),Z4859,Z7823,(R u1 Z825 1)⟩,⟨Z1888,Z5265,Z1888,Z1888⟩,⟨(R Z2556 u114 114),(R Z5748 u124 124),(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u7 Z305 7),Z3861,Z6672,(R u7 Z305 7)⟩,⟨(R Z1072 u69 69),Z4982,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2042,Z5382,Z2042,Z2042⟩,⟨(R Z2745 u61 61),(R Z5837 u124 124),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z486,Z4298,Z6827,Z486⟩,⟨(R u91 Z1386 91),(R Z5084 u84 84),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2216,(R Z5564 u124 124),Z2216,Z2216⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6042,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z644,Z4734,Z7288,Z644⟩,⟨(R u65 Z1692 65),(R (R Z5172 u84 84) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2345,(R Z5650 u124 124),Z2345,Z2345⟩,⟨Z3352,Z6226,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3668,Z6474,(R u65 Z69 65)⟩,⟨Z882,(R (R Z4892 u114 114) u124 124),Z882,Z882⟩,⟨(R Z1920 u69 69),(R Z5300 u114 114),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2645,(R Z5776 u114 114),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z338 7),Z3998,Z6708,(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),Z5008,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2076,(R Z5401 u124 124),Z2076,Z2076⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z5861 u114 114),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u91 Z535 91),Z4466,Z6879,(R u91 Z535 91)⟩,⟨(R u28 Z1413 28),(R Z5119 u84 84),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2240,(R Z5587 u100 100),Z2240,Z2240⟩,⟨(R u121 Z2964 121),Z6086,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z683,(R Z4765 u84 84),Z7418,Z683⟩,⟨Z1743,(R (R Z5192 u84 84) u124 124),Z1743,Z1743⟩,⟨Z2407,(R Z5669 u100 100),Z2407,Z2407⟩,⟨Z3422,Z6276,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z162,Z3733,Z6600,Z162⟩,⟨(R u91 Z954 91),(R Z4914 u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1961,Z5342,Z1961,Z1961⟩,⟨Z2665,Z5798,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z392 1),(R Z4098 u114 114),Z6751,(R u1 Z392 1)⟩,⟨(R u88 Z1224 88),(R Z5043 u114 114),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u121 Z2123 121),(R Z5509 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2854,Z5968,Z2854,Z2854⟩⟩,⟨⟨(R u28 Z565 28),Z4574,Z7012,(R u28 Z565 28)⟩,⟨(R Z1495 u94 94),(R (R (R Z5136 u84 84) u100 100) u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2256,Z5608,Z2256,Z2256⟩,⟨(R u28 Z3091 28),Z6134,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u7 Z723 7),Z4792,Z7559,(R u7 Z723 7)⟩,⟨Z1808,(R Z5223 u100 100),Z1808,Z1808⟩,⟨(R Z2449 u79 79),(R Z5689 u100 100),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3470,Z6332,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,Z6386,(R u65 Z19 65)⟩,⟨Z802,Z4837,Z7774,Z802⟩,⟨Z1833,(R Z5248 u100 100),Z1833,Z1833⟩,⟨(R Z2503 u128 128),(R Z5719 u114 114),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z287,Z3821,Z6648,Z287⟩,⟨Z1046,(R Z4946 u114 114),Z1046,Z1046⟩,⟨(R u71 Z2012 71),Z5364,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),(R Z5824 u114 114),(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩⟩,⟨⟨Z470,(R Z4230 u114 114),Z6802,Z470⟩,⟨(R u28 Z1291 28),(R Z5070 u84 84),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2185,Z5542,Z2185,Z2185⟩,⟨Z2878,Z6016,Z2878,Z2878⟩⟩,⟨⟨Z606,(R (R Z4685 u114 114) u124 124),Z7199,Z606⟩,⟨(R u91 Z1597 91),(R (R Z5159 u84 84) u114 114),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5632 u114 114),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R Z3261 u128 128),Z6186,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,Z6434,(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R Z4866 u124 124),Z7830,(R u65 Z845 65)⟩,⟨Z1897,Z5270,Z1897,Z1897⟩,⟨Z2576,Z5753,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z315 7),Z3868,Z6682,(R u7 Z315 7)⟩,⟨Z1076,Z4988,Z1076,Z1076⟩,⟨Z2048,Z5386,Z2048,Z2048⟩,⟨Z2764,(R Z5842 u114 114),Z2764,Z2764⟩⟩,⟨⟨Z490,Z4386,Z6858,Z490⟩,⟨(R (R u91 Z1390 91) u92 92),(R Z5102 u84 84),(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨Z2222,(R Z5573 u114 114),Z2222,Z2222⟩,⟨(R u121 Z2952 121),Z6050,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z650 u69 69),Z4747,Z7324,(R Z650 u69 69)⟩,⟨(R u65 Z1700 65),(R (R Z5178 u84 84) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2382 126),(R Z5655 u100 100),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3372,Z6234,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3691,Z6484,(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,Z4900,Z907,Z907⟩,⟨Z1924,Z5307,Z1924,Z1924⟩,⟨Z2651,(R Z5781 u124 124),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z361 71),Z4018,Z6716,(R u71 Z361 71)⟩,⟨(R u88 (R u71 Z1165 71) 88),Z5018,(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2080,(R (R Z5406 u114 114) u124 124),Z2080,Z2080⟩,⟨Z2826,(R Z5866 u124 124),Z2826,Z2826⟩⟩,⟨⟨Z548,(R (R Z4490 u100 100) u114 114),Z6915,Z548⟩,⟨(R u28 (R Z1419 u27 27) 28),(R Z5123 u84 84),(R u28 (R Z1419 u27 27) 28),(R u28 (R Z1419 u27 27) 28)⟩,⟨Z2244,(R Z5591 u100 100),Z2244,Z2244⟩,⟨(R u57 Z3019 57),Z6098,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z701 u94 94),Z4770,Z7463,(R Z701 u94 94)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5197,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2423,(R (R Z5674 u100 100) u114 114),Z2423,Z2423⟩,⟨Z3428,Z6288,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z166,Z3739,Z6610,Z166⟩,⟨(R u28 Z972 28),(R (R Z4919 u84 84) u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1974 u118 118),(R Z5346 u114 114),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2670,(R (R Z5805 u114 114) u124 124),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z421 65),(R Z4114 u124 124),Z6760,(R u65 Z421 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5047,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2131,(R Z5519 u124 124),Z2131,Z2131⟩,⟨Z2858,Z5976,Z2858,Z2858⟩⟩,⟨⟨Z576,Z4594,Z7031,Z576⟩,⟨Z1553,(R Z5140 u84 84),Z1553,Z1553⟩,⟨Z2260,Z5613,Z2260,Z2260⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6144,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z771,(R Z4797 u124 124),Z7566,Z771⟩,⟨(R Z1816 u100 100),Z5228,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2453 u79 79),(R (R Z5694 u100 100) u114 114),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3488,Z6342,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,Z6396,(R u65 Z25 65)⟩,⟨(R Z806 u79 79),(R Z4842 u100 100),Z7801,(R Z806 u79 79)⟩,⟨Z1837,(R (R Z5252 u100 100) u114 114),Z1837,Z1837⟩,⟨Z2507,(R Z5732 u114 114),Z2507,Z2507⟩⟩,⟨⟨Z291,Z3833,Z6656,Z291⟩,⟨Z1053,(R Z4967 u100 100),Z1053,Z1053⟩,⟨(R u71 Z2019 71),(R Z5371 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u124 124),Z5828,(R (R (R Z2717 u84 84) u100 100) u124 124),(R (R (R Z2717 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z478,(R Z4266 u100 100),Z6811,Z478⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5076 u84 84) u100 100),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2189,Z5552,Z2189,Z2189⟩,⟨(R u88 Z2911 88),Z6024,(R u88 Z2911 88),(R u88 Z2911 88)⟩⟩,⟨⟨Z618,Z4706,Z7222,Z618⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R Z5163 u84 84) u124 124),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨Z2323,(R Z5640 u114 114),Z2323,Z2323⟩,⟨Z3320,Z6206,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,Z6442,(R u1 Z45 1)⟩,⟨(R u65 Z853 65),Z4876,Z7844,(R u65 Z853 65)⟩,⟨Z1902,(R Z5283 u124 124),Z1902,Z1902⟩,⟨Z2616,Z5758,Z2616,Z2616⟩⟩,⟨⟨(R u71 Z322 71),Z3882,Z6690,(R u71 Z322 71)⟩,⟨(R u88 Z1114 88),(R Z4995 u100 100),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨Z2055,(R Z5391 u114 114),Z2055,Z2055⟩,⟨(R Z2770 u118 118),(R Z5850 u124 124),(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4414 u124 124),Z6865,(R Z514 u27 27)⟩,⟨(R u28 Z1405 28),(R (R Z5109 u84 84) u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2226,Z5577,Z2226,Z2226⟩,⟨(R u121 Z2956 121),Z6068,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z654,(R Z4755 u84 84),Z7380,Z654⟩,⟨Z1712,(R (R Z5182 u84 84) u114 114),Z1712,Z1712⟩,⟨(R u126 Z2390 126),(R Z5660 u100 100),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3382,Z6244,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3710,Z6572,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z915 u114 114),(R Z4905 u84 84),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u54 Z1930 54),(R Z5312 u124 124),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2657,(R Z5786 u124 124),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z365 71),(R Z4042 u124 124),Z6725,(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),(R Z5030 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),(R Z5410 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2840,(R Z5871 u124 124),Z2840,Z2840⟩⟩,⟨⟨(R u28 Z554 28),(R Z4510 u100 100),Z6939,(R u28 Z554 28)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5128 u84 84) u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2248,(R (R Z5596 u100 100) u124 124),Z2248,Z2248⟩,⟨(R u57 Z3030 57),Z6108,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4780,Z7477,(R u7 Z707 7)⟩,⟨Z1765,Z5201,Z1765,Z1765⟩,⟨Z2430,(R Z5679 u100 100),Z2430,Z2430⟩,⟨Z3445,Z6300,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3756,Z6618,(R (R Z191 u84 84) u100 100)⟩,⟨(R u28 Z979 28),Z4924,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1981 7),(R Z5350 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2675,Z5811,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4142 u84 84) u100 100),Z6766,(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z5054 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5523 u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2863,Z5984,Z2863,Z2863⟩⟩,⟨⟨Z585,Z4630,Z7050,Z585⟩,⟨(R Z1574 u27 27),(R Z5145 u84 84),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2272,Z5617,Z2272,Z2272⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z6152,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨Z780,Z4818,Z7613,Z780⟩,⟨Z1821,(R Z5235 u100 100),Z1821,Z1821⟩,⟨Z2472,(R Z5698 u100 100),Z2472,Z2472⟩,⟨Z3500,Z6352,Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41626 ok41626)
