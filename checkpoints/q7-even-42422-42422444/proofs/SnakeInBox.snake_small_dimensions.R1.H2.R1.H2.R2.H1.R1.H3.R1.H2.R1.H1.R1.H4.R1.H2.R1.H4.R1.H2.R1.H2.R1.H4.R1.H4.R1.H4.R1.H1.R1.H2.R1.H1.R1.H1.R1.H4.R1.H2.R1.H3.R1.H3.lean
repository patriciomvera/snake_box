import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s19018 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116998268757737500) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 8191075019440519381000) (lf 1417261) (lf 1417261)) (lf 1777753) (lf 3490135)) (node (node (lf 385041) (lf 9150422829054728552500) (lf 385041) (lf 385041)) (node (lf 99517816152213) (lf 7231817308207136849932) (lf 99517816152213) (lf 99517816152213)) (lf 131407277777095) (lf 9328918556)) (node (node (lf 98966046916740) (lf 963870381587365942) (lf 98966046916740) (lf 98966046916740)) (node (lf 13624713411) (lf 6494001601647080685604) (lf 13624713411) (lf 13624713411)) (lf 13577312605488510992432) (lf 1080963975187660854)) (node (node (lf 12953329823) (lf 9150620994035402981440) (lf 12953329823) (lf 12953329823)) (node (lf 1695823) (lf 8191327260602071187536) (lf 1695823) (lf 1695823)) (lf 3490067) (lf 1035945571099918422))) (node (node (node (lf 1335431) (lf 8486313016404165951532) (lf 1335431) (lf 1335431)) (node (lf 3154468903) (lf 7674593206973476683784) (lf 3154468903) (lf 3154468903)) (lf 12765696388194831515674) (lf 3539297)) (node (node (lf 1695879) (lf 1080962874132201524) (lf 1695879) (lf 1695879)) (node (lf 8120705079) (lf 7231844334202947633172) (lf 8120705079) (lf 8120705079)) (lf 8121098345) (lf 1080958477897957420)) (node (node (lf 14563942551) (lf 1035927976699183158) (lf 14563942551) (lf 14563942551)) (node (lf 98531217785703672605851654) (lf 8560289139485441769508) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 811091) (lf 1116994971498381370)) (node (node (lf 3557138469) (lf 136347495645268) (lf 3557138469) (lf 3557138469)) (lf 14966972619) (lf 3260711) (lf 136347495694347))) (node (node (node (lf 11074084997) (lf 8855301941074556616748) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446957) (lf 8191237149027105013768) (lf 62126769446957) (lf 62126769446957)) (lf 1585320401054597152) (lf 3391859)) (node (node (lf 10805715085) (lf 1035926877187555380) (lf 10805715085) (lf 10805715085)) (node (lf 4094124085) (lf 7674728322658879438870) (lf 4094124085) (lf 4094124085)) (lf 130857656139946) (lf 963869285632622644)) (node (node (lf 102264984453258) (lf 9150449853951027707962) (lf 102264984453258) (lf 102264984453258)) (node (lf 44535120453641) (lf 8191246172719034187814) (lf 44535120453641) (lf 44535120453641)) (lf 2040040) (lf 1116998269764829248)) (node (node (lf 1035927981061849222) (lf 5903588682303826657288) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 6107619411) (lf 3522875) (lf 837768490630152220))) (node (node (node (lf 9740205138888510980100) (lf 7084369478396991160372) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959857203) (lf 6051198665889813790732) (lf 3959857203) (lf 3959857203)) (lf 15235326117) (lf 3441021)) (node (node (lf 10403094675) (lf 7896044233139708969014) (lf 10403094675) (lf 10403094675)) (node (lf 1581215) (lf 8191102050933888303130) (lf 1581215) (lf 1581215)) (lf 16175194343) (lf 864791188308672523)) (node (node (lf 2080595991) (lf 1080969471201968192) (lf 2080595991) (lf 2080595991)) (node (lf 1663051) (lf 8560262124484747264048) (lf 1663051) (lf 1663051)) (lf 3482023) (lf 117653516222475)) (node (node (lf 860197) (lf 7305586267904576503816) (lf 860197) (lf 860197)) (lf 103367511405016791359471638) (lf 3195211) (lf 1035927976698888220)))) (node (node (node (node (lf 155659) (lf 117653516222492) (lf 155659) (lf 155659)) (node (lf 90673421238059478307602444) (lf 7231862342004387381256) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 53332287348809) (lf 3490139)) (node (node (lf 647215) (lf 864790090541957172) (lf 647215) (lf 647215)) (node (lf 12148048020) (lf 7231844329804901122060) (lf 12148048020) (lf 12148048020)) (lf 127008828350631) (lf 136347495137291)) (node (node (lf 10256777031044682629126) (lf 1053942375476953142) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 14161600707) (lf 7674593222366639472676) (lf 14161600707) (lf 14161600707)) (lf 132507192074417) (lf 102263641669690)) (node (node (lf 2617548835) (lf 6443139144) (lf 2617548835) (lf 2617548835)) (lf 7449747535) (lf 3293463) (lf 9328918618))) (node (node (node (lf 1335443) (lf 819749695013699628) (lf 1335443) (lf 1335443)) (node (lf 11879702695) (lf 8781397851398063046664) (lf 11879702695) (lf 11879702695)) (lf 52232909938719) (lf 3424615)) (node (node (lf 7600842271574581133446) (lf 98962489638964) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 991285) (lf 8781442893991406600212) (lf 991285) (lf 991285)) (lf 16712016103) (lf 819754091852234763)) (node (node (lf 14563844233) (lf 1035927976699232310) (lf 14563844233) (lf 14563844233)) (node (lf 127008023109831) (lf 7231916401692590342182) (lf 127008023109831) (lf 127008023109831)) (lf 1728691) (lf 105562444988480)) (node (node (lf 12148121765) (lf 1117010363385856086) (lf 12148121765) (lf 12148121765)) (lf 16040845519) (lf 3326251) (lf 1117019160754192486))) (node (node (node (lf 11074183301) (lf 94564040376364) (lf 11074183301) (lf 11074183301)) (node (lf 132504104607919) (lf 8191246156226359771144) (lf 132504104607919) (lf 132504104607919)) (lf 6913024035) (lf 3252619)) (node (node (lf 11879456905) (lf 1035926877187604532) (lf 11879456905) (lf 11879456905)) (node (lf 4362575917) (lf 6125039693076896153626) (lf 4362575917) (lf 4362575917)) (lf 7584194667) (lf 98965106982964)) (node (node (lf 33537319477275) (lf 1116994970223018042) (lf 33537319477275) (lf 33537319477275)) (node (lf 48933703852101) (lf 8560226090190170095654) (lf 48933703852101) (lf 48933703852101)) (lf 1007707) (lf 9328820296)) (node (node (lf 319525) (lf 7305541231908302716936) (lf 319525) (lf 319525)) (lf 48933972254741) (lf 3547567) (lf 98962086723612))) (node (node (node (lf 221195) (lf 819754094268170292) (lf 221195) (lf 221195)) (node (lf 12148170915) (lf 7231790286609372577804) (lf 12148170915) (lf 12148170915)) (lf 127558517031076) (lf 3383707)) (node (node (lf 12013723795) (lf 8855274924974350483510) (lf 12013723795) (lf 12013723795)) (node (lf 864793395251757214) (lf 8560081968405024210970) (lf 864793395251757214) (lf 864793395251757214)) (lf 16040943847) (lf 100064618512438)) (node (node (lf 1319071) (lf 105559559405632) (lf 1319071) (lf 1319071)) (node (lf 15772278987) (lf 8191246189211708604484) (lf 15772278987) (lf 15772278987)) (lf 3211529) (lf 9060483156)) (node (node (lf 7046832137) (lf 6125012661583527231496) (lf 7046832137) (lf 7046832137)) (lf 122610110881991) (lf 3211601) (lf 102259413696540)))) (node (node (node (node (lf 548883) (lf 136347495694364) (lf 548883) (lf 548883)) (node (lf 96768634470564) (lf 7969732104954111623176) (lf 96768634470564) (lf 96768634470564)) (lf 66526963769429) (lf 3318163)) (node (node (lf 1302673) (lf 8855301945472603127860) (lf 1302673) (lf 1302673)) (node (lf 12282388647) (lf 8191102043237306908684) (lf 12282388647) (lf 12282388647)) (lf 1044962122311188646) (lf 864785695515344940)) (node (node (lf 12282159251) (lf 100061598613558) (lf 12282159251) (lf 12282159251)) (node (lf 8338874188302428700867) (lf 8781397866791225835556) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 132507124957360) (lf 963872580610506763)) (node (node (lf 12013838499) (lf 1053959967663112264) (lf 12013838499) (lf 12013838499)) (lf 6375989319) (lf 3326235) (lf 131950724382810))) (node (node (node (lf 872488965) (lf 837764093523214380) (lf 872488965) (lf 872488965)) (node (lf 1433771) (lf 7453277314084833198088) (lf 1433771) (lf 1433771)) (lf 14967038159) (lf 3309935)) (node (node (lf 5435957261) (lf 1116991671688134708) (lf 5435957261) (lf 5435957261)) (node (lf 11585104750433446281242) (lf 6272586621870053474326) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 1925227) (lf 864790088797028363)) (node (node (lf 118757323341960) (lf 8855473083357955145782) (lf 118757323341960) (lf 118757323341960)) (node (lf 1035945575865442438) (lf 7969786164642314584102) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 958517) (lf 963875882433953856)) (node (node (lf 6912598055) (lf 693629117257695240) (lf 6912598055) (lf 6912598055)) (lf 12396716465226540187664) (lf 3506485) (lf 1117024658043895920))) (node (node (node (lf 73735) (lf 1116987273641525292) (lf 73735) (lf 73735)) (node (lf 132504104607889) (lf 8560226073697495678984) (lf 132504104607889) (lf 132504104607889)) (lf 1859779) (lf 3449251)) (node (node (lf 14027202705) (lf 8634112153373526245428) (lf 14027202705) (lf 14027202705)) (node (lf 4094009373) (lf 7969714100451206758426) (lf 4094009373) (lf 4094009373)) (lf 62129856929895) (lf 1080962875676033076)) (node (node (lf 33537319477269) (lf 1116994970223116346) (lf 33537319477269) (lf 33537319477269)) (node (lf 48933166948361) (lf 7305703380186586021930) (lf 48933166948361) (lf 48933166948361)) (lf 1958111) (lf 9060483144)) (node (node (lf 3288653833) (lf 6124985639985762959368) (lf 3288653833) (lf 3288653833)) (lf 12544308434414017740820) (lf 3162439) (lf 1080962874132037660))) (node (node (node (lf 1269899) (lf 8855256909476329340980) (lf 1269899) (lf 1269899)) (node (lf 12282388627) (lf 7969660049559096819724) (lf 12282388627) (lf 12282388627)) (lf 57731273252903) (lf 100059182235659)) (node (node (lf 1220629) (lf 7896071254737473241142) (lf 1220629) (lf 1220629)) (node (lf 12953460897) (lf 7231916398394055458848) (lf 12953460897) (lf 12953460897)) (lf 8855513644349823500462) (lf 100064618561590)) (node (node (lf 14966579355) (lf 963875879414054976) (lf 14966579355) (lf 14966579355)) (node (lf 14027415749) (lf 8560226106682844512324) (lf 14027415749) (lf 14027415749)) (lf 3244301) (lf 131950724382804)) (node (node (lf 58827831877675) (lf 7969687068957837836296) (lf 58827831877675) (lf 58827831877675)) (lf 122609976631447) (lf 3424597) (lf 105557948629020)))) (node (node (node (node (lf 1204357) (lf 810742496564248620) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 6494001586253917896712) (lf 1433647) (lf 1433647)) (lf 16644776150) (lf 3440993)) (node (node (lf 1433739) (lf 98962086887476) (lf 1433739) (lf 1433739)) (node (lf 100617260679318) (lf 7231817312605183361044) (lf 100617260679318) (lf 100617260679318)) (lf 7584161895) (lf 963864887586111532)) (node (node (lf 10805764245) (lf 963870382258569270) (lf 10805764245) (lf 10805764245)) (node (lf 1614019) (lf 8560081973902582349860) (lf 1614019) (lf 1614019)) (lf 958547) (lf 1053944576715079738)) (node (node (lf 15235080355) (lf 1080992560946430024) (lf 15235080355) (lf 15235080355)) (lf 14027448519) (lf 3522845) (lf 126452897726560))) (node (node (node (lf 4630618117) (lf 7896071249239915102252) (lf 4630618117) (lf 4630618117)) (node (lf 1958063) (lf 8781442887394336833544) (lf 1958063) (lf 1958063)) (lf 53332689952801) (lf 3441009)) (node (node (lf 3288604689) (lf 8634040095779488186420) (lf 3288604689) (lf 3288604689)) (node (lf 12550824091) (lf 6494001593950499291158) (lf 12550824091) (lf 12550824091)) (lf 131407411962027) (lf 98965106884660)) (node (node (lf 50031738707987) (lf 9150666024534118629430) (lf 50031738707987) (lf 50031738707987)) (node (lf 57729259987013) (lf 7305793449980110340134) (lf 57729259987013) (lf 57729259987013)) (lf 7986798647) (lf 105559559241739)) (node (node (lf 127005875298467) (lf 891809491094913072) (lf 127005875298467) (lf 127005875298467)) (lf 131955422773392) (lf 3391803) (lf 837764092583575580))) (node (node (node (lf 1122439) (lf 1080958476085887020) (lf 1122439) (lf 1122439)) (node (lf 1080969475564880016) (lf 8560289124092278980616) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 15504007331) (lf 3219847)) (node (node (lf 1812127763) (lf 9150639001836842729524) (lf 1812127763) (lf 1812127763)) (node (lf 1581243) (lf 6272640667264605274138) (lf 1581243) (lf 1581243)) (lf 132507192090855) (lf 1116991672963498036)) (node (node (lf 1302559) (lf 105559156654144) (lf 1302559) (lf 1302559)) (node (lf 57729796874249) (lf 7674737344151785357360) (lf 57729796874249) (lf 57729796874249)) (lf 3227907) (lf 131950724382792)) (node (node (lf 401445) (lf 5903633718300100444168) (lf 401445) (lf 401445)) (lf 48934106488855) (lf 3293511) (lf 100060390408220))) (node (node (node (lf 11611021453) (lf 7896044232040197341236) (lf 11611021453) (lf 11611021453)) (node (lf 1482805) (lf 8191029985643268849676) (lf 1482805) (lf 1482805)) (lf 108203214755541699262988326) (lf 9060286492)) (node (node (lf 46732801187861) (lf 8633941017687197483062) (lf 46732801187861) (lf 46732801187861)) (node (lf 5033730115) (lf 7674728328156437577760) (lf 5033730115) (lf 5033730115)) (lf 62129856913489) (lf 100064887046198)) (node (node (lf 1318945) (lf 1116998268757950528) (lf 1318945) (lf 1318945)) (node (lf 1712325) (lf 8560226107782356140102) (lf 1712325) (lf 1712325)) (lf 3244303) (lf 117656804606038)) (node (node (lf 8633859947400709554314) (lf 6493974564656153624584) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 999917878962176150) (lf 3359063) (lf 105559559241756))))) (node (node (node (node (node (lf 155653) (lf 5637734428) (lf 155653) (lf 155653)) (node (lf 26941055131661) (lf 6125057697579801018376) (lf 26941055131661) (lf 26941055131661)) (lf 53332287348821) (lf 3359067)) (node (node (lf 385035) (lf 864790089333997620) (lf 385035) (lf 385035)) (node (lf 12148162724) (lf 7305604284502109274124) (lf 12148162724) (lf 12148162724)) (lf 131407277777063) (lf 126450682527755)) (node (node (lf 1237015) (lf 100061598515254) (lf 1237015) (lf 1237015)) (node (lf 14161584323) (lf 7231871364596804927524) (lf 14161584323) (lf 14161584323)) (lf 13577312605488242360368) (lf 1080963975456096310)) (node (node (lf 12953329809) (lf 9150639008433912496192) (lf 12953329809) (lf 12953329809)) (node (lf 5436465227) (lf 8560262142076933308496) (lf 5436465227) (lf 5436465227)) (lf 3211543) (lf 1053959969877868630))) (node (node (node (lf 1204363) (lf 8855247897879028072492) (lf 1204363) (lf 1204363)) (node (lf 7449468971) (lf 7969741112153366380552) (lf 7449468971) (lf 7449468971)) (lf 1826911) (lf 3309923)) (node (node (lf 1433759) (lf 1116991671688036404) (lf 1433759) (lf 1433759)) (node (lf 991287) (lf 7305631310497920057364) (lf 991287) (lf 991287)) (lf 7584161865) (lf 1116987274648551468)) (node (node (lf 14563860617) (lf 1053942375477100598) (lf 14563860617) (lf 14563860617)) (node (lf 98531217821735768226848774) (lf 6494019617145101828134) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 111830139851395718072385586) (lf 105557948628999)) (node (node (lf 99517413499043) (lf 136347495694420) (lf 99517413499043) (lf 99517413499043)) (lf 16040714443) (lf 3309863) (lf 136348770959456))) (node (node (node (lf 13221568645) (lf 9150449846254446313516) (lf 13221568645) (lf 13221568645)) (node (lf 7583834161) (lf 8560172030501967134728) (lf 7583834161) (lf 7583834161)) (lf 1859683) (lf 3473779)) (node (node (lf 11879456909) (lf 1053941275965472820) (lf 11879456909) (lf 11879456909)) (node (lf 4094124077) (lf 7674737329858134196246) (lf 4094124077) (lf 4094124077)) (lf 130857655943338) (lf 98965106933812)) (node (node (lf 837756402512576650) (lf 102260621770810) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 57730333745223) (lf 8560181054193896308774) (lf 57730333745223) (lf 57730333745223)) (lf 2040024) (lf 1116998268757737483)) (node (node (lf 1035927981531652230) (lf 6051162634893771505672) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 14430134467) (lf 3350935) (lf 864790088797028380))) (node (node (node (lf 79174032212100) (lf 819754093060210740) (lf 79174032212100) (lf 79174032212100)) (node (lf 3959873587) (lf 6124985642184786214924) (lf 3959873587) (lf 3959873587)) (lf 15637979301) (lf 3473789)) (node (node (lf 12013707411) (lf 837769592289312822) (lf 12013707411) (lf 12013707411)) (node (lf 1532087) (lf 8560036932408750424090) (lf 1532087) (lf 1532087)) (lf 132507192058063) (lf 864791193341919286)) (node (node (lf 6375596059) (lf 1116998268757803072) (lf 6375596059) (lf 6375596059)) (node (lf 12175328513094792527882) (lf 8560289146082511536176) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3514795) (lf 9060434004)) (node (node (lf 7046733833) (lf 7674521149379438624776) (lf 7046733833) (lf 7046733833)) (lf 122610110882003) (lf 3244363) (lf 1080963973643681820)))) (node (node (node (node (lf 286731) (lf 126450682986524) (lf 286731) (lf 286731)) (node (lf 97318390292645) (lf 7305649318299359805448) (lf 97318390292645) (lf 97318390292645)) (lf 66526963769431) (lf 3539291)) (node (node (lf 81605370723245044590002182) (lf 864790090944610356) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1499191) (lf 7305631306099873546252) (lf 1499191) (lf 1499191)) (lf 131407143297191) (lf 136348770959388)) (node (node (lf 10256777044238822162438) (lf 1080963973643829302) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 15235342531) (lf 7969741127546529169444) (lf 15235342531) (lf 15235342531)) (lf 132507191877809) (lf 102259413696523)) (node (node (lf 2886000675) (lf 128649974677576) (lf 2886000675) (lf 2886000675)) (lf 5302214727) (lf 3326231) (lf 126450683035659))) (node (node (node (lf 1597587) (lf 8855256905078282829868) (lf 1597587) (lf 1597587)) (node (lf 1450159) (lf 6494019600652427411464) (lf 1450159) (lf 1450159)) (lf 105784551419033653416149022) (lf 3457383)) (node (node (lf 1187857) (lf 1035926877187506228) (lf 1187857) (lf 1187857)) (node (lf 991297) (lf 7305793440084505690132) (lf 991297) (lf 991297)) (lf 136905372803303) (lf 819754097556504628)) (node (node (lf 14563942537) (lf 1053942375477149750) (lf 14563942537) (lf 14563942537)) (node (lf 963883583311200390) (lf 7305703377987562766374) (lf 963883583311200390) (lf 963883583311200390)) (lf 15168323762) (lf 105562176651328)) (node (node (lf 11611185285) (lf 1117010363385905238) (lf 11611185285) (lf 11611185285)) (lf 1712209) (lf 3440941) (lf 1080992562758418538))) (node (node (node (lf 13221666949) (lf 94564443029548) (lf 13221666949) (lf 13221666949)) (node (lf 106114751766673) (lf 8560181037701221892104) (lf 106114751766673) (lf 106114751766673)) (lf 13060772241828601151522) (lf 3375481)) (node (node (lf 14026940553) (lf 1053941275965521972) (lf 14026940553) (lf 14026940553)) (node (lf 4362575901) (lf 6272613645666841002010) (lf 4362575901) (lf 4362575901)) (lf 7315742765) (lf 1035926879670681652)) (node (node (lf 15944730714125) (lf 9150548933142830039098) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729796874309) (lf 8191327237512327004198) (lf 57729796874309) (lf 57729796874309)) (lf 1007675) (lf 117656804573256)) (node (node (lf 2617548809) (lf 7674476113383164837896) (lf 2617548809) (lf 2617548809)) (lf 12544308436063486623812) (lf 3178821) (lf 98962489376796))) (node (node (node (lf 352267) (lf 819754094670823476) (lf 352267) (lf 352267)) (node (lf 12148170899) (lf 7305577262904345001996) (lf 12148170899) (lf 12148170899)) (lf 15168209060) (lf 136348770959367)) (node (node (lf 14161207443) (lf 9150422830154240180278) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 6125057710773940551712) (lf 1581121) (lf 1581121)) (lf 16040943823) (lf 100064886947894)) (node (node (lf 14966595743) (lf 1035933474257272896) (lf 14966595743) (lf 14966595743)) (node (lf 15772246211) (lf 8560181070686570725444) (lf 15772246211) (lf 15772246211)) (lf 3227913) (lf 9328918612)) (node (node (lf 860169) (lf 6272586614173472079880) (lf 860169) (lf 860169)) (lf 122610110881943) (lf 3244369) (lf 102261024309276)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6862999537914772619308) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96768634470540) (lf 8560027915313891016712) (lf 96768634470540) (lf 96768634470540)) (lf 66526426865737) (lf 3342687)) (node (node (lf 1433745) (lf 9150449850652492824628) (lf 1433745) (lf 1433745)) (node (lf 12282388631) (lf 7305703363693911605260) (lf 12282388631) (lf 12282388631)) (lf 1071983720075411622) (lf 94567060275244)) (node (node (lf 12282224791) (lf 100062001266742) (lf 12282224791) (lf 12282224791)) (node (lf 1613893) (lf 7305676355290286866468) (lf 1613893) (lf 1613893)) (lf 132507124760752) (lf 102260621656075)) (node (node (lf 15235063971) (lf 1117010363385823304) (lf 15235063971) (lf 15235063971)) (lf 7449731143) (lf 3375389) (lf 136348502523994))) (node (node (node (lf 2483101701) (lf 9150422824656682041388) (lf 2483101701) (lf 2483101701)) (node (lf 16040452267) (lf 7674638242969750470664) (lf 16040452267) (lf 16040452267)) (lf 122609909481630) (lf 3342703)) (node (node (lf 2214731785) (lf 963869282344288308) (lf 2214731785) (lf 2214731785)) (node (lf 11585104750433446215706) (lf 8191048005539336503318) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 61030076604459) (lf 864790093830291508)) (node (node (lf 118757994446984) (lf 9150620988537844842550) (lf 118757994446984) (lf 118757994446984)) (node (lf 8486466157489704943750) (lf 8191147093527231856678) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8121147495) (lf 963875879145439243)) (node (node (lf 6912663591) (lf 765696606900404250) (lf 6912663591) (lf 6912663591)) (lf 101553901350691461298454544) (lf 3522869) (lf 1117024658312331376))) (node (node (node (lf 188423) (lf 1080958476085788716) (lf 188423) (lf 188423)) (node (lf 864788446912544912) (lf 8781587002582412951560) (lf 864788446912544912) (lf 864788446912544912)) (lf 1859747) (lf 3473785)) (node (node (lf 7674638256168252833928) (lf 8855473082258443518004) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953542839) (lf 6125057707475405668378) (lf 12953542839) (lf 12953542839)) (lf 62129856929839) (lf 1080962875944468532)) (node (node (lf 10478020867438799962132) (lf 9150639005135377612858) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 57729259970569) (lf 7969930282029413957674) (lf 57729259970569) (lf 57729259970569)) (lf 1949918) (lf 126452897726536)) (node (node (lf 7046832167) (lf 7231790284410349322248) (lf 7046832167) (lf 7046832167)) (lf 12544308436063486509076) (lf 3211591) (lf 1116991671687872540))) (node (node (node (lf 1400971) (lf 9150404814656219037748) (lf 1400971) (lf 1400971)) (node (lf 12550824099) (lf 8191020978444014092300) (lf 12550824099) (lf 12550824099)) (lf 61029808136231) (lf 100064886702108)) (node (node (lf 46731190509587) (lf 864791190053584950) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953452704) (lf 7305703374689027883040) (lf 12953452704) (lf 12953452704)) (lf 1974385) (lf 100064886997046)) (node (node (lf 1302679) (lf 963875879816708160) (lf 1302679) (lf 1302679)) (node (lf 1712331) (lf 8560262135479863541828) (lf 1712331) (lf 1712331)) (lf 3260685) (lf 136348502523988)) (node (node (lf 90068884478223274941366282) (lf 8559982879317617229832) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 118211661586583) (lf 3473749) (lf 105558753935388)))) (node (node (node (node (lf 1335429) (lf 7896017206044386557996) (lf 1335429) (lf 1335429)) (node (lf 3288719403) (lf 7231871349203642138632) (lf 3288719403) (lf 3288719403)) (lf 52232909840411) (lf 3473761)) (node (node (lf 1695883) (lf 98962489540660) (lf 1695883) (lf 1695883)) (node (lf 4362526773) (lf 7305604288900155785236) (lf 4362526773) (lf 4362526773)) (lf 66527500755017) (lf 94567328858156)) (node (node (lf 10134659209) (lf 8855401025763917086774) (lf 10134659209) (lf 10134659209)) (node (lf 1613957) (lf 7969885242734605287460) (lf 1613957) (lf 1613957)) (lf 1007735) (lf 1080966174479351866)) (node (node (lf 12013887651) (lf 1117021358502264904) (lf 12013887651) (lf 12013887651)) (lf 14966989007) (lf 3178785) (lf 126450683084811))) (node (node (node (lf 4630683653) (lf 864785692495446060) (lf 4630683653) (lf 4630683653)) (node (lf 1450033) (lf 7305793433487435923464) (lf 1450033) (lf 1450033)) (lf 53332287299617) (lf 3457393)) (node (node (lf 5436088337) (lf 8855401024664405458996) (lf 5436088337) (lf 5436088337)) (node (lf 12550758555) (lf 8191120063133374562326) (lf 12550758555) (lf 12550758555)) (lf 131407411765419) (lf 98961684070411)) (node (node (lf 85232590957989897410068490) (lf 864793389076840506) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 40136939708425) (lf 7674728331454972461094) (lf 40136939708425) (lf 40136939708425)) (lf 7986667575) (lf 1035933474257109003)) (node (node (lf 127005875364007) (lf 891809491497566256) (lf 127005875364007) (lf 127005875364007)) (lf 1728595) (lf 3440955) (lf 864785690750451740))) (node (node (node (lf 1237127) (lf 9150638997438796218412) (lf 1237127) (lf 1237127)) (node (lf 1080969475564863632) (lf 5534689831825006821388) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 15772442819) (lf 3375485)) (node (node (lf 5570224147) (lf 9150666023434607001652) (lf 5570224147) (lf 5570224147)) (node (lf 12953510047) (lf 7231871359099246788634) (lf 12953510047) (lf 12953510047)) (lf 16175194347) (lf 837769595309211702)) (node (node (lf 2214846491) (lf 105559559307328) (lf 2214846491) (lf 2214846491)) (node (lf 57730333745161) (lf 7969885249331675054128) (lf 57730333745161) (lf 57730333745161)) (lf 3293443) (lf 136348502523976)) (node (node (lf 3288637449) (lf 6051207670890045292552) (lf 3288637449) (lf 3288637449)) (lf 52232641372183) (lf 3342663) (lf 963870381587218460))) (node (node (node (lf 11610988677) (lf 837768493180338228) (lf 11610988677) (lf 11610988677)) (node (lf 3557187605) (lf 6051225687487578062860) (lf 3557187605) (lf 3557187605)) (lf 108203214782563847118569510) (lf 9328820252)) (node (node (lf 46732801122309) (lf 8855301946572114755638) (lf 46732801122309) (lf 46732801122309)) (node (lf 6644342851) (lf 7674737335355692335136) (lf 6644342851) (lf 6644342851)) (lf 62129856716849) (lf 1035927978913873974)) (node (node (lf 53330676293661) (lf 1035933474257371200) (lf 53330676293661) (lf 53330676293661)) (node (lf 1712269) (lf 8191327255104513048646) (lf 1712269) (lf 1712269)) (lf 3260687) (lf 117657073041494)) (node (node (lf 8633913991695816810634) (lf 7231844327605877866504) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 972895731106496662) (lf 3408215) (lf 1035933474257109020))))) (node (node (node (node (node (lf 286725) (lf 128649974579228) (lf 286725) (lf 286725)) (node (lf 24741897609229) (lf 6272631650169745866760) (lf 24741897609229) (lf 24741897609229)) (lf 48934106603593) (lf 3391835)) (node (node (lf 385031) (lf 864790090139303988) (lf 385031) (lf 385031)) (node (lf 12148162708) (lf 6125039685380314759180) (lf 12148162708) (lf 12148162708)) (lf 128108608413863) (lf 128652189450268)) (node (node (lf 47830836371475) (lf 100062001168438) (lf 47830836371475) (lf 47830836371475)) (node (lf 15235326147) (lf 7305658340891777351716) (lf 15235326147) (lf 15235326147)) (lf 13577312604388730732592) (lf 1116992772206690358)) (node (node (lf 105563922088080) (lf 9150666030031676768320) (lf 105563922088080) (lf 105563922088080)) (node (lf 5436465223) (lf 8781623070961850581072) (lf 5436465223) (lf 5436465223)) (lf 3227927) (lf 1080981567373705302))) (node (node (node (lf 1335435) (lf 9150395803058917769260) (lf 1335435) (lf 1335435)) (node (lf 7449468967) (lf 8191102041038283653128) (lf 7449468967) (lf 7449468967)) (lf 53332690034775) (lf 3359079)) (node (node (lf 1695903) (lf 963869282075836468) (lf 1695903) (lf 1695903)) (node (lf 532533) (lf 7305658332095684329492) (lf 532533) (lf 532533)) (lf 8121032777) (lf 1116987274916986924)) (node (node (lf 10805747849) (lf 1080963973643976758) (lf 10805747849) (lf 10805747849)) (node (lf 98531217821735768159698950) (lf 8191120071929467584550) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1859795) (lf 105562176553024)) (node (node (lf 11611185315) (lf 1117021358502264916) (lf 11611185315) (lf 11611185315)) (lf 14966972615) (lf 3457321) (lf 1080990363466727526))) (node (node (node (lf 10000375941) (lf 94563637723180) (lf 10000375941) (lf 10000375941)) (node (lf 106114751783085) (lf 7674737322161552801800) (lf 106114751783085) (lf 106114751783085)) (lf 7181492323) (lf 3506547)) (node (node (lf 14026940557) (lf 1080962874132348980) (lf 14026940557) (lf 14026940557)) (node (lf 4094124061) (lf 8191291199919214952470) (lf 4094124061) (lf 4094124061)) (lf 129207784521898) (lf 98962086723595)) (node (node (lf 18143888236565) (lf 1053944574500208698) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933166964745) (lf 7969930279830390702118) (lf 48933166964745) (lf 48933166964745)) (lf 16712007896) (lf 1116998270033264704)) (node (node (lf 8486322024707295297670) (lf 6124949611188743929864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14430134419) (lf 3375425) (lf 98960878764060))) (node (node (node (lf 1138699) (lf 819754093865517108) (lf 1138699) (lf 1138699)) (node (lf 12282405043) (lf 6272559594774731063308) (lf 12282405043) (lf 12282405043)) (lf 15571108036) (lf 3506557)) (node (node (lf 14161191059) (lf 837769592691966006) (lf 14161191059) (lf 14161191059)) (node (lf 1499311) (lf 7969759136447480545306) (lf 1499311) (lf 1499311)) (lf 16175194319) (lf 100064618414134)) (node (node (lf 6375596055) (lf 963875879145603136) (lf 6375596055) (lf 6375596055)) (node (lf 99740291233317385788735498) (lf 7674737355146901635140) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3383707) (lf 6040485899)) (node (node (lf 401417) (lf 8559964864919107715080) (lf 401417) (lf 401417)) (lf 119311441748167) (lf 3342667) (lf 1116992771199516700)))) (node (node (node (node (lf 548875) (lf 136347495596060) (lf 548875) (lf 548875)) (node (lf 95119232770189) (lf 7453223270889304653832) (lf 95119232770189) (lf 95119232770189)) (lf 66526426882121) (lf 3162463)) (node (node (lf 1187979) (lf 8486367063997741006900) (lf 1187979) (lf 1187979)) (node (lf 3691307031) (lf 6125057699778824273932) (lf 3691307031) (lf 3691307031)) (lf 1071984270166999238) (lf 819749699509993516)) (node (node (lf 10256777044239291965446) (lf 1116992771199664182) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 14161633475) (lf 8191102056431446442020) (lf 14161633475) (lf 14161633475)) (lf 132506789224625) (lf 102263910105146)) (node (node (lf 11208532131) (lf 136347495596104) (lf 11208532131) (lf 11208532131)) (lf 6375989323) (lf 3195163) (lf 128652189450330))) (node (node (node (lf 1597603) (lf 9150404810258172526636) (lf 1597603) (lf 1597603)) (node (lf 16040468655) (lf 7231916385199915925512) (lf 16040468655) (lf 16040468655)) (lf 12913153249393756454942) (lf 3391851)) (node (node (lf 2214731789) (lf 1053941275965423668) (lf 2214731789) (lf 2214731789)) (node (lf 1531963) (lf 8781587009179482718228) (lf 1531963) (lf 1531963)) (lf 16712081641) (lf 837768496066019380)) (node (node (lf 87970997764232) (lf 1080963973644025910) (lf 87970997764232) (lf 87970997764232)) (node (lf 1035941177349128326) (lf 7453277330577507614758) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 991349) (lf 105558753935371)) (node (node (lf 12148056197) (lf 136347495694426) (lf 12148056197) (lf 12148056197)) (lf 62128917192777) (lf 3457325) (lf 1117021359509012586))) (node (node (node (lf 13221798021) (lf 1053936877918814252) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607917) (lf 7969930263337716285448) (lf 132504104607917) (lf 132504104607917)) (lf 1892579) (lf 3408249)) (node (node (lf 11879587985) (lf 1080962874132398132) (lf 11879587985) (lf 11879587985)) (node (lf 4094074925) (lf 7231844337501482516506) (lf 4094074925) (lf 4094074925)) (lf 7584194605) (lf 1053941277911760948)) (node (node (lf 33537051025429) (lf 1053944574500356154) (lf 33537051025429) (lf 33537051025429)) (node (lf 44535120437257) (lf 8560262118987189125158) (lf 44535120437257) (lf 44535120437257)) (lf 892989) (lf 9060433992)) (node (node (lf 7046750245) (lf 5682263782215928414216) (lf 7046750245) (lf 7046750245)) (lf 12544308436063486623764) (lf 3195205) (lf 1035926877187244060))) (node (node (node (lf 614411) (lf 8486322028001467220020) (lf 614411) (lf 614411)) (node (lf 12550856883) (lf 7453151215494289850380) (lf 12550856883) (lf 12550856883)) (lf 15570862244) (lf 94567328481308)) (node (node (lf 12013756563) (lf 864791188845625398) (lf 12013756563) (lf 12013756563)) (node (lf 4362477601) (lf 7231871362397781671968) (lf 4362477601) (lf 4362477601)) (lf 16040943791) (lf 963870384875814966)) (node (node (lf 10671579287) (lf 1080969471202066496) (lf 10671579287) (lf 10671579287)) (node (lf 129206509461699) (lf 7969930296323065118788) (lf 129206509461699) (lf 129206509461699)) (lf 3260681) (lf 126450682986507)) (node (node (lf 10920940892388130586632) (lf 6493947543058389352456) (lf 10920940892388130586632) (lf 10920940892388130586632)) (lf 119311441649815) (lf 3375445) (lf 1080966172666970140)))) (node (node (node (node (lf 1106053) (lf 7084360466799689891884) (lf 1106053) (lf 1106053)) (node (lf 95119165653132) (lf 8781388844198808289288) (lf 95119165653132) (lf 95119165653132)) (lf 66526963769417) (lf 3375457)) (node (node (lf 1695889) (lf 98961684234292) (lf 1695889) (lf 1695889)) (node (lf 100617327796375) (lf 6125012668180596998164) (lf 100617327796375) (lf 100617327796375)) (lf 1908841) (lf 94567328710700)) (node (node (lf 14429905047) (lf 1116992771199762486) (lf 14429905047) (lf 14429905047)) (node (lf 46734143692805) (lf 7305703376888051138596) (lf 46734143692805) (lf 46734143692805)) (lf 132506722107568) (lf 1035930175722176523)) (node (node (lf 11476983971) (lf 128649974775880) (lf 11476983971) (lf 11476983971)) (lf 7449862223) (lf 3440925) (lf 136347495645195))) (node (node (node (lf 4630585349) (lf 864785691287486508) (lf 4630585349) (lf 4630585349)) (node (lf 1433767) (lf 7969786148149640167432) (lf 1433767) (lf 1433767)) (lf 53332690018385) (lf 3375473)) (node (node (lf 3288473609) (lf 963869282746941492) (lf 3288473609) (lf 3288473609)) (node (lf 94905178115550791936065562) (lf 7231844335302459260950) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 109412288176133265261609002) (lf 98965106786356)) (node (node (lf 118757994430600) (lf 8855491097756464660534) (lf 118757994430600) (lf 118757994430600)) (node (lf 44535120453701) (lf 8560081975002093977638) (lf 44535120453701) (lf 44535120453701)) (lf 8121147479) (lf 105562176700480)) (node (node (lf 88859811120685952352403462) (lf 999883787524096026) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 16174948559) (lf 3424567) (lf 810742494416699420))) (node (node (node (lf 319495) (lf 1116987273641623596) (lf 319495) (lf 319495)) (node (lf 1080969475564880044) (lf 8191327221019652587528) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 15772475619) (lf 3506553)) (node (node (lf 1204243) (lf 9150620987438333214772) (lf 1204243) (lf 1204243)) (node (lf 12953542831) (lf 7969732114849716273178) (lf 12953542831) (lf 12953542831)) (lf 110620845065368920025317422) (lf 1116991672695062580)) (node (node (lf 10478020867438799962124) (lf 105558754000960) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 57730333810761) (lf 7305793455477668479024) (lf 57730333810761) (lf 57730333810761)) (lf 3162371) (lf 128652189450312)) (node (node (lf 319497) (lf 7305577260705321746440) (lf 319497) (lf 319497)) (lf 1761367) (lf 3227975) (lf 837769590141796380))) (node (node (node (lf 1663115) (lf 7084387492795500675124) (lf 1663115) (lf 1663115)) (node (lf 12550824083) (lf 8559955859918876213260) (lf 12550824083) (lf 12550824083)) (lf 108203214782563847118798918) (lf 102263909990428)) (node (node (lf 46732801122323) (lf 864791190456238134) (lf 46732801122323) (lf 46732801122323)) (node (lf 1597507) (lf 8191147090228696973344) (lf 1597507) (lf 1597507)) (lf 62129856946257) (lf 100062001020935)) (node (node (lf 14966579351) (lf 8855401031261475225664) (lf 14966579351) (lf 14966579351)) (node (lf 1663173) (lf 7969930297422576746566) (lf 1663173) (lf 1663173)) (lf 3162383) (lf 136347495596043)) (node (node (lf 129205167055019) (lf 6051252706886319079432) (lf 129205167055019) (lf 129205167055019)) (lf 122609976533143) (lf 3490133) (lf 963875879145439260)))) (node (node (node (node (lf 1597573) (lf 810742496966901804) (lf 1597573) (lf 1597573)) (node (lf 3288719399) (lf 7305658325498614562824) (lf 3288719399) (lf 3288719399)) (lf 12765696389844703002698) (lf 3490145)) (node (node (lf 1302663) (lf 1035926877187407924) (lf 1302663) (lf 1302663)) (node (lf 450613) (lf 6125039689778361270292) (lf 450613) (lf 450613)) (lf 8121032807) (lf 94567328907308)) (node (node (lf 14563860629) (lf 9150548930943806783542) (lf 14563860629) (lf 14563860629)) (node (lf 56630687899719) (lf 7969930278730879074340) (lf 56630687899719) (lf 56630687899719)) (lf 974931) (lf 1116994971229945914)) (node (node (lf 15235113123) (lf 117654187327572) (lf 15235113123) (lf 15235113123)) (lf 16040730831) (lf 3244321) (lf 131950455947360))) (node (node (node (lf 9463472261) (lf 864785692898099244) (lf 9463472261) (lf 9463472261)) (node (lf 4362477613) (lf 7674728314962298044424) (lf 4362477613) (lf 4362477613)) (lf 1585320401457315920) (lf 3482023)) (node (node (lf 5436219409) (lf 9150548929844295155764) (lf 5436219409) (lf 5436219409)) (node (lf 102816283967642) (lf 8191147084731138834454) (lf 102816283967642) (lf 102816283967642)) (lf 129207851638955) (lf 963869285364187188)) (node (node (lf 86871821664394) (lf 864793389479493690) (lf 86871821664394) (lf 86871821664394)) (node (lf 48933703852103) (lf 8560172046994641551398) (lf 48933703852103) (lf 48933703852103)) (lf 2039929) (lf 1080969472745799744)) (node (node (lf 819750800901554310) (lf 5460866824533992112136) (lf 819750800901554310) (lf 819750800901554310)) (lf 5839167571) (lf 3473723) (lf 94562832187420))) (node (node (node (lf 1368199) (lf 9150666019036560490540) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 5682263784414951669772) (lf 1466419) (lf 1466419)) (lf 15772442787) (lf 3391869)) (node (node (lf 82814444134824463330082835) (lf 7084387493895012302902) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1581239) (lf 7674593216869081333786) (lf 1581239) (lf 1581239)) (lf 132507192090831) (lf 837769595577647158)) (node (node (lf 2214846487) (lf 1035933474257174592) (lf 2214846487) (lf 2214846487)) (node (lf 99135754527527676485877828) (lf 7969930285327948841008) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 3318163) (lf 136348770959432)) (node (node (lf 7046832165) (lf 6493929528659879837704) (lf 7046832165) (lf 7046832165)) (lf 103367511432038939215151174) (lf 3408201) (lf 100061598367772))) (node (node (node (lf 774698310208405636) (lf 8486340042399976734772) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3557072917) (lf 6125012663782550487052) (lf 3557072917) (lf 3557072917)) (lf 128108608643271) (lf 117657073008668)) (node (node (lf 12147925139) (lf 9150449851752004452406) (lf 12147925139) (lf 12147925139)) (node (lf 5033746499) (lf 8191291205416773091360) (lf 5033746499) (lf 5033746499)) (lf 62129722499121) (lf 1035927979182309430)) (node (node (lf 10625612834976808796176) (lf 1116998268757999680) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1613965) (lf 8560262136579375169606) (lf 1613965) (lf 1613965)) (lf 3293455) (lf 117656804655190)) (node (node (lf 8633913990596238000266) (lf 7305631303900850290696) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 999917878962077846) (lf 3424599) (lf 1053947873035026460))))) (node (node (node (node (node (lf 548869) (lf 136347495497756) (lf 548869) (lf 548869)) (node (lf 90673421238059478307651620) (lf 6493992579054663139336) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 66526426882133) (lf 3440987)) (node (node (lf 385055) (lf 7896071253637961613364) (lf 385055) (lf 385055)) (node (lf 99517749035156) (lf 6272613637970259607564) (lf 99517749035156) (lf 99517749035156)) (lf 131407143526567) (lf 136348502523932)) (node (node (lf 10256632915856606773254) (lf 1035927976699035702) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 13624729795) (lf 7453232293481722200100) (lf 13624729795) (lf 13624729795)) (lf 132507192074449) (lf 1116992772475125814)) (node (node (lf 1335331) (lf 117653516222536) (lf 1335331) (lf 1335331)) (node (lf 6376005711) (lf 8560289168072744091736) (lf 6376005711) (lf 6376005711)) (lf 3277079) (lf 6443188235))) (node (node (node (lf 1597579) (lf 7084369473998944649260) (lf 1597579) (lf 1597579)) (node (lf 11879702699) (lf 8560036922513145774088) (lf 11879702699) (lf 11879702699)) (lf 52232909938767) (lf 3408231)) (node (node (lf 1695919) (lf 98962086985780) (lf 1695919) (lf 1695919)) (node (lf 8120705077) (lf 7674638249566820237332) (lf 8120705077) (lf 8120705077)) (lf 16175145191) (lf 819754097288069172)) (node (node (lf 14563942549) (lf 1116992771199811638) (lf 14563942549) (lf 14563942549)) (node (lf 127008023044291) (lf 8560054953404329705510) (lf 127008023044291) (lf 127008023044291)) (lf 1859763) (lf 105557948629003)) (node (node (lf 12148056227) (lf 117654187360342) (lf 12148056227) (lf 12148056227)) (lf 16040714439) (lf 3309867) (lf 1117019160485757030))) (node (node (node (lf 11074117765) (lf 963864884029227052) (lf 11074117765) (lf 11074117765)) (node (lf 132503030849709) (lf 7969885227341442498568) (lf 132503030849709) (lf 132503030849709)) (lf 6913024067) (lf 3539315)) (node (node (lf 10805715081) (lf 1116991671688183860) (lf 10805715081) (lf 10805715081)) (node (lf 4362575925) (lf 8560226081394077073430) (lf 4362575925) (lf 4362575925)) (lf 1071985919098699946) (lf 98965375369268)) (node (node (lf 18143888236557) (lf 1116994970222919738) (lf 18143888236557) (lf 18143888236557)) (node (lf 57729259986953) (lf 8191291208715307974694) (lf 57729259986953) (lf 57729259986953)) (lf 1007723) (lf 9060384840)) (node (node (lf 3288653861) (lf 7231754255613330292744) (lf 3288653861) (lf 3288653861)) (lf 117661905731730) (lf 3522881) (lf 963869282075574300))) (node (node (node (lf 106507) (lf 7896026217641687826484) (lf 106507) (lf 106507)) (node (lf 12550840499) (lf 6493920523659648335884) (lf 12550840499) (lf 12550840499)) (lf 15571108004) (lf 3539325)) (node (node (lf 10403111059) (lf 8486340043499488362550) (lf 10403111059) (lf 10403111059)) (node (lf 1499295) (lf 7969786158045244817434) (lf 1499295) (lf 1499295)) (lf 16175194287) (lf 100064886849590)) (node (node (lf 10805829783) (lf 105559156752448) (lf 10805829783) (lf 10805829783)) (node (lf 13893198019) (lf 7969885260326791331908) (lf 13893198019) (lf 13893198019)) (lf 3178761) (lf 9328869460)) (node (node (lf 860209) (lf 5903651732698609958920) (lf 860209) (lf 860209)) (lf 119311441748119) (lf 3178833) (lf 864793387331960860)))) (node (node (node (node (lf 286739) (lf 1117010363385823260) (lf 286739) (lf 286739)) (node (lf 97318390243469) (lf 7674584199774221926408) (lf 97318390243469) (lf 97318390243469)) (lf 53332287332425) (lf 3277151)) (node (node (lf 1187975) (lf 8633941016587685855284) (lf 1187975) (lf 1187975)) (node (lf 11437512780695877238806) (lf 7305649320498383061004) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1071984270166999206) (lf 837764098019508268)) (node (node (lf 84023517546408279781031942) (lf 963870381587464246) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235375299) (lf 8560036937906308562980) (lf 15235375299) (lf 15235375299)) (lf 132507124957392) (lf 102260219002891)) (node (node (lf 11476967587) (lf 117654187327560) (lf 11476967587) (lf 11476967587)) (lf 7449731147) (lf 3244315) (lf 131950455947354))) (node (node (node (lf 7158066364012550996100) (lf 7084387488397454164012) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452199) (lf 7305703361494888349704) (lf 11745452199) (lf 11745452199)) (lf 12913153249393488019486) (lf 3285391)) (node (node (lf 3288473613) (lf 1080962874132299828) (lf 3288473613) (lf 3288473613)) (node (lf 11585104750433446281258) (lf 8191327227616722354196) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 136355549880550) (lf 864790093561856052)) (node (node (lf 118757994446996) (lf 1116992771199860790) (lf 118757994446996) (lf 118757994446996)) (node (lf 1035945575395639430) (lf 7674638259462424887334) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 958549) (lf 105562445086784)) (node (node (lf 810742502000967812) (lf 9150666053121420951658) (lf 810742502000967812) (lf 810742502000967812)) (lf 12396644407632502259728) (lf 3522861) (lf 1117021359777448042))) (node (node (node (lf 7231862348606289805445) (lf 1080958476085690412) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 132503030833297) (lf 8191291192222633558024) (lf 132503030833297) (lf 132503030833297)) (lf 1925347) (lf 3424633)) (node (node (lf 14027071633) (lf 1116991671688233012) (lf 14027071633) (lf 14027071633)) (node (lf 4094074909) (lf 7305631313796454940698) (lf 4094074909) (lf 4094074909)) (lf 1957999) (lf 1053941278180196404)) (node (node (lf 18143888187405) (lf 1116994970223067194) (lf 18143888187405) (lf 18143888187405)) (node (lf 57730333745221) (lf 8560289140584953397286) (lf 57730333745221) (lf 57730333745221)) (lf 1711434936395595836) (lf 9328869448)) (node (node (lf 401447) (lf 5903624711100845686792) (lf 401447) (lf 401447)) (lf 102762974708232082422267924) (lf 3227973) (lf 1053941275965161500))) (node (node (node (lf 1155211) (lf 8633895980591412068404) (lf 1155211) (lf 1155211)) (node (lf 12282388643) (lf 7674512144379207122956) (lf 12282388643) (lf 12282388643)) (lf 1892455) (lf 100064618266652)) (node (node (lf 14161240211) (lf 864791189650931766) (lf 14161240211) (lf 14161240211)) (node (lf 1441187618913386528) (lf 7305658338692754096160) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 16040911055) (lf 963870385144250422)) (node (node (lf 1302683) (lf 1116998268757901376) (lf 1302683) (lf 1302683)) (node (lf 1053955576127045770) (lf 8191291225207982391364) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 3326217) (lf 131950455947348)) (node (node (lf 1400875) (lf 7453178234893030866952) (lf 1400875) (lf 1400875)) (lf 122609976631495) (lf 3391829) (lf 1116994970222805020)))) (node (node (node (node (lf 1138821) (lf 810742495758942252) (lf 1138821) (lf 1138821)) (node (lf 96768634421388) (lf 6272640657369000624136) (lf 96768634421388) (lf 96768634421388)) (lf 16711885015) (lf 3408225)) (node (node (lf 1302667) (lf 963869282075738164) (lf 1302667) (lf 1302667)) (node (lf 12282290327) (lf 6272586620770541846548) (lf 12282290327) (lf 12282290327)) (lf 62129454243913) (lf 94567328809004)) (node (node (lf 7896026205551422750854) (lf 963870381855916086) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1459205866317692932) (lf 7969786163542802956324) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 974965) (lf 1035930178205564986)) (node (node (lf 12013854883) (lf 136347495694408) (lf 12013854883) (lf 12013854883)) (lf 14027448523) (lf 3490077) (lf 136348770959450))) (node (node (node (lf 1409392645) (lf 864785692092792876) (lf 1409392645) (lf 1409392645)) (node (lf 16040452263) (lf 8560081958509419560968) (lf 16040452263) (lf 16040452263)) (lf 53332690018337) (lf 3408241)) (node (node (lf 5435957257) (lf 8486466143189543338036) (lf 5435957257) (lf 5435957257)) (node (lf 12550824107) (lf 7305631311597431685142) (lf 12550824107) (lf 12550824107)) (lf 131407411962059) (lf 98960878764043)) (node (node (lf 50031738724379) (lf 9150639002936354357302) (lf 50031738724379) (lf 50031738724379)) (node (lf 48933166964805) (lf 8781442903887011250214) (lf 48933166964805) (lf 48933166964805)) (lf 7986798679) (lf 105562176749632)) (node (node (lf 100617059360931) (lf 1071947978631921702) (lf 100617059360931) (lf 100617059360931)) (lf 16174948497) (lf 3359035) (lf 819749693805658140))) (node (node (node (lf 581639) (lf 8855401020266358947884) (lf 581639) (lf 581639)) (node (lf 1080961229026328720) (lf 8560262102494514708488) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 15504007363) (lf 3187075)) (node (node (lf 1543675923) (lf 8855491096656953032756) (lf 1543675923) (lf 1543675923)) (node (lf 12953542815) (lf 8560027925209495666714) (lf 12953542815) (lf 12953542815)) (lf 13503516619794991923246) (lf 1116991671687872523)) (node (node (lf 10478020865789331144716) (lf 963875879145504832) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 48933703852041) (lf 7674728336952530599984) (lf 48933703852041) (lf 48933703852041)) (lf 3195139) (lf 131950455947336)) (node (node (lf 860199) (lf 7674512142180183867400) (lf 860199) (lf 860199)) (lf 52232775721031) (lf 3260743) (lf 864791188308672540))) (node (node (node (lf 9887580933094851559428) (lf 837768491569725492) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 6863008549520194945170) (lf 8781316788803793485836) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 108203214782563847118798886) (lf 105557411463179)) (node (node (lf 46731190509573) (lf 8486367065097252634678) (lf 46731190509573) (lf 46731190509573)) (node (lf 4765294659) (lf 7305793446681575456800) (lf 4765294659) (lf 4765294659)) (lf 62129856946225) (lf 100064618610742)) (node (node (lf 1826975) (lf 9150548936441364922432) (lf 1826975) (lf 1826975)) (node (lf 13624713357) (lf 8191291226307494019142) (lf 13624713357) (lf 13624713357)) (lf 3211535) (lf 136348770959444)) (node (node (lf 6862972516324592599178) (lf 6125039683181291503624) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 999917878962176198) (lf 3539285) (lf 105559156588572)))) (node (node (node (node (lf 1204359) (lf 810742497369554988) (lf 1204359) (lf 1204359)) (node (lf 7449485359) (lf 7453232278088559411208) (lf 7449485359) (lf 7449485359)) (lf 12765696389844703002650) (lf 3514795)) (node (node (lf 1433735) (lf 1053941275965325364) (lf 1433735) (lf 1433735)) (node (lf 532535) (lf 6272613642368306118676) (lf 532535) (lf 532535)) (lf 7047274569) (lf 1053936880133685292)) (node (node (lf 10805764233) (lf 100062001315894) (lf 10805764233) (lf 10805764233)) (node (lf 98530627489893313900199942) (lf 8191327236412815376420) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 974899) (lf 1116994970222805003)) (node (node (lf 1351717) (lf 1117010363385823316) (lf 1351717) (lf 1351717)) (lf 13893198023) (lf 3277089) (lf 136348502524000))) (node (node (node (lf 10000343173) (lf 8486367059599694495788) (lf 10000343173) (lf 10000343173)) (node (lf 7583703085) (lf 7969876220142187741192) (lf 7583703085) (lf 7583703085)) (lf 1585320401457315872) (lf 3359091)) (node (node (lf 9731940489) (lf 98962489688116) (lf 9731940489) (lf 9731940489)) (node (lf 4362575931) (lf 7305793441184017317910) (lf 4362575931) (lf 4362575931)) (lf 130857656139978) (lf 963869282075574283)) (node (node (lf 102265185853578) (lf 8633941019886220738618) (lf 102265185853578) (lf 102265185853578)) (node (lf 57729796874311) (lf 7674737338654227218470) (lf 57729796874311) (lf 57729796874311)) (lf 13872496543863466164312) (lf 1116998268757737479)) (node (node (lf 1035923583015338118) (lf 5682227753418909384712) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6107603027) (lf 3506491) (lf 819754091852234780))) (node (node (node (lf 1630343) (lf 6863008549512073887796) (lf 1630343) (lf 1630343)) (node (lf 3691421747) (lf 5903624713299868942348) (lf 3691421747) (lf 3691421747)) (lf 15638225061) (lf 3416479)) (node (node (lf 10134659219) (lf 837769591081353270) (lf 10134659219) (lf 10134659219)) (node (lf 1581231) (lf 7969741122048971030554) (lf 1581231) (lf 1581231)) (lf 132507192090799) (lf 864791193073483830)) (node (node (lf 6375612447) (lf 1053947873035092032) (lf 6375612447) (lf 6375612447)) (node (lf 99135754527527676485861384) (lf 8191327243009885143088) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 3350935) (lf 117656804573268)) (node (node (lf 303113) (lf 7231799291609604079624) (lf 303113) (lf 303113)) (lf 103367511432038939215151126) (lf 3457353) (lf 100062001020956))) (node (node (node (lf 253969) (lf 8633913994989921583156) (lf 253969) (lf 253969)) (node (lf 93091568025196665124454420) (lf 6272586616372495335436) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 128108608643239) (lf 6040027147)) (node (node (lf 12147925125) (lf 100061195862070) (lf 12147925125) (lf 12147925125)) (node (lf 13356277955) (lf 6272640672762163413028) (lf 13356277955) (lf 13356277955)) (lf 13577312605488510992464) (lf 1053942377691824182)) (node (node (lf 10625756967207516225552) (lf 8855473088855513284672) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 114362766885004) (lf 7969930299621600002122) (lf 114362766885004) (lf 114362766885004)) (lf 3326223) (lf 117654187327499)) (node (node (lf 8633913991695749628042) (lf 7674566185375712411656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 999917328870719638) (lf 3473751) (lf 1080969471201902620))))))
set_option maxRecDepth 524288 in
private def p19018 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe9c1964c1984ca0a0a2b5c0d1183100c6018834d00c215ac03b4c3389d6154a616c017175130a622784648b3f136c261417d8b3e05f2613c22d0a12095a610c05b185930760bb82e898370b5c0544bff845605dc6134b8982ee2e225e2c43b075d2f0e26e80a8976f037c08b4baf8cca0aba5c6c2930a552e2611c8bb68cd3117c295466784c20aba332cb990cb5198e1ed810e8cbf0e9c5d2465d85d2196611c85528caf0bdc19045818b8e153a182c6010b010c0e18283030a5511f602f847c8abf0e2c2af41a381fe068a328c38d17fd192624a8bc48c8f03345d74643971a2e22031c05f00c518f602f8c288c67057460e4631870a3082315c357178501860288060896b151c25a441d8a9210720f9c06b03e504ee034813a8643015c190436380da0d8a18fc057063d0c9602b83248647015c19141b580aa06d2087c053021d042602981088217014c085410d80a60432083c053020d01de033807684ff14c413f43cf8a5e0f3a1e9c52f07a50f4629783d0879b14bc1e6436580da0d92157c54b055d10862a48420883f152420f42b58a960ad2159c54b05650ac62a582b0879714bc1e546298ca218a22fec6510bf916d632885b48c3f197c32145598c9215622e4c6571835155632b85548b8f17242e345c18b9217022d9c5c90b6516be2e485ae8b3317242cc40dd8c3e037230ec61f0c39182630f86088c03187c30045f58c3e17d22cbc61f0b2d189631e862a8bbf18f42ef46138cd218922e1c5c30c6518462e1861288971844225462f8c2218c2307c62f0c1d167e317859e8aaf19642ab454f8cce153a322c6650a9d190e32e854e8c47198c2a745238c8e148a2c0c6450a45156e32185228897188c22540dd8b020372009c55b002515662ac80128aaf155c00945558aaa004a605c05d181530462a48c1097a301cc5e84ba180be2e820dec05d0379071602e81c4838301740e041bf80ba06fa0e1c05d038507fe03981fe83ef01cc0fb41f980e607e25cbc073172d07f603981fc865b017c196411780b6045a03ec06f00f92e4e0388b92827b01c409e414180e20502197c05f065d0cc602f83308657017c1954bb9860e2ee2618c45b005d16b631e85ac817f113c262403d807a02fc5d4433380be0cca518c1cf03aa28c22f2c5c30bc930be0208baa985b059c0544c2b8042006c0314c2981a20e640544c2781a230961cd80a8984713ec1d845d198461742607c5a30acd157e028806d0abe307a2c6c58d0ba52fd6607817e8bc303442bc45d58cb217822bcc073044e02a2127c24f0151022e0458bf5021115d604585750af2195c32485670baa0184003831e86df01d41b74ba7974e0eca2e6c05d045202a22b4c5690cb2173418b4c238cae172e2e58316983f0e0c02882fd183d30860288c1f86820c822bfc57f011530760288108983715d404546418cbe19042914c198a1a096260bc50d04ad15de009808b0aee155a2d3c6110b4d173e32485ce8bb7170c2ed4c158a120962609c18f035d15c604882528ad715ac2b84c118782109420f4bef80ba2fba2dcc65f0b71303e2c2859c981b12a42a0404780de030c1078046981708a40de4c098a9e193432f865c8b4b18f42d243f787fe04841fb45638ac617d25f7c22917dd193e5e6843e8c0b197c30245ef8ca2193a2bec57d011516de32f85ee8acb15942db4bf385e603045f9465b8cb6153a603c39d015115ae324856a980b014c0458bf5021d2e6633485b68c7f148c2a78b990c7d1986330854e808f011c03e455f8bb6022c2af857e980715e40454c018c9217525ffc2fd07b60c925fec0d90af52fee0208ba297f301045d44bf797ea022a2bdc57b01151616324858497eb161432485788af715ec5df810697e701bc5f9458d8cb216322d1c6570ba115de32c85768b43022c5fa859a827f01c409f45878b0e18bc2d041fb80e607ea2aec55d0b4518b632f862c83f708c40fd4bf58cae15d25f9c04500f92fc602e823517df06340de4bed80ba08d40c681be8c7714042b0c5610c752fae00e802d035d2fa60218ba2828701c40a14199832e066429545638ac619525f3c11505312f96299849b0a7d2f8e09b815297c314dc18e83dc8b8b09941424191832200ba2b2c5650b892f7e21f852f077a18642f883cc97bb105c2a14bdb84ce0a125ecc3b70a2517c632885f0895712ac2a046038cd2180a5ebc0cd04a52f562f685f98cd217e25e9c251049202a25e8c23103ed2f3e29f843d179b193c3288618979714bc20283bd07952f2615e8073031e08c40fc4bc780ea0e7c183836e978b2f14526833f148d2f165e18a51068629125e1c355067a292a5e0c5d7177f18bc2c3447d865a11f42954bbd84ce0a0a5ddc09b014200ba0c8c191032614aa5dcc05f073e0caa5dbc3a901512ed607283c687f314941fc4bb382d610ca306c6570c192ec61cd83b8975f09645d6c0a303092eae02c80c900c52ea602c8062974f174432b85e6834703f40d1802e974b017c17f832c97470164065806297430e641954b9f87860f142948283173b06b40d3802e9737153c3018b998cd2196a5cbc19503ed2e56103854f0b5a18f43314b9381de04f25c8c54b04c60afc1574b8f8a9210941e0841c971b2e34205840d12b52e364ab841512e52e2e205840d12092e264bb897d0812258a29fc52d0a7d) (ReplayFast.packedGroup 6 0x19cc5ee807500e602fc3c146738ce619f45ee86988cfb1a5c039807103e22f7433e813715b20a34558467397ba1dea320c1b31889110e2788552851f1a5c1ea809b012e10cc335806500e20a3c33d876b0ece109409b8ab3051a2b82147c66b0ce60b0c2a086970a8610041ea809b012e10cc131807500de0ef414786410d021e2409b855308860ac41bf85bb06263142320c52f058612541ea809b012e10cc2a584250e9e154c26784ad0f2213341d689b28887026c04683df8a0e0ee2147c53b04c6019404c808d00de01cc038869b07be0a345708b2503e2080c1478b330d42095a1efc3bd0a5e152c046807500e601c41ef8ab3157617ec0f882030c820a3c55e8443184e131a34dca79051a2a4234bc099004a06f2339c2630d3a19b434b869b058a04dc1df8425083e3284305466b8b661c1c379866b0ce51a3630e843e8cd704dc5ee86f90d1a3274161854b0136025c03884330dde30442128609136a19122d9c5b305461be21e4c2630586132c1e445b38b660a8c375466580ea01cc05f45b38b66104433282a3013200940de807500e602fc161852d0a96327437f854f03e216bc33584a50dcd19ae59381cf0392081a332c07500e602fc161852d0a9612541518c9d0dfe187c326853f0a3e06722fbc263033916d629382828b670a8c346452380de01cc12682128a2f14b40ce43c983e219921c6c073152e0e340a3814b153d0e3654b806f00e629940a28a86851f1e343424157877e0f3206ec5b30bed019604b8c8f0dc6008c08b854b17ba1a2c3838797058a098c09b82b10b7e170430480650a2e147429c841f0f52108c2a984e909c21ebc3d984c90a9d019664786e3012e008c08b8bdd0d160b1438382630f2e04dc15885bf0b2e01bc039807100ca055c53f80dd14f60a3c352829d03521b62147c07500e6326a06ec0f1033e09f414486d880cb323c37180970046045c64c8bdd0e0e098c081868b058a1e5c09b82b10b7616d414785bf0b2e01940a980970046045c5ee8071039e075406e82f3023e27b206ec07105e2279c0918c3d15a22b341e4877680cb323c37180970046045c64c8bdd0e0e098c081868b058a1e5c09b82b10b7616d4147807102f2053c032829d0db2075465189cc80cb02b437180970046045c5ee868b029e323c383826302060b143cb8137056216ec2da828f0b7e18242f885c10cd6152c03a806500e601c408d8c9f136227ac4f7822103161ddc1df83d10a46037420f82fb0072057c1c68576993f1b8c3458c8f0e0e098c08182c50f2e04dc15885bb0b6a07541474c998dc6008c04b8117193e2f7464c4c9f8046025c08b8bdd0e0d326e0f88acb817e1eba4d9c6230ac213fa332c54b00e601c415a89b30cc918ee31d8622952f01bc039807114fe2b2c0a78a9695cb113429546e38dc632920cec54b05860672371cc8f0dc6046c08e8c9f026e01c464d46e3991e1b8c572478d826e1e32572cca9058a14b42a5854f0b820ac409b8c9e8f5707c457246e38dc60a8c65546a180ea01cc2cf469f8d421eac266869e8d43132426586a0995701d40378073193a1a34109824d0e0602fc26486fe8dc70a8c15586e2995309741318261050a1aaa653c2a305521aaa64dc2a3193627c404c802500e207540de8ade994b0a8c3394ca3851230bc1794ca18b820ac264fc2a30de5327603a8073099602fc37f4c9b8dd6104437c429b8e0e1d1414d86d899330a7c3a24c97853a1b6264ac09b011a0ee2649c5610c451e2e3c5866098ab31541e54c9189b6144a647c6dd012e008c08b8bdd191b0a8c3904c8b845e06540df4c89819a08a41788252975f08a4643419d899607c45d7419b833606742954c87831a06fa642c4730645320e06c808a990301b41c685c8815f02bc05c89c098ff033463ec169015131ee0b580a898f30e9c1984c77844e082c63ac18f03ed28de63a8a3703aa2cd263ac1e7039e07945134c0f981e0c7a639c0cf018229ba2e1c341064516a62e185a898e3122c0e24c6f84560ba230ec61d0c8931b60398231015131ae06b80d914b9022e029808a98d301340174c6788ae14aa632c0a7012a30ae61581be98c705b4073811698c30fa462dc3a506612fde1cf8c5a84b705745fb810c84ab096c049825498bf0ef420183cc98bb06a41414c5b860e0cb262cc6230ac2141262bc52708d531562fa864498a7099c15e4c518be20f2a627c44f097d30c62cb86449813185c21e479b88a600ba3c5c5f107991db60d48bbc8e77114c61842b3899e154a127c2b30f35091e123824e89cf139c054471581f2055a159c06900da0acc3b685be8d07093417942b38d0601a403682b30e7605542c986030e2914662568540856714642a682b28edb182438ac78b18961db22cccc090a7d0ace034806b05661c5228cc683189e1cec034806d059605542c985990c061e2c2a484210a32153a627cc4f0e2b0b6438a4c4f989e0b143414c4f8a9601a403582b30b82153c297876c989b098415a415580d2019c165817b02a9312e1df8420989301bc06080a8988f00640d74c4588ee156e312855a9887014c1ed86511782043a620c455097d30fe01a833b0642303e6078060987b032461dc043175130c6228802e87d7045c1f5813488bb0f54217430b88ba30c2184c30b061214aa61cc399065930de2728552986b)) (q (ReplayFast.packedGroup 6 0x102c20a8986989b313420288b48c930f14295462b8c9218aa646c2a310d518563018614990b0e8c2894ac5958a04ca2c0c58105dd320e18e847498ff03e462f4c71863606ac2354c578a5a14bc45847eb85820b3c3f5425b80a6096a30ec17b0c391ff616782c70ff91f063e08875058a1f0a628c7cf0596223a626c40f0806225a621c195045e07fa61fc0e10201305e20784110806264a5f1c2c1059e0b1c3f34bdf8a96151c43f47c185960afc3e04bd591b22ede151886e972f103c20888a287d705d41f546ef816e1bba2afc16518850d4e05b855e868f0b145f14163868e0d4a09dc16302752d1e1c98c84968308ac63f40b181a2305a018c0b10061194602b865080ef05c409e4037806e01da057c0b5015d2cde11b8c7080c703240314af985822be254fc47f153d2c961178b9695f301a40358c4c95ef0e8c2a94ae1981a093a56cc229038515d62ba8001001a303a568c18d03812b3e2278466959714a414c4ac5976e04d255ec3a3046612ec2784abb809204024e6c44d091919264e6864893df0af41058bc88c572734528862b14ad27364f789cc956711640174ab1890230d2555c0ef02852a9622d836b097d0c3e03a805b052a0664295830f005d2a7e2928199152f08a40df4a91811e005403e4a7980b629e419d834115812a2e19a8a4e950f0efc1e54a838b6e2f2a30ec61d088129fe0ae80b9011529ee5e0832493ff0f1c29540ad82ca041a03bc14f015a01da4fdc9fb13fe0cd44fe4a7980b601644ef833513c5292e22684648ac7158c29f4a438a520ffa1adc343069e28ea1a9c35316ce0d6c5b5435386a20d4c5be434786760d1c1a28b7293df0d141a08347170527b652583371485279619b8a2e93ab177c1af49cf95ee0d0457c49cd939a0d5c1ac8b7c939b2dd41ad8b789383175c6008bbf1806002408449bf889a119a4dbc52507f51ea6257844d08d51e963d28acf02962a2a3d2c14f028a2a0a3b7c16119051c5e04e801f02791b46080812c8d6b1ad44e789bd028e273235ac6b51382052c4f346b5829e05144df4587936e1bda1e7c6b5079e161c3688737075a146439e46d18e2e1ad42a08587054a1b4437b83ad095a1c02368c6b50b0e1c0c36483ad0a321b4238bc6b50a820f3c2c3829f0e6e0eb4256873c8d6b0f3c35a86e5053e1c9235ac703079e1c5a33cc05f00b601644f2833f13c10f3e1e785408ad300d42b48060879f19e42a183cf05ba049c4f78587095a150c20b87a90dca028404f809d011e01740ef829d0d6a0bcc12b843303522c321e7c4ad095219e407885430b0e105c4ea83cf0ed20eb43b743cf8a8610042c387a5075a0f3a4eac587069a27b2384c3bd17c10f3e3be8799077a2f845ea83ce8cf319e42a184010b0e1c2425484ad082e27541d687a50edd275602f805d00b21df43cc831d154a07544ea47a58f3a1e943c283bd17c22f5462f47098cf2150c200805b00b21d443a38417025a1d2c0bc8bde8cf3150c200805b00b227bc20b812d02f2075453d87510e8e19e453c852f0d6a2f6c14487090a960b1425681a90eae1a4c266868c94f7161c050809d00be01741a08433168129e63a380f90cf127be2a184170b0e028404e805d00b20b7421987a9144927b62c3805f00ba016419a8a1d05ba1ea24f5c05f13d60d041a68aaa93d7017c02c89d393aa0cd44e949b7875a1c023d4c4a9095a1ea436983ad0e0206cc3d249b585ee30fa3d4c4a90f5126c636f82430e01071e0e381cb14691b4e37b81b30f31161e3698542821f06d42c3810e8f531b940d987528f2f06a43c4cc5705051c0e02e805b0dff099414c46d3882e15043c485530dfe1bf438182dd00ba1b4c5a347918676289a3c6c44d09211e26050809d08651e0e02e878303ca077c580478380ba016450c81d914051dee02f8059039e1d9e0ea8a2e860b14dc1828be08e370ef438ccbe1087a17e430a46d3813e023c02c81d5095a1b4a38bc725054a1ad2381c6e50dda1c5c381805f00b2075452247178dca017c02e8b3f0e070c7425486fa8dff017402d85530dfa2d1c1468ac48dfb028404783de8de7006c0de46ef8ada175c1a0831f000f001c03045e385ee0cdc18f45cf8b9e178a375cbbb06591b8e2428c868dbb06640de413b883604ea369c1cf04b228ca06cc16101b2043a2bec05302ca15f2356c30f0a551a6e047808d0602012c01746998b7e182420f469780ba06fc01280a88d0313842a9427780ca1a6434d827700ca1bf435686810a9601d40378073017e19ac37f82130d56132411d8531058218ea13bc06504ee19ac14e86ca84ef1a0413180650d321a5c34d8099004a06f42a58523013601d4037802300e614e40d980bf0cd613c410a82770a82117c29583bb0da6134422289b718891b4e14e86ce8d37148c381866b053a1b4a34bc69b0d2d1ab603a8073099e134426186fe8d371a6c032469d89321ea234cc0650d321a6e3358ca68d3312542a0869780ca1c1c3358c968d031b7433e829d0d5919f6032866b80de01cc0d4821480cb019436e866b191919ce29482828cd7019436e86970a8212b425487170d1e026c04c808d00ea01cc38d8257047e06cc59680bf16461c6427885b389662cda1e4c539088a18fa032c5b300ca1a94335807500e61e5c345813707922b2a147c4010a850196147866b00ca) (ReplayFast.packedGroup 6 0xe442f14701819601640bb8c248d870e2c17e831e81cf039c03b466382ca198a35cc44f0981158e2b186b90d861c0416e87688e031b0c2b186b9054a1d02361c2a90ac51af626d84c08d73158c35e86b9053a1bb235cc6270ac60f3c21185410aa61bf435c86bd0d86133c24a805f00b20a743be85f30ac21b4c25686fb0b0e1c0418e850303ca2912361c29d0dc91af616e85630d7a0a9439846bd879e189c21282a50e691ae614e86e905ba0a9439545638d72016c02c801f002a158c2a084190ea1158e31386bd15061a9c29d84950d86158a3cfc1b308f5158e31386bd08061b542b1879e95071af431382dd0d5e0aac36a86c3879e109436145dd8b6e17723cfc6bd0c4e016c02c84190d7233c4098479d826e304206dc0db01ae0f323ccc26105820ac23becc5f01f219ba3b4c29d0e09193e20a864f17c91d4608081308c4f353c3cf85190c4d1cde1ed80028def136c62746c9849a1442313c6f70d92189c15486d30f3d1bde31386d30f3e0a8c65d46d3889a017c02e8ca48c4f3534267879d00be017402c87990932353c3cf8d4b0a821cdc16e86f70da614e45ee877d0dfa1d443b4831d143a2cfc23d834d1506189a6a7c2ab0546353c39b4d4d9a9a33843cf82a31a9f0b7437b4ce199c20f3a6a6c7371a970a9414f86c919771c0c37b46ef870a1bba3daccbb0f690f262a383c88af7014c2bd4c0f841602fa4e0c053138118ce1a6803500c1000e3778341177e18cc0088003181d1dbe034876e9a9301040c84d478352085a6a2c0d105e523e608b826b0509139e15588f889cb13942734d4385c20b7c0544d41873a154a69fc17b087d34f610b8215048a07fa687c163147e343c52b4d3b99f6192269cc419025d33de0888298932f265c67b4d3788a606942334d3587860c42699c463062134c665c88c69a5f06345f34d2d85522222691c4df1a46144a103c1f1040d34ae24e895c90270afc40944d989b2130228fc51f056134a614f882c9a4f01c403982bc9a3701d468d4d25811a02641294d1f814e347a691c227045a1302690c22703ed15c605185709a3f02541294d1d831e07f25cac1f11729311e0148c469a370c040174d19821200242e44ccb9996247a333c2c10ccd345e11881fe9a0334044124d0d896607ca4cbc997082a343266fc64919bd315e2988c569a2b2f9c689c235037d34461d2832c96b30f6c3b74b5794662d5c19d8b589a1f0ce45234d0d91fe2414208890c9a1733ec2954d0985fe1baa683c2ff19fd0676130819c9a0b0a944bb4d0385520aac4424d01910207c446c45b58b6a119a67fc26904d600ba67dc26f19f533f61f3852a99f709c40174ab996560f6c55c49dd945e0f6c4ee4ac1846e06fa55fcac1157d269e1e58a87077a269a67cc3c504e214aa67accf512dd33de60b8914933b26744b1896f081e25f24cec99d082610444ad457580ae15d267ac2a5116128de51b81eb03ce075c50c40e381c603942954ca58952124260dc26104be2392560c2a5055225f255fc8cf0556222a4c7c861131e3292430c2a910c10b5616a8c1a93bf2b044ef8341157d314662888d899e70bfc1974971877e0ef44b84c8389a2320a20fc41f0cb52ace295845788ae2aca633c3c318cd33c60788c5e99df1a042888bff0a1d33b62188552997f17e43254bfd97fa32fa23bc4450a7213440d9847699d70e842194ce987461ab41b74ce7846e1b72672c29f1229338e2678ce18846154a66fc3c3173933760c78bbc98130a8c413441d98121072280c23f0a01336e1e1852a8c77090431d4b9b9736335220fc603083d18d621183fe8c27184c31a45cb8a6a158c5e545558aaa172a66cc44d08d1335e43582a3119d33561df841e99a7147462a4ccd863211aa661ccc311260b24412486185460aac4304cb1847e316260bc92f081e24324cec99d12d12e5e24e889c935726ac45188cf081e22c24d5c9ab172e32c24d5c89b082622a24cec41512a9265e48984131209263e14e8ccc9313016402d8132930f262460b898719a526264c4898f132d26264ce89a3081a26224c7c4070826263a4cbc997080a26aa669c99f08122632668cc11084a302257bc3a115ed12d622284d1096932966528892999f128425288a084eb0254219427384e609d40174ccd854a23f2665c3c11231331e053843297fb0b1c6634b7780a62ff242dc85b0996132442e4545895215124d7c3a70655216e4d784cd10b52dbe1ee85fd0c0d293e5b78b770676293a664c3c10839331e166883c998b08a42884cc3858e0b344214cc188b214aa022c045018601f265fc81f0592222a2ccc2bd046207e21a7c52d0b310d0e1aa834f06862d9265ec44d094e1192655c3bf077a26a23e1c4950a811ed665587b505921f0a65dc2c7059e0b343dd427b84f618fa65cc2a512f132de1ed8a72996b006c6054cb38ca6189423a479b88da119c18d879a9963105444a4c558a5e3152657cbd305e51ab618686ac995b12b42874cab85a20b2c40a4ca9889a129c2334c85872e3212653c4a71399329614f88729933024c04a8c9898a30a944c14bcd979a14fa3fec7fd18a1328e11381fe981318146044ca1854a261264fcbdd116932761e1802e993711342494c9983fe00b41b7416d82da039c09e4c97819e0ee2647c4a914952ab61d6889e89ef13f427b8aac930f))) (q (q (ReplayFast.packedGroup 6 0x13ec54d415b81760bf41c1805901920ebc539836302ba056c52d8a5d024601c45388b89178a29dc2f58c010d860c841ea847318c60ec614b8a6286c70ebc53980bb05fa015c1c1806d0f460c842e98c010baa17ac60183630762134c54d47a3819211bc5fc8ba914c2006c0e48a9714c50ebe05d838308720ebc2f58c010f452a6e2a88a76947f0e0c17e8c01064221d623781d914c22fe40498c8701b11ebe036833f14ea0cd45348c3d14ce25343d78a5f01760e1402b815f0b9221d24a6c2190436087410f8a6514c6353c53b48758f5e297c21c815f066a29a461e8a670176166c3e1c2ed02fd1e8e36183db07ae296c3acc12314e11bce5c48cb68bc70e443d18a728b53178c3ac40bd817a03660e78a62817b003c53b82370906321c03fc1d914c1003e379811f14b6003c53381cf14c604ac5388393018e30ec53483370bc6175c6008bbf0bd601fc14582350b5101fe085810d18d605940388a73046a1c0405e8a6e801f1bcc1c98c3d14d204ac53883370bc6175c2ec8c01177e15742f5807f14c60894239828d036a003c085407f818e01fc14584d480ff031c06c810d14ba056403f816500e2173453982f107420e6c6528a6d14de13cc1d847b38b9a1e363aa8a628de71e341ec86f28f5f0d0419e89bd0de704ac53845a98de62ea226accb5175107ce11181f30b52135216dc28b05b60bc41698a5f1556057463581068f470e2c1c28a6d14de01d4380478d823e296a073c15d02b6296c0738a5c8ebb07944de475997d229a23aacc2f0e9f0724530474588e60bdc1c9832489cb02a42728c370736144a394c729147e0d045b64729866a0cec52646cb8a8e1b2a390c2c705860b2443a470d87de0662375c96f100203e444942c7858e0b34160882e8d9715242a5894c8d4b0e1421d833d07651a7600e832c8d2b045420c45e9876212cc2f485d506c51a3e02581008d17322c5d782148c3b0b2c30e468181162704008831e8ceb19d458781eb140519d60ef81e1144d19b60b782bc828703b40a1434b86962dd214dc66d053619d425287288ceb0aac14d466d8d020a6c291866d094a1a52336c6810a46125434e829b094a19d4386829b0d02148c24a869d00ca1a2c3368c19033e1a3c2a4852d0996079c5ca468b8d02148c345829b002e00940d78ca905521b2a34ec017004a314c3c68d268d17127414d44e189c21a2a340c29b0d0212843ac4681894a0a6a33ac6650ea919b662986810cea0b0c336468f853612943a7468198a60b44162866b0d1d19f615f85808b5730c41a343d198a619f214dc3d10f860a6c04d80270eba0cb434084a30f650f461e887c30cca1ebc3bb829b092a1a7427085aa8d3b1a2c3d987a30136023403a802700e61d7419583b9081e0eb41f48b53170a12cc5bf468b997a0de428743d18536009c00b802500461baa1c6c52709190a6e0f58099004a1254332829b07a21d140df869d1afe14643d787211b022a2454d866b04ca1a9434581f10532046c08f838c9537005c01286d9035e148c54d4d8187a21d1424a8025013206fc51b469d87a21a723a2c4950a8236143a2808d0132094c3358d80950b052c5424d8585ba0a6a34ec4950a821a721e8c49507a215042d5c7b309461d721e8c29b092a361411d86650132023400b8025197a32a4189819f1b0e094c0d7854105a609943d786a50e420a14265820701e216ac57285f107760f443bb4d878cd6148c3e18d829b0b30b403780731b0a32a41098665002e01cc01281af0a32314c3d787210d4a07c40f38a2a9b0b30b433280731afe36143e187af0f661c84352823f03e228aa6c1c6d915370a943a2478d835e149c233469d8d3a1eca14dc78d1b060b6424a8d8318a6150414d47a58f4a2a6a6c2c06f00e6084a6c1c099012e09dc174478d8132009424a81bd0f19360615286d8985b02346164d7f84da349a514ca17096628a2629c07300e2314a2c6c6510b1a04ea6b2c4551ac935f601e812c9af710e40af817e86d30da425f4d798a4601926bbc8bb075a225a682c2a91a0932361548c8c9aeb01e410b4cad886230da2e7c455098114462568cad0b9e14426b9cc2515b214426b8c177086535be2498d6b052214aa6b6c23517e206f40cb82829ad708d436e4d69861a0dba6b3c0e3005d081e16182069acb13a42464d3b9a7600ba677c4e1094e33ba6b1c4e90aa53586274848e9907125c6414bcf822a0fea2e7cbff0aa50c5e29a8425179d0be617c83630b9e0c5a55ec1150261136622a84d894fb142455e414f829e051453e4d5f831a0a5c59ac23503792b3611981fe95132a240f381e103ae2c02544ca890392076459a4a899632073c5874a819502052c0a28a8895032a040a78acc95372a6c5354a95952a298a6aec0cb17432e846adc01d17512a7654c814715412a6e551814715352a5654a8147153935662668c589aaf12cc3aa4d55806601826a9c345166135460cd81f69a9f065424181be9a9b066c5e84d4b81d6045a697c263056133c606482f297eb05745fa810699770a7c14e888a845f065411781bc994b03241148258990b0e7c1838332978b0cf45e24c25846e070a611c11502650ec61c183b0950733fc01780fd0509156e1328d2f1a2911d62ad84748efb321426e84be8ed3013468d40bd817a308a3a8c48517491cd60c681bc8e57) (ReplayFast.packedGroup 6 0x3445d485a10bb317ac53145a181a22ea400e8bfb14c2135454b829714d615be16d8a5a8a1708b460343f581660182003c3410726015c111806b000e05940af8a5b14be08ac27c83f508de142a1fac22b06820e4c1fa850b819a02dc12c812109e629c41eb8435174e0c8a1fac47314c60a5c56c40078726088c035850b000e11cc1fa400780d6088c1c98057016e15fc2ed85c90ace0d04003450b80ae02dc2bf85db0b92159c1a0846f000f001c31844f985d602dc1788a5f02be16842f144d78452095c1c283a106aa29b460f85d90c5e13e453282230966135a27cc3a114da307c2ed856f068202dc1058d5514c10fbe1118d0c86ab11bc1aa89bd07de0fd63a78a6287df175c1aac0bb001e297c616815b14da0e842e68a3f14c608b41aa43b3801e297c0ad8a6d074201d405d887514ce03242e6850914c60d562398a7683bb2fe40ee8a60857317340868a628337032c1cd80bb0336299c61685cd039b2dfc531419b97f601fa0b3c00f0176059c0e980cb0336073409741d3860e0bfc1bf41cd87ea2e820cdc3a507d210ca0b3c3a5001e297c688832b07aa0fa41fa8a7114b6059c531848b090a29dc53a829b033607340e98a6e839b0e240e6419b8176086410f819a83a7032c5f48bf919b107360ae8053016e10ec27c83550bce0eca0b3c3a506560fd452d83ef07aa344405d8b7f14de059c05b810d14ea120423e8a77044a1dbc52e81438572050a0cdca3f14cd059e5bf8a6f071229dc5588a75021b07340e98a61185e299a05dc50b14de02dc05d8a5f033626f40b98a5b02ee29cc21c816f18d60434531828d17ea0bb43aa8a66817b0fb452d40bb821a298c05e85d6816f02dc05d81668ca3003c52f45d783aa26f2285c19b137a2fec530810d15550c860e88a62833704343d141718a160ee20b5c19b03fd02e60528091077102d605c80b502cf297c00789bc82b312140df410d82b20244051816b14b605d40b38a7314be04340b881c30e6a29840918a710e56078421b8a7714ea0e5461d848514d21bcc535417182d6044c52d416b82e205ac0864171814606f400d8091175204320b5c16b08de1944241848514ee29ac1c98091187629a4145832102e229ba190c39305ee0cd419085d702de05dc5df8c6b0cc629ca328c1b90b1729d453d845983ce299a0b5c091014630aa086c0a3137a04346438700821b04340b98a5a821b065c53a848314ee12145358393137a162c0868a7302d611622c5c9bd014606f40c6870088b3116452f410d94d60f6c2378159051604342c58bbf0bb61bbc32886e314de29b419d837114d11cae05181130e6a070c530848303c229d2379c3d70e56183e217860f0bad1b8e1ed832288b326f422c87008ba7270412d806b001a2994192846f191511660cb8a75137a02cc05186e3190e29ac237848314ee0e4c4da846314d1065e0f589bc832b1924195418782f2040c0964105832a2994035818d14c2296c5c2823507b629cc0bb818708de1bcc2e9819714da041453780d103b6299a0cbc095032a065c22c8cc1098235a22e9ca6114b60f6c5398187004a008400d80a907360e845378a6d020a0d4e5d489bc820b0bf402b8033183e0d4c2e981050aad1bce0c68a61004a00845c4848b186e1bcc5354b8987aa00b460a8c3114d52e160ca8a65031a29841ea802d004a00841118a77170a2e2453983db14d6122c60ac3a706652e161118a770436299c61b8b84978f05cc08b4a7b819208a40df8ba90082010c66c474f975e1c060ef8a608bc702dc6bd43c7852a14ac18180eb078d05c611a80cb001e297c0ae8c2d17d22ea43808a69003629cc17b81bf07b611bc0b842db801e297c0ae81e1039207646168a7514c6299c61e8235019213545d48a690bc60a2c00d82f7037e11bc0878a6f0e0229cc1ed817194f60432087ca9f052214ac61e8a6905ee0a2c11a85e30192003c52f8c2d02ba01640ad833514da0c842eb8bbf021a041c16d83db18d632941298a7302e20e84123400f801e29d406381e117f2298205ec10f14c5003e05e800f14d502f6063810f14c6356c54b400f801e29dc063874f017a299a3a7c23905e23052087c0c70e9d002e004800b021d173e53b8393071e29ac53685cf178d30de2418a75012a0244049808d186e26f451f81dd14cd30de24181e314e930c61ed8bc58aa229ca5cac0d114de0e0c1c28387071229b45358a7314ee0c1c1fa89ae970b03244de80d114de024c0ea8a63172a2e140df4b95819226f40ea8a6301262f145358b95037d2f160668a5f019226f40ae806b00a2034453780ab0682000c1ed8d5514e6159c2e4822315352e56016809506592e161c18385070e29b45358a730e1a32125bfc0cb0e9f2fe43a745eb80821d3a2f3c5eb0bce161468c4b5397f22ea4530801d161f2a5c555c1c914c52a5e2428c65065928fe02c80c901511e8e0ea8a62823f048c08f45e1843a088453385e114c917561c88393153629ca08fc11f0f46175453747a3822a0e141c18a6b177229b22eac5d5019604d22eac135022a044c02d8381174229ac1c5839314da29dc03a80a909a708dc1168a63075f073c533407780ee29721b1c30318d1056e0ad833514d230f453381d908c629820adc0bb00ae0e0c036815b14ce253451f85eb1806057c0ae8a7314b60d8c352875886c7)) (q (ReplayFast.packedGroup 6 0xf7a005c229001629ac0df846f017609cc53b85eb136a02dc0598a6f14be0bc42b5813a801708a40ac8a7514f6065a000c02b000229ac0438a5d01da03bc005838107260e2c53b8a6d04320dba005c00b14e6006405b80b514de021453340198106296c00c8a630046057415640238106296c00c8a63051a002c5398a9b0106296c04080d50af60004535801914c611cc267800b14e600ac035806d049e299453683a106de12f42494019846a01844de808714ba03bc0158019003e008c01481bd037e342c23f858a80c3021c52e80ef01da00a429581bf08fe04ea005c08714ba108c030828b0052002c5318235038a03bc07680eb0aa501860058a63046a020c52d8165000229ac1ed808714ba03bc076808101aa0184602806b00da299453682bb188612f42954061805206d423781be801701840e78a67000229ac0458a7708e608ac0418a5b02ca0f6c04080d5036a002c602408b839e299c0418a5b02ca000453583db0102035411681ff011600ac035806d14ca29b41d184bb06dd021e085818714ee021c5318023017608b40ff841b030e29dc0418a5b02c201a40008a6b00a602041c083a307520e742bf8a6d14e629bc2ed82fd07b6086c18f410b8106296c0438a63051a299c19080b5010e298c085800114d6007c01180bb07020e140548a6f0196088a190c353030f021c53183af04560004535808714c611cc0418a5b030e0a340da41878106296c0438a63051a061a0dac00114d6020c52d80d5003e008c05d80ab016e02a4537839b072e29cc2af8a6c810f08d40da808683d30e6c21941b5800229ac0148235036a06f414585d5021506d6237800114d6020c52d80d5003e008c01480bb015602dc05a80a914de299c1cd8397181629cc536828b0abd061e0008a6b0726042e0418a5b00d2058406a80810af5041e0c38a5e80c3020c1468a5a800300040418a5b000a041c4de806100020a2c0148485181629d40f48a66820f0004145808314b600640148ba9012606f40024085803e008c5ff406180560cb4000828b0106296c01480a7038a00161468a62800300041d28a730106296c1c08165073229bc05b80d501020e7c536806d0af5000600c800514de00045d189bc80030004533802b065a0744531848503d229d2000c00514de00ac196801f004602ec00080d10a1615e42e7400580560cb4237832b010202dc0428a7307d229c40b389bd0642041c1ab8a670b122efc085855d0ada298c030800503690c86015832b020e2efc2b683590641021605b802b065a11bc19583c507aa020c52d808101aa05941c38c0500d2002c52e8a6301da02121acc0b50c6607a4534875114e9042e01480bb000208a421541078106296c06a83d502150006115808314b6020406a802b003e008c05d80a90c7a28fc05580cd14de26f452f815d020e15ec5df8069000215b452e806101da03bc1ac847d14e910ae2f58a77091606fa1a9c4d314ed020e04183530456299a1a9c08306a608d453143538106024c00c81d106a5106e51f85d686cb0e8453642ad94be003c2eb422383a226f210cc4b70a5507fe00f8023017602ac05b80a9073a29ba041c083032b298c044c1c9039e07545308a67185e26f2041c11101050216244852a810700a40de4081810229dc04284e901060864043c029037d02060428083043200a42678081188206fa040c083043200a40de80850446299425e821f14ce133c0ca8a6b01060224043808104320354014828b052e296c0df846f091a07fc4de85a1021e29ba0ffc9b5020e29a45df837108c615b45378a61068235520cac085010607fc53682ad032a29da156c02b00522cdc24584b704e20ab20cac219010600a40de81ff14da0e7c042822314ca12f4015827103290ab63248c1483ff020c1b0802b03fe29dc2458c3483ff02142678c4e810b020c10c8029037a020c0428a77044629941718c42810b020c10c80d5005202141ce83a707520e8c5378a6b14e629b40ff81c50516086c1568a5b07b6198c5e086c2855b00a4041821903fe0a5c0e2421b86821ebc4de41ff89de02160418219004600a405d808503fe299410d8a67147e26f40df8273890604ee0f58a74810b008c10c801f010600ac00c802904e602140df80eb890e14aa042c02b055a020c10c80d5005203ac0778a5b06de2974536808508de122c535858d1789021617181c4810708640158019003e008c05d8a63043a08845338a65010628fc4de808504e60aec09d89ef0313072c530413b94c6089453b8bc514c60884532822514ee12ec53684b1010a0aec52e82ad043a299c0118083003e2d0452f85e114de022404380d5005610e420d813b0b221794308836508560bf41ea89af14d50216531821d14ce02ec0118219010628fc4de801f1682297c05485e114de0884532822514ee0224040802b005207fc5e884b904960ba413886490aa218bc2748a7301d6305452d873714d5020e531822514ee0e8c53683a714d60bf41d48a73003e1784537822114ca08745338089010e0214041821901aa00a427581f903fe082c15682bb14c229740c4841b0276163c2c885590c2200cc21689bd087219422f0c22514ee02ec1ce85e08c5f12e429543b1886a0d5c4ca405580a601541d88a5a8bd70e241c9838f14de29ac53680750c79178e10587008b43) (q (ReplayFast.packedGroup 6 0x299c530818d0022002c5344003801e296c00380ab012600144de81bd03862fc453081db03c6299c53a80d1019a12145378a5f14d604140014023812606f2008c18d06c5003e0088115001e0144531400f800e008c0668011000a00cc00785a3000e008c0668a5f01a229bc00883d5015600144de800106820e145a386c3064629dc536846f08e229d453e8a65044215d40af808680a3003c2d1800700460344537801107aa024c00289bd0e9e11bc36e83f314d62e542e14033826a0fb4535400f804600440448a63006629c41f38199001e302a019c007000a26f4011808914c6159c0688a6f0156023c046800106ae00cc3198a6114d22fbc0c6829506c5008e53380d9002204545338007012600144de81db0e6a2982008c0010176045c007c005137a0a5c3d14007800e00143ae4007800a26f4533800f14ea001c0448a63090a1d3a003c00f14ea001c008850d0771004600380bb004629940398010804707bc0118a6d14d600144de8a6f0682001c0078a75017602245318a9f00c217342638d5714ed008e00380bb00ea00462e68194800f29ac008800f14ea029c029805500a215ac12c8a7714de13cc0038a63094e1a2a003c201070200144de81cb14c2082c53280070316008a02ac19500a609340078011070229d4345848314ee0154537808500c6015c1788a5e80c708bc5f7821480af00144de80b3037226d453482d308c634f202ac053001e29d400289bd09ae29cc00385e314c9014e00780a714ea095c00289bd0112298c3808035894e2eba011c1f314e612cc1b240118022298c0078a750046014453b847314d600d4537850d07320ee201ac0230022298c00289bd006a089c129820b031100d605b800f14ea008c0288a770022298c2398a6b08de2fdc536838f00da089400289bd14ca062c259803514d20bfc5d2832f1a22347c539820109860fbc1d885a714e215f405e403589660e3c01a834d05f10146284822d04b1008e0088a6308de003c53a80230a1214341248a7714de08942398a6b017617ac00289bd00a2014c5fb83a514da29cc03684f88047008c11582568047003c0088a63048a008c5378a75000a26f4028805514d60e141aa8a73039629841058a6500d6088427c405588de02ec02983a505660e9c53b405380be014c054402388de02ec0118a7708e629ac1cc863d00a7009c196401188de00143a789bc801f00140cb400d833206fa004cba918ca1a72002c005001202540068a67001e00240028a75021a3194531400f985e30ec66c400d8012025400281dd14e900260028a7508b2001453a829b0176032415c400580c6014c53b800514d6074c558400580aa296c00283db14e6014c54d4005801e297c02a8a5b00c629bc05b807f14ce25341c2815d138200243408a7f04b60cd4008828b14d20c9461d846f0126070c002400980fe299c4a6805514b6018c5378385001e297c0ae80b71382014c53b815b14da0e8c0358009001a29940848325046612ec2c2846f09e216741d98a7308721f0a029c07f14ce25340318a6f016e003c52f805514b60574029838909f601dc535805714e21a941ec85e680af29ac0318a6f00ae036203bc06314de0e2403f8a67129a02dc0078a5f00aa296c0ae805305da059c539843900ee166c2e4806b0012073c5328bf514c60a2c117407f819230bc5d48a61003a01fc5878a6a80ff01542b7406380fe018c0658ba9003a2a5c0e64063929a02d424a802314ee015452d800f14be066c539839502ba29ac5d183db0036010c4e08a690e8a0bdc531832508de174c14581c080ab1d6424a805514de008c53b80eb033629cc1ca806307aa003c52f84370b42299c03b859b0c1a10ba03fc5a114cd01de05a87c280c7003c52f815f033629ca02ac00f14be01540af80e714e5015605d805514ce0324616807700c629cc1d087b280ef003c52f8a6d02b601dc535406380aa299c03f8063060e2a5c2ec407f870e01545338c3d14d201fc07583d514d60cd417b860f063d03ae00080bb022e042c537800f01d629ac52f815b14da043c02a80ef14cd043e52f80bb02be33ac539410b81d629ac00080bb022e047c0918a71001e297c0cd8a7302be10dc1eb80ef14ce02d4176817f0b3a30042d440ef852e1e32075c00f14be059c539815f00ee3574537407780aa299c0648b5280ab01fc4a6800f14be02dc00080bb00ee29ac176816702fe29cc2cd838701d62ee408b8a6d00aa3202075c00f14be0bb40bf859b0c1a059c22e8a7280ff003c52f843b0eb101de09180d9001e297c0ad8a6d001e01d402c800103b229840c68bf9008200bc049830d0e6a0c3c0974057801e297c0ad8a6d0246296c02b8c0100ee299c03f8a6910ea035203fc0590002010c68d818d00fd03561c283350cad01de61782db14c1015e0918a5b001e297c0ad8a6d00ea02ec11a805714ce28fc06484d518ca11bc08740578b3a003c52f812314b605741c28057016e000410f87c3180610e4034807714e5022e3a783a514ce022c199870d1a25022e6308a7106ae02dc01682f5060e29b41c18c8b1582299453b84fb0bd1021e1f58a72806700cc1fa8a5f03b603345334085872e3102040c44f08d5008e0118a6714ea0204065875c81070bfc5584081873a299c06c80bb00c308dc2418696804729d400cc39d01a2) (ReplayFast.packedGroup 6 0xdbc0ea81e51aa62caa1b7c355013e0d4c04782590e4a1cf402f805906ca118c0d48691047e28b44f28a3486cb01643c181c906bb073c503435993b20cec55b435586a6027c047805d00b2096451b435386aa0d4c38182a90d5d0d561a982a30dbd0d4e28c874086a3132426884fe869711541a3c4e909250656223819483b7076c511432189de124a0b4cc2f02d204b2125c24b03060bca148c5270a521244673838c82d708c40b540e584c6098443540d5854a207a011c453031a119a004c059008206345d48023011a024c04a8c8701aa00242448a4b05fe33ec190832a81ab063402080231752024c64382910906121c07280d486730ce41a5432f985e08d417940e580822ea402c808d04ca359467480e500822ea4065803d06fd0bde5b98b7d066a2e0a06ac04117520a440498c870906150406a42bb8576220c154896285770a9415588a281ab0164020818d00462ea40468093190e0a4424384831496035411a82f704da0c0c19082bb1a710bde0c680411752024c6438291090600f46178041035e3594566821281ab04541e3403980720cd417b85d101a90a460208ba90126321c4e683471abe01045d48093190e11fc0c680230196023411a803d025e0aec148832f06060dfa197c18d0082008c11a8d5f05220cbc097434780822ea4046818d00b2024c6438023139a11fc148832109521062199c06916ed0cbe03a852b061a0aea192c3fb136e14a41904323847a090c42e432199b634ea0dac069036908de11b829f054625da11bc91d055623c20dec23703790c7e1e0896681770b1405d430f861e1f5c1518800861f0a7c15587e4860b261414f893885fb0a8c47d42f995761a3c23542ef851e0bbc60687fa85df0bbc28c87fe85df1fe45ee87f50fe61fc41de83ad0e3210943fb42db858a0b043e94009952e12140168009012606fa0a1c16f02850b0e4828929063a2462002c2f303060012112c22507f1008e0118ba88577016401f8d6682d305a4178822b0dfe0ba2072c52b050a03941b142b981a20ee2157c405179617741ae42ad854a200214ac40907821094182428b8b2e17d41a3815702f21004097427f8ac2140a139c29d11dd054e2dd85bf0be2165c304815702a610dc66a40bb877e04dc2a580070f1610dc05d425b8a3e14fa127c41102ad09162748c408473335430a8d3e846b031c5fc4233875a1872116c4c901890076015801d0201089e27b8aa709ea2aa2112cd11136d088e09b83bf04431a64697421f8a5e14c4442421b82f61a3210ccca111b5081e0ef89d481bb037413f416b8a5205aa100c86b082a218a074c0e9178d07fe3f587cb0fd60b1443d40ed81da05020fec5350782109429f8cbf07b9059e067816682a70b3c0a941f3894e13820f1c4cb040d077620b8abc82a303440a840eb852e03aa0e9c0c909a907361008720839711546b041c584ca337a0e1c0591a9106d61c88b5883370b3c38a419180920642008c0110e520d1419e833714790046008819b06a20d24522419b96ca0d5c51d401180222d9a05ac5270169066611a81c2832f152c33e418799a601fa062c187018a056a0c3c0c50ffa061a0c5c49f0315061e28c88d7018a223c46587cf02f60a3c44f83ad0486110431085c705dd059630f83ad0c2e26cc671843c818b1f3c46188ad030e059445c88cb0806031446b8137155a33420cac4490aa9031636686cf018a144416e8bd4818b1b3c3668cef11a2059445c8537032a133c44f831d0a32236424d80c517ca1484329864b0c4a17e423d83e105ba0a34437416582ca2f7446c41959196102444f418b8a760c743cf41898a5e1e2a0c3c2d910fd05fe09b841e82e312bc2324167873a00120b2c2dd176d057624f81b3168500460088b7482a703e40a9415b98a20aa4155888e82a30e740b8414d893211da0a4c261058209fa006c299046a00320a2c84b108a21245ee8847028a15340a480f1029a20c43de80f9026e205c608860b0b8217146978828829b05243de80f101f22f6c40b41498806109462f85ed0b6e180c30b8c110f7a04dc69f883105b220d20a2c403078210940a28c5f0bda16dc301861718221ef42a4852f0f16052421f41458f7a100c29784250a920544608814d028a1a320a8c6090c0a191430b8151087d018603084c082b3156c60c413b97ba25ba044cb8303ae2d12043c089010d047e2418c24821f043c3dd82bf0f71043e16482c30fcd043616882c51065042e02f8d0682130c241954107846a3072082c029005a1e6a077c36f06fd03ae0b9823505d1039e04680970309003e0f8800e81b3039464e40c5881a0c746598be4817b1cec0d4846a81770b142d540b781c204f205ac309065d02ce6bb88b481172e442b282ee8113075c33a40878cea07540e48a12810b00b40fb81fd04662a9203fc411069d01de126851480d7137c5e1406399fe0a1a030c1ef055d015e0248041026101561328be680a7107421e851d1799014603a83a118f500ce18e847a80231ca41a68a46801f132425a400b818a01f2003c5490a5e2e6a002c23918f9000e1148bef031a2ebc12b8cbd009a17140d74001800e00144de80010016000c639400b801e296c002810680071e8c2ea8a6b000a26f41c3838914e629dc245808a8003001c047808d000a26f4000808914c6000c14881e503be))))) (q (q (q (ReplayFast.packedGroup 6 0xa6c1c442d7995a0d4c19242d585ae0b541a9c18306a50fae0518cc687bf0c642324235846a0b7415583ea8423322c108423587e60fd414d8389092a069c1ef81ad04ca08d401583ec87eb30641f9c29b07120fcc2528b9687e70b7414d8389054e129469543ef8a96151c49f400d8a4e00321f5c4a507d503860708bc8842306fc114821087db0f1c11d43eb894225821f3cc8b158213021efc1bf158233121b1c0e3026108d614d849507160d8c2324167826208d409740778d92059c03b43dd87b61452112c45104490f6e1db83b501410f6604a80a503090f3e16780f90311043e08783cf058a0b4441743d782420a621e7c2cb021d086e165821a879305dc05043c784e233da06ec3bd01f203741e6405f826e017a0d1c2650b8a068c14143c385560a8c47643b3877a0b440c443b187860e421d7c4330cb90e9e1288bd8873f024c5d6439d85ba01941c2439786aa0a621cac211042a030c12c4325995a0e1200ac0150649001600a8004832300540c84167802a059a031c01500c502f600a80bc80a300540284105802a041206cc01501b10e4e00a845687230054559406b802a01aa1b1c01506c50e3e00a8768871b0054272438b802a1cea1c4c01519dd0e1600a8d42870700545414381802a346a0e2c01503890b5600a82d486df005467f4355802a33ea1a9c015195d0c2e00a879a851b00542bc427f802a31b2123c015048d096e00a8c48849f00545e941a3802a068a11dc015173902a600a8b9e81430054054402f802a00ba047c2650211017e212823880bb0a943e2405b8846358a02cc1730cb9008600a830a803f15240108959003e0b8c14f890280430b6400fc54b0a92250a00ac01f002a016c1794015802a01640108543024e0a2202dc05b002a15041e78423011e154c6138015079e108c2a984cf003e08ec02c824d002a00841418541092a0f3c2118389051203c4313805f0ef21e3c3b183ad00ba317a02fc01500420a0c2a08495079e108c1c4854308020a240788627084a1d7c3c28157075a017613f85f280b7005402c802105060f3c21183890c4e1d2c212874c80b30d5400a4021802a2f742b1801517ba1c0c12786ed04b61e040108541095a0052010c74b0c4e0284047805b0f0a0ee41d6849700b20a340108463158d016602f805d00b22d2459f835314410d9619d8b3a84b71b4c00a424f802a0f3c21185530a82118c37e80150e060f3c047805f00ba016c36981a9095a309c12786e50eae1d4c34981b3047e2ae2127c015079e00841ed877b002a0f3c02f805d00b6016455c81e5143906be2228c82821b0ef40c4409f835216d2010c05f00b6016453c89df070a2b0a00ac01f00be017402c809f0eb6189c00a8a3706ca0bcc010824f075a1ec428985510ee6118c34380110832049c1c489eb050a03e436a4021813e007c00a82f302f2016402e8a370c4e1d6c050808f00b60eac1dc83730a0e0de43c987730d0e0efc297840f0882185c2db815701e203e409886d5094e313c20c879700aa2f6c14287a70f5a1a8c382810d04ba0dba00ac627013e007c02e8059002a008412d824d0d460e0428683790e2e1e4c043846518521dcc34381af0a4e1eb44f7852f050a132c38e80f101750e0604f875b00be01741c0838303be07540f5834d06822ce4582846316850e0e313809f0eb61dcc20786870e2e007c12d824d1522017402c8383144627a44e2814b028e274409389f68707027c02d805903920e2c4ed828d07061c121c5c09f0eb60e0400f825b049a017c02e8059002a00840d7838d0c5619e420c828d07150e3604f875b00be017402c8463094e00443d3841903660e2e02a87048703096c04f875b00be017402c8381144229140eb8a510a12329c52984730f4d0e0602f805d03be07540f5838084b7189c04f875b0142023c02f805d07721ec41d684a304b6077c0ea838196122d2459f83538676118c59d425b813e1d6c3d88627075a023c05083b9003e017402d805913c6288414682dd0e09093e1c0805d00b22cbc0ea8a32813f007c02e805b00b2027c20c835302660e2c0f281d505e22cc204fc62700b6016415182a907061b9435386e9132e129433786f1049e108c12d809f0df5096e02f805d0aa2326a127c6f1003e0e2416c82850db603c41628137049e17b42fa8b990caa096a0bfc42502fd0e2e02c805d1446007c4c481cf05e228d21c4c05f00b6290a0bfc2c502fd088e162822286cb0d940ea87828703017402c81e507010e1e19d8afa870b0d344f0438385ba007a1b7c4cb0791027615f8d2e803f0274381801e86a70d4c209840d0ebd0d4e3a584070e8d007e1a982ab003e0d4c14f8704813b0d4c00f809d05561b5204fcbe50c9e19340bc85b7070604b204ec2a506a5007e02e805b003e1c0c565836e803f15042568ce10a86105c2a0809f011e096404e801f002a1bf41e784230cba0e140808bbd08c60d4c02f8059053e1b942c389b116ad0e165ed8562870703c40ab436f80be016c2b18635079d0d4e1a986af05521d041aacbdd0ac50d4e39283530e7a028404f808f00be017402d805904b20dbc1aa87030dbe0a8c3a084170e62189c1dc83cf075a27741c0c1cf14410d561aa809f06a6023c12c872500be01740ea81e516561e0c19d846316510dbe04f8353011e0964392805f00ba) (ReplayFast.packedGroup 6 0xbc40a58bed146d052e1788cbd06f2145203bc52300ed02c61808035011f150420c4035822e023c01a8c19050614a40588987083235ac02840b1806a3064141826b178e02c2099c5c5041100d6013808f006a10644c38051031a129c6894035804e00d409985c517b60a141358308826702c408e8119060104962958451032102c6178808f083204ca047c4ad004d021e0e781d50805013602681e5087501f603e8a21067a287203ec34506ae2cfa028c051039e075451a4051944607945984027804e0494197802680630d9422040278062021c0a5802718320a0c1448bbd07ea149c13480ff00ca060c03e8051021611a203ecbbd1832019414185270a5212bc1eb8384804f052c018802700fa0b741fa818104120a0402480fd034e023c05889090546266a058c0b10c5501f6018814b010e12bc0d6845f08c60b741fa8181030601f4104828107e62fc40fe420991f204c20a5c0310a85021e0d4814a80a30a440e0808680630144141828901fe2ef460c820900ca09a40188382841301440a5c28304d2149c5de829a80a3106402885408187030c513405188c610642a0819f0802009c028801f100a26644c8898b077a14bc0d4884d07da08fc16881890cb6153c0788b990b5e2f6c1428209128a09740a582b080a310646478331062e0bcc093805086132f1c0b4429b88d60df469e41fd86fe2ee46748492822f0cbc0924027804e0494197802680630c643c44027804e00c429e8108804f00c414d853d0352045c0138301130e295c0fe81e516c107f664481d51699023e64a82b6804f023c0c182dd006214f40d484af08be2fc40fe8481004e154a0fec32103f9023e08b8300806300c404785b480630cbc0188419011e0c041788a3705ba35b2180c2dd07e905ae1cc82b8811f023c0b58125851200fc0928cf1175105ae197808f8062023c084414585e20fd208bc03108310426141826905122ef460c80ff081e02f418c80650705023e01881a910b612bc2a3898708320fcc0d681a70352118c0478109050a04d4098826b0302045a084c0f1050203f405880111326201c4c683b310a102c61848bbb0211023e2e2826515ca03c407e83bb05a6023c0088807131a101c4a3408f84ca023c1848bba806302c401885408287069c1c740c383d607545a18341169102c61978430806302c42a18c19177a12a413b841b006100e60f281df03aa2c02018c28302d60a0c0a18c19177a09dc13481c104d60a242a180ff024e0e0c179822b017a095c06180d1085a0c040a2803108ae119c34d803888af072450b8205138900e65058a151386280c5078a0908e600e2018c4570d36077c0ea8aeb151a2c245818ad3028e00c2180c45908ba0c0402681c908cf283450a84b31409117622081c91416283c19a8a0888b310fc180845688831104510445783be07545888aff09662c1a058c4a90161110650d8335143903a614280e90259100e5188a39096628aa1ebc09b0806154c1d28d6e81630f5c015c543034e06b40d4822b04ae02341c1802b012202c4178804708be118c2204331808e06b40d381a908be118c178822b04ae02c40468091012a0e0c198802b08830c5c08b812d050214ac186837e887f07541b2c365069a0d0459c436586ca2cfa21cc9c713960cd44e443d785e6069c68983d7087110ee59185b316590f5e2a1826507ad10e61798051024e150a198c41f06620042028c2f317b609dc2a1841b00a110de5168335145d014621682df00a2154a026ca29143d012e025804d051110c62a18129051110be0b189ec8623149c188442d98b631e42a941f183e221521f9c3f3083f0ae464b82f28657124c6b78bef0ce501460938183050a0a24028832a88370b7c2a08c7909e2025457b80bd184e0bcc093828505120cae294852704d634cc11d4027874a0cac0138384881b15446b744078a960b140c443d3817a216a18bcc190b8a078e13281a7023a344c14c406387a6018a0c3c2a309ce0a8c29e899705560e7443080bd05460c5c2a3829b0a5a23d441384cb0c46061c1a785ad06261474299818911ee03c422681f317b611ac17e88dd033e08fc0f1439d85460aac4774317862e1db41ce8406862f0c5c20640bd8cd606a403180ff01fa02f418c841a80c706a414380630a4e33321e9c0f101fe03f420f83d280c706a4335828700c6149c638442b9012202c18e8802842f00f461e8216863f25c418f441f862602f215ec2bd0cda02da15bc29304760ada20dc36f0505104611e8856881f1ea4236440b847e20e210ac2151946085a03fc8f511de23dc299807e87bf132c03f4351875a0d421cec2cb057e1f5218bc2cb05921eda112c44d044907f616c839c820b102c0fe4025804a0412185c40b062d0ade185829388a20f7a0b5c2b702d503a614980e8830f10440c341c58a4a0712045c2bf011502f633580bc835f14dc0d7440d8fae0b44413440791ba0b143eb440389de0e1218fc31f12c90fe615183f887f710c41c243f9855221c21facac502e604ca17ec2ab05f90fce1cd8d4081bf04d406f813284bf097c47442c797c61f020a7ca95029e2a1456441cd858e07344098814830b0614099429b893a0a6c25282350546241a14dc4a1046a0a6c25282a312150f161e2823a87db0fb44cc84cb109d0fb626484cd1099037616780dc8537)) (q (ReplayFast.packedGroup 6 0x15c45eb8c3d1589008614280f101fe03f4010818707a60272010c6650041027604e822902fd01360268ce502fd09266948842846f0aac604405f930e106468e8237061e061c02f8979108625044c181370f55017e672829f11d624bc02f8926845314bc67241fb83f6167a10ec29f125d05fe023897912de20044bb894112fa0c7c297817e822f113c08b86bd1a4631d20b8c17110020b144a0417d82fa0bb407740ed899a03b20becb57043a10da045c17b01150136023804c813b02740b8817d1281027602386610a9e0274322417d82fa20020b9c11908d502762f886090b8208a41288249013a05cc1264251901a203c62f8810813b092412680bb026e0274497424d9352317c4d64249933e26843ce89a2845325244a58c5f12a107ee0fd823102a107e632c84f082a3136c0a841f1898a12fc2768c7480032a0454e8000836b152c2a3895282fb25e44b78173817625f20b8c2cb057e1fba0b7c16f027d05a61b684eb097d054660e855282330c0c4ff411789b60ed46b88552805b10cc22140218042045c295802d1769045e010802f0d5a12fc26284ed03ed042e0838d62821315242a588e3054224ea05bc599014602da077c9fb139e0d341c340a3814607e433640ed859218ea027c07b009d033e5fb865f097d03360678c2081830f6464b40b193f22bcc19d8af0810f0d6455a4085934a07c44a440838a520c42032c083068601945b8833d16d5020e17b833916da0cfc5b3406586920cdc5bc402784ce0dbc0428026809b32ac0c4404b89d633b2023c5490a96253a013c52706de0dac2624003822e009c5ee8002806f0dac05f400385ba02c40018065004e00dc04182f3008e2fdc19283b701820dfa023c0b1000600dc0418cbc808b021c0264003816200dc12680cd00062fdc0228289050a011c025810906fd011600180b1049a00dc02280ed01de04262868293187103be5fb837f08c609da076c0b1049a00dc06682830a4e012c2354003816209340668251006e009c194824f02e603b4144800302d103b6058824d019a00dc01380450212009c1938329049a03341248bbd050614a4293804b0452354426c80ef0a1a054424740b1806e042c03280ed036a02c41428527009605c2058c11900922fdc03280b105fe069c1c140b186fe06a40584119895e0194141852700961192076c10b00ca00dc013832701da0ac2032c07300de314c1098064821700dc0b583d102160a24142804704d6012c1bf83070475042e01b816b07a203b45fb810b008e0dfc17f832d0352095a085c4af02f903b601b802701da0a0c025840e806f009c1e8803702160bcc08c8551074e0fea085c3d1006e042c0134109850202a407e8124806f0f4401b84af04ba0424142425d87a200dc104c4af01fa0ada0c9c257057105f6141810984d60ada01bc027006e0424142828300922fc4178802903260a6c248850909c60012084c0270212057e0c1832482130a4429382f30a120caa01bc027021200dc14280ed8092069c17840378212009c294852704d6099c1488281017a06b4231823b01da34d41b3815f057200da0afc40d000a154a01bc5270522118c69a836b0a5209741758bef008e0a6c61380ab0306103401b814f0f7a1fa44028517100d00de0a3843f13f610e410481c7006e057c0be857285e30a0406c80fd07210b5616a81df03aa2c220a7c6b503aa053a16aca0f03922882158c289050a09ac11d411982320a1429483f68233046409383fc85370e4c249416997b605a2085c2510649012e025810a851b132c1a7422984521b7213bc2ff0cbe0cb42878257814e025412b41fd8a56336c1e241639a1e058c1ad842e828f1e9435a833b150200040fe81471531091632483b1005d08be5fb8c35189d08761a6834116a908264e989d683fb2a8419d8aa281070de428a80830a2500d601a81d9146a2d741a08b5a836b0e6420f407780ee1a0a0a1cbb918f2313a074c22f023e1ae2066cc5300c902c60238bf2813f00c40e7843f145e2d5c19a8a2c80d712bc04f402b843a06d2013c117004e03a4567802b01d202c407e80ff004e050c0c18181019a19940354143805603a405880fd01fe009c17980cd09ba07f405f8143185107f603982d518ed03360668073056d04ce52c81d5169d03a6013802b01d230641418289177a09ac13480ff1af20e0c0998183030201ac55241338d060bcc2848d21019903a625680e90306060420c8133009203f40fe866508be01ac260877d04fd07f628480cd00e6063c14681fd070503a607482f3009203f428480cd00e6063c63b838305aa07f61b68c4e805700ac0138acf004e07f4015828304d20a2407f826b01020e0412284ae83fb00ac14480ff050609a41358bbd1832009c0fe827701020c6401741fd80560a0c2a08527004e07f45dc8481097d07f6015828304d2306459a8527068e009a0edcbb90902313a015c2d90055071e5208a8b149100ae0158027013e069c5e88c2906ea02fa066c4c1098601d4010402b805603340138665034e06a422f8bd1098213141d18004819b009c0668c770352309c35c402b85e631dc013802b095e064627486b8805712a4015414b8296071c50881d1162d052e59881db161500d65088b1d06822c6a013c117006a009c2da40b18a8203a40c084190265009e01380350162) (q (ReplayFast.packedGroup 6 0x113c2608c75010103561de801f054a20d4393872312ba133429b8181021a315407a80fb0329010606a854317ba150416e80410a3212a412a81c11122234c4118191085a0c740d78b1503be07245178b2b007a322c549820516a101062a18bdd0a820a9428c84a904aa07044bf8841085a0c740d081db17ba150c21681cf03ca03cc5f58bed00822872079c1cf03ca2c145058c8b007a2c4c1018a8e81ab0b745ee81730a8212542a1840109e6095407981a3095210b410780d5054a090c45a88c9063a26ec045c4cd0a5e03b432284cf0c02022a107c2dd17ba150c0798541095210b42798255111625ec41e8973063a08fc0d081db962a06be5f58bed165601043b340f38a8212a421683ad09e609540b984950a86100410f82a5048606bc07984cd041e2064410871b084a0842079c16505c603ca0d7c52f1372076c18e81ae81e7152c4dd80f310f1087e2548173043e08a41d684cd107220dc41f871b0463109441d4229892a05942a4854b05c624ea10ec4cd19261402108c2a51039083e152881a841314bc2988894816b02d46798464831b06341f340418082048c1cb42019a260a5c00d80290da1063e0c781c903be27da0fdc52f0a62229406288a9115e22ac0bf889483ef0c6418d835483eb073c5b141e3854a210a0edc8ab054a25aa0e5c1e30a85071644d82a512b507064ba82a5117506de44b82a512ad06d644a82a512a906be45282a512c9068e45482a512d10646121823d1045062645082a512c100e60c48038831f2bac0ea89f4807300e41ae8a02831307640e481df1431061e09b88c6830b14dc0c0418385b6220416787ee82ff05fc1a84181877a09ec086408b8aa60ef4045411b826e046c3cc417f8c2606ba0b9c2e3039905c66b183e9069504c60dc8be680ab015409840f7855603da0b4c3c7005d058617282e709b60e3403f855282b3136c648855302ee0f6a025c04b0709054e031836882a3098412f414b90be0b143df413588b605a2097c549052904960b08332823703e40a941178b72199a087c4130b950126024821082172f7c15383ee81ef0aa444640f3863a21f2075c2ab05521aca070c2a91121037e1548814801b149400640d9826a1a5409640c7848a00bc294832707fd010e08a8131179e010c68440bb89b61ae2054c2a90546080204ec8b3026e1f1a045c42317c101ae0c081830139015661d80c7025d012664581b70729001e00382e3009207cc0038159009207cc003826518ba001c132804901520b9464383c705320b9c16e808b0aa60154142811b130e01446928509056d01560038265053204742e24049800e0994035804918ce015433581a280ab001c132806b00920154592819105ba043c08a8ae518320eec00481c50d961a7c0738c23025a100407881890eee19ec39787710ed61d242968232809302a40d4800704ca02a403580d9009203f405d40d981520364004800700d60b7417384830832154c075807f0309036600382650532012408e811b05ba09544c380508177113405d846480d701ac5f680a880d7001c16e806b04aa099414c8049023612bc51b40bb88c20462054cc19000d01e61078079071902763328062811701fc219825301360e3203fc09104e901262e28007800e1db40038267011601fc003826718a62ef45ed8049031e03642958125089e0382045c2bd17b501fe001807e810b0c8c4c28323010901fe003876d000e099c03f82bd0116001c629809d04ce01fc15e84db03ea313c552837306ea1064289808117ae30bc06f823a813b01fc0038267017602a404e40bb800e01fc6298208816f2fec03240a9835211340718172813b001c5de800717e2099c22681a70a56028c04e81ca814716640518b928117337405b407f97b6001a031c4ed09d6028202fc29f126500861d68cb0800f0084003805f195a35e4192809106a5017e03180bd030e022c297805f02e21b2c08b8249061e132c03f80a911fa05ec11e8196815314bc2fb407f899614bc4a0817b047a1602031c00702a2136c11886b8800f000c003404784c61902003c00700fe0c12003c07f02e2001c0da8047130613244b1896f094614bc4be899d0cc20eb42f88c5900c6021611f8842808f01fc00380bd048606d442d830f010a0a7c297892f121a305c1194007800e113401084e90cca1ae4627823105d2024412c80470152353203fc0070042061c22a84e90216124c35c8c4f04620ba404882590556011c0fb8d4d18ea006c1f28ba9133a052a023c1a908d60ddc6a3400780d601fc182807f021e05fc02f8047049208fc0e08941130223f4400873f0e8625e413184990a7204dc4b7852f077e02ec003866118b218fc07b80f30be210d41d68195150d070603f8249047e017c0bf830f053e33940bd88eb0a5e065a0bfc4cd049101fe03f82fc82130ad462581ef06c202fa03fc10f021205fc25082ab054601fa0bfc4cd046d050600182e8813b13a40ed80e91935008605e8020811733944b7405f843a25f2010c003004209ac04581ad013a050402f409d8cca009a045c26b04d2149c235831b06320dbc5dd8097075d00860018020810b268c4a48915010a022a026c1c101d2008a010c021021e0a14078809d030e261c08b82490996013208bc187126e0a7c4c1409d889e136c0fd811701020dc420c8d230a26) (ReplayFast.packedGroup 6 0x207a00fc01f000601040388041003e000c0374073989e0312020c01f0006010444d801f000601040008bdd00e6218c44a87c500060b6443b8899084a088a020c01f053a000416c88ff120a237c481811b0fb1007e00f804100020a9414e88ec8083220c000829f10c5007e0008075003e0f0c02086e7121a23b403d85410a8602f460688ff092a100420b8829120e14bc03984cd01da043426784d101e2154c4848bdb005e05dc22786b902a609fa03dc2cb0fb1010614f8075008202f441a404180020f0c4b1807b082e25542978041181a2572020c4990082133c268855312be05dc6758c4e8083007c02087f080f700041e1854312c501e6266850080eb01d4000890a80eb01d414e88a080eb000c4b08001053e242a039c07500e6225a03ac001053a2402039c0010006255c14f890080e30aa402ec00100b901be45182a300cb0004431405d921a0a74451405581ae02b2029c001131d01260008007131d005e08f8016808b30d461c850e808707bc05f404185a2087201bc29d125d00be049809105d100b62408c788053089423540218042090c11f88368043214c11e896c803b31bc115809104b10036006840b12e9005e0838552802b02e40f4865c801b090c2084001802a003400082650136026404b808d00ea01bc00b807300e2039c00385430a822ea43328519095209642788697053204740a780450d090056001800d85ba00540008bdd0019005616e8001002a1464006401585ba00040068c0d0002026c3328099012e00b2006c0eb1b0500060068001181a001a006c001000e000400681cb183100362e28001800207cc0008015022a003401082e705ca0b8c65682470142007423582e500f20f6c0ac821319320dfa00ec0f7034a35d200ac00103e6008400a8001004203dc17281bf006e0b9c1e382e307b601ec638846b003a03cc03c8d1706fe084c1b38246803b1af410581608003000413780211a6e0b7400e8029026212ba014c26f1a6e069422984a900920a6467e8542803b00840008015817609bc2298029023100260fc8552800300040108009005e151408a801502ce007407a402f85ba002420b8abf012a0aec1d68401022a0004226802118e233e40638245005e108c1f481f701060a4c0208361092a014c20e83bf19e9002600082dd004201942a28009057501060208d30801315142268c7100aa103c232800905ce0f1c171802f0202017406c839f07b2096c64b837f17720042004c1bb090a002400880890202059c02180d880ab0c64017811101c60152044c11106c501960008c0d0831010e1ec80cc806f119422880de8003008400081151a2a003413882f9006e12bc07b8464806f345413682710a5204540ee8417007a010c0b3803680030b740008abf057612bc4c38419016a01940df8095075a032405b8be90111032607b8162816f02dc207409581c20862032c093014e0ee40328c3b0c55013e1d6871a806f020410a400180420b7407b85430a82125402782e318e211ac079801d000200dc096805d807a2fe46178bfb06fe084c1b58c98806f0e7c1ec8bb3037e154c14c80fb09e10006171816f003a0b1c235842d0802044c090812305ca08045c6830d000207ec68b86cb005a025412c821306f6034c02e8037013e071201bc0c90846154401b817d0436132411380c501f2262a02ec2ef02fa0172069c0d302fa0622069c09f12c10326064803702fa06dc1528425113100de04f80368193032401b817b04362bf427e8af4806f257c4aa895d12ae220c26484450309000617a8135154a00dc607827f099e07bc10680ab01a600041d582ef02160a943e5410b827610f408586170fda045c3e8413b854a1f1c21287c8821710f430d85610486140a000c6b5028e15a400040fb82860dac04140c98192293a027c0f708a2003422f811102460474027802e81ef0c6418d80f280f7113c1c5845f00f6085207ac44d18e20d5412240df88da06ac0b4401b803606ac18d807b01bd03ce0178d13078d037e0408d3c8193071c1a0834d16d102ee22981a508d501061558d2c802b32a408a840f137e0c6c0fb8be70372121400a40218082008416e82ba8043010407a80c9046a008402082dd01be03841c480f70a6603cc1718d03039a02ec0ad810b07bd02ee17280bb17ae0562079c415046a14cc06f80f302b61ed42a3828c81e7136c2a98c4f05ce33aa070c2ab01c1037e15580de8193032402080f48193008402080c9104a236c46382dd112608f4171888118ae22c44d587d3026e05ec11c81970846132c2a984db02b503260108041054a03241c482dd01e632e44c081a101f60b8c08a8941001a33e40a4813a81770b9465682e701420b8c05d4149855a1bac17c8149051616c207dc5310c86341421283c117c217ec3028cc906c20b8c4a08261025e111437b815a8193010416e8ca08177056404280c91845021626d80bb0aa60f8c6a84021808203d40428415075a0aac29684a305ba037c266823f0a0a18e42f7853f0a3605cc0104085808203d41d6804118ae128c04284cd05ba03ca042c4f305ba02146618c590a9234c207ac2dd157d03ce0f1882481ab125c0bf404185ba2f74020851903121504254801f041205cc24a8543080206d40db83bd01aa220c40b889d01da133426784d118aa031418982e505c6)))) (q (q (ReplayFast.packedGroup 6 0x181c2fe86bf0d6e009c35d402b8042181c2fe870f0e221c2c013c42501122b82010c06900da312c5c78760801f1e843c38bdd0efe0f04034806d00061084007860b0b822be4018401d80061b5a00bc791167900560c38880801b08b403e400b836215da004c4451889001e0038543012200040058179000e1504004800d04d603f4096828700c219a2006c0090006003405380a515ee0ea409e82e9189e099c5de8c5d179100360038543082e303421680090006005c2a080a1001a118c5de801d00710036001879704aa02d405c84328013000c00b8553002a00240038bbd18a6099c07e80ff0a86105c2a0802d099e002c03a80a1181a06a41c581a70a5601341dd801f000606a412a846301e2125420b8401013e0eac015800d079a0084013809502f610aa006c5f30b6e158430b850300f210f40068243046100ae05683cd0be61584281823f014620f2004c0070006005c2a0801501420074015828308be0022015c2810071002600380a1000619740528097002a03f407f8283181a06a404c80090d5a07c200ac00b02f2000c5ed80590259002e050801f000202dc049800700162ef42a18289024e030400184170a8202840178bb1013603ba005c093016e001c2a180030002005c20b80a1181a10b400580070a86105c606842d012602dc0018001002e028405e800717b6150c001841701420054077400b80061e5c12a81ad023a049c07e80c3010e02c405c800b015e07a409e80cf13ce27f44fb802b1401033e0e88aed0676074457740c1800e150c00184170a8202842a9865d005a02e407740bd8c8e030404f4093800e150c048c00102522f6c1448bf9012602440a040b78002001c2a18003016e04a40698c3a816f02dc00380030002005c2a08463031d02de0038543024e001c2a08463051101d600080a1000602f405b80a1000e150c20b8003017a0954606842d002e01d406f892d11f6033c11e8b2b03aa28bc0958af302f61f8a06fcc0d0006095403a841701be038c18e829f12e9038e606800301c5037e00180df0366038e14f897e81bf000c59581d903ca2c1450e8bf90252034e049809117b60ba2067c931063a246a00bc017000d030e12a809e802f150400b8bf1177902d604f801e8147090c11e885881431464003409b895210b2041c00101062472046c00104e5009e4aa896d004e0eb4056402780420954227808d095225ac0c68027165e06cc00088ee804f113c0108955011a12a40c6896b035a09543978bfb004e026c04a831d03fa259204dc44f0286336c117409581a628ba046c09512dd022e350808c8047047c0114081892e0d4203ec03b11b501860ba80a0809b14a4051404184f2007c154851900b9006e026800f81c6006c466800f095a01da00dc0e30082031400d85bd00fa232422a82dd05b213a406f80e503fe018203ec00101d6233c071886b008203145ee88b50a7211bc00d85ff0be6226c0a1831d117e1f2c05683c1189a02241f083cd0846040c078855305b205bc0358d7d0f49006e00d804d81d6233a00dc0e30082031400780ad0f9622fc31282dd10d6113c60682d90036232402680df02de07fc44d84990a7206cc09b80e515c601542f8807d033e118c56d808115ba2e8c1b989e9097e0cec267847a8103126431285a5066a0d3423d84fb03d901f622780810626033c1bc821700fa2a1a020c00119ae02b407188bf077e14bc43585471136128c60688c9088a134429c804700630b6406f400f801e113c44d803101d6233c5ee80eb119e0a3c04d88c9116a0c7421680b5119a125c0208bfd1116207c056808b04aa26ea018c89b001e00c456780c305ba03a2061c00f006203b404d8081019e207c05a88cd047e232407588cf0186077c5ee88b5063a2cac61e8a1c818700c40e480ec806302d4466809b119212640078beb045e06340798193185e039c0188463018503ce04d800f17d608bc40f80b5119a08fc46480eb119e000443581b316560c7464f40ed816a233404d88c90932207c11f800f01e62c64076800101d103ce00080b50326026c0078ad901e630f404040f381362324007846b019e000416a886b03662c141a08a0281db207c05a88cd047e026c4648b0101cf06cc073400f801e026e0758c0d119d003e076881f016a233406288c9093203cc06f800f0c5a026a079c0b5119a232424c80f3111603b4062881f05a621ac0a686290c7201e2079c2eb01c503b605a88cd018a03ac46784d1181a232205ac00110d603ac46784ab11922f7445a889b063a12b46b980b502b903ae0008c8c81cf000443540e3800232ec47a82a510d50386000829d1271037e06f80dd1279037e000829f11c90376000800310f60a7447240d98c260532064c0010192031206bc29d118d034e0ea8b2a819b09e402940c9853a24da063c001000e21ca05fc52f0a62219205dc19f01b9015630385bb021100ee00083f8802700ec17d8557002615542258583063a01541f040b790560a7c42040ad8002244c056829d115102b6056800312d102b6000829f122502861f88d4a813718dc03c4037806e233a04cc23b0201008e01181bc812b00041ce4089880a1c2202fc08900be2602046c32509b60e9a044c00311aa000414e893280bf000402f40838552219a03dc29d054622f2038c39b0791010644588cd0482) (ReplayFast.packedGroup 6 0x23447888f5075a1c6c212804c802309e4004400f853a033413c800a80130014004854300160a7400780210782006c212800505460a743e982d900c200aa007c0090a86002c14e82a30fa600242a1800b053a26ac15188b1000a0004007801105b200ac00a82230846154c0118adf039e07540e48ae713e230bc56a401182da00a402b8c3f02cd003e14e82a3062600742f68b9905b200ac0c180151a5d002e00880090a8600040058021001e031c3838013105a14c416c808b11d6067449b401382be1a0a008c00f0012150c005802105520112007c0090a8600e400f800f00760eb41548ccf000202a4002802510ca0efc00883790a8612bc226840f17f6004c028801902d6124a009c00117e100462a184af003e004c207832f149a00440ea84851689004e189846307962c7410385f2801f007c00280090a86002c01080390a92000406380270a62128c1d68067105a00044cb804a801700242a18005000200e400582a900de1294082830b066a043c432400b800a00242a18039084a002c000805d018e003c009801714aa07940ef81d516be2c7c5f78b4a802f032c5d48bf9007e2c7c13e8aae802710942a1800117020eb449c801314aa00f400b851503a600ba00bc42507aa129c02f831d005a2dec1b08cf306fd004e00081eb03ca07545c38b5f1696129c56c400f8012150c000870700ba002c1ea83eb00fe0e1403883a50742003c3158011028a118c01a400f807a30ec1bf400b8a8600045c58031006d0026004801717ba125420080050a9200042568c0d003e002c14e801b001e22dc45280b30d8206cc29c852f077e004c211855303320b8416c84cf10f2011c222813f013a031456e806300d63512009c005087a185c16c860510f2027466a400f853a3034212800d11560b6443e82230f99003629d8425078206cc18e802d17c20d842ff8625031611e4267844500e5002e00b8009095a007c6068bdd092a10040028001017e002c432801b10ce21c44368425009d002e007801f181a2f7417580050a92000400680ad0586246466589290df21bd429b8199085a0b8416c80dd18360b040218423084e10a42a984cf08ea112422384451256018c03580ab00160f8401980550be2269c0ab80db002500ce09c812517ea06c4577400b801e14dc2fd85ff0bfa16dc3128055134e00cc09c83150015010e04485fb0b721e6409b87de801b0004006890f00020b64470811b0fb5003660680010782109416c800d126223a40a88be1005a04bc2fd8361088a16e449a80430ccd003621283c100020eb4668843d0c3217f45f088e7026e1f82004c00500120a7401c800105520a7448a82d911d6046c3f2400980de106400b801b18ae001400482a3001a011600082a30d560b8416b400d892a10042a48001007612bc022800d05b2052c0b24045800203a40b840098802005c00d8c57000a12542a480c711620024257802705b222040c187d302ca088c02d800c8013001445883bf018e005c62b84950a92129c02f81b3018e14e436c82d9064a022c44083a70192098c2678008802f100400285490002023c20b8c57004a017401b8017053a011449c84a3075a019c416804b800224541df87070a921f941e784c9126e092c0254067859a08fc6ac404580021c1c17082df195a093c1ee4017811e105c012805d002e127c251805f03e601f200bc08f082e100401282930db2031c000805d00ce01dc00b831b03e601dc063800100be35cc0d9804518262c9c16c82df010a3402022c67517562a2200bccbd08da119402f8ad1008a311c29281b302ba070c00b4067818e000401b807d00ce0c4c61484650192113402f80d90101019e1d6801d0be616dc2ef85610c2e0d7c21e81e508460acc2814025854600041548863094a001416c82e1004a217c3df813f026e2b8c0e781d503922ba44f98c2f15ad01860c18015044100965f88025166900e600080eb125d00be01781d7039200e4590402f969e07840f581e7161a28946178b32800b01641518061005e150402c829d00c20134151802f17ba22cc44c8c0d11820c740d985430036229c20086c7000212b446283ad01aa1c6c0628199085a108c6198385167e154c068800480c3000c0264059800201644938061124a013460689210932000460689210a8610044928bdd122e244400f8003123e035418e8869075a248c157844f05b20c4c471846b04c202ec3ee40598002016402640618002013428c892700b30aa40018868809b000402688f3054a001c434404d853e0a740038888807304cc5a78c2f03e900c6204805c805f000406b892680570004475829d1101009e070807c804301ec041401d91622a1c463400f805e0074001800f0546003c00082a90d51003e017800f000e00aa007c00f005e008439c80270b2a17c400386b117ba1cb463f8732805f0a940008007053e1aa2013c00f004e19da016c425171e0f0429b831d08122dba015c00f00d2019c33b86b103361cb2013c001053e19c2010c00f0e861a243d081550b26180c3ca806900da312c3ba401d80021b84003829d0d61003e0078021004e01b4034800f00421e543ba8c4b0c16170457c801c804f0b6438f4021800601a403380210d8a1d9416c871315f216fc2cb819b0cfd00865ee802717ba008430585c115f20b6401540278042)) (q (ReplayFast.packedGroup 2 0x4151829f001e000c00385191125000e00180088003001c000800f00c9000600080110016003c003851910e1002e005804880230044005c00300150046024800f0002001c2a1801b0802105c1d6886510ce3034436871b084a0162007c001054a0a7400785430a8210040208c0d095a004447b88fb082e) (q (ReplayFast.packedGroup 1 0x2c24a8011111a004c2008417110e007c00d800d0009004e000829f001e0a8c2a188928023003c000829f05463034449400b8006001c2a080528013) (ReplayFast.packedGroup 0 0xc003800f0012000414f82a31126))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19018 : (runProg 6 (evenMask 217) (s19018,get4 s19018 0) p19018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h46 h64 h76 h84 h94 h95 h100 h102 h114 h123 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u38 := (R u102 Z1924 102)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u118 := (R u126 (R u114 (R u102 Z2815 102) 114) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have u109 := (R u126 (R u110 (R u102 Z2382 102) 110) 126)
  have u112 := (R u126 (R u110 (R u102 Z2388 102) 110) 126)
  have u106 := (R u126 (R u110 (R u102 Z2391 102) 110) 126)
  have u78 := (R u126 (R u110 (R u102 Z2394 102) 110) 126)
  have good : Claims4 f s19018 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4989 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1076,Z6790,Z1076,Z1076⟩,Z2242,Z3722⟩,⟨⟨(R u7 Z305 7),Z5338,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1322,Z6924,Z1322,Z1322⟩,Z2645,(R (R Z4096 u78 78) u112 112)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5445 u100 100),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u65 Z1692 65),Z7490,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2900 u64 64),Z4358⟩,⟨⟨(R u76 Z790 76),Z5645,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1977,Z7843,Z1977,Z1977⟩,Z3408,Z4602⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5203,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1141 7),Z6813,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2320 u46 46),Z3764⟩,⟨⟨(R u71 Z329 71),(R Z5360 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z1401 28),Z7074,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R u20 Z2684 20),Z4244⟩,⟨⟨(R u76 Z579 76),(R Z5483 u109 109),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1788,Z7564,Z1788,Z1788⟩,(R u57 Z2945 57),Z4416⟩,⟨⟨(R u20 Z875 20),(R (R Z5766 u106 106) u109 109),(R u20 Z875 20),(R u20 Z875 20)⟩,(R u71 Z2018 71),Z3503,(R Z4667 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5244,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1197,Z6860,Z1197,Z1197⟩,(R (R Z2480 u46 46) u64 64),Z3835⟩,⟨⟨(R u71 Z362 71),(R Z5392 u109 109),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u62 Z1507 62),Z7267,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R (R Z2767 u118 118) u125 125),Z4280⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z5519,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1825,Z7615,Z1825,Z1825⟩,(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),Z4462⟩,⟨⟨(R Z967 u84 84),Z6716,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u57 Z2095 57),Z3596,(R Z4938 u78 78)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5314,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u57 Z1242 57),Z6887,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u114 Z2596 114),Z3876⟩,⟨⟨(R u65 Z418 65),Z5422,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u127 (R u95 Z1589 95) 127),Z7329,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,(R u127 Z2856 127),Z4319⟩,⟨⟨(R u7 Z716 7),(R Z5595 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1871,Z7728,Z1871,Z1871⟩,Z3335,(R Z4555 u106 106)⟩,⟨⟨(R u28 (R u20 Z985 20) 28),Z6757,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,Z2213,Z3663,(R Z4961 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5012 u78 78) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1102,Z6798,Z1102,Z1102⟩,Z2247,Z3739⟩,⟨⟨(R u7 Z316 7),(R Z5344 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6938,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,Z2655,(R Z4115 u78 78)⟩,⟨⟨(R Z515 u12 12),(R Z5450 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1700 65),Z7496,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2911,(R Z4374 u100 100)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5665 u100 100) u106 106) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1987 7),Z3428,(R (R Z4624 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5210 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1161 71),Z6817,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2414,Z3787⟩,⟨⟨(R u71 Z333 71),(R (R Z5375 u106 106) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 (R u20 Z1409 20) 28),Z7127,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,(R u114 Z2694 114),Z4255⟩,⟨⟨(R u76 Z587 76),(R Z5489 u112 112),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1808,Z7580,Z1808,Z1808⟩,(R u121 Z2963 121),(R Z4424 u100 100)⟩,⟨⟨(R u114 Z908 114),(R Z5794 u109 109),(R u114 Z908 114),(R u114 Z908 114)⟩,(R u71 Z2023 71),Z3525,Z4704⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5250 u100 100) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1217,Z6866,Z1217,Z1217⟩,(R u57 Z2522 57),Z3854⟩,⟨⟨(R u71 Z366 71),(R Z5398 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 Z1515 62),Z7294,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u62 Z2774 62),(R Z4286 u112 112)⟩,⟨⟨Z655,(R Z5549 u106 106),Z655,Z655⟩,⟨Z1829,Z7625,Z1829,Z1829⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4476 u100 100) u106 106)⟩,⟨⟨(R u28 (R u20 Z972 20) 28),Z6724,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,Z2151,Z3620,(R (R Z4944 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5319 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1270 121),Z6893,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R u114 Z2610 114) u122 122),Z3881⟩,⟨⟨(R u65 Z427 65),Z5428,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1600 95),Z7351,(R u95 Z1600 95),(R u95 Z1600 95)⟩,(R u127 Z2862 127),(R Z4330 u106 106)⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z5610 u106 106) u112 112),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u102 Z1900 102),Z7800,(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z3352,(R (R Z4562 u106 106) u112 112)⟩,⟨⟨(R u20 Z989 20),Z6766,(R u20 Z989 20),(R u20 Z989 20)⟩,Z2220,Z3690,(R (R Z4967 u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5040 u78 78) u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6802,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2254,Z3756⟩,⟨⟨(R u71 Z320 71),Z5349,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u95 Z1378 95),Z6968,(R u95 Z1378 95),(R u95 Z1378 95)⟩,(R Z2663 u123 123),Z4202⟩,⟨⟨(R u76 Z522 76),(R (R Z5465 u106 106) u109 109),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1706,Z7500,Z1706,Z1706⟩,(R (R Z2926 u118 118) u128 128),Z4387⟩,⟨⟨(R u65 Z845 65),(R Z5676 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1995 7),Z3449,(R Z4640 u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5223 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z6833,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,(R u127 Z2444 127),Z3824⟩,⟨⟨(R u7 Z338 7),(R Z5380 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1470 u31 31),Z7176,(R Z1470 u31 31),(R Z1470 u31 31)⟩,Z2719,Z4263⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5500,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1816 u100 100),Z7584,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u62 (R u57 Z2972 57) 62),Z4434⟩,⟨⟨(R u20 Z924 20),Z5965,(R u20 Z924 20),(R u20 Z924 20)⟩,(R Z2053 u38 38),Z3569,Z4722⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5256 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1228,Z6876,Z1228,Z1228⟩,(R u121 (R u114 Z2541 114) 121),Z3861⟩,⟨⟨(R u71 Z370 71),Z5408,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 Z1520 62),Z7303,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2826,Z4302⟩,⟨⟨Z664,(R Z5570 u112 112),Z664,Z664⟩,⟨Z1833,Z7636,Z1833,Z1833⟩,(R u127 (R u95 Z3257 95) 127),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R u20 Z976 20),Z6735,(R u20 Z976 20),(R u20 Z976 20)⟩,(R Z2161 u46 46),Z3642,(R Z4949 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5324,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1277 121),Z6897,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2623,(R Z4063 u78 78)⟩,⟨⟨Z440,Z5434,Z440,Z440⟩,⟨(R u95 Z1640 95),Z7436,(R u95 Z1640 95),(R u95 Z1640 95)⟩,Z2874,(R Z4338 u109 109)⟩,⟨⟨(R u71 Z746 71),(R Z5617 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1951 102),Z7810,(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3375,(R Z4580 u106 106)⟩,⟨⟨Z1032,Z6775,Z1032,Z1032⟩,Z2228,Z3710,(R (R Z4979 u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5198 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1129,Z6807,Z1129,Z1129⟩,(R (R (R Z2289 u100 100) u106 106) u112 112),Z3760⟩,⟨⟨(R u71 Z325 71),(R (R Z5355 u100 100) u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1391 u92 92) u123 123),Z7060,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,(R u20 Z2673 20),Z4220⟩,⟨⟨(R u76 Z573 76),(R Z5474 u112 112),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u114 (R u102 Z1744 102) 114),Z7520,(R u114 (R u102 Z1744 102) 114),(R u114 (R u102 Z1744 102) 114)⟩,(R u57 Z2936 57),Z4408⟩,⟨⟨(R u65 Z853 65),(R Z5702 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2010 71),Z3458,(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5238,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z6838,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,Z2463,Z3828⟩,⟨⟨(R u7 Z342 7),Z5386,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u95 Z1485 95),Z7216,(R u95 Z1485 95),(R u95 Z1485 95)⟩,Z2758,(R Z4274 u106 106)⟩,⟨⟨Z618,Z5506,Z618,Z618⟩,⟨Z1821,Z7605,Z1821,Z1821⟩,(R u57 Z3033 57),(R Z4443 u112 112)⟩,⟨⟨Z958,Z6505,Z958,Z958⟩,(R (R Z2081 u100 100) u112 112),Z3591,(R Z4923 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5295 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1233 u84 84),Z6881,(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R u121 Z2548 121),Z3868⟩,⟨⟨(R u1 Z398 1),Z5413,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u127 (R u95 Z1583 95) 127),Z7320,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,Z2852,Z4308⟩,⟨⟨Z705,(R (R Z5590 u100 100) u109 109),Z705,Z705⟩,⟨Z1837,Z7713,Z1837,Z1837⟩,Z3321,(R Z4504 u100 100)⟩,⟨⟨(R u28 (R u20 Z981 20) 28),Z6749,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,Z2198,Z3649,(R (R Z4954 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u102 Z289 102),Z5331,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1288,Z6914,Z1288,Z1288⟩,Z2637,(R (R Z4074 u78 78) u100 100)⟩,⟨⟨Z459,Z5439,Z459,Z459⟩,⟨(R u1 Z1666 1),Z7463,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2884,(R Z4344 u112 112)⟩,⟨⟨Z758,(R Z5630 u109 109),Z758,Z758⟩,⟨(R u110 (R u102 Z1961 102) 110),Z7825,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,Z3385,(R Z4590 u109 109)⟩,⟨⟨Z1072,Z6782,Z1072,Z1072⟩,(R Z2238 u123 123),Z3716,(R (R Z4984 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4992 u78 78) u100 100) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1079,Z6793,Z1079,Z1079⟩,Z2243,Z3733⟩,⟨⟨(R u7 Z309 7),(R Z5340 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6925,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,Z2646,(R Z4103 u78 78)⟩,⟨⟨Z493,(R (R Z5446 u100 100) u109 109),Z493,Z493⟩,⟨(R u65 Z1694 65),Z7493,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2903 u64 64),Z4360⟩,⟨⟨(R u76 Z801 76),Z5648,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u7 Z1981 7),Z7844,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3424,Z4608⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5205,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1145 7),Z6814,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2401,Z3773⟩,⟨⟨(R u71 Z330 71),(R Z5361 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 (R u20 Z1403 20) 28),Z7075,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,(R u20 Z2685 20),Z4246⟩,⟨⟨(R u76 Z581 76),(R Z5484 u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1790,Z7567,Z1790,Z1790⟩,(R u57 Z2948 57),(R Z4421 u100 100)⟩,⟨⟨Z895,(R (R Z5772 u106 106) u112 112),Z895,Z895⟩,(R u71 Z2019 71),Z3505,(R Z4668 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5245,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1200 20),Z6861,(R u20 Z1200 20),(R u20 Z1200 20)⟩,Z2507,Z3839⟩,⟨⟨(R u71 Z363 71),(R Z5393 u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 Z1509 62),Z7273,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R (R Z2769 u118 118) u125 125),(R Z4282 u109 109)⟩,⟨⟨(R Z651 u109 109),(R (R Z5524 u100 100) u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1826,Z7616,Z1826,Z1826⟩,(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),Z4463⟩,⟨⟨(R Z968 u84 84),Z6717,(R Z968 u84 84),(R Z968 u84 84)⟩,(R u121 Z2123 121),Z3613,(R Z4939 u78 78)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5315 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u57 Z1248 57),Z6888,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u114 Z2602 114),Z3877⟩,⟨⟨(R u65 Z421 65),(R Z5423 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z7330,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,Z2857,Z4320⟩,⟨⟨(R u7 Z720 7),(R Z5596 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1894 u38 38),Z7730,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3337,(R (R Z4558 u106 106) u109 109)⟩,⟨⟨(R u20 Z986 20),Z6759,(R u20 Z986 20),(R u20 Z986 20)⟩,Z2216,Z3665,(R Z4963 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5016 u78 78) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1103,Z6799,Z1103,Z1103⟩,Z2248,Z3741⟩,⟨⟨(R u7 Z317 7),(R Z5345 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1341,Z6939,Z1341,Z1341⟩,Z2658,(R Z4116 u78 78)⟩,⟨⟨(R Z517 u12 12),(R Z5451 u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u65 Z1701 65),Z7497,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2914,(R Z4375 u100 100)⟩,⟨⟨(R u1 Z823 1),(R (R Z5668 u100 100) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1990 7),Z3430,(R Z4631 u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5219,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z6818,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,Z2423,Z3789⟩,⟨⟨Z334,(R Z5377 u106 106),Z334,Z334⟩,⟨(R u28 (R u20 Z1412 20) 28),Z7145,(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,Z2697,Z4256⟩,⟨⟨(R u76 Z590 76),(R Z5490 u112 112),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1813 u100 100),Z7581,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z4430 u106 106)⟩,⟨⟨(R u114 Z909 114),(R Z5800 u112 112),(R u114 Z909 114),(R u114 Z909 114)⟩,Z2030,Z3530,Z4712⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5251 u100 100) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1222,Z6867,Z1222,Z1222⟩,(R Z2530 u50 50),Z3858⟩,⟨⟨(R u71 Z367 71),(R Z5399 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 Z1516 62),Z7295,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u62 Z2781 62),Z4296⟩,⟨⟨Z657,Z5557,Z657,Z657⟩,⟨Z1830,Z7627,Z1830,Z1830⟩,(R u62 (R u57 Z3131 57) 62),(R Z4478 u100 100)⟩,⟨⟨(R u20 Z973 20),Z6726,(R u20 Z973 20),(R u20 Z973 20)⟩,(R Z2157 u46 46),Z3632,(R (R Z4945 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5320 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1271 121),Z6894,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R u114 Z2611 114) u118 118) u122 122),Z3966⟩,⟨⟨(R u65 Z428 65),Z5429,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1606,Z7398,Z1606,Z1606⟩,(R u127 Z2865 127),(R Z4332 u106 106)⟩,⟨⟨(R u71 Z740 71),(R Z5612 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1903 102),Z7801,(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z3353,(R (R Z4564 u106 106) u112 112)⟩,⟨⟨(R u28 (R u20 Z990 20) 28),Z6767,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,Z2222,Z3691,(R (R Z4972 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5194,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6804,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2256,Z3757⟩,⟨⟨(R u71 Z321 71),Z5350,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u95 Z1379 95),Z6985,(R u95 Z1379 95),(R u95 Z1379 95)⟩,(R Z2665 u123 123),(R Z4206 u100 100)⟩,⟨⟨(R u76 Z525 76),(R (R Z5466 u106 106) u112 112),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1712,Z7505,Z1712,Z1712⟩,(R (R Z2928 u118 118) u128 128),(R Z4391 u109 109)⟩,⟨⟨(R u65 Z847 65),(R Z5678 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1996 7),Z3451,(R Z4642 u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5233,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1171 71),Z6834,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2449 u109 109) u112 112),Z3825⟩,⟨⟨(R u7 Z339 7),(R Z5382 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1471 u31 31),Z7185,(R Z1471 u31 31),(R Z1471 u31 31)⟩,Z2735,Z4264⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5501,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1817,Z7585,Z1817,Z1817⟩,(R u57 Z3020 57),Z4435⟩,⟨⟨(R u20 Z926 20),Z6245,(R u20 Z926 20),(R u20 Z926 20)⟩,Z2055,Z3570,Z4724⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5274 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1229 u84 84),Z6877,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u121 (R u114 Z2542 114) 121),Z3862⟩,⟨⟨Z386,Z5409,Z386,Z386⟩,⟨(R u95 Z1580 95),Z7307,(R u95 Z1580 95),(R u95 Z1580 95)⟩,Z2829,Z4304⟩,⟨⟨(R Z675 u46 46),Z5582,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1834,Z7678,Z1834,Z1834⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z4494 u100 100)⟩,⟨⟨(R u20 Z977 20),Z6740,(R u20 Z977 20),(R u20 Z977 20)⟩,(R Z2162 u46 46),Z3644,(R Z4950 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5325,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1279 121),Z6898,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2632,(R Z4064 u78 78)⟩,⟨⟨Z447,(R Z5435 u109 109),Z447,Z447⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z7437,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,Z2878,(R Z4340 u109 109)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z5618 u112 112),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u110 (R u102 Z1952 102) 110),Z7813,(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,Z3376,(R Z4582 u106 106)⟩,⟨⟨Z1046,Z6777,Z1046,Z1046⟩,Z2230,Z3712,(R (R Z4981 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5199,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1132 7),Z6810,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2310,Z3761⟩,⟨⟨(R u71 Z326 71),(R (R Z5356 u100 100) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 Z1395 28),Z7061,(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2674,(R Z4224 u109 109)⟩,⟨⟨(R u76 Z574 76),Z5478,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u114 (R u102 Z1757 102) 114),Z7548,(R u114 (R u102 Z1757 102) 114),(R u114 (R u102 Z1757 102) 114)⟩,(R u57 Z2938 57),Z4412⟩,⟨⟨(R u65 Z854 65),(R Z5703 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2012 71),Z3469,(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5239 u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1182,Z6856,Z1182,Z1182⟩,Z2472,Z3829⟩,⟨⟨(R u7 Z343 7),Z5387,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u95 Z1487 95),Z7235,(R u95 Z1487 95),(R u95 Z1487 95)⟩,Z2761,(R Z4275 u106 106)⟩,⟨⟨Z625,(R Z5513 u109 109),Z625,Z625⟩,⟨Z1822,Z7607,Z1822,Z1822⟩,(R u57 Z3034 57),Z4451⟩,⟨⟨Z961,Z6507,Z961,Z961⟩,Z2083,Z3593,(R Z4924 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5308,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1234 u84 84),Z6884,(R Z1234 u84 84),(R Z1234 u84 84)⟩,(R u121 Z2550 121),Z3873⟩,⟨⟨(R u1 Z402 1),Z5415,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u95 Z1585 95),Z7324,(R u95 Z1585 95),(R u95 Z1585 95)⟩,(R u127 Z2853 127),Z4314⟩,⟨⟨(R u7 Z707 7),(R (R Z5591 u100 100) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1838,Z7714,Z1838,Z1838⟩,Z3325,(R Z4506 u100 100)⟩,⟨⟨(R u20 Z982 20),Z6750,(R u20 Z982 20),(R u20 Z982 20)⟩,Z2207,Z3651,(R Z4957 u78 78)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z5333 u112 112),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u28 Z1291 28),Z6918,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2638,(R (R Z4084 u78 78) u106 106)⟩,⟨⟨Z460,Z5440,Z460,Z460⟩,⟨(R u1 Z1669 1),Z7469,(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2888,Z4350⟩,⟨⟨Z774,(R Z5633 u112 112),Z774,Z774⟩,⟨(R u110 (R u102 Z1965 102) 110),Z7827,(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,Z3386,(R Z4592 u109 109)⟩,⟨⟨Z1073,Z6785,Z1073,Z1073⟩,(R Z2239 u123 123),Z3718,(R Z4986 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4998 u78 78) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1082,Z6794,Z1082,Z1082⟩,Z2244,Z3735⟩,⟨⟨(R u7 Z312 7),(R Z5342 u106 106),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6933,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,Z2649,(R Z4108 u78 78)⟩,⟨⟨Z506,(R (R Z5447 u100 100) u112 112),Z506,Z506⟩,⟨(R u65 Z1695 65),Z7494,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2904 u64 64),Z4362⟩,⟨⟨(R (R Z808 u78 78) u112 112),Z5650,(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨(R u7 Z1984 7),Z7845,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3425,Z4610⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5206,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1148 7),Z6815,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2402,Z3784⟩,⟨⟨(R u71 Z331 71),(R Z5373 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 (R u20 Z1405 20) 28),Z7100,(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,(R u20 Z2686 20),Z4248⟩,⟨⟨(R u76 Z583 76),(R Z5485 u109 109),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1791,Z7575,Z1791,Z1791⟩,(R u121 Z2961 121),(R Z4422 u100 100)⟩,⟨⟨(R u114 Z897 114),(R Z5784 u106 106),(R u114 Z897 114),(R u114 Z897 114)⟩,(R u71 Z2021 71),Z3512,Z4698⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5248 u100 100) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1210,Z6864,Z1210,Z1210⟩,(R u57 Z2518 57),Z3840⟩,⟨⟨(R u71 Z364 71),(R Z5394 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 Z1510 62),Z7284,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R Z2770 u118 118) u125 125),(R Z4283 u109 109)⟩,⟨⟨Z653,(R Z5528 u100 100),Z653,Z653⟩,⟨Z1827,Z7623,Z1827,Z1827⟩,(R (R (R Z3121 u92 92) u122 122) u123 123),Z4464⟩,⟨⟨Z969,Z6718,Z969,Z969⟩,(R u121 Z2125 121),Z3614,(R (R Z4940 u78 78) u100 100)⟩⟩,⟨⟨⟨Z194,(R Z5317 u106 106),Z194,Z194⟩,⟨(R u121 Z1265 121),Z6889,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R (R u114 Z2607 114) u118 118) u122 122),Z3878⟩,⟨⟨(R u65 Z422 65),(R Z5424 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u127 (R u95 Z1597 95) 127),Z7339,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,(R u127 Z2859 127),(R Z4322 u100 100)⟩,⟨⟨(R u7 Z723 7),(R Z5608 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1897,Z7798,Z1897,Z1897⟩,Z3341,(R (R Z4559 u106 106) u109 109)⟩,⟨⟨(R u28 (R u20 Z987 20) 28),Z6762,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,Z2217,Z3670,(R Z4964 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5019 u78 78) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1108,Z6800,Z1108,Z1108⟩,Z2250,Z3750⟩,⟨⟨(R u71 Z318 71),Z5347,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z1349 28),Z6946,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2660 u123 123),Z4196⟩,⟨⟨(R Z518 u12 12),(R Z5452 u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1703 65),Z7498,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2923,(R Z4376 u100 100)⟩,⟨⟨(R u65 Z840 65),(R (R Z5670 u100 100) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1992 7),Z3443,(R Z4636 u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5220,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1165 71),Z6831,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2425 u63 63),Z3803⟩,⟨⟨(R u7 Z336 7),(R Z5378 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1447,Z7166,Z1447,Z1447⟩,(R u114 Z2703 114),Z4260⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z5491 u112 112),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1814 u100 100),Z7582,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4431 u106 106)⟩,⟨⟨(R u114 Z910 114),(R (R Z5821 u109 109) u112 112),(R u114 Z910 114),(R u114 Z910 114)⟩,Z2047,Z3531,Z4714⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5254 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1223,Z6874,Z1223,Z1223⟩,(R u121 (R u114 Z2535 114) 121),Z3859⟩,⟨⟨(R u71 Z368 71),(R Z5400 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 Z1518 62),Z7299,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u62 Z2787 62),Z4298⟩,⟨⟨Z658,(R Z5562 u109 109),Z658,Z658⟩,⟨Z1831,Z7628,Z1831,Z1831⟩,(R u62 Z3192 62),(R (R Z4482 u100 100) u109 109)⟩,⟨⟨(R u20 Z974 20),Z6732,(R u20 Z974 20),(R u20 Z974 20)⟩,(R Z2159 u46 46),Z3633,(R Z4947 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5322,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1274 121),Z6895,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z4056 u78 78)⟩,⟨⟨(R u65 Z430 65),(R Z5431 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1623 28),Z7415,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R u127 Z2866 127),Z4334⟩,⟨⟨(R u71 Z742 71),(R Z5614 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1909,Z7808,Z1909,Z1909⟩,Z3355,(R Z4571 u106 106)⟩,⟨⟨(R u20 Z993 20),Z6768,(R u20 Z993 20),(R u20 Z993 20)⟩,Z2224,Z3707,(R Z4976 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5195,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6805,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2259,Z3758⟩,⟨⟨(R u71 Z322 71),(R (R Z5353 u100 100) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1381,Z7055,Z1381,Z1381⟩,Z2666,(R Z4208 u100 100)⟩,⟨⟨(R u76 Z529 76),(R Z5471 u106 106),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1727,Z7515,Z1727,Z1727⟩,(R (R Z2930 u118 118) u128 128),Z4403⟩,⟨⟨(R u65 Z849 65),(R (R Z5689 u100 100) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1997 7),Z3454,(R Z4643 u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5235 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z6835,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,Z2459,Z3826⟩,⟨⟨(R u7 Z340 7),(R Z5383 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1472,Z7194,Z1472,Z1472⟩,Z2741,(R Z4266 u100 100)⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5503,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1819,Z7586,Z1819,Z1819⟩,(R u57 Z3021 57),(R Z4438 u109 109)⟩,⟨⟨Z943,Z6281,Z943,Z943⟩,(R u102 Z2059 102),Z3575,(R Z4921 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5275 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1230 u84 84),Z6878,(R Z1230 u84 84),(R Z1230 u84 84)⟩,(R u121 Z2544 121),Z3863⟩,⟨⟨Z387,Z5410,Z387,Z387⟩,⟨(R u95 Z1581 95),Z7316,(R u95 Z1581 95),(R u95 Z1581 95)⟩,Z2848,Z4306⟩,⟨⟨(R Z676 u46 46),(R (R Z5588 u100 100) u106 106),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1835,Z7705,Z1835,Z1835⟩,Z3317,(R Z4500 u100 100)⟩,⟨⟨(R u28 (R u20 Z978 20) 28),Z6741,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,Z2189,Z3645,(R Z4952 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5327,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1280 121),Z6899,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2634,(R Z4068 u78 78)⟩,⟨⟨Z450,(R Z5436 u112 112),Z450,Z450⟩,⟨Z1659,Z7441,Z1659,Z1659⟩,Z2881,(R Z4341 u112 112)⟩,⟨⟨(R u71 Z749 71),Z5622,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u110 (R u102 Z1955 102) 110),Z7823,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,Z3382,(R Z4583 u106 106)⟩,⟨⟨Z1064,Z6779,Z1064,Z1064⟩,Z2233,Z3713,(R Z4982 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5200 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1135 7),Z6811,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2316 u46 46),Z3762⟩,⟨⟨(R u71 Z327 71),(R Z5358 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 (R u20 Z1396 20) 28),Z7069,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,(R u20 Z2675 20),(R Z4228 u112 112)⟩,⟨⟨(R u76 Z576 76),Z5479,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1773,Z7557,Z1773,Z1773⟩,(R u57 Z2940 57),Z4414⟩,⟨⟨(R u65 Z856 65),(R (R Z5754 u106 106) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2013 71),Z3471,(R Z4662 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5240 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1193 20),Z6858,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R (R Z2475 u46 46) u64 64),Z3830⟩,⟨⟨(R u7 Z344 7),Z5388,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7245,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2764,Z4278⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5514 u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1823,Z7610,Z1823,Z1823⟩,Z3071,Z4458⟩,⟨⟨(R Z964 u84 84),Z6713,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u57 Z2086 57),Z3594,(R (R Z4925 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5310,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1235,Z6885,Z1235,Z1235⟩,(R u121 Z2551 121),Z3874⟩,⟨⟨Z410,Z5418,Z410,Z410⟩,⟨(R u127 (R u95 Z1586 95) 127),Z7327,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,Z2854,Z4316⟩,⟨⟨(R u7 Z710 7),(R Z5593 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1839,Z7723,Z1839,Z1839⟩,Z3326,(R Z4508 u100 100)⟩,⟨⟨(R u20 Z983 20),Z6753,(R u20 Z983 20),(R u20 Z983 20)⟩,Z2210,Z3653,(R (R Z4958 u78 78) u109 109)⟩⟩,⟨⟨⟨(R Z294 u78 78),Z5335,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u28 Z1302 28),Z6919,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2642,(R Z4088 u78 78)⟩,⟨⟨(R u76 Z469 76),Z5441,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u1 Z1672 1),Z7480,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2894,Z4352⟩,⟨⟨(R Z779 u12 12),(R Z5636 u112 112),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z7828,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,Z3388,(R Z4594 u112 112)⟩,⟨⟨Z1074,Z6786,Z1074,Z1074⟩,(R Z2240 u123 123),Z3719,(R Z4987 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5000 u78 78) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1098,Z6795,Z1098,Z1098⟩,Z2245,Z3737⟩,⟨⟨(R u7 Z314 7),Z5343,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6934,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2652,(R Z4114 u78 78)⟩,⟨⟨(R Z514 u12 12),(R Z5449 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1698 65),Z7495,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2910,Z4364⟩,⟨⟨Z811,(R (R Z5663 u100 100) u106 106),Z811,Z811⟩,⟨(R u7 Z1986 7),Z7849,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3427,(R (R Z4623 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5209,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1158 71),Z6816,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2412,Z3786⟩,⟨⟨(R u71 Z332 71),(R (R Z5374 u106 106) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1407 28),Z7123,(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R u114 Z2693 114),Z4254⟩,⟨⟨(R u76 Z585 76),(R Z5486 u109 109),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1805,Z7576,Z1805,Z1805⟩,(R u121 Z2962 121),(R Z4423 u100 100)⟩,⟨⟨(R u114 Z899 114),(R (R Z5789 u109 109) u112 112),(R u114 Z899 114),(R u114 Z899 114)⟩,(R u71 Z2022 71),Z3524,Z4702⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5249 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1212,Z6865,Z1212,Z1212⟩,(R u57 Z2521 57),Z3841⟩,⟨⟨(R u71 Z365 71),(R Z5395 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u62 Z1513 62),Z7285,(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R Z2771 u125 125),(R Z4284 u109 109)⟩,⟨⟨Z654,(R Z5530 u100 100),Z654,Z654⟩,⟨Z1828,Z7624,Z1828,Z1828⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4474 u100 100) u106 106)⟩,⟨⟨(R u20 Z971 20),Z6723,(R u20 Z971 20),(R u20 Z971 20)⟩,(R (R Z2131 u106 106) u109 109),Z3619,(R Z4943 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5318,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1268 121),Z6890,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R (R u114 Z2608 114) u118 118) u122 122),Z3879⟩,⟨⟨(R u65 Z424 65),Z5426,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u127 (R u95 Z1598 95) 127),Z7349,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,(R u127 Z2860 127),(R Z4324 u100 100)⟩,⟨⟨(R u71 Z736 71),(R (R Z5609 u106 106) u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1898 102),Z7799,(R u102 Z1898 102),(R u102 Z1898 102)⟩,Z3351,(R (R Z4560 u106 106) u109 109)⟩,⟨⟨(R u28 (R u20 Z988 20) 28),Z6764,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,Z2219,Z3689,(R Z4966 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5027 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,Z6801,Z1114,Z1114⟩,Z2253,Z3754⟩,⟨⟨(R u71 Z319 71),Z5348,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1367 u31 31),Z6952,(R Z1367 u31 31),(R Z1367 u31 31)⟩,(R Z2661 u123 123),Z4200⟩,⟨⟨Z519,(R Z5464 u106 106),Z519,Z519⟩,⟨(R u65 Z1704 65),Z7499,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2925 u118 118) u128 128),(R Z4383 u106 106)⟩,⟨⟨(R u65 Z843 65),(R (R Z5673 u100 100) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1993 7),Z3445,(R Z4638 u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5222,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1167 71),Z6832,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2426 u63 63),Z3823⟩,⟨⟨(R u7 Z337 7),(R Z5379 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1469 u31 31),Z7167,(R Z1469 u31 31),(R Z1469 u31 31)⟩,(R (R Z2717 u84 84) u100 100),Z4262⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5492 u112 112),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1815 u100 100),Z7583,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4432 u106 106)⟩,⟨⟨(R Z911 u84 84),Z5869,(R Z911 u84 84),(R Z911 u84 84)⟩,(R Z2052 u38 38),Z3534,Z4716⟩⟩,⟨⟨⟨Z87,(R Z5255 u100 100),Z87,Z87⟩,⟨Z1224,Z6875,Z1224,Z1224⟩,(R u121 (R u114 Z2538 114) 121),Z3860⟩,⟨⟨(R u71 Z369 71),(R Z5401 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u62 Z1519 62),Z7300,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2825,Z4300⟩,⟨⟨Z663,(R Z5564 u109 109),Z663,Z663⟩,⟨Z1832,Z7630,Z1832,Z1832⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R Z4484 u100 100) u109 109)⟩,⟨⟨(R u28 (R u20 Z975 20) 28),Z6733,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,Z2160,Z3635,(R Z4948 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5323,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1276 121),Z6896,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2613,(R Z4062 u78 78)⟩,⟨⟨(R u65 Z431 65),(R Z5433 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1630 u31 31) u64 64),Z7416,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,(R u127 Z2868 127),Z4336⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z5615 u106 106),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R Z1923 u109 109),Z7809,(R Z1923 u109 109),(R Z1923 u109 109)⟩,Z3359,(R Z4578 u106 106)⟩,⟨⟨Z1023,Z6773,Z1023,Z1023⟩,Z2226,Z3708,(R Z4977 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5196 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6806,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R u76 Z2278 76),Z3759⟩,⟨⟨(R u71 Z324 71),(R Z5354 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u95 Z1384 95),Z7056,(R u95 Z1384 95),(R u95 Z1384 95)⟩,Z2672,(R Z4216 u106 106)⟩,⟨⟨Z545,(R Z5473 u109 109),Z545,Z545⟩,⟨(R (R Z1735 u38 38) u50 50),Z7518,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R u57 Z2933 57),Z4404⟩,⟨⟨(R u65 Z851 65),(R (R Z5691 u100 100) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2007 71),Z3456,(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5237 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1174 71),Z6837,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2461,Z3827⟩,⟨⟨(R u7 Z341 7),Z5385,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u95 Z1484 95),Z7195,(R u95 Z1484 95),(R u95 Z1484 95)⟩,Z2757,(R Z4267 u100 100)⟩,⟨⟨Z609,Z5504,Z609,Z609⟩,⟨Z1820,Z7587,Z1820,Z1820⟩,(R u57 Z3032 57),(R Z4442 u112 112)⟩,⟨⟨Z954,Z6445,Z954,Z954⟩,(R u102 Z2072 102),Z3589,(R Z4922 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5282,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1231 u84 84),Z6879,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u121 Z2547 121),Z3866⟩,⟨⟨(R u1 Z389 1),Z5412,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 Z1582 95),Z7318,(R u95 Z1582 95),(R u95 Z1582 95)⟩,(R Z2851 u63 63),Z4307⟩,⟨⟨(R Z677 u46 46),(R Z5589 u100 100),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1836,Z7707,Z1836,Z1836⟩,Z3319,(R Z4502 u100 100)⟩,⟨⟨(R u28 (R u20 Z979 20) 28),Z6743,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,Z2194,Z3647,(R Z4953 u78 78)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5328 u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1282,Z6900,Z1282,Z1282⟩,Z2635,(R Z4071 u78 78)⟩,⟨⟨Z458,Z5438,Z458,Z458⟩,⟨(R u1 Z1663 1),Z7461,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2882,(R Z4342 u112 112)⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z5623,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u102 Z1957 102),Z7824,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3384,(R Z4584 u106 106)⟩,⟨⟨Z1070,Z6780,Z1070,Z1070⟩,(R Z2236 u123 123),Z3715,(R (R Z4983 u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5201 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1139 7),Z6812,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2318 u46 46),Z3763⟩,⟨⟨(R u71 Z328 71),(R Z5359 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 (R u20 Z1399 20) 28),Z7070,(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,(R u20 Z2676 20),Z4240⟩,⟨⟨(R u76 Z577 76),(R (R Z5481 u109 109) u112 112),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1787,Z7561,Z1787,Z1787⟩,(R u57 Z2941 57),Z4415⟩,⟨⟨Z864,(R Z5759 u106 106),Z864,Z864⟩,(R u71 Z2016 71),Z3472,(R Z4666 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5242,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1195 20),Z6859,(R u20 Z1195 20),(R u20 Z1195 20)⟩,(R (R Z2477 u46 46) u64 64),Z3833⟩,⟨⟨(R u71 Z361 71),(R (R Z5390 u109 109) u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u62 Z1504 62),Z7265,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R (R Z2766 u118 118) u125 125),Z4279⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z5517,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1824,Z7613,Z1824,Z1824⟩,(R Z3092 u64 64),Z4461⟩,⟨⟨(R Z966 u84 84),Z6715,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u57 Z2089 57),Z3595,(R Z4937 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5313,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1239 57),Z6886,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u114 Z2590 114),Z3875⟩,⟨⟨(R u65 Z415 65),(R Z5419 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u127 (R u95 Z1588 95) 127),Z7328,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,Z2855,Z4318⟩,⟨⟨(R u7 Z714 7),(R Z5594 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1844,Z7727,Z1844,Z1844⟩,Z3328,(R Z4554 u106 106)⟩,⟨⟨(R u28 (R u20 Z984 20) 28),Z6756,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,Z2212,Z3656,(R (R Z4959 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5336,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1313,Z6920,Z1313,Z1313⟩,Z2643,(R (R Z4091 u78 78) u109 109)⟩,⟨⟨(R u76 Z480 76),(R (R Z5444 u100 100) u106 106),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u65 Z1689 65),Z7489,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2899 u64 64),Z4356⟩,⟨⟨(R Z783 u12 12),Z5644,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R u102 Z1973 102) u118 118),Z7833,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,Z3390,(R Z4595 u112 112)⟩,⟨⟨Z1075,Z6788,Z1075,Z1075⟩,(R Z2241 u123 123),Z3721,(R Z4988 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19018 ok19018)
