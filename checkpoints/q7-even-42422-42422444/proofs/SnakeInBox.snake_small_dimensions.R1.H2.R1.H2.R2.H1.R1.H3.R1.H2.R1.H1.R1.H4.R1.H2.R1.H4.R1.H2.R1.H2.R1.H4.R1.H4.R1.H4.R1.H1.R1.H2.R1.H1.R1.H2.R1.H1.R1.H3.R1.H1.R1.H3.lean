import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s19358 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080956277062582312) (lf 155653) (lf 155653)) (node (lf 1482805) (lf 9371954907919625748556) (lf 1482805) (lf 1482805)) (node (lf 57731273252903) (lf 882782499758440460) (lf 57731273252903) (lf 57731273252903)) (lf 3359103)) (node (node (lf 647185) (lf 1116991671688036404) (lf 647185) (lf 647185)) (node (lf 1026937276964839618) (lf 9372063008604333998182) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 62129856929871) (lf 909834883848290372) (lf 62129856929871) (lf 62129856929871)) (lf 589878)) (node (node (lf 11208532131) (lf 1144031961552699446) (lf 11208532131) (lf 11208532131)) (node (lf 1062963875027697804) (lf 138000520839200) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 17114783975) (lf 16643981402)) (node (node (lf 96768366002340) (lf 1008911876090445888) (lf 96768366002340) (lf 96768366002340)) (node (lf 66526963769429) (lf 74773770272776) (lf 66526963769429) (lf 66526963769429)) (lf 3178801) (lf 8265060165114212745244))) (node (node (node (lf 1409359877) (lf 1008900880973873196) (lf 1409359877) (lf 1409359877)) (node (lf 8120705079) (lf 8855446078252865290324) (lf 8120705079) (lf 8120705079)) (node (lf 1108016365720617126) (lf 7453376399873705295892) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 116558702215196)) (node (node (lf 14161191059) (lf 1026919677798596660) (lf 14161191059) (lf 14161191059)) (node (lf 126458200121538) (lf 137997836943368) (lf 126458200121538) (lf 126458200121538)) (node (lf 1657386792662138928) (lf 114356189380688) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 128655343566906)) (node (node (lf 125906229436579) (lf 1080989262411497526) (lf 125906229436579) (lf 125906229436579)) (node (lf 62128917192781) (lf 1130496976098770982) (lf 62128917192781) (lf 62128917192781)) (lf 1720444884563640414) (lf 136355146301546)) (node (node (lf 128655344107691) (lf 954875276826345544) (lf 128655344107691) (lf 128655344107691)) (node (lf 745557) (lf 7674728314962298044424) (lf 745557) (lf 745557)) (lf 3547567) (lf 9371954881531346681884))) (node (node (node (lf 73735) (lf 8265105209906579554348) (lf 73735) (lf 73735)) (node (lf 2089153) (lf 9150611998930776129622) (lf 2089153) (lf 2089153)) (node (lf 57731139051561) (lf 118753161642010) (lf 57731139051561) (lf 57731139051561)) (lf 123156577386536)) (node (node (lf 954862087519248516) (lf 954868679756480566) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 57730333810761) (lf 1130494775867523092) (lf 57730333810761) (lf 57730333810761)) (lf 2007267) (lf 15033172040)) (node (node (lf 88858040197222780681601030) (lf 1035930175722438714) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14295916691) (lf 1130534360165761072) (lf 14295916691) (lf 14295916691)) (lf 3326217) (lf 7084360458003596869660)) (node (node (lf 1062946280693907596) (lf 131948912263240) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1843297) (lf 972852293282758664) (lf 1843297) (lf 1843297)) (lf 3178845) (lf 954855485616865320))) (node (node (node (lf 106507) (lf 837768492777685044) (lf 106507) (lf 106507)) (node (lf 15235342531) (lf 1080992560946430042) (lf 15235342531) (lf 15235342531)) (node (lf 9224435015574619766954) (lf 936839988267057190) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 128654404042796)) (node (node (lf 2214830093) (lf 1026932871938015286) (lf 2214830093) (lf 2214830093)) (node (lf 15705137346) (lf 16845176854) (lf 15705137346) (lf 15705137346)) (lf 2007253) (lf 126458065109076)) (node (node (lf 2751782921) (lf 7822338327135587500096) (lf 2751782921) (lf 2751782921)) (node (lf 119311441748167) (lf 5460866824533992112136) (lf 119311441748167) (lf 119311441748167)) (lf 3162395) (lf 1116978477548355612)) (node (node (lf 132504104607917) (lf 1144050653250650184) (lf 132504104607917) (lf 132504104607917)) (node (lf 15772442819) (lf 666609716973174796) (lf 15772442819) (lf 15772442819)) (lf 3285391) (lf 1026913080728682536)))) (node (node (node (node (lf 548883) (lf 8486529186987256873000) (lf 548883) (lf 548883)) (node (lf 134152566751396) (lf 8634040113371674230868) (lf 134152566751396) (lf 134152566751396)) (node (lf 108203214755541699262988326) (lf 81365605466132) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3473791)) (node (node (lf 2214731789) (lf 8486421107193269551156) (lf 2214731789) (lf 2214731789)) (node (lf 1026937276964839556) (lf 137997836304392) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 69826438324271) (lf 107759119614020) (lf 69826438324271) (lf 69826438324271)) (lf 15033172022)) (node (node (lf 11476983971) (lf 128649974726710) (lf 11476983971) (lf 11476983971)) (node (lf 5436465223) (lf 16845094944) (lf 5436465223) (lf 5436465223)) (lf 2039929) (lf 128657893703776)) (node (node (lf 96768365985928) (lf 1116998268757950528) (lf 96768365985928) (lf 96768365985928)) (node (lf 136903762043093) (lf 6494001586253917896712) (lf 136903762043093) (lf 136903762043093)) (lf 3391797) (lf 954848888949997596))) (node (node (node (lf 2483134469) (lf 7822284272944942678060) (lf 2483134469) (lf 2483134469)) (node (lf 8120705065) (lf 8855491114249139077204) (lf 8120705065) (lf 8120705065)) (node (lf 57731273498665) (lf 972858890352525332) (lf 57731273498665) (lf 57731273498665)) (lf 125354795368476)) (node (node (lf 10182981059645083369476) (lf 1116991671688183860) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 48933703852103) (lf 137998104707084) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507191877809) (lf 130849266532446) (lf 132507191877809) (lf 132507191877809)) (lf 12885639232)) (node (node (lf 125906229469349) (lf 1144040757645852726) (lf 125906229469349) (lf 125906229469349)) (node (lf 101553901350691461298454544) (lf 137999850127398) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 140204511772910) (lf 139654620758136)) (node (node (lf 26941055131685) (lf 1117004865827602504) (lf 26941055131685) (lf 26941055131685)) (node (lf 794701) (lf 7453376393276635529224) (lf 794701) (lf 794701)) (lf 3260743) (lf 9371999917527620468764))) (node (node (node (lf 1122313) (lf 1053936877918961708) (lf 1122313) (lf 1122313)) (node (lf 4362477601) (lf 1026943867054456922) (lf 4362477601) (lf 4362477601)) (node (lf 66527500509225) (lf 107759119400992) (lf 66527500509225) (lf 66527500509225)) (lf 131952670539816)) (node (node (lf 32437539397651) (lf 1026926274868150326) (lf 32437539397651) (lf 32437539397651)) (node (lf 1663051) (lf 1130534358286712852) (lf 1663051) (lf 1663051)) (lf 2023651) (lf 16107044936)) (node (node (lf 88859811120685952352403462) (lf 8855446063959214129210) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5704818709) (lf 1130514570432561222) (lf 5704818709) (lf 5704818709)) (lf 3162383) (lf 8264952078723155656732)) (node (node (lf 3288719399) (lf 1144037459110920264) (lf 3288719399) (lf 3288719399)) (node (lf 1843408) (lf 666609712141336588) (lf 1843408) (lf 1843408)) (lf 3391845) (lf 1080956277062287400))) (node (node (node (lf 1155085) (lf 8265006135112823734324) (lf 1155085) (lf 1155085)) (node (lf 46734412161093) (lf 1144046255204073562) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726093) (lf 1071947978162028582) (lf 15906726093) (lf 15906726093)) (lf 112162266251316)) (node (node (lf 10537304204) (lf 963886874261880886) (lf 10537304204) (lf 10537304204)) (node (lf 42336231399437) (lf 137999849668634) (lf 42336231399437) (lf 42336231399437)) (lf 8121147495) (lf 139652204838996)) (node (node (lf 2751766537) (lf 9371864829330008408128) (lf 2751766537) (lf 2751766537)) (node (lf 135254427492562) (lf 7231754255613330292744) (lf 135254427492562) (lf 135254427492562)) (lf 3178785) (lf 7527136358968959959068)) (node (node (lf 131954281685164) (lf 8486457149184428113996) (lf 131954281685164) (lf 131954281685164)) (node (lf 1603338648727339076) (lf 909804095509020684) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3482023) (lf 1144006672785145896)))) (node (node (node (node (lf 1335429) (lf 9150666016837537234984) (lf 1335429) (lf 1335429)) (node (lf 3691405351) (lf 1035944469373599828) (lf 3691405351) (lf 3691405351)) (node (lf 135805726941383) (lf 891794094777647124) (lf 135805726941383) (lf 135805726941383)) (lf 139646433181703)) (node (node (lf 5435957257) (lf 8634031088580233429044) (lf 5435957257) (lf 5435957257)) (node (lf 98531217785703672605851654) (lf 1130496974085505032) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131957436268774) (lf 936857581124190278) (lf 131957436268774) (lf 131957436268774)) (lf 16107044918)) (node (node (lf 15235113123) (lf 1026943867054456886) (lf 15235113123) (lf 15235113123)) (node (lf 7449731147) (lf 1130494776941264932) (lf 7449731147) (lf 7449731147)) (lf 136905708437720) (lf 126459138850916)) (node (node (lf 58827831894059) (lf 8855446067257749012544) (lf 58827831894059) (lf 58827831894059)) (node (lf 136354006221012) (lf 747672311913824264) (lf 136354006221012) (lf 136354006221012)) (lf 3227961) (lf 1026906483659063324))) (node (node (node (lf 11074084997) (lf 1008900880974020652) (lf 11074084997) (lf 11074084997)) (node (lf 172627285393450) (lf 9372062998708729348180) (lf 172627285393450) (lf 172627285393450)) (node (lf 66527500755017) (lf 936856480001851414) (lf 66527500755017) (lf 66527500755017)) (lf 98967321215016)) (node (node (lf 117110136283283) (lf 8634085131775761973300) (lf 117110136283283) (lf 117110136283283)) (node (lf 48933166964745) (lf 1130494775330652172) (lf 48933166964745) (lf 48933166964745)) (lf 132506990543024) (lf 128655746220096)) (node (node (lf 125906229436549) (lf 7822284280641524072506) (lf 125906229436549) (lf 125906229436549)) (node (lf 16107839692) (lf 1130511270018580522) (lf 16107839692) (lf 16107839692)) (lf 3285391) (lf 8486258964412544385052)) (node (node (lf 97318390292645) (lf 1053958868151468104) (lf 97318390292645) (lf 97318390292645)) (node (lf 630813) (lf 891787499989942280) (lf 630813) (lf 630813)) (lf 3260747) (lf 810740295527727144))) (node (node (node (lf 79791760605864921497911300) (lf 9371999926323713490988) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 5033730115) (lf 1117015860944044122) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098570) (lf 765703203097755686) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 105564659515436)) (node (node (lf 10404224881745549475850) (lf 123151745351734) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 99740291179273090748661770) (lf 137999849668630) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2056403) (lf 13690945612)) (node (node (lf 126455112851618) (lf 9371981919621785370682) (lf 126455112851618) (lf 126455112851618)) (node (lf 1098997070630109332) (lf 1130534361642156102) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3293455) (lf 954848888547098652)) (node (node (lf 7449468967) (lf 1053968763756265544) (lf 7449468967) (lf 7449468967)) (node (lf 7181492323) (lf 6124985642184786214924) (lf 7181492323) (lf 7181492323)) (lf 3359079) (lf 7822284270745919422504))) (node (node (node (lf 112711552835717) (lf 9150449850652492824628) (lf 112711552835717) (lf 112711552835717)) (node (lf 55531042086981) (lf 9150639026026098540640) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177901) (lf 972870984980430890) (lf 16175177901) (lf 16175177901)) (lf 123157382692916)) (node (node (lf 1297089473536073756) (lf 1035944469373550646) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 130306155323595) (lf 138001997414426) (lf 130306155323595) (lf 130306155323595)) (lf 8523800663) (lf 128657222615126)) (node (node (lf 7046832169) (lf 8412670166292385923136) (lf 7046832169) (lf 7046832169)) (node (lf 1777753) (lf 666607517949919240) (lf 1777753) (lf 1777753)) (lf 3162407) (lf 9150449837458353291292)) (node (node (lf 3959873587) (lf 1026932871938129996) (lf 3959873587) (lf 3959873587)) (node (lf 130307497435301) (lf 972854491231764492) (lf 130307497435301) (lf 130307497435301)) (lf 3252619) (lf 8486421100596199784488)))) (node (node (node (node (lf 1597603) (lf 94562832269356) (lf 1597603) (lf 1597603)) (node (lf 4362526773) (lf 1144030862041104468) (lf 4362526773) (lf 4362526773)) (node (lf 1108016365720846534) (lf 909808493555613716) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 10469425180)) (node (node (lf 1812111379) (lf 963869282344288308) (lf 1812111379) (lf 1812111379)) (node (lf 14362927298) (lf 1130517864806744072) (lf 14362927298) (lf 14362927298)) (node (lf 1974385) (lf 1071965570348154950) (lf 1974385) (lf 1974385)) (lf 116560715481146)) (node (node (lf 55528894341157) (lf 1117015860944044086) (lf 55528894341157) (lf 55528894341157)) (node (lf 1712209) (lf 1130512369127571492) (lf 1712209) (lf 1712209)) (lf 2056379) (lf 139653278580836)) (node (node (lf 129205167038635) (lf 8855464081656258527296) (lf 129205167038635) (lf 129205167038635)) (node (lf 6107521051) (lf 765686710423339016) (lf 6107521051) (lf 6107521051)) (lf 3391803) (lf 1144000075715526684))) (node (node (node (lf 13221601413) (lf 8634031084182186917932) (lf 13221601413) (lf 13221601413)) (node (lf 12550824107) (lf 1080981565830021206) (lf 12550824107) (lf 12550824107)) (node (lf 62129454227529) (lf 972891874627551254) (lf 62129454227529) (lf 62129454227529)) (lf 112161460944936)) (node (node (lf 117110136283269) (lf 8855473082258443518004) (lf 117110136283269) (lf 117110136283269)) (node (lf 44535120437257) (lf 137998105296908) (lf 44535120437257) (lf 44535120437257)) (lf 679987) (lf 13690830920)) (node (node (lf 8412526040113757855876) (lf 8855392020763685584954) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6107603027) (lf 138000118644778) (lf 6107603027) (lf 6107603027)) (lf 3178761) (lf 774704903854850076)) (node (node (lf 130304007577765) (lf 1008923970718318664) (lf 130304007577765) (lf 130304007577765)) (node (lf 69825498701911) (lf 7969930263337716285448) (lf 69825498701911) (lf 69825498701911)) (lf 3473749) (lf 8264952085320225423400))) (node (node (node (lf 1122436) (lf 1008905279020384308) (lf 1122436) (lf 1122436)) (node (lf 14161584323) (lf 1144039658134208602) (lf 14161584323) (lf 14161584323)) (node (lf 131407411765419) (lf 891803991993270310) (lf 131407411765419) (lf 131407411765419)) (lf 117659287601196)) (node (node (lf 18143888236557) (lf 136347495497782) (lf 18143888236557) (lf 18143888236557)) (node (lf 13691871426) (lf 138001997414422) (lf 13691871426) (lf 13691871426)) (lf 1728691) (lf 117661971955796)) (node (node (lf 2751782949) (lf 105559156654144) (lf 2751782949) (lf 2751782949)) (node (lf 1761367) (lf 138002668781648) (lf 1761367) (lf 1761367)) (lf 3211543) (lf 1026906483658768412)) (node (node (lf 91882494649641645491159056) (lf 1080992560946430024) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 15369789603) (lf 7305577262904345001996) (lf 15369789603) (lf 15369789603)) (lf 3359083) (lf 918826688061177896))) (node (node (node (lf 112161729912964) (lf 1008905279020531764) (lf 112161729912964) (lf 112161729912964)) (node (lf 125908377247941) (lf 9150621013826612281444) (lf 125908377247941) (lf 125908377247941)) (node (lf 8855504637150434525356) (lf 972874283515314224) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 131953475846196)) (node (node (lf 1335331) (lf 1026938369496236086) (lf 1335331) (lf 1335331)) (node (lf 130306155323533) (lf 16845176858) (lf 130306155323533) (lf 130306155323533)) (lf 7986667575) (lf 15033172058)) (node (node (lf 92919941079177) (lf 9150539929242110165056) (lf 92919941079177) (lf 92919941079177)) (node (lf 53332287348809) (lf 74773770190856) (lf 53332287348809) (lf 53332287348809)) (lf 3309863) (lf 85767947354140)) (node (node (lf 12148170899) (lf 8486511192379956658252) (lf 12148170899) (lf 12148170899)) (node (lf 9003074083391570215076) (lf 972854491231813644) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473785) (lf 8412670153098246389800))))) (node (node (node (node (node (lf 286725) (lf 1116985074618417192) (lf 286725) (lf 286725)) (node (lf 3557187621) (lf 8855464088253328293964) (lf 3557187621) (lf 3557187621)) (node (lf 61029808136231) (lf 8781587004781436207116) (lf 61029808136231) (lf 61029808136231)) (lf 3383707)) (node (node (lf 647215) (lf 7822338320538517733428) (lf 647215) (lf 647215)) (node (lf 954875284410613892) (lf 9372063014101892137072) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129856929839) (lf 7969930296323065118788) (lf 62129856929839) (lf 62129856929839)) (lf 14227767350)) (node (node (lf 11476967587) (lf 123151745499190) (lf 11476967587) (lf 11476967587)) (node (lf 1062962225558880396) (lf 138001997414432) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17114783959) (lf 17046683738)) (node (node (lf 792726454291169416) (lf 1035933474257322048) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 66526426865737) (lf 6125057697579801018376) (lf 66526426865737) (lf 66526426865737)) (lf 3244337) (lf 8486421093999130017820))) (node (node (node (lf 2483101701) (lf 1144008871808253996) (lf 2483101701) (lf 2483101701)) (node (lf 8120623145) (lf 9150593983432754987092) (lf 8120623145) (lf 8120623145)) (node (lf 62129454243941) (lf 891794096388620308) (lf 62129454243941) (lf 62129454243941)) (lf 117658213859356)) (node (node (lf 1220629) (lf 1035926877187555380) (lf 1220629) (lf 1220629)) (node (lf 44535120453701) (lf 1130534357481406472) (lf 44535120453701) (lf 44535120453701)) (node (lf 1657386792661942320) (lf 1071971067906293840) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 12885491776)) (node (node (lf 99517413531813) (lf 1144039658134208566) (lf 99517413531813) (lf 99517413531813)) (node (lf 62128917192777) (lf 1130512369261789222) (lf 62128917192777) (lf 62128917192777)) (lf 210015244697710) (lf 139653681234026)) (node (node (lf 1053944578930204834) (lf 112156226453576) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 745549) (lf 7969876220142187741192) (lf 745549) (lf 745549)) (lf 3162439) (lf 8634112140179386712092))) (node (node (node (lf 188423) (lf 1008900880974168108) (lf 188423) (lf 188423)) (node (lf 2089147) (lf 9371981935014948159574) (lf 2089147) (lf 2089147)) (node (lf 66528037642313) (lf 107759119400986) (lf 66528037642313) (lf 66528037642313)) (lf 125355600674856)) (node (node (lf 1252030384766599174) (lf 963875879145439286) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 48933703852041) (lf 1130496974890811412) (lf 48933703852041) (lf 48933703852041)) (lf 2007251) (lf 15301640264)) (node (node (lf 88859811084653856798556166) (lf 1053944574500356154) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14430134467) (lf 138001863393348) (lf 14430134467) (lf 14430134467)) (lf 3178765) (lf 810733699665920028)) (node (node (lf 1062944631225090188) (lf 136347495645256) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332689952801) (lf 74773770780680) (lf 53332689952801) (lf 53332689952801)) (lf 3318163) (lf 92365016973352))) (node (node (node (lf 221195) (lf 864790089333997620) (lf 221195) (lf 221195)) (node (lf 8338874188302428700867) (lf 1117021358502264922) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9224444022773874507946) (lf 936839988938145830) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 12080037940)) (node (node (lf 10537304204) (lf 1035940071326974006) (lf 10537304204) (lf 10537304204)) (node (lf 1679437) (lf 138004682096662) (lf 1679437) (lf 1679437)) (lf 2007221) (lf 128657088397396)) (node (node (lf 7046766631) (lf 918839883140268096) (lf 7046766631) (lf 7046766631)) (node (lf 135804250415303) (lf 630578716099051528) (lf 135804250415303) (lf 135804250415303)) (lf 3195163) (lf 837755298638151708)) (node (node (lf 132504104607913) (lf 954875277229064268) (lf 132504104607913) (lf 132504104607913)) (node (lf 15772442787) (lf 666609717644263436) (lf 15772442787) (lf 15772442787)) (lf 3375473) (lf 1035920280117641256)))) (node (node (node (node (lf 548899) (lf 8855464068462118993960) (lf 548899) (lf 548899)) (node (lf 134152566751380) (lf 8855401042256591503444) (lf 134152566751380) (lf 134152566751380)) (node (lf 131407143526599) (lf 909808493555531796) (lf 131407143526599) (lf 131407143526599)) (lf 3506559)) (node (node (lf 3288473613) (lf 954862083089530932) (lf 3288473613) (lf 3288473613)) (node (lf 1630279) (lf 137997836353544) (lf 1630279) (lf 1630279)) (node (lf 132507192090855) (lf 1071964470836527172) (lf 132507192090855) (lf 132507192090855)) (lf 15301640246)) (node (node (lf 12013854883) (lf 131948912263222) (lf 12013854883) (lf 12013854883)) (node (lf 6376005711) (lf 16442523680) (lf 6376005711) (lf 6376005711)) (lf 8121032793) (lf 131956428636256)) (node (node (lf 32438747504683) (lf 1144019866924826688) (lf 32438747504683) (lf 32438747504683)) (node (lf 136904298930391) (lf 7453232278088559411208) (lf 136904298930391) (lf 136904298930391)) (lf 3424565) (lf 8265096193911231774748))) (node (node (node (lf 4630618117) (lf 8265006130714777223212) (lf 4630618117) (lf 4630618117)) (node (lf 1405158271735988264) (lf 9150639019429028773972) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 66528037642343) (lf 90166933094422) (lf 66528037642343) (lf 66528037642343)) (lf 128653330300956)) (node (node (lf 10182981059645553156100) (lf 1144013269855060020) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 57729796874311) (lf 137998104739852) (lf 57729796874311) (lf 57729796874311)) (lf 132507057660081) (lf 123158187999296)) (node (node (lf 125905424130181) (lf 1144042956669141046) (lf 125905424130181) (lf 125905424130181)) (node (lf 132506252353741) (lf 137999850209318) (lf 132506252353741) (lf 132506252353741)) (lf 3187075) (lf 756690502929416220)) (node (node (lf 26941055131661) (lf 963886874261880904) (lf 26941055131661) (lf 26941055131661)) (node (lf 794653) (lf 7674737322161552801800) (lf 794653) (lf 794653)) (lf 3293511) (lf 7822194198753371848744))) (node (node (node (lf 40134926016521) (lf 1080958476085837868) (lf 40134926016521) (lf 40134926016521)) (node (lf 1581232) (lf 1035951066443415642) (lf 1581232) (lf 1581232)) (node (lf 108807751488355205353373736) (lf 747687705076613156) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 136350717116456)) (node (node (lf 50029725442067) (lf 1035933474257109046) (lf 50029725442067) (lf 50029725442067)) (node (lf 58829979623499) (lf 16844537878) (lf 58829979623499) (lf 58829979623499)) (lf 2023635) (lf 16643981384)) (node (node (lf 127004935774371) (lf 9371954898024021098554) (lf 127004935774371) (lf 127004935774371)) (node (lf 12544182333624451366932) (lf 1130517868967493702) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3211535) (lf 864776894657511452)) (node (node (lf 7449485359) (lf 1035953265466703944) (lf 7449485359) (lf 7449485359)) (node (lf 15101264080) (lf 666609712409772044) (lf 15101264080) (lf 15101264080)) (lf 3424613) (lf 7822257249148155150376))) (node (node (node (lf 42334217805837) (lf 8412580087702768582708) (lf 42334217805837) (lf 42334217805837)) (node (lf 55530505183301) (lf 9150612004428334268512) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906726061) (lf 1071947978162110502) (lf 15906726061) (lf 15906726061)) (lf 116560312827956)) (node (node (lf 10537304204) (lf 116554273030198) (lf 10537304204) (lf 10537304204)) (node (lf 5167996941) (lf 138000118136858) (lf 5167996941) (lf 5167996941)) (lf 8121147479) (lf 14362034262)) (node (node (lf 7046766629) (lf 7896161332227578953792) (lf 7046766629) (lf 7046766629)) (node (lf 1108004270019068102) (lf 7453115184498247565320) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3211553) (lf 7822284264148849655836)) (node (node (lf 131954281685160) (lf 9150539935839179931724) (lf 131954281685160) (lf 131954281685160)) (node (lf 1603338648727339044) (lf 936825693675896844) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3359091) (lf 7822338313941447966760)))) (node (node (node (node (lf 1597573) (lf 7822230229749414133804) (lf 1597573) (lf 1597573)) (node (lf 3691405335) (lf 1053958868151517268) (lf 3691405335) (lf 3691405335)) (node (lf 135805726941351) (lf 972858889278275604) (lf 135805726941351) (lf 135805726941351)) (lf 92369446043676)) (node (node (lf 3288604689) (lf 8855392017465150701620) (lf 3288604689) (lf 3288604689)) (node (lf 98531217821735768226848774) (lf 1130500272620437512) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 139654084813034) (lf 972886377472131142) (lf 139654084813034) (lf 139654084813034)) (lf 16643981366)) (node (node (lf 1351717) (lf 1035951066443415606) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 1130496975964553252) (lf 6375989319) (lf 6375989319)) (lf 16712106200) (lf 128658162139236)) (node (node (lf 90067113590792198824411146) (lf 9371954901322555981888) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 136354476007638) (lf 8781397851398063046664) (lf 136354476007638) (lf 136354476007638)) (lf 3277113) (lf 1053928081825939484))) (node (node (node (lf 13221568645) (lf 7896161321232462676012) (lf 13221568645) (lf 13221568645)) (node (lf 172627285393434) (lf 1008923970718351446) (lf 172627285393434) (lf 172627285393434)) (node (lf 66527500754985) (lf 972885277557686294) (lf 66527500754985) (lf 66527500754985)) (lf 11274731560)) (node (node (lf 99516339626117) (lf 8855446060660679245876) (lf 99516339626117) (lf 99516339626117)) (node (lf 57729259986953) (lf 1130496974353940492) (lf 57729259986953) (lf 57729259986953)) (lf 974947) (lf 131954281152576)) (node (node (lf 6641602578041397330052) (lf 8265006138411358617658) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16107962577) (lf 1130512369530224682) (lf 16107962577) (lf 16107962577)) (lf 3318163) (lf 9150341751067296202780)) (node (node (lf 97318390292621) (lf 1080980466318344264) (lf 97318390292621) (lf 97318390292621)) (node (lf 12839366270349736509468) (lf 8781541966586139164680) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3342667) (lf 7084360464600666636328))) (node (node (node (lf 9740205152082650513412) (lf 864790088797044788) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 5033746499) (lf 1144037459110920282) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098538) (lf 792724800862027814) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 11543314476)) (node (node (lf 10404368996933625331722) (lf 125351037042742) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 99740291233317385855918090) (lf 138000118136854) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2056371) (lf 123158993305676)) (node (node (lf 15436415143) (lf 8855491099955487916090) (lf 15436415143) (lf 15436415143)) (node (lf 9002984002601856041108) (lf 138002266046538) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195157) (lf 963856087936057372)) (node (node (lf 1450033) (lf 1080990361923141704) (lf 1450033) (lf 1450033)) (node (lf 15504023779) (lf 6272559594774731063308) (lf 15504023779) (lf 15504023779)) (lf 3424615) (lf 864783493472190504))) (node (node (node (lf 112711552966797) (lf 918833285130944564) (lf 112711552966797) (lf 112711552966797)) (node (lf 117111747289283) (lf 9371999954911015813216) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676941) (lf 93465468452906) (lf 15906676941) (lf 15906676941)) (lf 125356405981236)) (node (node (lf 10625756967207516209168) (lf 1080980466318344246) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 114912724082829) (lf 138002265882650) (lf 114912724082829) (lf 114912724082829)) (lf 8523800631) (lf 131955757547606)) (node (node (lf 57727649128457) (lf 8486457142587358347328) (lf 57727649128457) (lf 57727649128457)) (node (lf 53332287348821) (lf 666607518621007880) (lf 53332287348821) (lf 53332287348821)) (lf 3211559) (lf 9371810766343270563868)) (node (node (lf 3959840787) (lf 1080976068271882316) (lf 3959840787) (lf 3959840787)) (node (lf 1099008066820260036) (lf 747674506507845644) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3375481) (lf 8855355982071061905448)))) (node (node (node (node (lf 106663500726404) (lf 954857684640120876) (lf 106663500726404) (lf 106663500726404)) (node (lf 3691421737) (lf 8412724220483030745172) (lf 3691421737) (lf 3691421737)) (node (lf 1108016365720846502) (lf 972858889278324756) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 102265050841116)) (node (node (lf 1812127763) (lf 8265105214304626065460) (lf 1812127763) (lf 1812127763)) (node (lf 15436669122) (lf 1130522262853320712) (lf 15436669122) (lf 15436669122)) (node (lf 62129856913457) (lf 111057654497354) (lf 62129856913457) (lf 62129856913457)) (lf 117660227125306)) (node (node (lf 99517145063587) (lf 1144037459110920246) (lf 99517145063587) (lf 99517145063587)) (node (lf 62127843434569) (lf 1130514568150859812) (lf 62127843434569) (lf 62127843434569)) (lf 2056429) (lf 128658296356966)) (node (node (lf 129205167022243) (lf 9371972915721065496640) (lf 129205167022243) (lf 129205167022243)) (node (lf 52232909905947) (lf 792708308187611144) (lf 52232909905947) (lf 52232909905947)) (lf 3473723) (lf 8634085118581622439964))) (node (node (node (lf 11074183301) (lf 8855392013067104190508) (lf 11074183301) (lf 11074183301)) (node (lf 137451504287914) (lf 1144031961552732246) (lf 137451504287914) (lf 137451504287914)) (node (lf 62129454227497) (lf 114356189265942) (lf 62129454227497) (lf 62129454227497)) (lf 116559507521576)) (node (node (lf 810733704834072708) (lf 9150666023434607001652) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 57730333745221) (lf 1130534357749841932) (lf 57730333745221) (lf 57730333745221)) (lf 1666396739890462770) (lf 14227767368)) (node (node (lf 56628003282983) (lf 9371900854828492554298) (lf 56628003282983) (lf 56628003282983)) (node (lf 6107619411) (lf 1130534359763107882) (lf 6107619411) (lf 6107619411)) (lf 3227913) (lf 8855211860285916020764)) (node (node (lf 130304007577741) (lf 1144031961552699464) (lf 130304007577741) (lf 130304007577741)) (node (lf 69825364451415) (lf 936823496263729160) (lf 69825364451415) (lf 69825364451415)) (lf 3490133) (lf 864783491727278120))) (node (node (node (lf 11275411588) (lf 1026919677798301748) (lf 11275411588) (lf 11275411588)) (node (lf 15235326147) (lf 1053968763756265562) (lf 15235326147) (lf 15235326147)) (node (lf 129207851638955) (lf 909818390502785062) (lf 129207851638955) (lf 129207851638955)) (lf 11543461932)) (node (node (lf 2214830107) (lf 954875276826345526) (lf 2214830107) (lf 2214830107)) (node (lf 128656552321218) (lf 138002265882646) (lf 128656552321218) (lf 128656552321218)) (lf 9224480056518695862450) (lf 14227816532)) (node (node (lf 22542605918217) (lf 1008911876090298432) (lf 22542605918217) (lf 22542605918217)) (node (lf 52232775720983) (lf 1130534362313244752) (lf 52232775720983) (lf 52232775720983)) (lf 3227927) (lf 1035913683047727132)) (node (node (lf 91882494649641645356941328) (lf 1144042956669141064) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 15772475619) (lf 7453151215494289850380) (lf 15772475619) (lf 15772475619)) (lf 3391851) (lf 954855485617012776))) (node (node (node (lf 112161730035853) (lf 1026919677798449204) (lf 112161730035853) (lf 112161730035853)) (node (lf 117111747289221) (lf 9150666049822886068324) (lf 117111747289221) (lf 117111747289221)) (node (lf 1957999) (lf 7674737355146901635140) (lf 1957999) (lf 1957999)) (lf 136351522422836)) (node (node (lf 2617548835) (lf 1035945568885194806) (lf 2617548835) (lf 2617548835)) (node (lf 130305886822541) (lf 138004682096666) (lf 130305886822541) (lf 130305886822541)) (lf 17114800375) (lf 15301640282)) (node (node (lf 97318121824393) (lf 9371900858127027437632) (lf 97318121824393) (lf 97318121824393)) (node (lf 66526963769431) (lf 74768938385416) (lf 66526963769431) (lf 66526963769431)) (lf 3195179) (lf 1008892084880998428)) (node (node (lf 12550824099) (lf 8634085144969901506636) (lf 12550824099) (lf 12550824099)) (node (lf 1099008066820014244) (lf 76972793528332) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3187075) (lf 8634031081983163662376))))) (node (node (node (node (node (lf 548869) (lf 8634085125178692206632) (lf 548869) (lf 548869)) (node (lf 1387137825643986964) (lf 963886874530332756) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 108203214782563847118798918) (lf 972854492306014220) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408255)) (node (node (lf 9961593105863934033926) (lf 918833286070501428) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1026932878448541828) (lf 1130480481410842632) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826572574823) (lf 936856481612562500) (lf 69826572574823) (lf 69826572574823)) (lf 14362001462)) (node (node (lf 12013838499) (lf 125351037190198) (lf 12013838499) (lf 12013838499)) (node (lf 1062963875027648652) (lf 138002265882656) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16577781975) (lf 125359358771296)) (node (node (lf 92919873962120) (lf 1053947873035239488) (lf 92919873962120) (lf 92919873962120)) (node (lf 66526963769417) (lf 738665112659066888) (lf 66526963769417) (lf 66526963769417)) (lf 3309873) (lf 8855355975473992138780))) (node (node (node (lf 4630585349) (lf 837764094731173932) (lf 4630585349) (lf 4630585349)) (node (lf 8120705077) (lf 9371954912317672259668) (lf 8120705077) (lf 8120705077)) (node (lf 66527500755045) (lf 7674755343157132083220) (lf 66527500755045) (lf 66527500755045)) (lf 10469720092)) (node (node (lf 10182836931262867980292) (lf 1053941275965472820) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 57729259987013) (lf 1103463281961631756) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657386792259289136) (lf 118754235891800) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 116561118134336)) (node (node (lf 125905692598437) (lf 1053968763756265526) (lf 125905692598437) (lf 125905692598437)) (node (lf 101553310987325458780586000) (lf 1130514568285077542) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 210015244697694) (lf 136355548954736)) (node (node (lf 128655344099490) (lf 1035940071326974024) (lf 128655344099490) (lf 128655344099490)) (node (lf 745501) (lf 882780300735184904) (lf 745501) (lf 745501)) (lf 3211591) (lf 8855491083462813499420))) (node (node (node (lf 319495) (lf 1026915279752085548) (lf 319495) (lf 319495)) (node (lf 17047224506) (lf 9150666042126304673878) (lf 17047224506) (lf 17047224506)) (node (lf 66528037642281) (lf 1071967769371164698) (lf 66528037642281) (lf 66528037642281)) (lf 126455112319016)) (node (node (lf 1252047976952643590) (lf 105559156588598) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 57729796874249) (lf 1130514567077117972) (lf 57729796874249) (lf 57729796874249)) (lf 2007219) (lf 15435874376)) (node (node (lf 88859811120682653817520134) (lf 1080966172667232314) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430134419) (lf 134703328591940) (lf 14430134419) (lf 14430134419)) (lf 3195149) (lf 7822230220953321111580)) (node (node (lf 1062946280693858444) (lf 139646433181768) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101264080) (lf 1071931485487611912) (lf 15101264080) (lf 15101264080)) (lf 3514795) (lf 1008898681950617640))) (node (node (node (lf 352267) (lf 7822284277342989189172) (lf 352267) (lf 352267)) (node (lf 1613893) (lf 1144042956669141082) (lf 1613893) (lf 1613893)) (node (lf 16175177963) (lf 8781587019075087368230) (lf 16175177963) (lf 16175177963)) (lf 105565196386356)) (node (node (lf 1286292) (lf 1080976068271767606) (lf 1286292) (lf 1286292)) (node (lf 44535388921925) (lf 16844587034) (lf 44535388921925) (lf 44535388921925)) (lf 2023543) (lf 131955623329876)) (node (node (lf 57727112241161) (lf 8265060184905422045248) (lf 57727112241161) (lf 57727112241161)) (node (lf 1108004270019068102) (lf 630578716367486984) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3244315) (lf 8855274910680699322396)) (node (node (lf 105564995944616) (lf 8265096220299510841420) (lf 105564995944616) (lf 105564995944616)) (node (lf 1876069) (lf 8781316788803793485836) (lf 1876069) (lf 1876069)) (lf 3408241) (lf 1080956277062434856)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150611973642008690728) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1098977826827436180) (lf 1008922871206723668) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 131407143526567) (lf 81370168868884) (lf 131407143526567) (lf 131407143526567)) (lf 3539327)) (node (node (lf 2214731785) (lf 8265096207105371308084) (lf 2214731785) (lf 2214731785)) (node (lf 56630687899719) (lf 1130493675550572552) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203907735783) (lf 909835983359918150) (lf 140203907735783) (lf 140203907735783)) (lf 15435874358)) (node (node (lf 15235080355) (lf 136347495645238) (lf 15235080355) (lf 15235080355)) (node (lf 5302214727) (lf 16845176864) (lf 5302214727) (lf 5302214727)) (lf 1693419988264484952) (lf 136354475212896)) (node (node (lf 58827026571307) (lf 8412724209487914467392) (lf 58827026571307) (lf 58827026571307)) (node (lf 136904298930389) (lf 7969741112153366380552) (lf 136904298930389) (lf 136904298930389)) (lf 3473717) (lf 8486457122796149047324))) (node (node (node (lf 9463472261) (lf 954857684640268332) (lf 9463472261) (lf 9463472261)) (node (lf 1405189058732654632) (lf 9371999948313946046548) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 62129454243913) (lf 96764002959382) (lf 62129454243913) (lf 62129454243913)) (lf 131951865233436)) (node (node (lf 99516339626131) (lf 8412724202890844700724) (lf 99516339626131) (lf 99516339626131)) (node (lf 44535120453641) (lf 137998104789004) (lf 44535120453641) (lf 44535120453641)) (lf 132507124990160) (lf 125357211287616)) (node (node (lf 99517413499013) (lf 1144046255204073526) (lf 99517413499013) (lf 99517413499013)) (node (lf 131956429430988) (lf 1130534359494672422) (lf 131956429430988) (lf 131956429430988)) (lf 3219847) (lf 7084306414808068325404)) (node (node (lf 24741897609229) (lf 116554273030216) (lf 24741897609229) (lf 24741897609229)) (node (lf 696397) (lf 7969885227341442498568) (lf 696397) (lf 696397)) (lf 3162443) (lf 8264916056523206393896))) (node (node (node (lf 9740061023700435124228) (lf 1144008871808548908) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1597507) (lf 1053965465221333082) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 972867686445547556) (lf 1925227) (lf 1925227)) (lf 98967589650476)) (node (node (lf 50031738724379) (lf 116553870278710) (lf 50031738724379) (lf 50031738724379)) (node (lf 58829979639883) (lf 16844587030) (lf 58829979639883) (lf 58829979639883)) (lf 2023603) (lf 17046683720)) (node (node (lf 11275657378) (lf 8634112156672061128762) (lf 11275657378) (lf 11275657378)) (node (lf 119311307415701) (lf 138001997611078) (lf 119311307415701) (lf 119311307415701)) (lf 3244303) (lf 85766739247132)) (node (node (lf 3154468903) (lf 1080989262411497544) (lf 3154468903) (lf 3154468903)) (node (lf 6913040483) (lf 666609712812425228) (lf 6913040483) (lf 6913040483)) (lf 3457381) (lf 8264979106917989695528))) (node (node (node (lf 80999653353768227677749252) (lf 8486367063997741006900) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 55531042054213) (lf 9371972933313251541088) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175177957) (lf 882798992432857130) (lf 16175177957) (lf 16175177957)) (lf 117659824472116)) (node (node (lf 1297071879269613584) (lf 1008922871206674486) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 44535388872717) (lf 138000520839194) (lf 44535388872717) (lf 44535388872717)) (lf 8121147447) (lf 123159664394326)) (node (node (lf 57727112224777) (lf 954868680159297600) (lf 57727112224777) (lf 57727112224777)) (node (lf 135254427492550) (lf 7674476113383164837896) (lf 135254427492550) (lf 135254427492550)) (lf 3244321) (lf 864776896402423836)) (node (node (lf 1466419) (lf 8265105227498765598796) (lf 1466419) (lf 1466419)) (node (lf 1603336999258325028) (lf 76972793446412) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391859) (lf 8265060171711282511912)))) (node (node (node (node (lf 1335443) (lf 810742496966901804) (lf 1335443) (lf 1335443)) (node (lf 3691307031) (lf 1080980466318393428) (lf 3691307031) (lf 3691307031)) (node (lf 131407143297191) (lf 81370168901652) (lf 131407143297191) (lf 131407143297191)) (lf 94568469331996)) (node (node (lf 5436088337) (lf 9150539922645040398388) (lf 5436088337) (lf 5436088337)) (node (lf 98531217821735768159698950) (lf 1130512367248523272) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139654084813030) (lf 972886378143219782) (lf 139654084813030) (lf 139654084813030)) (lf 17046683702)) (node (node (lf 55528357404707) (lf 1053965465221333046) (lf 55528357404707) (lf 55528357404707)) (node (lf 7449731143) (lf 1130500274499485732) (lf 7449731143) (lf 7449731143)) (lf 2089211) (lf 131956697071716)) (node (node (lf 90068884478223274941366282) (lf 8486529200181396406336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 136354476007636) (lf 7231889363602151653384) (lf 136354476007636) (lf 136354476007636)) (lf 3309881) (lf 1080949679992815644))) (node (node (node (lf 10000375941) (lf 954857685043019820) (lf 10000375941) (lf 10000375941)) (node (lf 172627285327898) (lf 1035945568885227606) (lf 172627285327898) (lf 172627285327898)) (node (lf 57731273269289) (lf 107759119400982) (lf 57731273269289) (lf 57731273269289)) (lf 105564391079976)) (node (node (lf 117108525670533) (lf 9150593965840568942644) (lf 117108525670533) (lf 117108525670533)) (node (lf 48933703852101) (lf 1130512367516958732) (lf 48933703852101) (lf 48933703852101)) (lf 974899) (lf 136352327729216)) (node (node (lf 8412526040113757855906) (lf 954865381624414266) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728595) (lf 1130514568553513002) (lf 1728595) (lf 1728595)) (lf 3326211) (lf 774704901438930972)) (node (node (lf 95119232770189) (lf 1117009263874179144) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332690034775) (lf 7674755336560062316552) (lf 53332690034775) (lf 53332690034775)) (lf 3211601) (lf 7822230227550390878248))) (node (node (node (lf 9740205152083120300038) (lf 954862082686631988) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 13356277955) (lf 1053967664244621402) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545428901930) (lf 7969876236634862157862) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 112161729380396)) (node (node (lf 1286173) (lf 126450682888246) (lf 1286173) (lf 1286173)) (node (lf 99740291233317385788735498) (lf 138000520839190) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1859795) (lf 131955086458956)) (node (node (lf 15436406946) (lf 9371999934020294885434) (lf 15436406946) (lf 15436406946)) (node (lf 1098995421161226388) (lf 1130534361910591562) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3227925) (lf 85767947206684)) (node (node (lf 62126769446957) (lf 1117019159478976584) (lf 62126769446957) (lf 62126769446957)) (node (lf 15772459235) (lf 6493920523659648335884) (lf 15772459235) (lf 15772459235)) (lf 3457383) (lf 8412580081105698816040))) (node (node (node (lf 94568470126724) (lf 954862082686779444) (lf 94568470126724) (lf 94568470126724)) (node (lf 125907840311491) (lf 9372026976508780085344) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906676909) (lf 1071950177185366058) (lf 15906676909) (lf 15906676909)) (lf 126455917625396)) (node (node (lf 1297089473536073744) (lf 1117009263874179126) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 130306155323589) (lf 138002668584986) (lf 130306155323589) (lf 130306155323589)) (lf 7986798679) (lf 136353804124246)) (node (node (lf 7046766601) (lf 8634031095177303195712) (lf 7046766601) (lf 7046766601)) (node (lf 48934106603593) (lf 74768535699464) (lf 48934106603593) (lf 48934106603593)) (lf 3227943) (lf 918820090991411228)) (node (node (lf 12550840499) (lf 1117004865827717196) (lf 12550840499) (lf 12550840499)) (node (lf 1099008066820260004) (lf 891789696731185164) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3408249) (lf 954855486019764264)))) (node (node (node (node (lf 1089541) (lf 963864884029079596) (lf 1089541) (lf 1089541)) (node (lf 8120623157) (lf 8486511196778003169364) (lf 8120623157) (lf 8120623157)) (node (lf 1071983720075411622) (lf 7453367392674450538516) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 105563585773596)) (node (node (lf 5570256915) (lf 9371909858729212428340) (lf 5570256915) (lf 5570256915)) (node (lf 126458200121538) (lf 137997836861448) (lf 126458200121538) (lf 126458200121538)) (node (lf 62129454063665) (lf 972891875030270032) (lf 62129454063665) (lf 62129454063665)) (lf 12482986042)) (node (node (lf 125905424130211) (lf 1035953265466703926) (lf 125905424130211) (lf 125905424130211)) (node (lf 53331750395977) (lf 137999715909668) (lf 53331750395977) (lf 53331750395977)) (lf 16779215084) (lf 131956831289446)) (node (node (lf 102266125508770) (lf 9371999937318829768768) (lf 102266125508770) (lf 102266125508770)) (node (lf 52232909840411) (lf 7305793433487435923464) (lf 52232909840411) (lf 52232909840411)) (lf 3522875) (lf 8855446047466539712540))) (node (node (node (lf 13221666949) (lf 9371900847131911159852) (lf 13221666949) (lf 13221666949)) (node (lf 1581243) (lf 8486511197877514797142) (lf 1581243) (lf 1581243)) (node (lf 66527500738633) (lf 118754235842582) (lf 66527500738633) (lf 66527500738633)) (lf 117659019165736)) (node (node (lf 954848892909928580) (lf 105557948629046) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 48933166948361) (lf 137998641610772) (lf 48933166948361) (lf 48933166948361)) (lf 2023669) (lf 14362001480)) (node (node (lf 56628540153895) (lf 8265105217603160948794) (lf 56628540153895) (lf 56628540153895)) (node (lf 14430150867) (lf 1130512369932877872) (lf 14430150867) (lf 14430150867)) (lf 3260681) (lf 9371720694350722990108)) (node (node (lf 792728653582860428) (lf 123151745499208) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 69825364451407) (lf 8781587002582412951560) (lf 69825364451407) (lf 69825364451407)) (lf 3424599) (lf 92363809013800))) (node (node (node (lf 11275411588) (lf 1035926877187260468) (lf 11275411588) (lf 11275411588)) (node (lf 13624729795) (lf 1080990361923141722) (lf 13624729795) (lf 13624729795)) (node (lf 9224444023324234498250) (lf 909818391173873702) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 123156845821996)) (node (node (lf 15944730714125) (lf 112156226453558) (lf 15944730714125) (lf 15944730714125)) (node (lf 15705145547) (lf 138002668584982) (lf 15705145547) (lf 15705145547)) (lf 2040053) (lf 123159530176596)) (node (node (lf 3288670247) (lf 1026926274868215872) (lf 3288670247) (lf 3288670247)) (node (lf 52232641372183) (lf 16845176926) (lf 52232641372183) (lf 52232641372183)) (lf 3277079) (lf 1053928081825644572)) (node (node (lf 106114751766697) (lf 1117024657037197384) (lf 106114751766697) (lf 106114751766697)) (node (lf 15504007363) (lf 7674512144379207122956) (lf 15504007363) (lf 15504007363)) (lf 3441003) (lf 92365017120808))) (node (node (node (lf 918828892453707908) (lf 1035926877187407924) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 125907840311429) (lf 9372063007504822370404) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856929895) (lf 7969885260326791331908) (lf 62129856929895) (lf 62129856929895)) (lf 139650057355316)) (node (node (lf 2885984291) (lf 1080981565829988406) (lf 2885984291) (lf 2885984291)) (node (lf 1062963875027697860) (lf 137999849668640) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16712130791) (lf 15704342618)) (node (node (lf 97318121808009) (lf 963875879414054976) (lf 97318121808009) (lf 97318121808009)) (node (lf 66526426882121) (lf 74773770223624) (lf 66526426882121) (lf 66526426882121)) (lf 3391789) (lf 7822338307344378200092)) (node (node (lf 12550824083) (lf 8855446073854818779212) (lf 12550824083) (lf 12550824083)) (node (lf 1892455) (lf 7231889365801174908940) (lf 1892455) (lf 1892455)) (lf 3219847) (lf 1008898681950912552))))) (node (node (node (node (node (lf 286739) (lf 8855446054063609479208) (lf 286739) (lf 286739)) (node (lf 99517816152213) (lf 8265105231896812109908) (lf 99517816152213) (lf 99517816152213)) (node (lf 108203214782563847118798886) (lf 1071933684510949388) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3441023)) (node (node (lf 1140957193) (lf 8265060178308352278580) (lf 1140957193) (lf 1140957193)) (node (lf 1026937276495052932) (lf 137997836271624) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826438324327) (lf 972885278631592004) (lf 69826438324327) (lf 69826438324327)) (lf 737334)) (node (node (lf 15235063971) (lf 126450683035702) (lf 15235063971) (lf 15235063971)) (node (lf 5436465227) (lf 138002668584992) (lf 5436465227) (lf 5436465227)) (lf 1144050661371723990) (lf 126458870415456)) (node (node (lf 96768366002312) (lf 1080969471202115648) (lf 96768366002312) (lf 96768366002312)) (node (lf 123709622509781) (lf 6272640657369000624136) (lf 123709622509781) (lf 123709622509781)) (lf 3375413) (lf 9150503880653881835548))) (node (node (node (lf 1409392645) (lf 9371783753541599313964) (lf 1409392645) (lf 1409392645)) (node (lf 8120606761) (lf 9371972926716181774420) (lf 8120606761) (lf 8120606761)) (node (lf 57731273498697) (lf 936830093333495828) (lf 57731273498697) (lf 57731273498697)) (lf 123155772080156)) (node (node (lf 10182981046450943836164) (lf 1080962874132348980) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 40136939708425) (lf 1130484879725854732) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192107185) (lf 1071975465952804952) (lf 132507192107185) (lf 132507192107185)) (lf 117660629778496)) (node (node (lf 99517145063557) (lf 1080990361923141686) (lf 99517145063557) (lf 99517145063557)) (node (lf 101553901283135817486237712) (lf 1130517866820010022) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 210015244632158) (lf 139654083887216)) (node (node (lf 1417261) (lf 1080976068271767624) (lf 1417261) (lf 1417261)) (node (lf 794709) (lf 8781532959386884407304) (lf 794709) (lf 794709)) (lf 3227975) (lf 9150638988642703196188))) (node (node (node (lf 581639) (lf 1035922479141044268) (lf 581639) (lf 581639)) (node (lf 1581121) (lf 9372026971011221946454) (lf 1581121) (lf 1581121)) (node (lf 62129453998121) (lf 118754235842586) (lf 62129453998121) (lf 62129453998121)) (lf 128654135607336)) (node (node (lf 1252047979033059334) (lf 1008911876090232886) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 57730333745161) (lf 137998642167828) (lf 57730333745161) (lf 57730333745161)) (lf 2056439) (lf 15704342600)) (node (node (lf 88859811120685952419553286) (lf 1144016568389943354) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1744981) (lf 1130534361507938372) (lf 1744981) (lf 1744981)) (lf 3244301) (lf 810733700873879580)) (node (node (lf 3288719403) (lf 1117015860944044104) (lf 3288719403) (lf 3288719403)) (node (lf 1843416) (lf 1071931485487693832) (lf 1843416) (lf 1843416)) (lf 3375461) (lf 1026913080728535080))) (node (node (node (lf 614411) (lf 864790090541957172) (lf 614411) (lf 614411)) (node (lf 55530236715075) (lf 1117024657037197402) (lf 55530236715075) (lf 55530236715075)) (node (lf 15906726117) (lf 972868785957175334) (lf 15906726117) (lf 15906726117)) (lf 12080185396)) (node (node (lf 1286284) (lf 1144026463994478646) (lf 1286284) (lf 1286284)) (node (lf 44535388921869) (lf 137999715434522) (lf 44535388921869) (lf 44535388921869)) (lf 8523817079) (lf 136353669906516)) (node (node (lf 26940786647049) (lf 8855355995265201438784) (lf 26940786647049) (lf 26940786647049)) (node (lf 118761685926086) (lf 6124949611188743929864) (lf 118761685926086) (lf 118761685926086)) (lf 3277083) (lf 9371783744745506291740)) (node (node (lf 131953275011240) (lf 8412670172889455689804) (lf 131953275011240) (lf 131953275011240)) (node (lf 57731139018789) (lf 882782497342144524) (lf 57731139018789) (lf 57731139018789)) (lf 3457393) (lf 1116985074618269736)))) (node (node (node (node (lf 1204357) (lf 9150620980841263448104) (lf 1204357) (lf 1204357)) (node (lf 134152566636692) (lf 1026937269984641108) (lf 134152566636692) (lf 134152566636692)) (node (lf 127008828350631) (lf 747678904554307604) (lf 127008828350631) (lf 127008828350631)) (lf 94564040146951)) (node (node (lf 3288473609) (lf 8486457135990288580660) (lf 3288473609) (lf 3288473609)) (node (lf 98530627489893313900199942) (lf 1130494775062216712) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1144046262788374758) (lf 7969930297422576746566) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 15704342582)) (node (node (lf 12013887651) (lf 139646433181750) (lf 12013887651) (lf 12013887651)) (node (lf 6375989323) (lf 138004682096672) (lf 6375989323) (lf 6375989323)) (lf 16712122612) (lf 139653010145376)) (node (node (lf 58827831877675) (lf 8486511185782886891584) (lf 58827831877675) (lf 58827831877675)) (node (lf 123159866687700) (lf 747672311242735624) (lf 123159866687700) (lf 123159866687700)) (lf 3178809) (lf 1008892084881145884))) (node (node (node (lf 10000343173) (lf 94564040376364) (lf 10000343173) (lf 10000343173)) (node (lf 32439015923739) (lf 9150666041026793046100) (lf 32439015923739) (lf 32439015923739)) (node (lf 62129454243881) (lf 909834881834975254) (lf 62129454243881) (lf 62129454243881)) (lf 136349911810076)) (node (node (lf 117108525670547) (lf 8486511179185817124916) (lf 117108525670547) (lf 117108525670547)) (node (lf 57730333745223) (lf 1130493675819008012) (lf 57730333745223) (lf 57730333745223)) (lf 132507124990128) (lf 126456722931776)) (node (node (lf 125906229502117) (lf 1144050653250650166) (lf 125906229502117) (lf 125906229502117)) (node (lf 15034097868) (lf 1130500274902138922) (lf 15034097868) (lf 15034097868)) (lf 3252619) (lf 756690505345335324)) (node (node (lf 1351106279510409228) (lf 1008922871206674504) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 696349) (lf 891787499318853640) (lf 696349) (lf 696349)) (lf 3195211) (lf 8486276985408123666472))) (node (node (node (lf 9740205138888510980100) (lf 8855446056262632734764) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4765294659) (lf 1080987063388209242) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 765703202426667046) (lf 61030076604459) (lf 61030076604459)) (lf 11543167020)) (node (node (lf 50031738707987) (lf 6040387638) (lf 50031738707987) (lf 50031738707987)) (node (lf 99739700883462732043010058) (lf 137999715434518) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2056419) (lf 116561923440716)) (node (node (lf 126455112851618) (lf 8855473085556978401338) (lf 126455112851618) (lf 126455112851618)) (node (lf 1098997070630109380) (lf 138001997692998) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3260687) (lf 918820090991263772)) (node (node (lf 7449468971) (lf 1117018059967332424) (lf 7449468971) (lf 7449468971)) (node (lf 7181475939) (lf 6051198665889813790732) (lf 7181475939) (lf 7181475939)) (lf 3506533) (lf 864783492264230952))) (node (node (node (lf 81000833945388945089052676) (lf 8855301945472603127860) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 55530236715013) (lf 8855491120846208843872) (lf 55530236715013) (lf 55530236715013)) (node (lf 16175177933) (lf 891806191687614506) (lf 16175177933) (lf 16175177933)) (lf 12080332852)) (node (node (lf 1297089471455658000) (lf 1026937269984591926) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 114912724082885) (lf 138001863180314) (lf 114912724082885) (lf 114912724082885)) (lf 8523800679) (lf 125358687682646)) (node (node (lf 3288670217) (lf 8265096213702441074752) (lf 3288670217) (lf 3288670217)) (node (lf 135254360342726) (lf 7453151213295266594824) (lf 135254360342726) (lf 135254360342726)) (lf 3293473) (lf 8265006121918684200988)) (node (node (lf 3691421747) (lf 1008918473160212556) (lf 3691421747) (lf 3691421747)) (node (lf 1603338648727093284) (lf 747674506507796492) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3424627) (lf 8412634124301227360296)))) (node (node (node (node (lf 1597587) (lf 8264952087519248678956) (lf 1597587) (lf 1597587)) (node (lf 7986405399) (lf 1117009263874228308) (lf 7986405399) (lf 7986405399)) (node (lf 135805189808295) (lf 747678904554356756) (lf 135805189808295) (lf 135805189808295)) (lf 98966515908636)) (node (node (lf 1543675923) (lf 9371900851529957670964) (lf 1543675923) (lf 1543675923)) (node (lf 127008023044291) (lf 1130514566271811592) (lf 127008023044291) (lf 127008023044291)) (node (lf 139654017663206) (lf 108858631241798) (lf 139654017663206) (lf 139654017663206)) (lf 105565599039546)) (node (node (lf 55528357437477) (lf 1080987063388209206) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449862223) (lf 1130511269615927332) (lf 7449862223) (lf 7449862223)) (lf 2056427) (lf 136354743648356)) (node (node (lf 90068884532267570048622602) (lf 8634103152771341254720) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6376087627) (lf 7305676339897124077576) (lf 6376087627) (lf 6376087627)) (lf 3359035) (lf 1116978477548650524))) (node (node (node (lf 11074117765) (lf 8265096202707324796972) (lf 11074117765) (lf 11074117765)) (node (lf 1414162721943142426) (lf 1053959967663145046) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66528037642341) (lf 936859778536783894) (lf 66528037642341) (lf 66528037642341)) (lf 11274879016)) (node (node (lf 117110136348821) (lf 9371954894725486215220) (lf 117110136348821) (lf 117110136348821)) (node (lf 57729796874309) (lf 1130514566540247052) (lf 57729796874309) (lf 57729796874309)) (lf 811059) (lf 139650862661696)) (node (node (lf 8412490009117514285188) (lf 8265096210403906191418) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5839167571) (lf 138000118562858) (lf 5839167571) (lf 5839167571)) (lf 3482023) (lf 7895981168451274506268)) (node (node (lf 97318390243469) (lf 117653784674376) (lf 97318390243469) (lf 97318390243469)) (node (lf 69825498701915) (lf 909801898499457032) (lf 69825498701915) (lf 69825498701915)) (lf 3244369) (lf 810740297943646248))) (node (node (node (lf 11275411588) (lf 98962086740020) (lf 11275411588) (lf 11275411588)) (node (lf 13624713411) (lf 1117018059967332442) (lf 13624713411) (lf 13624713411)) (node (lf 1630361895557480490) (lf 882796792738512934) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 116559775957036)) (node (node (lf 18143888236565) (lf 131948912115766) (lf 18143888236565) (lf 18143888236565)) (node (lf 129206375243971) (lf 138001863180310) (lf 129206375243971) (lf 129206375243971)) (lf 1859763) (lf 136353133035596)) (node (node (lf 1384489) (lf 954868679756546112) (lf 1384489) (lf 1384489)) (node (lf 1098997070629994644) (lf 138002668699728) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3162391) (lf 1008892084880850972)) (node (node (lf 91880723694654925561987088) (lf 1144040757645852744) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15369789635) (lf 7231790286609372577804) (lf 15369789635) (lf 15369789635)) (lf 3342697) (lf 8855301938875533361192))) (node (node (node (lf 112160656171140) (lf 98962086887476) (lf 112160656171140) (lf 112160656171140)) (node (lf 125908377182403) (lf 8855473108646722584676) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906480301) (lf 936845486496284720) (lf 15906480301) (lf 15906480301)) (lf 128654940913716)) (node (node (lf 10625756967207516209168) (lf 1144030862041055286) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 114912724033677) (lf 16845094938) (lf 114912724033677) (lf 114912724033677)) (lf 7986798647) (lf 139652339056726)) (node (node (lf 97318121824421) (lf 8855392024062220468288) (lf 97318121824421) (lf 97318121824421)) (node (lf 66526426882133) (lf 74768938352648) (lf 66526426882133) (lf 66526426882133)) (lf 3260711) (lf 954848888547246108)) (node (node (lf 12148170915) (lf 1144026463994593356) (lf 12148170915) (lf 12148170915)) (node (lf 1099004218327990436) (lf 909804095509102604) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3449251) (lf 8265096200508301541416)))) (node (node (node (node (lf 872488965) (lf 94564040228908) (lf 872488965) (lf 872488965)) (node (lf 4362526761) (lf 8634085149367948017748) (lf 4362526761) (lf 4362526761)) (node (lf 1108012517094375590) (lf 7674728321559367811092) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 10469572636)) (node (node (lf 12013707411) (lf 1008905279020679220) (lf 12013707411) (lf 12013707411)) (node (lf 15436792007) (lf 134699302060040) (lf 15436792007) (lf 15436792007)) (node (lf 1657386792662138960) (lf 972891875701358672) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 123157785346106)) (node (node (lf 99517413499043) (lf 1053967664244621366) (lf 99517413499043) (lf 99517413499043)) (node (lf 62127843418185) (lf 1130534359360454692) (lf 62127843418185) (lf 62127843418185)) (lf 2089087) (lf 131957099724906)) (node (node (lf 128654404575394) (lf 9150666030031676768320) (lf 128654404575394) (lf 128654404575394)) (node (lf 794715) (lf 7453367386077380771848) (lf 794715) (lf 794715)) (lf 3350935) (lf 9150593952646429409308))) (node (node (node (lf 13221798021) (lf 963864884297777196) (lf 13221798021) (lf 13221798021)) (node (lf 17114341563) (lf 8855446079352376918102) (lf 17114341563) (lf 17114341563)) (node (lf 66527500738601) (lf 91262015504410) (lf 66527500738601) (lf 66527500738601)) (lf 11275026472)) (node (node (lf 954862087049461892) (lf 918839882200645686) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 57729259970569) (lf 137998641659924) (lf 57729259970569) (lf 57729259970569)) (lf 2056437) (lf 737352)) (node (node (lf 56628540203047) (lf 1008908577555562554) (lf 56628540203047) (lf 56628540203047)) (node (lf 14295916739) (lf 1130514568956166192) (lf 14295916739) (lf 14295916739)) (lf 3293449) (lf 810733698457960476)) (node (node (lf 1062946280693907620) (lf 128649974726728) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 69825364418639) (lf 972852292611670024) (lf 69825364418639) (lf 69825364418639)) (lf 3490135) (lf 918826688061030440))) (node (node (node (lf 1376393) (lf 1144013269854765108) (lf 1376393) (lf 1376393)) (node (lf 14161600707) (lf 1144040757645852762) (lf 14161600707) (lf 14161600707)) (node (lf 9224444023324234498218) (lf 7969930279830390702118) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 125355869110316)) (node (node (lf 18143888187405) (lf 1008918473160097846) (lf 18143888187405) (lf 18143888187405)) (node (lf 128656552321218) (lf 16845094934) (lf 128656552321218) (lf 128656552321218)) (lf 2007269) (lf 125358553464916)) (node (node (lf 26940786663433) (lf 1116998268757803072) (lf 26940786663433) (lf 26940786663433)) (node (lf 103367511432038939215151174) (lf 138004682096734) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293463) (lf 1080949679992520732)) (node (node (lf 132503030833321) (lf 1144046255204073544) (lf 132503030833321) (lf 132503030833321)) (node (lf 15504007331) (lf 7969660049559096819724) (lf 15504007331) (lf 15504007331)) (lf 3457387) (lf 1008898681950765096))) (node (node (node (lf 385041) (lf 1080962874132201524) (lf 385041) (lf 385041)) (node (lf 125908377182341) (lf 9150666050922397696102) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826572574827) (lf 891820485338775620) (lf 69826572574827) (lf 69826572574827)) (lf 12885426230)) (node (node (lf 2886000675) (lf 1117010363385823286) (lf 2886000675) (lf 2886000675)) (node (lf 936861435992506508) (lf 138000118136864) (lf 936861435992506508) (lf 936861435992506508)) (lf 16712130775) (lf 16107044954)) (node (node (lf 792726454291169416) (lf 8265105220901695832128) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 53332287332425) (lf 747672307484590088) (lf 53332287332425) (lf 53332287332425)) (lf 3440941) (lf 918820091930968092)) (node (node (lf 837768498751226002) (lf 9150593979034708475980) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 61029942616103) (lf 7674611223571009454092) (lf 61029942616103) (lf 61029942616103)) (lf 3416479) (lf 1053934678895706152))))))
set_option maxRecDepth 524288 in
private def p19358 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bdc56582450a2e2ba412581e302ee05ec2498ae7151200a4119c317100507ce119823503e607c40c58af315122d5455581ad03562b9c0be8aec96ab00b402c4af3808201945658af715ca023406185570aba17ec2f085390a9e0214189830f06162d545794d0f95d6113c5794d0d80620172661ccc31511342e20f849699ef074c0684abf86260c3c67b4abd957e2af455380d715552af606f80d915792afe55f8ae501ba2ab2684c0c30136025c55e4b5596aa0bca599c517166a334c5994d058ada33e62f8853a996b018c5744b23996a010c28c85170a2a0314122824701ea2ca41ae83b507722c8c5328cd3089e2c9267bcb2519a62c8a65ac09b15d1165e301859692a3085434742f38a2e334c16e8ab505e62d2a2a2c5fd0a89253665885c6845f12ec11785c68ae700dc03a419580ca011407f8cb5032a15cc2fe857a904f08744844571808a32d2299c5190a2e14544a8847f129914ae2b885790a5614cc29c85ab104d14be04285490a9a14ac29785390b4e209e413805099bf03e40d24cb581fe050a5adc5171a09214604d88510aed2d5600f804c967f133c263841a967b145c1888315167e334c59e45b1803e021c2d84b5181362baa5a3caf119a62bca58bc04d0002030a564c02f00ad2aee2f8855a951b156c2f8854c90a3332406145858a661612413c00505212096031806515d5208e2fd85568cbf010c32f48038086008c04685b1809a021467b853882732c5c54682a71631034628c851504960912014c51b0a32145c0688139036a00a42b3c1bf0ac304240d24029836a04e406885190a2e145426984c7097e0824014824503ba05345af8afb00320b845aa839d0f861edc10e850f100500a609c8b1f0052055c0b48737154506d609c8b1f165a056459681b516821584068802903662cec0e68065008a2d7c5718cf3010a15342978575042a33ea2b0c0d1005206d45a08b0f0a3214540468aa3005a09140ee805a836b2cb406881a715f6018c2b081b501262c3a2b0ccf316bd06d60e480450a3214542b04139805203440d385190a2a06d40db8b3b168201940e38b5f15c62c3c6798043012604e4596815d0ac333e42a1c247048904e601480d1036a2cec03281b71682071c5af8cf315c6010c5878093010a15242958581034e040409c81d70a5b055c0a64139961e00a406881b70271070612481d681df17ec2b84029957603440e08b0f0112018428d80291676070c0778b5f15c62bec06c804319e614b404281cd165a05dc0a640ef957603445878afb01b200a459d851b0386040459681cd008a006404480610a2e0b845af8ae316aa33cc04d839d01dd09462fe856280532aec06881c1161e022403081a70a32145c0d881a5163e00640148afb01b201b42a1852b0ac20b845af8ae316aa026c1ce80d28383146c28c85170382071410bc103034906362fd85a281df034c04285630bfa152a068c2171a0e2cec0328b0f16be2b8c57d8cf31592026c0688089011a025455d8aa316b600b403c82e305e60bdc5aa8b47073a094406982cf0ace17842d840d18136010c03285190a2e14542968085031606344aa80d1128615841db852b0ad203ba296c09b008614b239bc02d00b5197e04d80850a5b15242a5854d0a5614b429785690ac6156c07780d3076a0312307c0c3009a154e2ab85fb0a7114c62b5839b8bfa154a10bc39b0e6e085a1cdc60f1a0e2cec28b84d1098e2d7c5718afb013614c45aa8cd316a20dbc1ae883e845f180c2f54217904a197c28a851710a20f3c28c88271a0e2cec5af8ae315f6208c1ce839b045e085c2288cb519be1772683c5190a2e0682682c2f305b9340e28c85150489340629985788e6f145c26884c716be2bec58783bb076e0e745648b5519a60b741b787371082039c17983c899ff18142edc5ff0bb533f62bc80850a66154209cc249168104d609a8011027133ee07f814099f3075c042858119ef17ec2a448258a32146c28b84cf097e06845af8ae315f62cec021809b0a622d54170825707e514c657d8b0f159233cc03185190a2e0e74424882503221ce406980e701ca158c2b3803500f214b429882e30a9616c4167808504a202545a382f716b52b2606a80d701b22b2455d8cf5806a01d2679c51706260c3c5a88cd316a933c6080814c8c0318042914cef898e12fc28745e78202053a29bc5370bcd32ce273852319661432676c013003204ca675c03300b514460948cd0821b13841c485108217042c08684da99d3138428e45898bfe1622673c4f5051a0d7a672c1050035338e26e85108bdf17bc25d4ce189ba13f42874cdf8bee17ba2c5c5f70b15130626784c10a3933762908601893e180430185e299b7137c1a74cd9801e005c1414cd784763356081819e99a709741704cd189c60822157c2af17720aac5d642af85522eec1578baa8477146411d4ccf8a2a1472154c2c105522ec2666c29b0a0a0a62665c5a9199317842ae4cc783ea0822082c105020e136a289c4dd0a25331626e84fb0a210db60be805a86cf0db4265836699872a5c1ce8a9c9983138c09483fa997b095c65e4cbf84aa0a6a65ec2ef05b1130e1a1834509b2130c1048cbb8262048400d4cb98bea17262ff85c8996f11dc28e4cb5879e12ea659c5f31963180c3004caf867e0d0400d4cad83e208c2655c10902a9) (ReplayFast.packedGroup 6 0x50406585430f59032606481910282036c2cc88250082033c2ae80850516131c28a851709a20dbc3e680288abb036c2cc8825008215242a585fb0bfa14e42b180d30002026c02782b315c1033e06481910282036c2cc88250082033c09c80850a87036c2cc80410a2e00a40e78ad3166e0d741ce85ed166a157417085e1049a095c2d4828f054e2cc209cc54d0be2156c2a485fb0ad2145428c813901db150c07642938322036c28b8adf073a2b6c170829304ae2b5a064c0cd01920504014828b01b6166426385150a2e13441b787ad0f9b073c5698b3706ba28dc2448a3a8f5b034406d80d5032216644128041010a15242a685fb0be214e42ad813901b2064c2f6835d157208d458e86a182d2200a0c9c041155208d45a08ace827301045848acd06ba031207ec0db0b3220940c9819701fa2c7c58e844f027119860c8814101b6145c2d182e10526095c577464795fe035c56145ed808203122d1c0db0b3214be0638d0f15f50ca622782d4852715342f885a70a9217ec29c824d0032010401282a700a20a440ab8b148323050418a80288283034428a8517092612a40a0831306122d5a0a0c0d10a2e145424984a9092e0ff406d828b0b322094263851909a205040638aeb15f22bd41598ae507920dbc5658af702ea0f0c1ae852f032224f20a0c0d10a2e145424984a9092e0ff40a08b59055a2b841498b5c8283050458482b300822b340ba809b06ba01542a980c482830acc28a8517092e0ff4020832902ea015429c85fb0b460a44129814086530acc28b8515092e0ff4194829381360a4a194c0d10a2e145424984a90932010456e83c302ea0ca402a8cf90b6d0a4e020835d018a332c14945bf8a2a145c66f452f808214ba0a0c0410a2e2d4c66982e1169a093412b81408b57334c5a945798a9202122b7c3c3058a0ca22abc82515d603fc10b45518a2e0c3c1898b4682bf023c0488b0109522c1a0a0cb171685036e0a080410a2e14645658ad115be018c0af866101b62b4c0d2801902062b3c0ad855115c607442ab8217011e021c3508ad48aaf0ff4201829b15b115460a08acb15be145c28c80db15a6069400c82e115b60e745688103159e056c0d0866102be018c0208515092e124c1fe8557042e072456a84a903be2b3456e83c907861ff210bccfd0285036e0a08adf0cc22b440af8acb00c6010428a8517039a036c571849709260ff410b81430af2170c2a880850aaf023c0488ad509522b7210bc16515c1036e0a08ad1039a2b7c3308acb00c6010410b8adb073a113c566808d010a152c2fe85630b5e0b5400480db01a5085e0af80410a2e334c1708ad9049a095c2018ad7054e0a442d585c30af205840a1415f8a2e146407c80ff034a2b4a0a0c15f042e145428b81611a0605040e481cd03a22c0457f8b0f1a0e0784249414195ca08540a0454f8bfe17b425d4141808221440a0421795fa057e02085150a2e14640468cf302be2ba465a8b29157e03441228217165a153c0ee8557164206940d9864700322ac40738b1105c203640b48b25073a1cba2abccb5039e02142a4854d0bf617c42b4855b1645153e55f85170a32068459081cf0cbe035406b80d9158233d455842179652145428b85190926078425481e31656068459383c902ea2c841e187ad0f9a063c402415f842a02340af821715762bb4573864715d607340b0860e842f057c046804100c6026c2df856f0aae157406c85fb0bc214e42a7857716762abc10b4b3b8082056c011804c955f023459d8aaf0c8e058455981cd0c1d2cee0b08b3a8b0733e42c14cf38a2a14642a14b41804605a40264abb811a010428a851702b603ec3078abb03a2170c57d85791681057e046815f0392183a5a0c145167b0ff424b42178a2a145c10b80ff039a02140a48b3d07fa125c5a04b3b811a010428a85170c1e01340e481cd03a2000c0118217028a06cc1fe849716750c4628a8517061a0c445a68b5f19bf105424b4b2f8082009415f804e957f145c55f41398082012428b8b1b19a60b8458c824d04ae0d7409c828e962f0a9c1484b1587fa053a0a0c5170a3233ec0a08cdf15fd183e0208abb0b8615e40a080070006183a55dc0410a7e157c58b4a89862e33ca350c1b31551198628b830f06262b6c6698ad88acb2aec2b242178a2e146458a8217165d191e08186468367145c28c81b30341191e28b85190362068a305cd0501d903c626784c70a2a145c07845bf8136030a2ccc5170a3215822b9c5ff0b3115be020808d01da030c1decabb0ad908d60db8572841312a424940c78a2e1a3c10480c702ae2b2c10a8cf115d1082625f84d30412031c28b821b0ced07ce2a88084818f145c0638646831716fc2e2860a818f031c67b8aec818f031c28a85170a3209140ee866081e3124c20d40c7818e145c28c86a0818f145428b8723034e341c575818b104a08d40f9859d0b4218341de81a9035a2bb45558ae51596010c07885c30af233ec574817b151202340118803009a14e42fd855715ee0efc06340f195ca2b2c02185150a32157c2b78d09018e00d403a80d515e6150c0784af389e20ee429243bd834e341c575818b104a08d45738acb0a2e2bdc572890900860eec1de80c70aba17842a78577010a33ec0468ae902f22a2211ac1a71a0e2bac412818b1596085428a851915ca)) (q (ReplayFast.packedGroup 6 0x1172105c4e30415083e271820e849b13742874029859200a20dac4fd19c506ce2718cc6835b097414c404b80962a8a0cbc04b153906560258a9a82fb012c54b415f80962a5207fc04b152503e60258a9081e3012c54740ed80962a2a067c04b150903360258aa08197182c02640c787c2006a042c4690a39016e02d80d901ae2f6a02dcbf701ba3062016c2150c1d00a628a85170a32091401681b31a0e039c0f0849300522cfc02d80cb018d016e28a85190a2e09140168d0703c2124c59f80290652145428c8245005a341c126801103ba012c02d8cc2805b145428c8245099e131c28b802d010a033453280cf03c6124c530841b035a00a2067c51712121cdc0258a87042a2a3a066c02d018e145c067839d12a22ca2042c02d018e145428c82450a2e039c04280f1019a06543c940cd8a2e033c1ce8b2901da0a4a042c04b19860db2016c5150a32091428b8085019a00b407f80f90a5e124c0f1805a81ff145428c8245099e131c28b8197010a1cdc06640f981f2019c28a8517059a0e745848b29166e0bcc0e680ff02be125c5ab8b5d07fa0a2a066c51501f2145c0668ae915ca2bdc575852f155607342a88af9092e02240b18482819b039c28a8519048a133c2638517019a05f40cbc1e3092614b20bec0e7019a145428c8085048a145c0be844f036a124c0f081950ec6063c39c419595922af20bec4bf15fd03b658480d91571033628d82cb019e0e745848b2905e62ae410a815f01b20c043a7408580962a1c54782150109032e28a8517032e03b428a8517019a1ea406587a481db145c28c80ec81e3133c26385150a2e055c0f1817d01e2106c0148195073a065e5328197035b121452d419596522cdc55c8b1d16ba07340d683ff032914ce2cf85b28a5b106c0148329832e11fc19444bf96422acc06c872f02c62ce21b6c04b1516031c28b80e7150a03643c9408580962a3c54881cd089e021455142f385e62cda126c5170a320692078c5150a2e03c20a4c03106d903e6021804515a1021603380450096145c28c815f1532093418380850a9a17c42ba84bf029203e407f81a5152112fe28a851716791226080813689070ff42ab43bd80660162194c47d14bd0c46483890b08462412179c44f16bd0b4e2168cdc852708543ae40ed81da254a145c163012a085a126c04b1516025454c40f181e2123a104c041010a01042a485fb0a7214b4026418d831a14e20cbc5150a2e29a4530848714b9064e1de80f48323073467d415f8a2a145c10441418b4a04e62fe85ae81fb021454680c481db126428a85170a32255424285190a66253a06dc4cf098e145428b8d0a81a311f44ed40cb8a2e11fc2428533019a1e8a064c0850a9a33e4028404b8a2a145c064808f010e02440258aed15562bd45ad82090b45012e0648091010e023c04680db0b3212fc26784c70a36145c5808aff155a2c1c5ad8b0501962c3c2278b09073a26fc02587ff02ee2c3428783f514c610f452a40cb8192023428a851702be124a064c0db0a2e03240658af119a616fc2d140cb8196036c2cc88250a2a146409c80fd0052073c57f8ad316a2034406985630bfa15ac07640d181b6166407e8139019200a40e78aff01a22ccc0c880cb104a010428a851901aa191c06c8ab3046a00d467a8b1300ee008c0b482e3009a14e42fd85ad05a6120c244824503c229a207ec13901b6034406481910196166441280410a2e02142a585fd0ac616bc01480fd01a6002404d8ad915a6334c0cb40fd81b616644128041010a152c2fe85af0196034428b80fd0282334c0c980090136065e1948ada8327145c0a08cd301a203f406d8599104a0104042854d0be2156c2a585fd0b5e032c0c98acd160a0ca40628359032d064e28b8cd301aa036c2cc8825008202142a685f10ab6152c2fe85af0a9217ec29c80cb01a203640c985ed06b2065c1948ab7046a1a8458d4197849a0a620a0c0d50192034406d8599104a2c0c56c80d9156a08d43508b1881fb035406d8599104a2bfc56980d9156608d43508b12819f2b7c1ce8ada8197032406880db0b32209402085150a32033c0c881390052073c04285490bf615a406580fd01da2c2207ec0cb01b6166406480cf027200a40e780d10322209428b839d01fa334c582865f15b503f606480db0b322094581865f15b1032e06d8599104a034406481910082033c09c8029039e02142a585fd0af6145c06a80cd019605045a640cb819a035406d8599104a034406481910082033c09c8029039e02142a685f10ab6169c2a585fd0af6145c1ce80cb19a62c1456d80d701b22b1455b823519ea069c07e40cb873a032c06685150a322c0c56c8b490bda036417983b507760c641e4894a8273034406d80c90322010428a8517092616fc09c84a9169e16dc5a581750be20b1429d80548323145c0c88a89169a0c442d541918a2a145c24985bf09522d341858b4a82832c2466980d701b22d4c5638ab9089e33d40d381968273032406880db0a2a145c24985bf093212a45a68b03169e15bc5a540cf96660e7459b40c981b616644128041028206440648afb15d619840e780848193032428b8519019e250c28a894702820a2c26784c70052121c20c8940819f06440a080db0b3220940208029019e02140e7854301362b4a067c0cf0272026c14940cf8322) (q (ReplayFast.packedGroup 6 0xe0444041f3812207ca54ec4ef153900160488004805b058401641c1812607024ebc31913ad2a6604c8ab0951b0acc54642b185622a6239cc4250e712b8e21185fc8017100c0054ae183a6092a56fc38d19c52b7621481170bf92ade26b841e87ef0f5423383f485b30b641fb4147842a025c061802102c2157c6648d010a7a051c03f804c808f05dc678400b8016011a3bfc3a1075e0eb43bf430d956e0c346204a8189ea13ac2788a8095b72b5c1d08ad9875a1b4256bc6db074a1882567c439159d2b5621c842d088629e24ebc2ad156503464e880d113ad2746242847f13a110be217842b088a1f8a217c7e7085e2752569c6cb08561b12157ca91055d2a5e35182250ccd0aa65488bbb05522f02548ca9715212b4656789cf088a1f82567c44708862032566c27104da1f62565c423087210dc4ea472f939e1cbc4e54ac7820604da562c4db04b22b0e1ef801a95831a5433e821d0e512afe046804c957b11a41f082d705152aee0808154957300e403a40d3873a034a55bc0df01ae2fc255ac35d01892ace55982b9057e3242559cc7b058a31fa558c02701ba029a557c357155b13541654aab872a0e4c554c33d05952a361558a8c8b4b169424f4aa387a60d5a550c18f19592a762428404953712143d14a99953231f41638c7e95330af415f8c9485630a9c15982b1190d2a5e15882ad0566327a2b8c1cd0ae12a56014817c95272ed41748b6c95232a4416182c519292a4664782c719212a3e1fd85f2951b0a945d044b987a60fd2210c3cd07d1107621084c9083912d625c84b506bd2a2e2738520951304641f7418d88de119416d400b8016000c0c64a8788da0d5a542c4dd199d297e15682ab1785255627f824c8b6f06c40f245a988ea04bc1a7c34f19a1157623985cc851f02f4107404f87a6107a002c53d0b520ab41478005009d116e22c845b08310c960e48044808f011c0a141f3864a15742db410b82160532021c04303e502ee04f801103ee02ea069c09b01ae034a4a9c4e3196d25461c383c6929f13ac27688fc92970b2422849438a321472246c48d07e714041f9493d89d21432484c26d10a30f3c1f4482588a233fc290480589ce1432401c0e701ca00d403c45eb87ea0d5c01f85ea8bdf11fc1e785ef08a11ffe0fc80b1041906f609181bc8bd317a45f582e517cd17a617382e9186113ee27d824c87170e2c2f447f989ae33422c6c4bb0b191fae1c385d28f9b0f3c1f5459b803e013229fc50f0b35117e115845f0a7d1eb60a4824a8f531544303430d81ba2fe216ac46d0a390a560808177029d04463fc87eb04d61f6a087c10f0222136a0a0c30d04a60a540a082d481fb026c07e47a389de148a3b1c1b1020606720b7c16f17360584629416f82e205740b78b908e7310f421b89d28e5f10ac218842513991a861c385ab867a16aa330c3cf07d9197e17382e517ad191e25085a58a6e17e2299c5a5051d0b66149846905b10036299800c8c1f0b0c15c8c328c17025c04d8bca81fb010c07e4603807e006a2ffc01100ad06ee0dd80788bfb0f341f5446388c6171a2fdc47f0a4517de232851c8be3097414d45ef87d215242ee428988da12c2140c28100260a222f5c25705050d3e26b834e8bd313fc67145e18a2e14722efc1f5041917660fa820a8baf078c25745d58252083a2e9c33d06a1174613c834e8b9b138c28e445588fe11522e5c3d900350a4627182908b8b078c12545c3816a0b2a2e0c3d907ae006a2dfc0b7041916f628a80848b77078412545b389be14722d7c06700ca115a2d6c0b7041d115e1e784568b5702dc1a8429188d614720c6c291031a01422d3c3db051516960c6804e897b12a42484135826a04dc0fb820a814b119c05243e3897a1472063c3e3018d168e205841109b51686130825f09b5167e19e82cc8b3b11a41b6459987aa0d5a2cac4ab0a39164e0dc851c818302f4060809f19a11646237851c8afb00fc141457b804201322bcc259050d032e00f80d90195151e12a8298814b0f541b6406d80da029429a85468ab711941b641918ab606422bac21507f115be12a82828acb0064142456389ba1472069c0c50aca034a2aeccf900a1156e2bb845d0455096e17b807884b3096c12c84da8aaf140c1f945558746034a10bc03100b101760ab805c808b011410b452b805e0162023c0470a550aa616182a880a30104028404d80820132029c04100a5013e020804e80ab010402a40d380c6034a148c047052101b6030806c85a3019c168428f808e0a3a14ac047052905160228144828701140a14147808a051a062c04301890b3e03382ce80df018403742d580ce0b522a8c5f70bdd15362fb85d28a9717dc2de45498bee172a2a1c5ff0af914ee2f885908a6b17c42aa452f8bf615e2296c5fb0b5914a62d0859c8a3717142dd450f8bd2177a25fc5e90ba912ee2f485cc87f7180c1fd44838c061762231c6030ba111862cf85d688bf170c2ca445d8bc2164a1fdc5eb09750ece2e083b2801b14d400640cb811a01040654191808a06421fcc09b0187010c061410d89fe04321fac4df07e90836271820c87ef145c22f43f38a2a14a21a8c4e106a10db628b846086af137c1f9435589be0fea1a9c4df07ed0d3e26f83f8865313841ab42f389c20d4a166c4e1069d0b2e27083548527145c231428b8a2e) (ReplayFast.packedGroup 6 0x7bc3d48cac9a5b005405f4d2b873e0e9c36d4af588722bd2694c39f0df52bce5798a3708fe149a68ac06904ca0b2468a4a39876e0ee451c4d2189f63482693c1f5074e0e7c44e8a189a4b0e9c59f4835873e0e9c41a4d23876e0ee43754d21873e1c0a287c50f1a3f0f3c2294c41874e310268cc3a71a3134761d3839f1359346e1cf866e9a230e9c6884d19873e283a68bc39f1421345618c82fe9a2704f46314d11873e222a687c2190d0d295652a884914c20fbc2a4857e880f04f42034d0b84b20a12684c4790a3902fe07280e7006a02fa67accf50d750dd61ba86c09a0f088448b4d03844619fa67fc12906a533f60fa8cfb99ae06ca1bac3750dd933d61bc86d899e702cc098820c99bf028c105488d911a0e8444f4cdd849a144c27f838e999728540ea8834998f00e40744cc3873e0e9c50c4cb583aa12824ffc4730ac50d961b289ff13c5178e2f18cb10a4d2d662f285e30bb632c45ac4cad88fe13cc2904c8f87a60d4a63fc46d09712c8e236835493c72c8c4f14a0d8b8a1f0a4f2c01100320a0a4f1c9e507520e7c4f149e593ca0e8c5064b15873e25b2558c12b06a9214e1c087b387061b023d8c7b104421eca3d8c7b10452214a547c4e907a22a3c57e4919843a23321bfc91906fe236242fc50d100a217a3e2c21d0f8922565588881116a0dfc44a4ab198fe2ac458a4c7f90f20e0c4464c7d91da0e0c4684a97952e1b2a63dc3a113011eee1128227043a1eea629c70d0d960dfc3734ae793f62b9a620c39f14291926221864898670df44d74c3186ee0e0c4dc4c1985321072327c21d0c9d24a627384ed09d224a25fcc3d108fa114a5fbc49308310d961b28bf183ea227605b820a9133226445583b511390d964ff836516a522661dc83b71131169618f85a497d7110c43e488587520e7c442437b86f60e1435e4b9b8d820df437641fb83f607f400d4b4d89da13ac46149fb93f6091c5a782190d2527ee5a786b486cb0d944fd823f13fe2d3410c8a8b87520e7c46e49f993f21a224fdc9ff06ca08fc5ae89f984321aaa4fbca8b0df10b5626f82d493eb087434749ed89be14640fd83d909b50d961b289ff115d25f60ea897c86cb0d944ff89f686cb1be44fc89fb176a16cc5cd847f04f20e8c4fa89ed04fe09dc26f8519067a0d941c485d3015e2f9c27f801b03f6136a5f3c3d305352e6e13c8be693f327ec5da85b313fe2f9c23f83a313ea2e6c4f6c9ed077613c419d85210c0e237c0f7855107a233844fc4be7874627f2545c3a30da5115623f85f50be6176c6588455072e2a2a5dac21d0d1127ee52689ff13f52e6e19e838905992db614c841e96bf08744874b5d92060e8c46f4b5b88fe13c42914b5988fe114425985228aff07542bf81af00d203aa562cb57158927fe26f89fe96af0e9c1cf8a12958b2cc450f4a518a32006c0fd8ac486cb0cf41b249fb874627ea495c4e709da24aa4ffc47312851e4e1d5879286cb0e241b249f593ea0e8c1cf89fe93eb29441d489f4896f12dc102498994ae0e7c535490d921a26225a9c887115f0e7c1d486d0910f221c1d1889e914722bc1cf88a2916f22ac1cf88b696a3067c11d48a191420e7c456474996a21d241d2889e96a30e7c1d5874694031a1c1cf868893ef28041cf83a913ed2d3e112821d0cfd280650083a314a525965a68965074626025a6c39f0752258a5a5c43d070a0fac5a4ccb90a191db63b6839f0edd2d1e270858b88de250a1f6c58b0a9208143cf83ec96870f6408e83f4954711b45514b418a0a136a3cfc26501460b2a3c3cb410f0e0ea43cf4b4187620eac4ff47698ed225941d8876e8ed30ea41d58768967f23ac1cf88ec967b20d41cf88369673236c1d188ea8f170cec41947898f120e7c1d2878a8f1328341d5878892c30e8c4b049eb874627aa511ca17073e288a441c88b0746220a59bc3a114c52cd62378562966711c44a145b388da16ca3c7c3af0f1d27c61d083ad13e11e4e1cf879296630e841d38a4c8f1f0e841d3878e96530e845944b2d843a2082595c21d103d2ca61d68884964f0e9c1d08a50964b0eb44fa4b2387420eb41d389ee96430e841d38a52963f08844144b1d86ba2f8258dc3b90a412c661d38756962f08943b045cb86aa0fd413e85ca962b0e1443a4b1386560f22588c32b07892c3e19584ac961b10f44844b09843a23da582c03700f91e06266824c8efb1e04582877d07521e2a582c3ab076227923c0c3ad074e0ebc3c04b0390ca2254582897890cb2c0c432458d8b1a08123d9c2230f652c1e12e82da8f47121c3d14b05843223d2486c2191219202622484311011170e13d85c28bbb17742a488509607089410e88c095d3089457449999332088449048c5843a2312435c34300352196432822110a9216e42d886a90b321644344b018442215a57fc07301cd16ce28c85b286cb13fc1b24afd885624f257dc4430a192be61e9841895ef12142158cb290b3088442c4af58646127a578c4ef090a14824e9c47f090e274a1a2c3b707722812157c01b03fa0d1426d42a9855e0aa251ec3bb14792766146840493a327444ec4aef88fe32ca287c50f0c12148a42dc22110b529c610e8910922b29c410e891495db1a9c14686ae95d710e44844ae9843a23221b9c37f06e61af2573c67b15cb1994110866290bf13b442f4ab186fe)))) (q (q (ReplayFast.packedGroup 6 0x13c441c81d50a4a181430386090b92152c29b83ef06be0a8c2524339874226c20d7c3a10a322cd437481af1076282c27883bb067626cc19c87b30226046466888928673282c2788524835f0f3c1d0847f035e10e41df84a1093e0ecc19c883309e20eec29086050c0e17242a7854b10a20a8c25a43b3876607544b543bf88fe178c1cb8b58876710e423f84f107760cec29085e30c0a1ecc25085db110906be1d08957135620b427883bb035e044c08c8cd110e90b8e28c8b3505c628dc42489851426298419b89bf04da10e41d980a3069616e425d83ef1512044c66888a48767212452a81130232083445242e38a92080c17183b30a322cd437f43b388fe1afc57584390b8e172465885e50942148c278897d107d0b8e28c8b3505c60f0406a83b3140a25b450a852d199611fc4d68439094217942f18b590b920efc4288267059d152628c8b35147629944268a19131629a419b89c504da2bac2e785490a360d2c051857f0232082c45540bf99fa02fa1a2c3cf023207bc1a2485990b20e844f54859964a285a3c5c78b07420e8c367478b95b21b6a330c4fb047e161e38083a112f20c4447a436584da26a219cc3390f15080e25183650b0e080c535885909460d942c3820314d6198444e84a30b0e0d942878a1a90b307d4330ca711159161e33081f50b0e128c1b288428cc3128c1b2839f120a161c25183650cc208744504661913a1982421c68b043a19ca330c4a306ca3462327c3a712e11636574885a8b0f128c10183651311128e10184a303ea193c2c389151161161e32784a303da13642c3866106e20d4416680a304ca21642c6865c8cc3216442186610b0e193c5968119043a246c5ae84e7168e154421b891690b3193c25181f50ce1210e42186610c9e2ed2421c4a303ea193c330823f10b11986101864f0e19161e2c3864f0cc2087440b88ec8cc3193c25181f51119193e32788c513ea23aa327c4a303da136447588b5118a210c3278371070a0d4416680a304ca194c2c6c1190b1a1982327c23f0c9e0e7c4bf84e71225210e462884311d525963da85c51125231625181f51a3522d647584a303ea0e7c1124827873e1c02251c8b50946209c5da48b5904e080c386489f8a0a136c433c3dd15851ece30286070b92152c3e688c50cc106be23f81d5035e1482375c3df0296107a251c8270ce2227441387090946209c44644a390ce128c41386eb0a3222d44b28cd1022627ec320889f0f9a171c65887a30f66264a4fdc2230d11227e4b284e3084a227c383499389c6287444fc89f116525966188c33140d22d643384a309ce209c66881130aa210f436044a3904e128c44e86708a4f09cc16544a3904e149c2514867904e080c43388b492b700fc142890d803204da433c89d0b0d209e1cf88268f531eac2e2883a822f045c3d4482791d6209c1c286be904f2594475882712ca2434433823f11d6256c4bfc84d121e13b4489496599f619ba4adc4e71656244e08c821d0aa210dc4858b471515219e4758cfb10ce34444138b2b09ce0f3c08c8b4b1a3924364758cfb0449240e4fd867a91d70e7c1018700918b0a941af48b38236049c00d47d38fa608843e148af906223023e8c7d104421f02433c5271985161e2c38866915306bc291489f86860f745a048678406288a112c867044a2c02433c8c510cd226e48688a8910f242c2c588dc910b06a468f4869903608744094843843a3492420c22112e917762ee8d1e906f1a0c418c2210d49205e1d089028f5310fc2a84527847e149a102c1ef040915462868cb90f99149e29385510f5231ec1d0822112051ea62a8858784062c9a2a8c5270db9150e11088ea8a4f0e9c1018b150d060c4611086e684070d9418882030e09143e1d08a4884070c443848203062204341a44451949e0e8451043498a1e1be2101c31113ee080c11f83cf0622146459a8cfd0e1e1be41a48451102d0d2618886ed0622080c28c8b35079e08fc38786f909e20cec1dd83490232149c29086050c0e17242a887cd122e108c67089128a4f11fc3854349862233f43384205879e0cdc1fd85c70b0e19841a482048a1f0e8436e44a396422892101c31119fa143c1888cfd09f60f3c28c8b350a86128c38787a90a4e210442784f106760eec29286050b92153c10187cd087220c2293c70b0232075423f81af0a4e20861dd86ec8f53205c44d88b30776075423f85e3094210e443c46eb802a2d422a1c82b132626044bf88691322046427883bb08fe148430285c90f9a10e44ad44a3913e210c5278a530dd604640ea847f035d1146420884f0f5220820d7c3cf0c0a18242e485430bb614dc33081af08a2345425147a989e20cec1dd87a88dd728cc5278b5b14a5196e42183a1106d143e4b2888704322d721a2c3fb0b8e1f3219ac47f0a1d0c46188810d1a550c461b28d29073e1bf41b288851a420e7c1a286eb0a320c4459a88ae86230ee41cf8335103e242c08c8af30c0a172467083110f990cd61cf83350232196a19ac3b9079e0e7c19a860715e61bfa19ac1ef0aa20cd41f64345910a34841cf83a70a32278c59e8345166a04646208af30c0a17246708ae3142115460f784f90aa122de1d38a2c910b13ec28c88b719fa226457a8b3511092bd61cf88a5114e2bcc23f86090a6e2bd443b48b789f622dc27d8d268f53) (ReplayFast.packedGroup 6 0x26e1c683c680df0f243f5854700d203ac070858300de308c65e8623184101be123808901c20f041de87eb0b0603cc2b5813900de2dc465e831316de094c1ce82eb059d01be123808901c20f043f5858301e615ac2a2825100d203ac00f806f197a026c60686231815026e04d85548c470e7431245838a8e01a40758c11182a30241ae862283af160c0eb49619a0a01320b3c1670099029e04b80a683ff006400b81fe814f037c01380a701e907fe0ff82588327064c061495f838e0762235c46b0ac5226644c8670929b04240a6492d84ba0a82494c471037d0c9e18383268baf11942eb491b82521e063c08cd0922b0f7414b841e9227145c2348562921313346684903886e09b41c183ef19722bea47fc4bf0c111e3e54d894d15c515666558180869711fc27385fb0c1214dc1a540c9808203221cdc17919e102a62ac839b01511e261538c848ba3118c2044533882a053a004c78f0f11001623985d0800300141568cc90bda0024000853281fb018c07e42db8656122c16d48f5807a336405e48eb82463342468c03d0505231623683f4916b048c0d944ad892e12b2449c1290ff10ac61588ba311262f02458cca519260acc5df427d88da09f4558488583c62212457c3d704ee0d5a1c0c46d0702137c4a185c5048914c62988963075a25b2412c3d11049221e20984da86ff221c1bf425b84fe096a456c3630b411eee54087ba82b731345e0815b18cd21a609888689143340c31a453187422582053c531014d216e13b833f0595178e2f18c1887030e0407340ff99ee03fa39bc103034516ce04b80c4870322842d98381115a00dc097889c8b6711b426f80b70a3a134426982cb19e6083413c812f00f10e062d988a10e6e22bc090812f08da137c28e8517034603e41ca819518a6216c330818f0d3e0e0434c48af914222b623687f89143137c236851d099e0fd445084df08da147439b80370a2e16ec1258133003204041708a94913b22741e4450b832a314c28580cc9093078442448ab816e22a616588a589b2082a443cc7d070a221a450c5b3048922761958078912f0d7407e4893854a2eb2448c4d30a391f7e1d387de910f2334468838111b1221619784b090d332ec41f88689103095441f437b86f62e6a434c0ad0415219664b8a5f19411fe63fc83f490bf02b400d483f83ee07e400d425b84ee20fa01cc03904b5216e3c58c5290b31aec1c086c0907f02dc41f4849834a06fa41fc7ff041a07dc00d483986760eec673437f86fe23d241bc9290a1920ce33783bb0cd9208669188210df10dce1b98cf4905f1c0c1da86f68d6b1ad4349c693043e192a0b8c221045218ca0a0c39d028105be0b7817502e2058c5c4409f813e028426d420589ce0812416c44712bd204e26f85e08f7713a452147b3888e22023d8c7bb0f611ea630285c910a11e2e32b83830ca5198637183830d8d17962f283a10d760df436c45e58bca0e0c1bb89b68bcb28141be89ac8bc7141420d45cf8b2a0f2205fc23d017d16e6349821b0c9515fe2ca824a8a93139c276892c84e32d3c57240bf817e14241388ae6817f02fc1e382028a5b132c16643cb85ea0f2a292c70107461b5a291c4cd19c502fe10180bf04e20e3448144b584aa0a72188c187042e0602138cbf1017d07562138a7e822f10f421f84370fc902fe1d981d5017e045c26281f504e212d42c583a11652087418844b583ea08fc24c85251026089c3d4427183aa045c0fa80bf047e09c208bc1d5017e33ec25a811710d20e842914117847e14941d0852d09ce045c5068543843a19ba296cb5f1155149629284e7022e14b42e287c08a5b126410e89648a4b2c2444b44b599f602fc296827184e20e84292821d114e12d4455427190d2152413888f310aa150c47b427189da08744498897086e09c442f45499116285450c8543823210dc27385508a5b08fc0ea4525921612d4487427186ca09c42a8452187420c461d688dc83ab075405f852106220e84112452396562052290c0bf03aa2194188c52106220e842718499075a0884443431189c6162c284854307460c4446d4521915e138c1d0858b075a258a279c3a1114d075605f883704860e8427981d508a9146e4598cd083ab0e8437e843707420754577884c83ab10dc1d081d506ca1c0a279c98b130a261c25ac47f086e32ca22ac22112150d9623f8647100909c60d4845483fb25dc11088f2835f09c41b240bf835e07f405f43bf88fa27620d7c1af077e13cc42c43bf835e13cc25a8243077e0e8438043bf840628c450b851b06320cac51789b508fe0efa28dc3c904050efe21c83be89e70e2c10143bf877e127a0d7c78b0cc206bc25dc70107421b9a25acb371455081627884f311fd06be10181af040a0ece37e83a10dc50b8e53283a11459081628c8b3505c608141d086e5074211fc1df86bb08720d2e57084a0840b146459a86db040a27041a289090b8e32c412687a309fa29721a2c42719c22972102c47f040a2bac21c85c90bca0ce624f83190791081646789b7105e13cc19c88770232081219cc47f049633440e9811311510b8e17183a10dd10b8e48789c51476213450c8a6909f209b45758439066e173c1a2851b1156337c1a541af8a322cd417183a1035e25d45168839145228241dd833b06720ecc089811919a222421d9c4391412)) (q (ReplayFast.packedGroup 6 0x2f44003829b0be209545ed8bd700ce00940b080c8800f008c5e8813f0276001c062400197922c740018bdd179a02541848bcb01fa008c5e881c917aa000c5ee8bcd061202540008b6100462f440a48bcf02b20854061400380462f445f1816300a201145ea8be300062d840118bd102922f3c07d8bc9042a01340a2405180462f442bb8cc900ad01364b783fd08020a6c5ec40458046000c5b08217008a074c0c0404580ca000e0018be2808702340164003800602345e6401d89520cca001c02317a205940018bd90566018c003c55300a9000e0218bdb00ce008c5e88165000e2a9c55283ff17ca01445ef807f165e2cec0268bd7179e0074001854704aa32fc282836107fa102c26d8045064a07ec0e68bd50ec62f4a03fc02317a214e44118057979215d45e5405180462f440b28be1058e015429c882317920d6c03f404384ba008c5e881650be233341fe804317ae009415f80510a7203bc2b88bd300ae334a040c10f0349015e1ed84590835010e0d685f104ba0bbc1978331160e1fac0c683db0a81001e0118bd102ca010c5f28be106260c3c5ec8bdb04ba001c15f85f117ae0bbc19782db0661001e0408be106262f64003853900a9010e18b8be0800f03bc411808300462f4402183fd0286001c5e48be10bda0c3c1ac86028087208c5e4860b17c217b41878359125a2f6a011c0231046018c5ec80570086055400c829a80c72f243058ab517c1008e02b80630a7215a42c0802316c205ec0bc8bcd17aa2f3c124809301ea0f040538cab17a6071c0d481c0814f018c02b8be302f62f545e682490126029c5f283fd029610542098bd90156076c4af81a717a6067c22d8bc917962f842268bdb06ba0502055c499093a25b2053c1cb0211008e5f1805700c6029c5ea8177179e008c55f8bcc814f015c04780a701560acc5e78bd91576010e20a8be500862f22062c3f91791019602f8b6080af017c5e68bc916c2018c046806517ca015c0808bcf0046013429c8823054201fe30580c480cb0194031c15700c6055c02f406396c20534080816880af053c5f1853317b2015c5b082b30c6d015e5f1805719d600c464783e70c85010e0ab8bcd17962f84031804316c201fc0e7823302d9010e18b817b17c62f540e5849b01260924021858503b1073e5f083171796018c5b0808d00fe225c1048bd880ff01fc5f14065829a25340a9810117a62f3c03281cf046617fc5b043f987f22f2a0b6c101179d042624d81d880ff2d8403f81cf03962f4c5ea81091792182c5f08047179e008c0b6804d0a72208c0aa85ed156a0d645ec840f0a8e2f5c1a983e7057e1b0a104c06301fa08241ac80250a8e2f5a1ffc04103a20ffc022852f000610b2119cbcd04662f822ffc14b0bfd0a86150841512450a861ac80190542248e58e8bd882d305a45e740c3924603ec0a285771992182c061496f802601624b6c33317b9180e0d68bda84b30964301496b99c20e4a491c40117c52166237880290a7314c42c8853070a1b721dfc385077d197e01d80bc837f11c40ef81be8bd70d8c1b084da8b6b08844914327882a0a7a174c65f183d0b461688c2505d22f72168c2ed05ca2f6a09cc2e5064e113c2da813905a10c9e172832682d705ac6258175170505ae0b4816b17210ab615682a3174915062f5828088c30ebc1d889e888970cf45a0430d83c6062206cc30d01b1059e00f844b02ce11842a0496585662aca4b1c0dd17e525862668ab687cf2f3c1f38bd6905f2e1c2278b928b9711cc2e5482188e60d5a3e0c279155a00123dac43d09d61e6a3b5c96f07561daa3cdcb4910a10c5621e83148f331e641d58a528edb1db43c9c3ab074a2602375c7930f360e9452641bf824606fa0ccc1b30bb200ec0cc40f792c203da34fc3a70f71188e5aa80ea8c3b0e84337459790aa088c3da4583844e19c22b5c2270f81128e1c18666845f08bc1f4442d8a7201320cdc821105e1c3a0ccc199033604da203c4f7080d0d26216870d09ba0d2221bc5150b9910b629a84e30693333c1a4870513ee11a423b842d0d3e128c31383a50df110b64fb84770cba11a4384818f085a15ac132848d0e160d243828cc50e1a10dc42885c70b2e08c40f88688885b27dc23b865d08d21c24246870b06921c141b885830ce213ec3868437085a044c0d98cd10d121a7c0f684ed031e14342fa85730461160e1b889f708ee19741a48705023210b427d870c8ad70d24382848d0e1615ac386843713ee11dc32e84690e121b041df842d022604643388cd10d12136427682cd062a1b72216c3490e0a1234385843713ee11a4384855109da1a221dfc3bf070610b22b5c50119c515960088564869327dc1e9847306ae09e41a4455583ee33422a2c475025e12e229acbb50ce1122e13c82cc885b0b3436e43bf87060dec19e86dc873b10b41df4315961a0e0c5a442eb8fd60e1c129c03d0599094624585a681bf187431782210c31035e06f80d717dd05ce28286eb122a006a005c3150015059e043805081e703cc5e840d997be304c06c8c1a81e7303c06c8c1681c3110453d40ab8046059a053c17300a901a6034834d078d01be087819c80d302241de80e100de0d1c1e08247014e01a407b856d0a6a2a645ba4069868e0f04123808900de009c03480eb01c203dc2b68cf90a6a013405582270c5e) (q (ReplayFast.packedGroup 6 0x60a3c4c1db0595163621e858c8ef702c400d4779875e0e843c8477787220f1a3bac9970bf6266a3b8c771117a088c3e74771844208a43de476f8bb207d4668811b024e22d427185190ede0f6c67e476f81422d021bfc895043a0dfa3b5c875074e21e2349c4e7078e092c1b881d30a1a07562fc853703aa0f222d2c343113d14be29786930ef101b62d2806c8e671ccc46a45a787fe0d422cdc59b075e169a2cdc59b0eed187e30f83af0d751d363a683af11990d7e237835e8b3f0e1c2cf47618b762c4c40146bf844a0edc1dd89b88b7f02dc2df46038d96157e2af86030bda1afa2dfc5bf06a11afe35d83a10d7d116628b84588e7f0e8446742918a2e0a4239cc5f70d451cce10e887c8e5f00fc657472d8866272a2e3c681044618da241c5c70906347a36ec33d113d180e301861e8d270e8c3ba460b8c161dec1cf87788c170eac360446b88d6180e1d286be88d711ac30f442d859610b41a0833f025a047c00d45ff8c6e199c172c21b0d0105a60b48a9305ca0bb45b542fb85f603a2235c2410d4611ac2fbc66704321a02235c46b0bdb02dc07245e980b206122f2c3bd030916fe05b88a48b6316241e482f901cd0046008820c887f10fc21287e280db01b44d0457180e2070a0d7c9dd135206bc2b889c68b4f0eac4d745a5875e0eb43ba459b875e0e9c3bd4599831e05022c4c3310791161623b8cce8b03088c3ed4577875a269a2b8c321190515a62378cce8abf199c2adc21d0d01154e28a841e8a7f1454226446b89f611aa29cc4dd196d12a648c887488d7090425489b508d6255a254c3a1138612a44ac407388ee01cc0e1453383ba092a19cc3f308f60ce2297c3b1074a268a291c4e101f512de2338942835f26d40d789ce8953088446744a784e60b3224ec0b310bd126e57d84430b49120635186cb08d70884340416982d22da21cec3d10739116e09784750ff1116623485cc885b10b41064453816e10b42df440d816e10342df444d88de1732225c0bd0419110605b82ca887711f465a442d89b20b2a194c0b706510fa61e6828d07d2118c54e441f88e2173220dc3cd08460fa220cc419083629e422089d4883710d421489ce88331f9c4068427101d0aae1558bbb0f12324220acc5102c22e62209c1b919d1103e26b84cd09a61364085841e881b13641a840ef81de0382155c9d705562ec218dc47304f22aba157c4810636127a08bc4df0a3227b415740e181c2045c56889cd0892202a070c40d13ba0384408440d959e2b4421d87e688170a1c14184730971101e20383a71a2d101e52583a114390d162758344876b0ed4203874b04461dc2203c21f04521d821dac72b0e66088439641498bd205245f482ed186d0dde1be86f286e7048c10741ab86ee1b9206ec3730f0a0eac4fe4099876e0ed44dd408b991631b42278c8080db0ec41d68776804f009c04581ab01320374036440186f61b2a180c32b06010ffe26c833f068222cc2df43f9899a135c20d430186022ae417e43ef8916135400243e7887e11244ae43c58faa10f43e743c3962e1cfa1bac0870b350dce1d483b10f390d863b583af074e1dba1afc32b0961020626684c501010d76266808189a61364040435b86760eec1af434589da139c4804205840a13e449741cf86460c7c4f741938326073a0c0c21b03010ab62788b1a85570aac156432589c2112a05fc3e5017d030e28280c286271054248417b82f607aa185c51708d50bbe0f0892885d7141448a427b8a1209ea173c4670b310946232825085b70cf417542a188e22122145c439068909ee27387ba84d3179425d425d82e21a4a124c3d717cd08ce21e8808844b26dc4e283b913790826112889a83b700ec67241d9871a0f120eac3190949073e10184771285072e1e6840680c313842c8404180c201042d841c7892a0a2a0e0c37306ea1b720cfc52319a1064e2348942831b07c42a7413f823217242c484b707d5031e063855a827704ec09f4181843e19920bcc43f04461a2a0b6c4a70a3905a65d082e7173d05262f48c2e8223052408887ee829f1a0410f86a2802b168414c40118022005405e41118222052413487e0829700f42bc4149959a04420a2c7a91959050e0c78bf881430284435414188a614fc1184035806a01da09dc16302d501360268ad5027610f42188a7682772b5409d8a7a827f05ac0b08159170904ee1f28ad503a90496033843d1691043e00c819c821311c442c4103802a003c09b40fd8b820d4a07dc5170bed03be23881e1096103261a984d70419031613d82ca81870f7414b841881570ed452340a7946a0ee45254095949e28e4534409384ca1e6a041c33d091501fe0c78c7080cf10f41f74065825a02e4106406388d211dc1014057964e288a02ac475024a12e2028c4a903d10136397873915962772019c4690b4d008e65b8330800f103c20b84da800710344434001800e2d84000800317ba01640198bd7056e2f8a003c00100062f741628be28003000c5ee800106162f82000c00317ba001c0008bcd009a2d845e48be10786182c5e5802317a208542ba81930abe09246808bd502922f3c07d8159028901360018bdd000e008c5e88be302ca2f245e580550a72208c2ba4007812a2f32000c3fd000e00045b04045820606c40cf400180022f644b7829a800f0ff40008bd90046) (ReplayFast.packedGroup 6 0x3c001844308621c72007c509001e180a095c1f10b31003e095800302f2003c218843d0a120e04119891d0b8a166a0bcc06b08b608ca035c1bf0246077c2ac400f82f20d7c21884490256000c18d846d115e003c03e883f00d50f6627584ed11f501ae28885cd0f5e1cc43f887f900d6033a18dc431087a000c388417986be04ac0bc846f04f20c6c59180b1099d05e6218843d000624740bc858c86bf10c4001835f08c21e0c3c6435f801211bc0958003086e125a182c2210d5d04ae0018547060a10ac095430580060d7c2a3887d084a21ec284838106be151c001887d084a21ec2a2874307b20eac182887886bf08742a3835f08661ef42a3855a86bf151c2be430588da0cac13c835f060a08d4591457d80061cca2adc5090b8a2a5a2a2c5450abd10ae10e88d50856235a2a2c57d0862156c2a280030256223c42e822110da078c1af83ad111115f62be821d0b01166e21e80030b1b08843ea45818862110c21e80030a122474493838189be11b466783808afb000c10e84310aef23c41d7875a8ab7151c3b5855b0a8f10c400186750862000c10e868c8a8b000c32244f3824232ba270c0b710b610341a8834119750f6643983b10e85000e001855e878b1a4411086b286230c443c283a30f290c461d883a513e507ee21e899881b70f4c3c4404f870a1c2a001c003009e036c22481fb0afa0f642ea851103ff09dc0fb877a83f7110c00181178d22087433c404f8e2a000e001811700aa151402787b08267138436e41178006045c0278849087a0f1441a4117809e163207cc965151a2e7415b8baa8007112406d813318fe07fc02780030252014631a82210c65000e3d8846d115e2a8c13f848d18fe045c07c824503f614642708b43195e000c18880510791045e551827f08da22bc24683d30a0a0cf408b8244809f036c0ff8133089213cc23688af18fe2a8c09481210b9a05343bd84c70fd6013a279c5c5081512be1d883a511b9102e319821d0c6107fe09980db154609fc23688af18fe12bc138840b0266036c551827f08da22bc63f81ff095f0484254c83f088b1dec10541ff8a1212341c081fe881704cc06d844907a61e2423688850c650f0e1d888de83ff08743a4413382f210f43c840db82661aec09980db08861b92099c3c3026614242404133878604cc42f840b088a12a40ff81290fbe04a42848869078e33c4175839083ff12a40ff885e89530f0c20584450266217c25481290c6d12a61e1885f097211cc036440b81b60f0c46b813310be102c09482230fc9102e06d83c310be12e42398576878704cc06d885f0892110c1e1840b0786217c06d8443097211cc1d688e50442259a205c1290fae08843e443c3878604cc221844901b6217c0ff8129074220020ffcc8f097211cc0ff8013049606ee0dd80e68787036c22183af07421e521dacd07132107fe20588d1198d04ce09981ff074221da0ffc21d0e7d04ce06d844309e608741d0890a82030ebc3af40db90be31fc06d81010a122c0c094877108921f42080c85f18fe040409480db0a1212341c083af0769040606d850910be12341c083af02020874110874082030f0c3a540f9895e011c09940db90be31fc07c85bb01b6233425481290b01036e07c885f01b6078c284848d0702166c1af806c81b7217c2368c7f01b604840a68aa303fe0402099c5470839036e06d885f18fe1424246838107a621fc11183f481f316ec42f846d09be250c42f8aa3091a31fc224813301f2078c0948509070200241af8b39043a220a07cc73719d61fec3d587cb031e03e416a41338b76217c284848d070204cc0f1886b06be1dfa1fac3af163104ce22481ff10be31fc551846d01b604840a68101809e131c2e640db90be11b4246850907022a8c63f872b03fe00fc1e984df19da04cc34f83f502020c043ce81ad01b614720ffc5bb10be11b426f894310be31fc284848d070221d409481e30012141463f8aa3007e137c1af828305d607fc1cd80fe90eb217c63f8aa3007e1424246838110d621d41418cf105d521d6236827510e921fe2368ced07ea21d6170830090d7217c24685090702002234fc21d0d3d1cae1d7872a90bf142442f86030e2b10f438a45b58b6a266a433c2210d59217e410879102f317140bc43c584420f12407c80f11dd21665aa81889093138c09188b5037e0d7466848358f8e112446947918d1608843c8471588861c52410c509087a180a408c3830dbd203e1d0890482f305e42e3843d0c85203656986c88cb720d432d480b84ea208204fc09f0179202601b803b01d5013e1e9804f04aa2db23c4c2791041192626f8473199d04ae095842b17d50f6609483d8823b0d0408e412b917210c443f411d8256047400d457d8c9218da1ecc35301920d561eb83d90ef5003e007827f06aa133e45784df06ae135426784c90f111186036843108c10fd62368a870afa0fd21aac35507ea09fc2e047f99a1a33ac1aa46458c8a10cc22486c48c8b18dc21886448fdf065416a47bb8f3a11bc3dd83008fb714642264783875a1e0a3eac9950862257224bc4970f391eee23d894a8e5b00640098136887f0cf41b74233846610fc119872d0fc118f61be863c8ef702e43bd47a987420e9c49f479d88de2c3a1f3c0b110cd094e1298350878b0f9c1e247918d5a10f435143bd877a))))) (q (q (q (ReplayFast.packedGroup 6 0x11dc44888ea814311c40ef818316aa071200dc00d02460284229801b00aa142430184e311d613641ae806503a60b341b88125070e05e2092c003028a088409286b306ca1a42050c00d024602840df81df0ac20ef2050c00d00aa159400d81230ffe23ac2bc84cd09ae09545fb401b801a1424301812309c6000c246801b06e623ac05c835d0bd201940bd833105560c4c1f9401b801a015428085150a12180c271801b06ba01542b2848d02461ffc1b985e50af20d3412a806502f6027619882a880cb048c42c81bc8037138c0328d0a801b006c006812918fe0f4c67f85d50a22242401e888109262be200dc2410a02003409484b908e631fc1e98cff09c6000c28485110366083c0fb81f906ba00f400d80bd11a2095457c847b013a09a41c88c71189a15641e284810a1a126c2fc8537094206a432a409d814216c41ca401b8ffe09dc13f801a801b00342e28cfd013906ae1be86a6828b125c25787530eba1d3c13587b4824b1dcc1d88968813b00342468244809f0f7c222400d801a000c28481450a92013c04e81ab0a1a17d42b98cfd024a0e9c3bb81fc813b013c00681450a92000c28485050ede180c04e850d0bea15cc09283af098a10ac14b834306dd04962a288f2809f33f4027800d028a152400182370a1a17d42b98125016e133c26241258682082c10784d303f2173412988b2809f0d0400681450a92000c284876f0c060834027850d0bea15cc0fe83a90756131405b88ab0b5a10ac13281130a4e049450142378a120ddc30141fd909e29bc48b8aa112910516120800d046e07f41d08144846f0d7c0068267048608da133c4e305f5094e2938478846f253c00182370a1a05142fa83a50ae6131211bc37708d5051622a8986822b07d42ec80b1026502761c186e4801b051419c825319fa1424301877700060b8c006869300062bbc348868e801b0d141718723000614342fc85370bea176c2b982af0e321e6c2a883cf04ca09ac1378267022622ac66881ed0a9e0274006873d074a2132006c115001902763b383a5128d00362d7818f08ae08dc1cc82cf013a184400642e386fa1bdc34d86850cb21bbc37881f1031e11fc1e7814084a70ce42848603028a0dec1c9825305c6000c5778ac485c7000c1718335116e29ca19ac3450a1a17d42e48b0d0dd10b8e51383a714d9094e1a08351016e094a0a2c1450a12180c19c820d0ede0cd41cb82e300061a4a171c2e311ee0e8448742e3800613b428685f50b9215cc2ed83bf05c62c3449d883d03e2063c22b8237073228621dfca27074229621cbc003077e20142fa85c9072e1a2c3478b0d0d050e5e00183bf100a17d42cd83970db9166e00188050be632c427382210ee90efe2da8695000613b428685f5072e08844ce43978ae61724586859a866b0e0c3c588110cc21a0c34c86e9031e13b419a420d8a0a0e1c19e87eb05b60b34058836b052e220428d41458a0a14240a28395041a00240a2c5ed06721424301814504a7000c3758aef0f320e7c1d287a0828b0cf428284e300060dc41c283bf0ba6094c344865d0e121c14387826501620dac23f85ef028a177414b8397031e294434e43398482090c19c464589b2149c37943d9885609cc45543398dfe11ac1ec83390c8a1a1c1d086828c8b000c276850d0bea19141d0869d0dfa0c5432788448dbb088437e83a112e90ce627183390b4e0bee05b83ff199e0b2c17d84788b4f1a1c1d2861886931d641d2890486731bfc1a4800308d60f64276850d0bf214dc19c43d986fa1a1411086a6869311ac28483490726169c1ec459991de0e9c48843d98006163432d84ed0a1a17d42e4857307b22b145868aa10b31169e36e80b70b4d1bfe120835e8af31dec459820e829707d427185790296049c2ef435f8dfe1454271835f07ea16c428e435f8a0214241ca835f041b10ac14b820c8dff0cf427186ff016e0b2c215851504e6342237fc9510db91bce0fb877b018a20fa36ec55b0ed90d261c283488d3f31c40c88c66804f009c63c469184421ac232fc2210a61193e2b98aa08c8b000c276850d0bea15cc2cdcb1f0d322a844204599844224c22bec65b0afa2cc40c787a88afb15f40c78935073e24da2c6cb3f074e205a2c0cd19143515f65ab8a1e8acf206c1d7873487cf140428a834109c6334410584db024e0f9a1a0c4d906820cfc28d455b844218641d586888ab313ac27686848aaf07740c445478ef21b7a2a2ca2910762a8449c44f3816e114c165813109e506de4048079836e01e2267c3a50dfd13163af87a50e762a843b241ab83561bca24bc8e107621d62230c4910aad103e26c84cd02160fe20c1c56703050da6262840e81e7140c1b440d781e6035c4b18c3e889727c44f383a3141d0f66110864f13190ede27483d8814f029c1db8a3c82f305e43b4444983c610f60c48abb030d10de00c8017002604dc225442b8862049c08d842a841b0d0c1b540a18866083405980a106d510ce26c836a8863334410780b3107d10ae41f849d04150f0e35583a70d4905e6110817907560f0a1fac3f50442109634183af0c310fd628480df075e1a921b0c74b075e23021afc36104420fd447683ab0ea10c6e668820b0206197a008c1f7002105e63a783a90ead003e00788db07621d42007c3af075a1d3a001c003001e05e4284880c82f3) (ReplayFast.packedGroup 6 0x85c39b80bd00ea005c143829d01f2147423c82f1049203d6116853b08ba15b429e8375011a2fec1598bf4811b023407a424984a609bc152824881f303e4155408984ce15b4044426f972a2e9c2278b9e84b711e42e6424997522ecc2278b96811308b42c788230492096c04480f484cf14ec116425d807a00fc107425b96c62d9c2ba8b6484a72edc5cc844f178d09265bb8b7f0aea2dea121c47900ea0bfa11ccca918e6113c64d4237993232342278c6e846708cc21c8a4114ae0eec53e4233948a299c1dd8a82845f085c02c80b9041d069637a8729034a11fc3004211869a006e139801a841b1c341bc86f4840b0cb4101c341059a0d4413980b1037a146a05dcac91a1a083a055c047029a334405d820e812b02ac04a404f89ae0f7402741ed866e13e40f6854683fb0ebc1d0862483db0f3c136822f075e07c430d41df93a6277a0e2c3af07421e5a04aca3f14ea0eec04a40ab947202ac04a41c38e261e3c39141bf802e02f20d5c5a9025e0196032820e82f727444ed417983ce092a0afc669074619ba0a1c1430e8e0e843a24143875e0e9444541018a422ce2061c5811a32143a057c179197605fa00dc1bd0415003e007801b015e1a0c1c18680815f006c00783710b4e16fc138401b844202bc00d800e815f088405740b58386185a057c0af12a202d2057c0af001d02d600781ab0d4502be35583850d45019e322820a801f003c03381710cfd019e007806681270e541b54071915609dc07940678a120974033406b816a02bc2e04067844618d2007c06b0d1e01ac033800300e2024c0bd800f02be09c40068129037e030c2fc81430a6e04042b341bf838a00141b041018aee1a0c21d8100801f019c038809302f6057c0df806b04e204a446284d50992003c1c3824906d507163a583b1117d06fe236830102f20b820bdc06b04e2019c0af809300e210942cf82db04ee20fc475415f80d609c4006809300e2019c00180c30bea17241fa859f04ca21441a44143870e020c0af409380d601c42ad8092818724f43464093918e0eac3a5407180d6019c0018271001a05ec350809300e2118441b85f90be614dc65886830d42050c0c683a11216030c65a418d90360e8440f40718126019c138817b0d420034035800308c220dc2f98cb1116a06341d6807111ca238c54d88e6831b23cc4788a9b11ed050e350818d1181024e035806704e205ec04986a10d060eb41d088dd0a7e0912049c06704e205ec0df86a100d6024c0a141bf89c62ccc2a9824482f701ac2c685ed04e1050e05f880e8187242c23e890680d701ac3484093825223141eb846d19821f6c46885de80d7030c110806700d6024a061c06b07e9024e4a8876c80d7088400184ed012614342f98cb10bea01ac26f8271001a05ec0618143031a25ec3d18972831b0e844c187a31315050e0a185b1199d050e2ed8203031a06fc1d3882b131e050c49941bf874e0ed20c6c82912ee25cc0a18930818705ec0948475069e03cc13a8530812701ac236889304e101ae433800309da14342fa806b0b922c342af406b906209c411084ed00ce000c433806b01be1e4c049859e80d7024c061406780ce1a3c348806780ce000c284818d0722077c138800d076e14342fc84bf0a6e06fc03581c5040a08341e281250d19071600183b70a1a17d428481c5096a32541c0874d03fa23a414688f080d709c400681df00ce01ac0f68682837f000c138800d076e14342fc84bf0bea17240ef80670a120e440df855f0d062c341d688e1162216620dfc3b70abe06fc18a8682841b235440c843b11ad081647e88fb087620720f6c3c511d61a1434681ed066e2a3a0fec00f0bb60ebc2bb83a707a21eec3ab41df844206320e2c46d198106365a68067000614342fa85c9169a000c138800d031a230446188cb066e0f442a781ed19a2044c09485fd119106362e4830507a21a943538337031a1a5c0d98113025217f4433415f895e1d3c1d1875481870ffc220406781860edc001850d0bea172428481c5090209c42d688ab02f6057c089826500ce219a0afc1c501860edc001850d0bf212fc2fa85c907fe02dc0bd82cb04ca12d431181df0d1e214447c81bf051a057c03088e1074624120efc91d10a224920bdc12902f5071606185a70a1212041db80030a1a17cc2fc84bf04420c1435886a707a20a34204821107f60cec35440df8a12037a0e1c3a50cdd001600283550f8106fe490891d123e049447c41bd89b21bca0d4c233083106962758204830713c41ad417f82f2172a0bdc25b09e505e61eb880a810308e40404139860e04e207bc08d01ed002e0e8800a824b13d41ce40f390d210c2061c00d04e1019601e80c080ab0dcc05c88b503ba01542b0806480371a941c186a2801b003409181b3003501ce6448c97054e2f0a038c47702460dcc47581f700e6030403881a5038501ce0d280728143191c2864055824601640bf401b801a14cc00d800d0246138c02a837311d60d74050807300260302050c47709c60d742b8883e80ab003409180a100aa1424301801b000623ac26c81790186049407940c38006003402a801b0a12180c09180a106e605e447581f7018612741fa4179850214241348391190e112c0a2c26d04d61b3a092c5090b120e52061c4930185006e0068533001a048c05084e30036)) (q (ReplayFast.packedGroup 6 0x5ec0da8247040203842448ac702de09ba017c02f0801029609a896b0016004401380b90102004401380b9036a091c10080e109122b1c052816f00da09ba0bdc12102b709dc25441358016079a040c121195e336a02ac03f069a04d2005c01100aa002c668808109a6056c0bd89530b1105ee66881f7041e02e4254814b033e116c0438603096a09cc19682a882b700440058cd103ee020402a814d04cd052e3c08392806719041cf863e801700440058033025e0154271809b0352033428e81b9049503d60d680f880db18f4325400b806604b408f812f0226004402a85bb001606b42548257010e0e4c03684fb08ee06e42f3832d02de03e43f087e90fc61e3c3f2400b8016092a068c46b0802123c65380c181a205ea043c513035202ea036c39319de01b2005c01100aa04bc019812d023e06e411a8295152a01b428981a9017612d4060832d055211ac200848f180a2f046338c95194e021c0b0800a818309cc25440bb814a00bc13840a588d6100404c8ca480db158c1c94065863a0c8c36a4033849604bc008805503c206e467080e1019a1732017c37b0419009e45282f28023138c0138517002200cc668802f041d00ce3d6801184960294019801100ca083c0608013053201b4044c155030901b6670839104d20ac43014033814a078c0ab8247040204a411a817700da0e441348033009a30f463381c5042a117a019c0a5004e01b41c881dd03c6091c1e3860306660e440bb83db04d208d408d81270252138c10082a9035a00cc1408213011207d42ec822b017a005c2f14089838206741528191056e2ee2019c3db0252145c019859d05fe10440a5876280db029466e824d099a082c09380bd004e338422c8017053a0f042848177046a055c123820100da03d4044401d865a007455e40a58176009c27180fb014a00440cc82690722009c1fb80e102b601943018c870c7609b432141998f020296052802703ea138c11d84b7033108ae115829e81b318b4314862f0c3218842768902814b0364125802705ce119c1ea8763014a11642a040d98542036413480e11782092c12382010ec6011c137816118cd0a8606c8390820703e430140d9804e0934266820b007602f422c8cd906160b9c081407f8c260ebc31d4027804e171405d807f004e0c3403f81b3004e01fc3c08269072203620e0cc8719060b145d140d980220a840d1814d0f02091c100813b04de000c325403d807a027a040c2ef0102334203fc02700fe1714686407f8382009c2dd824b0bb2082c11a8081099a09341c8826901b218bc315861b0c2a000c03f41c1804e1714271803b040e092c2dd80bd0636005c23681c119e20abc2898b1104d223d4551829d05620aaa157c391051e338427d84ac8383009c2e285bb040e0c6c1c781c10fdd0aae31b86cb04461a02065cc49188630040658ba4851f0cac255851d05ba2a52115c1ad0532104454a85a08323064410a860f1871084e1098b8c820b00ec08284db03b60f5c09b421398aa0ae462f419182c20644115845d0a7a0dd45fe82b917fd070e38f81c30e35056e0a6815a828b1c8438f86c70dc61c4c495890280eb1bc437e83bb0e45009e01383b280a72434143402789c601d42848003072209a40138053028a334410784d3005f133426b802f013d05160ab824704020e6c08d812319fa068c13740538176009e03a850904d20e440018247040205140ab800d187a014c25a825d00ca04a408d812305020a1c67e861f002e068c15480bd18e209bc17b8c29188e0a540138c0480a7142413483911782321c01282710d8a014c35e86bb0d9213a41e88afd0a7a0cdc2fa845d0a9e084c1154271853e0ac20a2c271028a0192141c283065a09541544145828a01d42848269072206541298271828a01d4284826900060e440ca855d0b8e321c5e082b90662327a0a2c27100ea14241c88269032a051414081ed879617320a2c0750a1209a41c881450abe0ac414c801700260a3a0a2c0750a120e441348195028a00fc140828712a624320a2c0750a1209a40018391178206542718c87028a07d42af82b10572327c14c8023086d051603a85090722000c1348c87032a157c15882990032004c09b8953028a07b2138c0750a1209a4001839104e211ac15580650a1209a41c882a4855711ac27182a5007e0a0414380190b0a04da138c0750a1209a4001839104e2157c03282a59782321c15c8333193d09c603a8509072209c40fa82a5007e0a1c12a855f054f0ccc15442a580ea14241c88269041600ec05e855f002e09fe14c82b084e3044c03a80030a1209a42af83450aa207b634586df03da1bba129c3f10b9900560668507091e005407c851d08f20bc411bc25301160a9c11b426f987a319c10a869e84cf0fe41208492845b10bc4ee408d845a117429e853b0ada099c24981ad04a60dd40468bfa84cf124c20e41c597820dd4602407580ea0714373407580ea138c12684c7099a09bc668417582ea099a137c51d049606e40bc426784a6058c133417582ea058420a8c6b089e3172112c16118d5077e3ee83a30fb1026635f822501322722010c1b90b99007e26385628003008400f800081a303440ef4267905e2e2a124c155030d01d630f891b19c2055c12384e3040233741e084fb049a14cc24784c7099a33f4668820b024e) (q (ReplayFast.packedGroup 6 0x22aa03ec00700fa092c10781b701d501f600380b300ee092c03e807901cd01f61258cd109a606ec2b1407780ee00fe289800700fa023401f827501e500fe03e809d007e001c046801b050e09541e3802f032a0244301401b816e006a04ec007011a083c056817f00fa0974003840d04d2065404682870c060954048c2a905ea1732046c00700fa0234270809104d20654129409180fa001c04684e113ca00641fb83c704ba0a0c36585c7001a05542f2408d8502159405b840d0e5e0d42037c55f00dd01f61e38007065209a403e80610c0501f600c833280df0cb40d740618382018415b82b9178101865dc82bf193d009e4ee89a90642271a00cc06100ee0064236801f803e093200cc06f00c201dc12e8ce1004e0a04143824b166a006412b8155152901de00385ed07210186289806f000e0e0403b80b7081a01841a84077800e0e04037826905020654226406f80de138c07d800700ee3384455838f0b8a092c0a9828f079101de0038391072602dc22980eb085a202444e406f80de001c28988ab04d216ec1c086030b8a1cb413f406f800e144c4558269032a173423783c70702334430181f700de07041868111029a04ea037c46f065d0186268833f007e01841424015819202e407e401198760ae461a400b8f8e09ac3df4007802208bc271800b01f6004403b800704ba0054668820f110220fc301834d04e6027200ac0150022001c08d807d00de092a03ec25d04ae12a2037c01502ee046c003825d00ee002c28b801109c612a400b825504e601bc03e81f5047e141c12c407d802a04a403b80110016001c0bb811b04ba12a412a827300de01341f086030ec60a4c198824105520dc423d81d300fa09ec050831080fb01f4432406f92c20cc4105834d0552180a003c015011a01dc005801100de3344107818509b207dc30180b90952055400381ad05ae0cc407c406f802a046c0488249002a02440c3811b024e002c0468011068212a400381ad05ae0cc407c852e800f0f6c28b84e304c6001c20b832703ea01bc1494091802a046c093800b00ee004404881ad09520b5c19881028123005411a807700160044048834106620b341e48392812311a4181408d8246155a03bc015001600443c0809b049a338448d891309f6009c089812702360cb426584c9095201dc0d680f900d101de14f826280db01940cd8c9c80d31b2436286c30f1e1b32032c0650e160c7c36940158016138c07d8014804f093428984cd069a082a00ac00b052205e2005c01100160054668820f09a607dc05c85cd0952009c13981ff08f20c3400a81b3041e00440058cd1004e07fc1a6819f0c06134c05c81f7095209540d184cd09b2091c100807702760da403681a904dd009e00a8069030a009a039c7a7074a298a013c24b00d20044013801519a21364166838d09a6002c271808d012205b4301840f00e502460058178811b0a3c0bc40698022009c00a8cd109b20b341c684d30b9a083c05c84d7099a002c03480770312078c1a980f50c0501de271810a80d30044013801519a21364166838d09a607dc2718319049605342ca8155191e003412086030e4a021c0d28720802b00542e28015004e138c67883c9051e092a00ac011002a00fc0bd800b0022009c00a803f011a0244101807708f21734067806901d9024601f808d12b6026c07080cd03d902361a6820b09a620fc10885cd04ee11e200ac01100160054166834102f101d62e387e680e70a7c07c4055842a318a015c1750d1e088c39040158022009c454838d0016015410384e30496011c66a81e7025200ac14f804d0482180c00a807500e500ae013824b0016079c0ab80110782091c00683e70c0600ac043c72508721c5a015c201011a1c82001c48f01f2030404080031932322c6038bc7061200ac176822503e5000e001822c81032ef46518c0318ca0594001842f02cd01f637a870107761ca202ac2350495009e00884e3004e334410784d303ee02e4254807d00aa0d3412a819f0c0615fc154407d8022009c66881f7041e02e400584a909a601540ff827304b501560138cd109b20044166814b004f01542e28055002201f41c9802f032a0184005802705aa256a013c055002201f41c9800b004e020405c8aa3091204dc39681070a5a2db203ec05519c21124289805519c2002c00884e3049a131c26684c90bce2cd410580b9069a01f4543851d0e5a2b1c048824b19c20a7407c824d098e2cd427d849902da021a052c0f901331b1c0ba8636810f0a7416f8099010e077a048c4ab0495021e0438b8f02d22ebc5e284031349021e0b08c5918ae318462d8c69189e093c048813880ab00440528055024200bc0438129040a013405d8bc101a212d4548408780aa004409080a5010200fc25a817b03520a9c0684081804e021c05c80808243144c02ac0a500160044271839300aa04a4093811b049a132c26384cd0992082c254851d08f2182c1a6812101eb03d41214121853e0bc4131405580220154090813102b601540988121014a00441c9829f0666093427d80f90996132427281350592098c254413581821b0436386cd0d7a1b141dc882480ab00441c9800b0666029402a824d099a082c05c813700320a7407c860a814b0294008800d12d606d41018786814b00444b581b5005e002c09a80a5007e) (ReplayFast.packedGroup 6 0x82c05980ad0226001c12384e30402055c21585a512aa01940238853072a00640068763008a018c16b801d05fa32fc154400d809a09ba001c00500161334001400b800202dc455825d003601e407440058002001408485cc800b000466884cd0b5a000e003824d099a13643018853072a024c19980a500c10006002800309c600042c8800712a22b6a001c24b00160084125800303ce001c000820b001607e4459838b0252011c175804d0bb2180c0ab87630fd608d4089835907920cc42e6845905e2118425e808d01b2051406b823900820c3c18b805b1889000e0f3800b007600040948023000606fc1434003847a0004003800b004600ec05e80170252011c089838b0ec6180c2c485cd08b20f2417882410926000c14d800d004d000e20e804d0006070a005c0010026254c005820f000e0e2c01a89510356091c07082810022044406540138496079c005c24b03ba0004011820f036633440fb819d09ae1334271800b013e00f400980290aba1622014c001000e0e2c301802d0482003424982e1004f01cc043808b0a8e09b456b402392a2001a005c4590b110006000800589a6334400384c70a2e13440028cd306dd00160be80ff008e00a2000c001000e04340044003891e08dc034400180120004003844d0006002c01385f1000a008c10580a51551008e00380270be2113427180b9016202bc14d82730e5a008c0154005841e334400280b9014a0ccc015c2fd08ee11a41214027852e013c0de83248017000c0008007067a138c101821106c62aac058800b005a076c10385a080170a5c01540038002113400182ab06660aa410880f88007000422682030422180c19980f880030004003810d0ef900063be8003001600fc003806f0236049c254826104aa009c0218129009a0d1c2f881dd00f6074c196835909c60804301807700fa17ac103824100aa000436b406f804e00b40054055906e17e429b80dd094a0c8c0e783a50c4d00fe3be80270016010c196802d022604a401f820b00aa0196235855f13ba27544e7878f13c1015607c80c9055100fe03a8006805b33440c281f702a9009e0058043065a001c0138297005600fc0948281005900fe10788d1005b0344301402b809e0c940fc81f70af1009e0058043065a009c0168129000e1414015402d8502040a015ccd109b2024a013c00b0006001c027832503f207dc2bc8013004e011c0b94027800e013c19285050866010c196820f069a040a005c00b0ef900561ca885300310046668813b03ee0532005c003008602ac016800b041e1764105876309ae07e402a80110be202040dc836d092200ac0194011801600b41078043041607e402a803e8017010c00380b90162002c2e08011040e07fc00a4011867a0cb42718cd1197609dc66d85eb01f20aaa005c043005a000c055832d000e038403284cd03ee081c301877b0276009c12a806f18c62eec6428011042a002a032c043000600b4055832d000e138c66880650be202040d881b90536168412a82610a060d8c24a81c700fa0262040c72d05350196021802d007f000c2718593012100b600180ab00860ff4016820f041607e41b4805504160cb40708603014a02840328c2718c6051c5dd402d800e02e4058802d040e04ca016c00719a207dc01f877a80071df40038003005a083c08d8249041e049c105883f052e01d6266843e805b000c0168207031100b605880b9000e3344099811b0491000e021832d000e091c001820f041607dc01681a7025e03bc0968603095200fc2f3816f00de31dc6318bbb184e072404781d70af500b610581f9041e00b402a872d0536024202ac85b197500b610581f9041e001c1968369052e029465d80e10c0633c40b780a10c6601bc02a40038006081c0fb84cd0162010c19680070ef600fc0a8813b004e095400a80e10c0601bc63b8c6317760724047802d0141009e058833d06d60d3400a8026807f0a5c1b44003816202e4021832d000e138c6688003025e03bc08f81330ef6179c0b7807500de00fc64f834d115a009a001ccd1016202e4003833d0086138c5828133020a179c264850302de000c14d85eb04aa336c39640038bce0cb404883e5197622bc13b846701f2000c3f280c10fb20c8424780808123179c4ad80268087010c4aa800680871df4003833d0086082c266836f014a0b2a000c091029205a40008096814b09744404043816202e412581e303c202ac02184e3047a02ec05280c7034205b40158613074a18fa063c251018e043c14d40a583c602ac003833d09c60dbc1b384cd0192334407d816d0ec6029205dc0fb05b9010e12584e301750106076804117f6010c5f640ed83a2073463a40eb8a2e334c26384d106dd034e2d5850a819f033c068c39500f9033e19e844081930d3447a40bb8b2a0cb2046cbc316e602345c040a9855215bc03ec07d00c20b1c15d82c1174102860088b7880330cb41408018813b11942584097812e02a42d9409185a20ba460e402783520cb407c855f00ea23640138d1313a902365be8bb701a62de203ec06100ef01dc15e82b5177501de5d282c3190901be037831d06461fca037c807063e1fb201fc64b070a190200cc06100dd001e00380190f5a083a003c019000e02cc02c4019800e006401f807700fa02341c7824d098e16c42b1408d8422)))) (q (q (ReplayFast.packedGroup 6 0x190410f80010d550046008884280371e2413c804680332804003c01b00320074317809b000d006600d801901362b6c00c824d098e14e400c824d098e026c0158b35075e1b92015c019005600e404d824d09ca131c27e838b00b601041d786e080b70ebc36c4041893200f427d83af0cae1ba4242802913fe1b7a01cc09b0036050a015c019049a133427d8001122633ec122401980320076015801b803a008c12684c709ba147400d85b0803b00741e44025808216e433d401d803a1d840bc8aff0661007612380d50782055c29985c501ca0f2407388030a5600e417c803d00b613041ab824d00be147400e8b4516162a7c01280f680bf0074066402380462b9a00fcafb09da198a002c46f000a007c5734005800a01c4031800519c219d43318631027a33840a9805f01e22cd2039c15302dd018e670824d0a261124265801500b214ac062400580e219ec02080050ce609f402c806301b60022038c32b004e19ec020800503c60a24339406f8c3a19aa031cae70892010202bc5b700dd010e1228cf1036500be1e884870255006e08485628013002400d4013831e11fc11881410a5212cc30685fa801301c40d3800913c60004021807508d211bc2398063158a15f400980c3023201cc02b8ce1080e108c01740758002010c00f805700e708742c640718cb6002457f89e280370f0c00d82190b19006e021800d0036087c2c6406f83ea08ea01ec03d0c050196340821b0c6d00f6364806f00e2181412684ff0d7a139426484c70996338434086c503de019404d86c107521ae43c486c30a72108c01e865280cb1aec19b854f07a20194363407199c213ec36486c515361b32037c06f0002199a037c739001a01bc0a787bc80df0034037821f0c6d01be006814f0f9d019e05b806680db0e1c041406b83162bc2026c04d07de04742454069890a0b4a017c47d005d019635d83ad12261ae2014c119084e00a2030c8270e1901161d586248037006c1cf83a10fed00fe31d83a10c7d00f62e4813f0f3e2a22008c001000b2084002824b03ba0102002c02b100600140308045078e00441b88117007e2bbc120803c80c3171402040558a861a1a022c0050022090401e8117007e2bbc2af83850a6900160028b13000a0f1c1b8824b03a6090408b803d03aa2012021cd1111190016021823d022e00ac0228241007a019400280a301c9001600284e700aa32cc2868af708f617d416c806107b6228a032cd2d0339011602280438b8a010a022c241007a045c02a84e7100a17cc65885fb007d010e02183a70089018610e813f0319016e26383e2805700ac2d3821d01690156284837e808b011410e859680a7128c33540518c7e0e8c31c4021879a0082027c4290395013619f84a6808f135403582ca808b15ac42a40438b061f143dc40418816088c1138662807f27d433b403d8a122b0201dc467102500de0538485012900d60b888a0805f120c3e6402d8002008e00686b5004608a46814023801a0142010c4f7027a10a42e88adc80371fd41d387fc802f00340a885e70aa9003e4fd8640801b00346708023002e0f64000800f0b0d005e007801a801b003400b853f0059005e00b84e30b0a00b200bc0210002085c00b402180423342014c28d005100b600684fb0047003c292402183ee0082007c00d0002003c271802b0b7a17b4011402b8002037c1d286a904421a1a009cc4108a100462348010801b138c00680fb00262ccc67e400d8026003400181f511d6000400b40238cbe0402010c0030111003600680010056338400981f517e223ac2888021001e09a405f8716804300340098bf119c212ec0068013085600042ec81b3024e2fc4670802b00462af41c884810a560082011c013036607d4288800d08562fc428c8ce100560004271802304be168a011c269068a044c1c88481042e22c4011847b19661c9c37489030e3100ae00684e3002614640fa81b30bb210ac09380ad0b4900a61e6840508c60faa002c3e1021e0012013ccef1669008e119844303f5008619880a8801b000c006401d8e2a021a006c01303ea06cc47584e319ae03ec00981f5000200344758ce1002f07a421e400d8026146400084e3001a164400b400d802607d4475800d0792138c1988cfd0a2e021200dc62f00330e94380401781f6003c31783b10dad003600688eb03ea004a006c00d19fa004a006c291001900561c789550729003600485230019004628b8ce8801b003408d812709520f8465785170002138c008801303ea136c0018caf066607a400a84fd0879005601783930c06129c036401380020912008c0030002003408d8127048a145c08a815503d2061a006c001001706cc122400783fa2b5a002c2d70b39000e10b8002800300143d68000800b0004001c52b041d0006003824b0002134c668804701d62a52000c0010006092c271851d0b9e16c2001c001000e000c269820b016e25541ca80d2800700040038003083e0014038812f08ea16a42618cd10862095426685630125001600389550496000c00084e3196e005420985ac8007000c000855d00e2278a001c24b0002001c002800b0006078c006820b0166014c4aa860309c61654067400d8002000c002820703c61cb441f803701c5000e002800b0002001c001820b01660034029833312aa033c155400d8002) (q (ReplayFast.packedGroup 5 0x5bc001815703d6005e001804119c200f40008435088e22e2001c047000200641118033008e138c00c821f009a1ab467086af0852008c35b8015027a000c00b80f100420434352826d005603ec35840218d5e2bb4010841f0ca1013e0118057048900ae243802a809b00a400c822302ae00cc0c08ce1049a116c2648a8719d607940394029808200a2023c0050083086c00c403f8a3e13ec381403b8046001201cc227043a1f0a019c00700c100b610e803e804713ec016401580461b2400a86c700661a8c00080050c0600e403240338bee008c3648247001a053c01d4015802a00cc00085fe806700540a78032802b00340028603007a17dc00a84fb19c2093428986810d461b0c36686c5099613fc0f7800f000e16ec1e784870d7a0e3c32982ad02320fb4303403f801a001201ac03f006a019c028403b80a2000427185690b16091201ac07f000200d432586130756026c3204033800e00ca014c0010009009608b88ba8047126401e401585ca006431b821d0d9600f410c846d000e093428984c9150e00543518279110900761e684850c0a181c30485c90a9a14dc20d8a9d0546127a002c01d0ce6057c3248004803f008c0af801d0ce611cc5428004803b00ec002c01d004a01bc086801f063201bc00286790cce0c8c0ec8670803f19f433684f100de001433c804119c2199c44c80690ce9007600e801f19c219d200fc01d00de043433e84ef0cce001433c801f0ce20c8c44c8068803f0074333806f000a19e433e838d003e19cc0148675008e132c27f82cd0cda09940274047803a2b7c037402989fa2b7a00fc06f003a0e3433380050cf219f4020804d063e19a200ec66700de19ec0148673003e057c06d801d00da011a00fc67b000a19e4014867316a6007c05a404f88720fa2023c6750cda001433c867d0cde20cc0358838800b00140af4041871a0e2c02081b50ce9010633684f10cce20cc034403b805213ec33d4011802200ea014c509005100ee28480228057013c231842080530f940088022803f199c26f8473003a007c2fc85370052178433b847f0c9219f2014caff0c9a110c65a86650c9219f401d834b0ced0076333837106fa014c041866c801f001c00e870d001e2ed40068670803b001c00e89f9003213ec387821b0c823384383802b0d82093427f86ed09ca131c0208709008e1c2c2dd865d00520b543824047953623fc09240418032007400389f9049a13fc3768ce10e0e144c360828d06e2086c32084fb0e1e00e43858a9b0c0e152c0c186f88073001c0f1809d00c60cba015c47b090a121c38585d70e11007600e80070ce1007600c8007001a) (ReplayFast.packedGroup 3 0x343e940118022002c02a40118066144c008838d0db60ebc3124011808a1be2005c00d000600d2002c4e309be137400880328007011c0008003008e055c02180410075000e00c8003042a05640b18c2b008200140148019000608540ae816302ae013c616400380820014000800b009205bc001815703d5002e0208005004600a400b800b1721005e0018019044601040108017004a005c00080190446000c10f882d133d005e0018019043e010400b802b002e13ec005c00b00620172015c86f088e218a010c0030032088c0208021005600963d98024805705bc0ab80410032087c111816b0042000402788708043))) (q (ReplayFast.packedGroup 2 0xbc4254001802a000c14587030002003400c801d120e211c52d894103de004a00ec01d15e1006600185130712066a00bc01109a214542e18703091e01640cb80370095003600688568017002c6878247003d003645388150cee21840f88012800700cc0068687005a000c01c80010f6d003600180330412) (q (ReplayFast.packedGroup 1 0xe3400083ad0db500060038009000a004400081930da1000600185130712004436889130036338401380170a7200fc38186fb0002242c4a28a6114ba) (ReplayFast.packedGroup 0 0x839f001d0006000800b0d510006000800307521be2001c0030a26))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19358 : (runProg 6 (evenMask 217) (s19358,get4 s19358 0) p19358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h79 h91 h94 h95 h100 h109 h116 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u80 := (R u95 (R u79 (R u71 Z739 71) 79) 95)
  have u77 := (R u95 (R u79 (R u71 Z745 71) 79) 95)
  have u75 := (R u95 (R u79 (R u71 Z748 71) 79) 95)
  have u111 := (R u95 (R u79 (R u71 Z751 71) 79) 95)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s19358 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5169 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1288,Z5737,Z1288,Z1288⟩,⟨Z2623,(R Z7014 u116 116),Z2623,Z2623⟩,Z3880⟩,⟨⟨(R u7 Z306 7),(R Z5361 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1759 u100 100),Z5868,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2828,(R Z7806 u116 116),Z2828,Z2828⟩,(R (R (R (R Z4801 u12 12) u76 76) u91 91) u100 100)⟩,⟨⟨(R u65 Z840 65),(R Z5480 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1974 u110 110),(R Z6308 u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z3055 121),(R (R (R Z4881 u12 12) u76 76) u109 109)⟩,⟨⟨(R (R Z1018 u92 92) u116 116),(R Z5625 u109 109),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2254,(R (R Z6791 u80 80) u116 116),Z2254,Z2254⟩,Z3545,Z5005⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5215 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z1401 28),Z5771,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2664 u116 116),Z7152,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u65 Z422 65),(R Z5391 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z6024 u116 116),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7846 u111 111) u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4822 u12 12) u76 76)⟩,⟨⟨Z899,(R Z5496 u91 91),Z899,Z899⟩,⟨Z2044,Z6404,Z2044,Z2044⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4899 u12 12) u76 76)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z5653 u100 100),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6858,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3620,Z5041⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5278,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u95 (R u79 Z1589 79) 95),Z5805,(R u95 (R u79 Z1589 79) 95),(R u95 (R u79 Z1589 79) 95)⟩,⟨Z2682,(R (R Z7303 u77 77) u80 80),Z2682,Z2682⟩,(R (R Z4761 u12 12) u76 76)⟩,⟨⟨(R Z492 u76 76),(R Z5433 u91 91),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1835,Z6120,Z1835,Z1835⟩,(R u121 Z2951 121),(R (R (R Z4842 u12 12) u76 76) u100 100)⟩,⟨⟨Z938,(R Z5561 u109 109),Z938,Z938⟩,⟨(R u121 Z2119 121),Z6532,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3359,Z4939⟩,⟨⟨(R Z1126 u94 94),(R (R Z5684 u100 100) u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2454,(R Z6879 u116 116),Z2454,Z2454⟩,Z3742,(R Z5092 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5332 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z1701 65),(R Z5832 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2770,(R Z7624 u111 111),Z2770,Z2770⟩,(R (R Z4780 u12 12) u76 76)⟩,⟨⟨(R u46 Z667 46),(R Z5458 u91 91),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R Z6228 u75 75) u116 116),(R (R (R Z1923 u69 69) u103 103) u109 109),(R (R (R Z1923 u69 69) u103 103) u109 109)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R u28 Z978 28),Z5598,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2217,Z6713,Z2217,Z2217⟩,Z3441,(R Z4964 u91 91)⟩,⟨⟨Z1223,(R Z5707 u100 100),Z1223,Z1223⟩,⟨(R u121 Z2550 121),(R Z6898 u111 111),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3823,(R Z5132 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5178,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5757,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2637,(R (R Z7037 u75 75) u77 77),Z2637,Z2637⟩,Z3884⟩,⟨⟨(R u7 Z336 7),Z5368,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1764 u100 100),(R Z5968 u77 77),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2840,(R (R Z7815 u111 111) u116 116),Z2840,Z2840⟩,(R (R (R Z4806 u12 12) u76 76) u91 91)⟩,⟨⟨(R u65 Z849 65),(R (R Z5484 u91 91) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1984 7),(R (R Z6340 u80 80) u111 111),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3071,(R (R Z4885 u12 12) u76 76)⟩,⟨⟨(R (R Z1022 u92 92) u116 116),(R Z5630 u109 109),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2271,Z6807,Z2271,Z2271⟩,Z3564,(R Z5013 u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5237,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z1412 28),Z5783,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2670,(R Z7168 u116 116),Z2670,Z2670⟩,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R Z464 u12 12),(R Z5395 u109 109),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1823,(R Z6036 u75 75),Z1823,Z1823⟩,⟨Z2914,(R (R Z7852 u111 111) u116 116),Z2914,Z2914⟩,(R (R (R Z4830 u12 12) u76 76) u109 109)⟩,⟨⟨Z905,(R Z5502 u91 91),Z905,Z905⟩,⟨Z2055,(R Z6440 u111 111),Z2055,Z2055⟩,(R (R Z3258 u111 111) u128 128),(R (R Z4903 u12 12) u76 76)⟩,⟨⟨Z1077,(R Z5661 u100 100),Z1077,Z1077⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6863,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3647,Z5053⟩⟩,⟨⟨⟨Z141,(R Z5288 u109 109),Z141,Z141⟩,⟨(R u28 Z1623 28),(R Z5817 u109 109),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2686,(R (R Z7466 u80 80) u116 116),Z2686,Z2686⟩,(R (R Z4765 u12 12) u76 76)⟩,⟨⟨Z605,(R Z5437 u91 91),Z605,Z605⟩,⟨Z1871,Z6168,Z1871,Z1871⟩,(R u121 Z2955 121),(R (R (R Z4846 u12 12) u76 76) u100 100)⟩,⟨⟨Z943,Z5569,Z943,Z943⟩,⟨(R u46 Z2154 46),Z6632,(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3382,Z4945⟩,⟨⟨(R u7 Z1135 7),(R Z5692 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R (R Z2504 u80 80) u110 110) u111 111) u128 128),(R Z6884 u75 75),(R (R (R (R Z2504 u80 80) u110 110) u111 111) u128 128),(R (R (R (R Z2504 u80 80) u110 110) u111 111) u128 128)⟩,Z3776,(R Z5099 u91 91)⟩⟩,⟨⟨⟨Z247,Z5345,Z247,Z247⟩,⟨Z1723,(R Z5836 u109 109),Z1723,Z1723⟩,⟨(R u126 Z2806 126),(R Z7631 u111 111),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R (R Z4788 u12 12) u76 76)⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R Z5464 u91 91),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨Z1931,(R Z6244 u77 77),Z1931,Z1931⟩,(R u57 Z3020 57),(R (R Z4867 u12 12) u76 76)⟩,⟨⟨(R u28 Z984 28),Z5607,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z2238 u75 75) u111 111),Z6723,(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩,Z3469,Z4980⟩,⟨⟨(R (R Z1232 u72 72) u87 87),Z5712,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6911 u75 75),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3830,(R Z5137 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5190,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z1343 28),(R Z5763 u109 109),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2656,(R Z7061 u77 77),Z2656,Z2656⟩,(R Z4645 u109 109)⟩,⟨⟨(R u7 Z341 7),Z5378,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1788,Z5984,Z1788,Z1788⟩,⟨(R (R Z2874 u87 87) u103 103),(R Z7825 u116 116),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,(R (R (R Z4810 u12 12) u76 76) u91 91)⟩,⟨⟨(R u65 Z856 65),(R Z5488 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1993 7),Z6352,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3120 u92 92) u128 128),(R (R Z4889 u12 12) u76 76)⟩,⟨⟨Z1038,Z5635,Z1038,Z1038⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6816 u116 116),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3583,(R Z5030 u109 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5251 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5788,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2674,(R Z7267 u75 75),Z2674,Z2674⟩,(R (R Z4752 u12 12) u76 76)⟩,⟨⟨Z476,Z5399,Z476,Z476⟩,⟨Z1827,Z6052,Z1827,Z1827⟩,(R (R Z2930 u116 116) u128 128),(R (R Z4834 u12 12) u76 76)⟩,⟨⟨Z910,Z5511,Z910,Z910⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z6464,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,Z3324,Z4916⟩,⟨⟨Z1103,(R Z5668 u100 100),Z1103,Z1103⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6867 u116 116),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3666,(R Z5073 u91 91)⟩⟩,⟨⟨⟨Z164,Z5309,Z164,Z164⟩,⟨(R u1 Z1666 1),(R Z5821 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7576 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R Z620 u15 15),(R (R Z5447 u91 91) u100 100),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1894,(R Z6184 u75 75),Z1894,Z1894⟩,(R u121 Z2959 121),(R (R (R Z4851 u12 12) u76 76) u109 109)⟩,⟨⟨(R (R Z967 u67 67) u91 91),Z5580,(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨(R Z2185 u110 110),Z6652,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3388,(R Z4956 u91 91)⟩,⟨⟨(R u7 Z1148 7),(R Z5698 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2518 57),Z6888,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3784,Z5117⟩⟩,⟨⟨⟨Z292,Z5350,Z292,Z292⟩,⟨Z1729,Z5848,Z1729,Z1729⟩,⟨(R u126 Z2813 126),(R Z7683 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4792 u12 12) u76 76)⟩,⟨⟨(R (R Z781 u12 12) u15 15),(R Z5468 u91 91),(R (R Z781 u12 12) u15 15),(R (R Z781 u12 12) u15 15)⟩,⟨Z1953,(R Z6268 u77 77),Z1953,Z1953⟩,(R u57 Z3030 57),(R (R Z4872 u12 12) u76 76)⟩,⟨⟨(R u28 Z988 28),Z5611,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2242,(R Z6745 u111 111),Z2242,Z2242⟩,Z3498,Z4989⟩,⟨⟨(R u57 Z1248 57),(R Z5726 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2605,(R Z6928 u77 77),Z2605,Z2605⟩,Z3854,Z5143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5210 u91 91) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z1395 28),(R Z5767 u109 109),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2660 u116 116),(R Z7076 u80 80),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R (R Z4736 u12 12) u76 76) u91 91)⟩,⟨⟨(R u1 Z392 1),(R Z5382 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6012,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2878,(R Z7832 u116 116),Z2878,Z2878⟩,(R (R Z4816 u12 12) u76 76)⟩,⟨⟨Z882,(R Z5492 u91 91),Z882,Z882⟩,⟨Z2030,Z6376,Z2030,Z2030⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4893 u12 12) u76 76)⟩,⟨⟨Z1058,Z5640,Z1058,Z1058⟩,⟨(R u46 Z2304 46),(R Z6827 u116 116),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3591,(R Z5035 u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5273,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u95 Z1484 95),(R Z5793 u109 109),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2678,(R Z7283 u75 75),Z2678,Z2678⟩,(R (R Z4757 u12 12) u76 76)⟩,⟨⟨Z486,Z5409,Z486,Z486⟩,⟨Z1831,(R Z6092 u111 111),Z1831,Z1831⟩,(R u57 Z2947 57),(R (R (R Z4838 u12 12) u76 76) u100 100)⟩,⟨⟨Z916,Z5548,Z916,Z916⟩,⟨(R u57 Z2089 57),(R Z6488 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3351,(R Z4929 u109 109)⟩,⟨⟨Z1115,(R Z5673 u100 100),Z1115,Z1115⟩,⟨Z2407,Z6874,Z2407,Z2407⟩,Z3712,Z5081⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R Z5320 u91 91),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R u65 Z1694 65),(R Z5827 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2761,(R Z7615 u111 111),Z2761,Z2761⟩,(R (R Z4775 u12 12) u76 76)⟩,⟨⟨Z654,(R (R Z5452 u91 91) u100 100),Z654,Z654⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R Z6208 u75 75),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,(R u121 Z2963 121),(R (R Z4859 u12 12) u76 76)⟩,⟨⟨(R u28 Z972 28),(R (R Z5590 u100 100) u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2189,(R Z6684 u116 116),Z2189,Z2189⟩,Z3424,(R Z4960 u91 91)⟩,⟨⟨Z1207,(R Z5702 u100 100),Z1207,Z1207⟩,⟨(R u121 Z2542 121),Z6894,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3801,(R Z5127 u100 100)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5356 u100 100),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1755,Z5855,Z1755,Z1755⟩,⟨Z2821,(R Z7728 u116 116),Z2821,Z2821⟩,(R (R Z4796 u12 12) u76 76)⟩,⟨⟨Z811,(R Z5475 u91 91),Z811,Z811⟩,⟨Z1966,(R (R Z6288 u77 77) u116 116),Z1966,Z1966⟩,(R u57 Z3034 57),(R (R (R Z4876 u12 12) u76 76) u109 109)⟩,⟨⟨Z999,Z5615,Z999,Z999⟩,⟨Z2247,(R (R Z6762 u75 75) u116 116),Z2247,Z2247⟩,Z3505,(R (R Z4994 u100 100) u109 109)⟩,⟨⟨(R u121 Z1271 121),Z5733,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2611,(R Z6942 u80 80),Z2611,Z2611⟩,Z3862,Z5151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5170 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z1290 28),Z5740,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2632,Z7030,Z2632,Z2632⟩,Z3881⟩,⟨⟨(R u7 Z316 7),Z5363,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1760 u100 100),Z5872,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2829,Z7808,Z2829,Z2829⟩,(R (R (R Z4803 u12 12) u76 76) u91 91)⟩,⟨⟨(R u65 Z843 65),(R (R Z5481 u91 91) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1975 u110 110),(R Z6324 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z3056 121),(R (R (R Z4882 u12 12) u76 76) u109 109)⟩,⟨⟨(R Z1019 u116 116),(R Z5627 u109 109),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z2256,Z6793,Z2256,Z2256⟩,Z3547,Z5007⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5221 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z1403 28),Z5772,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2667,(R Z7155 u111 111),Z2667,Z2667⟩,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨Z440,(R Z5392 u109 109),Z440,Z440⟩,⟨Z1819,Z6028,Z1819,Z1819⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7848 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R (R Z4826 u12 12) u76 76) u100 100)⟩,⟨⟨Z901,(R Z5498 u91 91),Z901,Z901⟩,⟨Z2047,Z6424,Z2047,Z2047⟩,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R Z4900 u12 12) u76 76)⟩,⟨⟨(R Z1074 u69 69),(R (R Z5655 u100 100) u109 109),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6859,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3642,Z5047⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5285 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u95 (R u79 Z1595 79) 95),Z5810,(R u95 (R u79 Z1595 79) 95),(R u95 (R u79 Z1595 79) 95)⟩,⟨Z2683,(R (R Z7375 u77 77) u116 116),Z2683,Z2683⟩,(R (R Z4762 u12 12) u76 76)⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z5434 u91 91),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1836,Z6124,Z1836,Z1836⟩,(R u121 Z2952 121),(R (R (R Z4843 u12 12) u76 76) u100 100)⟩,⟨⟨Z940,(R Z5562 u109 109),Z940,Z940⟩,⟨(R u121 Z2123 121),(R Z6620 u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3372,(R Z4940 u100 100)⟩,⟨⟨(R Z1127 u94 94),(R (R Z5685 u100 100) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2463,(R (R Z6881 u111 111) u116 116),Z2463,Z2463⟩,Z3756,(R (R Z5094 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5340 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1706,(R Z5833 u109 109),Z1706,Z1706⟩,⟨Z2771,(R Z7625 u116 116),Z2771,Z2771⟩,(R (R (R Z4784 u12 12) u76 76) u91 91)⟩,⟨⟨(R (R (R Z699 u77 77) u80 80) u94 94),(R Z5459 u91 91),(R (R (R Z699 u77 77) u80 80) u94 94),(R (R (R Z699 u77 77) u80 80) u94 94)⟩,⟨Z1924,(R Z6232 u75 75),Z1924,Z1924⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4864 u12 12) u76 76)⟩,⟨⟨(R u28 Z979 28),(R Z5600 u109 109),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2223,(R Z6714 u75 75),Z2223,Z2223⟩,Z3443,(R Z4971 u109 109)⟩,⟨⟨Z1226,(R Z5709 u109 109),Z1226,Z1226⟩,⟨(R u121 Z2551 121),(R Z6899 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3826,(R Z5133 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5180,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5758,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2651,(R Z7047 u75 75),Z2651,Z2651⟩,Z3885⟩,⟨⟨(R u7 Z337 7),(R Z5374 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1765,(R Z5972 u80 80),Z1765,Z1765⟩,⟨Z2852,(R Z7817 u116 116),Z2852,Z2852⟩,(R (R (R Z4807 u12 12) u76 76) u91 91)⟩,⟨⟨(R u65 Z851 65),(R (R Z5485 u91 91) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1986 7),(R (R Z6342 u80 80) u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u28 Z3091 28),(R (R Z4886 u12 12) u76 76)⟩,⟨⟨Z1025,(R Z5631 u109 109),Z1025,Z1025⟩,⟨Z2274,Z6812,Z2274,Z2274⟩,Z3566,Z5014⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5240,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5784,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2671,(R (R Z7213 u75 75) u116 116),Z2671,Z2671⟩,(R (R Z4747 u12 12) u76 76)⟩,⟨⟨(R Z466 u12 12),(R Z5396 u109 109),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1824,(R Z6040 u77 77),Z1824,Z1824⟩,Z2920,(R (R Z4831 u12 12) u76 76)⟩,⟨⟨Z906,(R Z5505 u91 91),Z906,Z906⟩,⟨Z2070,(R Z6444 u116 116),Z2070,Z2070⟩,Z3318,(R Z4906 u91 91)⟩,⟨⟨Z1079,(R Z5663 u100 100),Z1079,Z1079⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6864,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3649,Z5063⟩⟩,⟨⟨⟨Z160,(R Z5289 u109 109),Z160,Z160⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5818 u109 109),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2692,(R Z7499 u116 116),Z2692,Z2692⟩,(R (R Z4766 u12 12) u76 76)⟩,⟨⟨Z606,(R Z5438 u91 91),Z606,Z606⟩,⟨Z1879,(R (R Z6172 u75 75) u77 77),Z1879,Z1879⟩,(R u121 Z2956 121),(R (R (R Z4847 u12 12) u76 76) u100 100)⟩,⟨⟨Z947,Z5571,Z947,Z947⟩,⟨(R Z2160 u58 58),Z6636,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3384,(R Z4953 u91 91)⟩,⟨⟨(R u7 Z1139 7),(R Z5693 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),(R Z6885 u77 77),(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,Z3778,Z5105⟩⟩,⟨⟨⟨Z267,Z5346,Z267,Z267⟩,⟨Z1724,Z5841,Z1724,Z1724⟩,⟨(R u126 Z2807 126),(R Z7632 u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R Z4789 u12 12) u76 76)⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z5465 u91 91) u109 109),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R u46 Z1933 46),(R Z6248 u77 77),(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R u57 Z3021 57),(R (R (R Z4868 u12 12) u76 76) u109 109)⟩,⟨⟨(R u28 Z985 28),Z5608,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z2239 u75 75),Z6725,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3470,Z4981⟩,⟨⟨(R (R Z1233 u72 72) u87 87),Z5715,(R (R Z1233 u72 72) u87 87),(R (R Z1233 u72 72) u87 87)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6912 u75 75),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3833,Z5138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5198,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z1344 28),(R Z5764 u109 109),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2657,(R Z7064 u77 77),Z2657,Z2657⟩,(R (R Z4733 u12 12) u76 76)⟩,⟨⟨(R u7 Z342 7),Z5379,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1790,Z5988,Z1790,Z1790⟩,⟨(R (R Z2875 u87 87) u103 103),(R Z7827 u111 111),(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩,(R (R (R Z4811 u12 12) u76 76) u91 91)⟩,⟨⟨Z864,(R Z5489 u91 91),Z864,Z864⟩,⟨(R u7 Z1995 7),Z6356,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R Z4890 u12 12) u76 76)⟩,⟨⟨Z1044,Z5637,Z1044,Z1044⟩,⟨(R (R Z2293 u76 76) u100 100),Z6817,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3585,(R Z5032 u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5268,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5789 u109 109),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2675,(R Z7268 u75 75),Z2675,Z2675⟩,(R (R (R Z4753 u12 12) u76 76) u91 91)⟩,⟨⟨Z483,Z5400,Z483,Z483⟩,⟨Z1828,Z6056,Z1828,Z1828⟩,(R u57 Z2939 57),(R (R Z4835 u12 12) u76 76)⟩,⟨⟨Z911,Z5514,Z911,Z911⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6468,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,Z3326,Z4919⟩,⟨⟨Z1105,(R Z5669 u100 100),Z1105,Z1105⟩,⟨(R u46 Z2370 46),Z6868,(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3670,Z5075⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5314 u91 91),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u1 Z1672 1),(R Z5822 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7586 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R (R Z4772 u12 12) u76 76) u100 100)⟩,⟨⟨(R Z621 u15 15),(R (R Z5448 u91 91) u100 100),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1895,(R Z6188 u75 75),Z1895,Z1895⟩,(R u121 Z2960 121),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R (R (R Z968 u67 67) u87 87) u91 91),Z5581,(R (R (R Z968 u67 67) u87 87) u91 91),(R (R (R Z968 u67 67) u87 87) u91 91)⟩,⟨Z2186,(R Z6664 u111 111),Z2186,Z2186⟩,Z3413,(R Z4957 u91 91)⟩,⟨⟨Z1182,(R Z5699 u100 100),Z1182,Z1182⟩,⟨(R u121 Z2535 121),Z6889,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3787,(R Z5119 u109 109)⟩⟩,⟨⟨⟨Z293,(R Z5352 u100 100),Z293,Z293⟩,⟨Z1743,Z5849,Z1743,Z1743⟩,⟨(R u126 Z2815 126),(R (R Z7685 u111 111) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4793 u12 12) u76 76)⟩,⟨⟨(R Z782 u15 15),(R Z5470 u91 91),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1954,(R Z6272 u77 77),Z1954,Z1954⟩,(R u57 Z3031 57),(R (R Z4873 u12 12) u76 76)⟩,⟨⟨Z989,Z5612,Z989,Z989⟩,⟨Z2243,(R Z6746 u116 116),Z2243,Z2243⟩,Z3500,Z4990⟩,⟨⟨(R u57 Z1254 57),(R Z5729 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2607 u116 116),(R Z6933 u80 80),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3858,Z5145⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5212 u91 91),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u28 Z1396 28),Z5768,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2661 u116 116),(R Z7078 u80 80),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4737 u12 12) u76 76)⟩,⟨⟨(R u1 Z398 1),Z5383,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6016,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨Z2885,(R (R Z7840 u111 111) u116 116),Z2885,Z2885⟩,(R (R Z4817 u12 12) u76 76)⟩,⟨⟨Z892,(R Z5493 u91 91),Z892,Z892⟩,⟨Z2036,Z6380,Z2036,Z2036⟩,(R u126 Z3197 126),(R (R Z4894 u12 12) u76 76)⟩,⟨⟨Z1067,Z5642,Z1067,Z1067⟩,⟨Z2308,(R Z6837 u116 116),Z2308,Z2308⟩,Z3594,Z5038⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5274,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1498 u77 77) u94 94),(R Z5795 u109 109),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨Z2679,(R (R Z7285 u75 75) u116 116),Z2679,Z2679⟩,(R (R Z4758 u12 12) u76 76)⟩,⟨⟨(R Z487 u76 76),Z5415,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1832,Z6100,Z1832,Z1832⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z4839 u12 12) u76 76) u100 100)⟩,⟨⟨Z924,Z5550,Z924,Z924⟩,⟨(R u57 Z2095 57),Z6492,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3353,Z4934⟩,⟨⟨Z1118,(R Z5679 u100 100),Z1118,Z1118⟩,⟨Z2413,(R Z6876 u116 116),Z2413,Z2413⟩,Z3713,(R Z5089 u91 91)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R Z5321 u91 91),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u65 Z1695 65),(R Z5828 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2764,(R Z7620 u111 111),Z2764,Z2764⟩,(R (R (R Z4776 u12 12) u76 76) u109 109)⟩,⟨⟨(R u46 Z656 46),(R Z5454 u91 91),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z6212 u75 75),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u121 Z2964 121),(R (R (R Z4860 u12 12) u76 76) u109 109)⟩,⟨⟨Z973,(R Z5591 u100 100),Z973,Z973⟩,⟨Z2196,Z6688,Z2196,Z2196⟩,Z3425,(R Z4961 u91 91)⟩,⟨⟨Z1208,(R Z5704 u100 100),Z1208,Z1208⟩,⟨(R u121 Z2544 121),Z6895,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3803,(R Z5128 u100 100)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z5357 u100 100),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1756,Z5860,Z1756,Z1756⟩,⟨Z2825,Z7798,Z2825,Z2825⟩,(R (R Z4797 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5476 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1969,(R Z6292 u77 77),Z1969,Z1969⟩,(R u121 Z3045 121),(R (R (R Z4877 u12 12) u76 76) u109 109)⟩,⟨⟨Z1002,Z5616,Z1002,Z1002⟩,⟨Z2248,(R (R Z6764 u77 77) u80 80),Z2248,Z2248⟩,Z3519,(R Z4995 u100 100)⟩,⟨⟨(R u121 Z1279 121),Z5734,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2612 u116 116),(R (R Z6944 u80 80) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3866,Z5153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5174,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5753 u109 109),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2634,(R Z7032 u116 116),Z2634,Z2634⟩,Z3882⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5365 u109 109),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1761 u100 100),Z5956,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2830,(R Z7810 u116 116),Z2830,Z2830⟩,(R (R (R Z4804 u12 12) u76 76) u91 91)⟩,⟨⟨(R u65 Z845 65),(R (R Z5482 u91 91) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1976 u110 110),(R Z6328 u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z3058 121),(R (R Z4883 u12 12) u76 76)⟩,⟨⟨(R (R Z1020 u92 92) u116 116),(R Z5628 u109 109),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2259,(R Z6804 u116 116),Z2259,Z2259⟩,Z3550,Z5009⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5227 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z1407 28),Z5773,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2668,Z7158,Z2668,Z2668⟩,(R (R (R Z4743 u12 12) u76 76) u109 109)⟩,⟨⟨(R Z461 u12 12),(R Z5393 u109 109),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1821,Z6030,Z1821,Z1821⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7849 u111 111) u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R Z4828 u12 12) u76 76)⟩,⟨⟨Z903,(R Z5499 u91 91),Z903,Z903⟩,⟨Z2052,Z6428,Z2052,Z2052⟩,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R Z4901 u12 12) u76 76)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z5658 u100 100),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6861 u116 116),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3644,Z5051⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5286 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u95 (R (R Z1601 u87 87) u91 91) 95),Z5814,(R u95 (R (R Z1601 u87 87) u91 91) 95),(R u95 (R (R Z1601 u87 87) u91 91) 95)⟩,⟨Z2684,(R Z7387 u77 77),Z2684,Z2684⟩,(R (R Z4763 u12 12) u76 76)⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R Z5435 u91 91) u109 109),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1837,Z6148,Z1837,Z1837⟩,(R u121 Z2953 121),(R (R (R Z4844 u12 12) u76 76) u100 100)⟩,⟨⟨Z941,(R Z5563 u109 109),Z941,Z941⟩,⟨(R u121 Z2125 121),(R Z6622 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3373,Z4942⟩,⟨⟨(R Z1128 u94 94),(R (R Z5686 u100 100) u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),(R Z6882 u111 111),(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,Z3763,(R Z5095 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5342,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1712,(R Z5834 u109 109),Z1712,Z1712⟩,⟨(R u126 Z2800 126),Z7626,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R (R Z4786 u12 12) u76 76)⟩,⟨⟨(R (R (R (R Z701 u77 77) u80 80) u94 94) u110 110),(R Z5461 u91 91),(R (R (R (R Z701 u77 77) u80 80) u94 94) u110 110),(R (R (R (R Z701 u77 77) u80 80) u94 94) u110 110)⟩,⟨Z1925,(R (R Z6236 u77 77) u80 80),Z1925,Z1925⟩,Z3018,(R (R Z4865 u12 12) u76 76)⟩,⟨⟨Z980,Z5601,Z980,Z980⟩,⟨(R Z2236 u111 111),(R Z6715 u77 77),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3445,Z4976⟩,⟨⟨(R (R Z1229 u72 72) u87 87),Z5710,(R (R Z1229 u72 72) u87 87),(R (R Z1229 u72 72) u87 87)⟩,⟨Z2560,Z6900,Z2560,Z2560⟩,Z3827,(R Z5135 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5181,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1339 u94 94),(R Z5761 u109 109),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2652,(R (R Z7050 u75 75) u111 111),Z2652,Z2652⟩,Z3886⟩,⟨⟨(R u7 Z339 7),Z5375,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1773,Z5976,Z1773,Z1773⟩,⟨Z2856,(R Z7821 u116 116),Z2856,Z2856⟩,(R (R (R Z4808 u12 12) u76 76) u91 91)⟩,⟨⟨(R u65 Z853 65),(R (R Z5486 u91 91) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1990 7),(R (R Z6344 u80 80) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3092 u58 58) u64 64),(R (R Z4887 u12 12) u76 76)⟩,⟨⟨Z1027,Z5632,Z1027,Z1027⟩,⟨Z2280,Z6814,Z2280,Z2280⟩,Z3568,Z5016⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5248 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5785,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2672,(R (R Z7246 u75 75) u116 116),Z2672,Z2672⟩,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨Z472,Z5397,Z472,Z472⟩,⟨Z1825,(R Z6044 u80 80),Z1825,Z1825⟩,(R (R Z2925 u116 116) u128 128),(R (R Z4832 u12 12) u76 76)⟩,⟨⟨Z907,(R Z5507 u91 91),Z907,Z907⟩,⟨(R (R Z2077 u100 100) u103 103),Z6448,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3320,Z4908⟩,⟨⟨Z1082,(R (R Z5664 u100 100) u109 109),Z1082,Z1082⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6865,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3661,Z5066⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5291 u109 109),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1659,(R Z5819 u109 109),Z1659,Z1659⟩,⟨Z2719,(R Z7562 u116 116),Z2719,Z2719⟩,(R (R Z4768 u12 12) u76 76)⟩,⟨⟨Z609,(R (R Z5444 u91 91) u100 100),Z609,Z609⟩,⟨Z1885,(R (R Z6176 u75 75) u80 80),Z1885,Z1885⟩,(R u121 Z2957 121),(R (R (R Z4848 u12 12) u76 76) u100 100)⟩,⟨⟨(R (R (R Z964 u67 67) u87 87) u91 91),Z5577,(R (R (R Z964 u67 67) u87 87) u91 91),(R (R (R Z964 u67 67) u87 87) u91 91)⟩,⟨Z2177,(R Z6644 u111 111),Z2177,Z2177⟩,Z3385,(R (R Z4954 u91 91) u100 100)⟩,⟨⟨(R u7 Z1141 7),(R Z5695 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2509 57),(R Z6886 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3780,Z5108⟩⟩,⟨⟨⟨Z268,Z5347,Z268,Z268⟩,⟨Z1726,Z5842,Z1726,Z1726⟩,⟨(R u126 Z2809 126),(R Z7665 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4790 u12 12) u76 76)⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R Z5466 u91 91),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨Z1937,(R Z6252 u77 77),Z1937,Z1937⟩,(R u57 Z3022 57),(R (R Z4869 u12 12) u76 76)⟩,⟨⟨Z986,(R Z5609 u109 109),Z986,Z986⟩,⟨(R (R Z2240 u75 75) u111 111),Z6726,(R (R Z2240 u75 75) u111 111),(R (R Z2240 u75 75) u111 111)⟩,Z3471,(R Z4983 u109 109)⟩,⟨⟨Z1235,Z5718,Z1235,Z1235⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6915 u75 75) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3835,Z5141⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5200 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z1349 28),(R Z5765 u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2658,(R (R Z7065 u77 77) u111 111),Z2658,Z2658⟩,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R u7 Z343 7),Z5380,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1791,Z6004,Z1791,Z1791⟩,⟨(R (R Z2876 u87 87) u103 103),(R Z7828 u116 116),(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,(R (R (R Z4812 u12 12) u76 76) u91 91)⟩,⟨⟨Z871,(R Z5490 u91 91),Z871,Z871⟩,⟨(R u7 Z1996 7),Z6360,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z3151 121) 126),(R (R Z4891 u12 12) u76 76)⟩,⟨⟨Z1046,Z5638,Z1046,Z1046⟩,⟨(R (R Z2294 u76 76) u100 100),Z6821,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3586,(R Z5033 u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5269 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5791 u109 109),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2676,(R (R Z7270 u75 75) u116 116),Z2676,Z2676⟩,(R (R Z4755 u12 12) u76 76)⟩,⟨⟨Z484,Z5401,Z484,Z484⟩,⟨Z1829,Z6076,Z1829,Z1829⟩,(R u57 Z2941 57),(R (R Z4836 u12 12) u76 76)⟩,⟨⟨Z912,(R Z5543 u109 109),Z912,Z912⟩,⟨Z2083,Z6472,Z2083,Z2083⟩,Z3327,(R Z4922 u91 91)⟩,⟨⟨Z1108,(R Z5670 u100 100),Z1108,Z1108⟩,⟨Z2402,Z6869,Z2402,Z2402⟩,Z3690,Z5078⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5317 u91 91),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u65 Z1689 65),(R Z5824 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7608,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4773 u12 12) u76 76)⟩,⟨⟨Z652,(R (R Z5449 u91 91) u100 100),Z652,Z652⟩,⟨Z1897,(R Z6192 u75 75),Z1897,Z1897⟩,(R u121 Z2961 121),(R (R Z4856 u12 12) u76 76)⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),Z5583,(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨(R Z2187 u110 110),Z6672,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3415,(R (R Z4958 u91 91) u109 109)⟩,⟨⟨Z1197,(R Z5700 u100 100),Z1197,Z1197⟩,⟨(R u121 Z2538 121),Z6890,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3789,Z5121⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5353 u100 100),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1744,Z5851,Z1744,Z1744⟩,⟨(R u126 Z2816 126),(R Z7687 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4794 u12 12) u76 76)⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R Z5471 u91 91),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨Z1962,(R Z6276 u77 77),Z1962,Z1962⟩,(R u57 Z3032 57),(R (R Z4874 u12 12) u76 76)⟩,⟨⟨(R u28 Z990 28),Z5613,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2244,(R (R Z6748 u75 75) u77 77),Z2244,Z2244⟩,Z3501,(R Z4991 u100 100)⟩,⟨⟨(R u121 Z1268 121),(R Z5730 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2608 u116 116),(R Z6939 u80 80),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3859,(R Z5149 u109 109)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5213 u91 91),Z35,Z35⟩,⟨(R u28 Z1398 28),Z5769,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2662 u116 116),Z7146,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R u1 Z405 1),Z5389,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z6020 u111 111),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2897,(R Z7843 u111 111),Z2897,Z2897⟩,(R (R (R Z4818 u12 12) u76 76) u109 109)⟩,⟨⟨Z894,(R Z5494 u91 91),Z894,Z894⟩,⟨Z2041,(R Z6392 u111 111),Z2041,Z2041⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R Z4895 u12 12) u76 76)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5649,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2310,Z6856,Z2310,Z2310⟩,Z3596,Z5039⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5276,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u95 (R u79 Z1582 79) 95),Z5797,(R u95 (R u79 Z1582 79) 95),(R u95 (R u79 Z1582 79) 95)⟩,⟨Z2680,(R (R Z7288 u75 75) u116 116),Z2680,Z2680⟩,(R (R Z4759 u12 12) u76 76)⟩,⟨⟨(R Z488 u76 76),(R (R Z5431 u91 91) u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1833,(R Z6108 u77 77),Z1833,Z1833⟩,(R u121 Z2949 121),(R (R (R Z4840 u12 12) u76 76) u100 100)⟩,⟨⟨Z926,Z5552,Z926,Z926⟩,⟨(R u121 Z2112 121),Z6508,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3355,Z4936⟩,⟨⟨(R Z1123 u94 94),(R (R Z5680 u100 100) u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2415,Z6877,Z2415,Z2415⟩,Z3719,(R (R Z5090 u91 91) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),(R Z5322 u91 91),(R (R (R Z191 u67 67) u76 76) u100 100),(R (R (R Z191 u67 67) u76 76) u100 100)⟩,⟨(R u65 Z1698 65),(R Z5829 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2766,(R Z7621 u116 116),Z2766,Z2766⟩,(R (R Z4777 u12 12) u76 76)⟩,⟨⟨Z657,(R (R Z5456 u91 91) u109 109),Z657,Z657⟩,⟨(R (R (R Z1921 u69 69) u103 103) u109 109),(R Z6216 u75 75),(R (R (R Z1921 u69 69) u103 103) u109 109),(R (R (R Z1921 u69 69) u103 103) u109 109)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R u28 Z975 28),(R Z5592 u100 100),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2207,(R (R Z6704 u111 111) u116 116),Z2207,Z2207⟩,Z3427,(R Z4962 u91 91)⟩,⟨⟨Z1219,(R Z5705 u100 100),Z1219,Z1219⟩,⟨(R u121 Z2547 121),Z6896,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3805,(R (R Z5130 u100 100) u109 109)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5358 u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1757,Z5862,Z1757,Z1757⟩,⟨Z2826,Z7799,Z2826,Z2826⟩,(R (R Z4798 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5478 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1971 u110 110),(R Z6300 u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z3046 121),(R (R (R Z4879 u12 12) u76 76) u109 109)⟩,⟨⟨Z1008,(R Z5617 u109 109),Z1008,Z1008⟩,⟨Z2250,(R (R Z6777 u77 77) u116 116),Z2250,Z2250⟩,Z3528,Z5002⟩,⟨⟨(R u121 Z1280 121),Z5735,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2613,Z6974,Z2613,Z2613⟩,Z3868,(R Z5165 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5175,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1322,Z5754,Z1322,Z1322⟩,⟨Z2635,(R Z7036 u116 116),Z2635,Z2635⟩,Z3883⟩,⟨⟨(R u7 Z335 7),Z5366,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1762 u100 100),(R Z5964 u75 75),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2836,(R Z7813 u116 116),Z2836,Z2836⟩,(R (R (R (R Z4805 u12 12) u76 76) u91 91) u109 109)⟩,⟨⟨(R u65 Z847 65),(R (R Z5483 u91 91) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1981 7),(R Z6332 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z3069 u91 91),(R (R Z4884 u12 12) u76 76)⟩,⟨⟨(R (R Z1021 u92 92) u116 116),(R Z5629 u109 109),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2269,Z6806,Z2269,Z2269⟩,Z3563,Z5010⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5234,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z1409 28),Z5778,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2669,(R Z7165 u116 116),Z2669,Z2669⟩,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R Z462 u12 12),(R Z5394 u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1822,Z6032,Z1822,Z1822⟩,⟨Z2908,(R Z7851 u116 116),Z2908,Z2908⟩,(R (R Z4829 u12 12) u76 76)⟩,⟨⟨Z904,(R Z5500 u91 91),Z904,Z904⟩,⟨Z2053,Z6432,Z2053,Z2053⟩,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R Z4902 u12 12) u76 76)⟩,⟨⟨Z1076,(R Z5660 u100 100),Z1076,Z1076⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6862,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3645,Z5052⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5287 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1606,Z5815,Z1606,Z1606⟩,⟨Z2685,(R (R Z7393 u77 77) u116 116),Z2685,Z2685⟩,(R (R Z4764 u12 12) u76 76)⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R Z5436 u91 91),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1838,(R Z6160 u111 111),Z1838,Z1838⟩,(R u121 Z2954 121),(R (R (R Z4845 u12 12) u76 76) u100 100)⟩,⟨⟨Z942,(R Z5565 u109 109),Z942,Z942⟩,⟨Z2136,Z6628,Z2136,Z2136⟩,Z3375,(R Z4944 u109 109)⟩,⟨⟨(R u7 Z1132 7),(R Z5691 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R (R Z2503 u80 80) u110 110) u111 111) u128 128),(R Z6883 u116 116),(R (R (R (R Z2503 u80 80) u110 110) u111 111) u128 128),(R (R (R (R Z2503 u80 80) u110 110) u111 111) u128 128)⟩,Z3775,(R Z5096 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5344 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1715,(R Z5835 u109 109),Z1715,Z1715⟩,⟨(R u126 Z2803 126),(R Z7628 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R (R (R Z4787 u12 12) u76 76) u100 100)⟩,⟨⟨(R (R (R (R Z702 u77 77) u80 80) u94 94) u110 110),(R Z5463 u91 91),(R (R (R (R Z702 u77 77) u80 80) u94 94) u110 110),(R (R (R (R Z702 u77 77) u80 80) u94 94) u110 110)⟩,⟨Z1928,(R Z6240 u77 77),Z1928,Z1928⟩,(R u57 Z3019 57),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨Z982,Z5605,Z982,Z982⟩,⟨(R (R Z2237 u75 75) u111 111),Z6718,(R (R Z2237 u75 75) u111 111),(R (R Z2237 u75 75) u111 111)⟩,Z3446,Z4978⟩,⟨⟨(R (R Z1231 u72 72) u87 87),Z5711,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2576,(R Z6909 u75 75),Z2576,Z2576⟩,Z3829,(R Z5136 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5185,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5762 u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2655,(R Z7055 u77 77),Z2655,Z2655⟩,(R Z4221 u109 109)⟩,⟨⟨(R u7 Z340 7),Z5377,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1787,Z5980,Z1787,Z1787⟩,⟨(R Z2873 u87 87),Z7823,(R Z2873 u87 87),(R Z2873 u87 87)⟩,(R (R (R Z4809 u12 12) u76 76) u91 91)⟩,⟨⟨(R u65 Z854 65),(R (R Z5487 u91 91) u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1992 7),(R Z6348 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R Z4888 u12 12) u76 76)⟩,⟨⟨Z1032,Z5633,Z1032,Z1032⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6815 u111 111),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3581,(R Z5029 u109 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5250 u100 100) u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1464,Z5786,Z1464,Z1464⟩,⟨Z2673,(R Z7266 u75 75),Z2673,Z2673⟩,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z473,Z5398,Z473,Z473⟩,⟨Z1826,Z6048,Z1826,Z1826⟩,(R (R Z2926 u116 116) u128 128),(R (R Z4833 u12 12) u76 76)⟩,⟨⟨Z908,(R Z5508 u91 91),Z908,Z908⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6452,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,Z3322,(R Z4913 u109 109)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5665 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z6866 u111 111),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3663,Z5068⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5295,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u1 Z1663 1),(R Z5820 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,(R Z7575 u111 111),Z2735,Z2735⟩,(R (R (R Z4769 u12 12) u76 76) u91 91)⟩,⟨⟨Z618,(R (R (R Z5446 u91 91) u100 100) u109 109),Z618,Z618⟩,⟨Z1893,(R Z6180 u75 75),Z1893,Z1893⟩,(R u121 Z2958 121),(R (R Z4849 u12 12) u76 76)⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z5578,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R Z2183 u110 110),(R Z6648 u116 116),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3386,(R Z4955 u91 91)⟩,⟨⟨(R u7 Z1145 7),(R Z5696 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2512 57),Z6887,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3782,(R Z5115 u100 100)⟩⟩,⟨⟨⟨Z269,Z5349,Z269,Z269⟩,⟨Z1728,Z5847,Z1728,Z1728⟩,⟨(R u126 Z2812 126),(R Z7671 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R (R Z4791 u12 12) u76 76) u109 109)⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R Z5467 u91 91),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1951,(R Z6264 u77 77),Z1951,Z1951⟩,(R u57 Z3029 57),(R (R Z4870 u12 12) u76 76)⟩,⟨⟨(R u28 Z987 28),Z5610,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z2241 u75 75) u111 111),Z6742,(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,Z3473,Z4984⟩,⟨⟨(R u57 Z1239 57),(R Z5725 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6919 u77 77),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3837,Z5142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5201,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z1351 28),(R Z5766 u109 109),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2659,(R Z7069 u80 80),Z2659,Z2659⟩,(R (R Z4735 u12 12) u76 76)⟩,⟨⟨(R u1 Z389 1),Z5381,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1805,Z6008,Z1805,Z1805⟩,⟨(R (R Z2877 u87 87) u103 103),(R (R Z7830 u111 111) u116 116),(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,(R (R Z4813 u12 12) u76 76)⟩,⟨⟨Z877,(R Z5491 u91 91),Z877,Z877⟩,⟨(R u7 Z1997 7),Z6372,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4892 u12 12) u76 76)⟩,⟨⟨Z1047,Z5639,Z1047,Z1047⟩,⟨(R u46 Z2297 46),Z6822,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3589,(R Z5034 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5270,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5792 u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2677,(R Z7278 u75 75),Z2677,Z2677⟩,(R (R (R Z4756 u12 12) u76 76) u100 100)⟩,⟨⟨Z485,Z5402,Z485,Z485⟩,⟨Z1830,Z6080,Z1830,Z1830⟩,(R u57 Z2946 57),(R (R Z4837 u12 12) u76 76)⟩,⟨⟨Z913,Z5544,Z913,Z913⟩,⟨(R u57 Z2086 57),(R Z6484 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3335,Z4928⟩,⟨⟨Z1114,(R (R Z5672 u100 100) u109 109),Z1114,Z1114⟩,⟨Z2404,(R Z6872 u116 116),Z2404,Z2404⟩,Z3691,(R Z5080 u109 109)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),(R (R Z5319 u91 91) u109 109),(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨(R u65 Z1692 65),(R Z5826 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7609 u111 111),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨Z653,(R (R Z5451 u91 91) u100 100),Z653,Z653⟩,⟨Z1903,(R Z6204 u75 75),Z1903,Z1903⟩,(R u121 Z2962 121),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨Z970,(R Z5588 u100 100),Z970,Z970⟩,⟨(R Z2188 u110 110),(R Z6680 u111 111),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3422,(R Z4959 u91 91)⟩,⟨⟨Z1203,(R Z5701 u100 100),Z1203,Z1203⟩,⟨(R u121 Z2541 121),Z6893,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3800,Z5124⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5355 u100 100) u109 109),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1746,Z5854,Z1746,Z1746⟩,⟨(R u126 Z2818 126),(R Z7725 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4795 u12 12) u76 76)⟩,⟨⟨(R Z784 u12 12),(R Z5472 u91 91),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1963,(R (R Z6284 u77 77) u111 111),Z1963,Z1963⟩,(R u57 Z3033 57),(R (R Z4875 u12 12) u76 76)⟩,⟨⟨Z997,Z5614,Z997,Z997⟩,⟨Z2245,(R (R Z6749 u75 75) u80 80),Z2245,Z2245⟩,Z3503,(R Z4992 u100 100)⟩,⟨⟨(R u121 Z1270 121),(R Z5731 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2610 u116 116),(R Z6940 u80 80),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3861,Z5150⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5214 u91 91) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z1399 28),Z5770,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R Z2663 u116 116),Z7147,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R (R Z4739 u12 12) u76 76) u100 100)⟩,⟨⟨(R u65 Z421 65),(R Z5390 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R Z6022 u116 116),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7844 u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4819 u12 12) u76 76)⟩,⟨⟨Z895,(R Z5495 u91 91),Z895,Z895⟩,⟨Z2042,Z6400,Z2042,Z2042⟩,Z3211,(R (R Z4898 u12 12) u76 76)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5650,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6857,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3613,Z5040⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5277 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u95 Z1583 95),Z5799,(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨Z2681,(R (R Z7294 u77 77) u80 80),Z2681,Z2681⟩,(R (R (R Z4760 u12 12) u76 76) u109 109)⟩,⟨⟨(R Z490 u76 76),(R Z5432 u91 91),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1834,(R Z6112 u80 80),Z1834,Z1834⟩,(R u121 Z2950 121),(R (R (R (R Z4841 u12 12) u76 76) u100 100) u109 109)⟩,⟨⟨Z935,(R Z5559 u109 109),Z935,Z935⟩,⟨(R u121 Z2117 121),Z6512,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3357,(R Z4937 u91 91)⟩,⟨⟨(R Z1124 u94 94),(R (R Z5683 u100 100) u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2418,(R Z6878 u111 111),Z2418,Z2418⟩,Z3722,(R Z5091 u91 91)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R Z5326 u91 91),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R u65 Z1700 65),(R Z5831 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2767,Z7623,Z2767,Z2767⟩,(R (R Z4778 u12 12) u76 76)⟩,⟨⟨Z663,(R Z5457 u91 91),Z663,Z663⟩,⟨(R (R Z1922 u69 69) u109 109),(R (R Z6224 u75 75) u111 111),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨Z976,(R Z5596 u100 100),Z976,Z976⟩,⟨Z2210,(R Z6708 u111 111),Z2210,Z2210⟩,Z3428,(R Z4963 u91 91)⟩,⟨⟨Z1221,(R Z5706 u100 100),Z1221,Z1221⟩,⟨(R u121 Z2548 121),Z6897,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3806,(R Z5131 u100 100)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5360 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1758,Z5866,Z1758,Z1758⟩,⟨Z2827,(R Z7801 u116 116),Z2827,Z2827⟩,(R (R (R Z4800 u12 12) u76 76) u91 91)⟩,⟨⟨(R u1 Z823 1),(R Z5479 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1972 u110 110),(R Z6304 u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z3047 121),(R (R (R Z4880 u12 12) u76 76) u109 109)⟩,⟨⟨(R Z1017 u92 92),Z5618,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2253,(R Z6780 u80 80),Z2253,Z2253⟩,Z3530,(R Z5004 u109 109)⟩,⟨⟨(R Z1282 u91 91),Z5736,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2620,Z6977,Z2620,Z2620⟩,Z3875,(R Z5168 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19358 ok19358)
