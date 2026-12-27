import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s38527 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1035926877187244043) (lf 155653) (lf 155653)) (node (lf 125905424130211) (lf 8633895973994342301736) (lf 125905424130211) (lf 125905424130211)) (node (lf 98530627489893313900199942) (lf 981896877006602316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 7453250307880231714852) (lf 1925227) (lf 1925227))) (node (node (lf 81605370723245044590002182) (lf 8633778871607937433624) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827831894059) (lf 7896161321232462676012) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 7453115184498247565320) (lf 6375989319) (lf 6375989319)) (node (lf 25233924214) (lf 8781650071668893925418) (lf 25233924214) (lf 25233924214))) (node (node (lf 810733705035423890) (lf 954846691940007960) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11879702697) (lf 8634040095779488186420) (lf 11879702697) (lf 11879702697)) (node (lf 14564384979) (lf 7010483400919983849484) (lf 14564384979) (lf 14564384979)) (node (lf 3424565) (lf 999917878088810570) (lf 3424565) (lf 3424565))) (node (node (lf 86322065875085) (lf 837755300651417628) (lf 86322065875085) (lf 86322065875085)) (node (lf 11584834533905444192282) (lf 8043699252721969889338) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6913040483) (lf 1071975468502990868) (lf 6913040483) (lf 6913040483)) (lf 3482023))) (node (node (node (lf 2483134469) (lf 125353654517832) (lf 2483134469) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 8412634124301227360296) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 8412697198885266473044) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960551) (lf 999917875538673700) (lf 7449960551) (lf 7449960551))) (node (node (lf 5435957261) (lf 7822194189957278826520) (lf 5435957261) (lf 5435957261)) (node (lf 8633913991695816810634) (lf 1053936877919010860) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 53331750412365) (lf 972865489569316872) (lf 53331750412365) (lf 53331750412365)) (node (lf 3260681) (lf 999917876343980080) (lf 3260681) (lf 3260681))) (node (node (lf 117659959279768) (lf 1026904285978066968) (lf 117659959279768) (lf 117659959279768)) (node (lf 12282388627) (lf 1053941276905127988) (lf 12282388627) (lf 12282388627)) (node (lf 14564360344) (lf 1044939576550342668) (lf 14564360344) (lf 14564360344)) (lf 3244351)) (node (node (lf 12819112095) (lf 8043735265026314502172) (lf 12819112095) (lf 12819112095)) (node (lf 12819325087) (lf 954875276826345544) (lf 12819325087) (lf 12819325087)) (node (lf 55531981545509) (lf 972881983451938842) (lf 55531981545509) (lf 55531981545509)) (lf 3359103))) (node (node (node (lf 92369178460297) (lf 1035944469373550603) (lf 92369178460297) (lf 92369178460297)) (node (lf 1035927981128999074) (lf 8634058103580927934504) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 129207314800843) (lf 981902374564741206) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449747505) (lf 7453376409769309945894) (lf 7449747505) (lf 7449747505))) (node (node (lf 14027202705) (lf 819738699897421848) (lf 14027202705) (lf 14027202705)) (node (lf 792728653582860428) (lf 837768491569725492) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5839167571) (lf 7231979435594699227144) (lf 5839167571) (lf 5839167571)) (node (lf 3195163) (lf 972891881472655422) (lf 3195163) (lf 3195163))) (node (node (lf 119307817394313) (lf 6641602571436743295004) (lf 119307817394313) (lf 119307817394313)) (node (lf 4228309031) (lf 8043699250522946633782) (lf 4228309031) (lf 4228309031)) (node (lf 794715) (lf 972862191839690772) (lf 794715) (lf 794715)) (lf 3490133)) (node (node (lf 88521357631641) (lf 1053928081825988636) (lf 88521357631641) (lf 88521357631641)) (node (lf 13624713411) (lf 117654187327560) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012121219142) (lf 972867690203217952) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 1026904287253135384))) (node (node (node (lf 81000834017446539126980612) (lf 1053967666459263076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128104447402149) (lf 810742498980167724) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912724082885) (lf 8634112174264247173210) (lf 114912724082885) (lf 114912724082885)) (node (lf 135255098540210) (lf 7453277332776530870314) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 46732801155093) (lf 83569326751768) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243183) (lf 8043699249423435006004) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 8781559980984648679432) (lf 1744981) (lf 1744981)) (node (lf 3309863) (lf 7674755370644922777670) (lf 3309863) (lf 3309863))) (node (node (lf 120409073885339) (lf 8633886960198017777692) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120623129) (lf 981884782378696758) (lf 8120623129) (lf 8120623129)) (node (lf 6376087639) (lf 7453340371076686266388) (lf 6376087639) (lf 6376087639)) (lf 3539301)) (node (node (lf 11476983971) (lf 7822230227550390878248) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 128650914381896) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941351) (lf 7674755349754201849888) (lf 135805726941351) (lf 135805726941351)) (lf 774711504212951080)))) (node (node (node (node (lf 1204363) (lf 954863185889493046) (lf 1204363) (lf 1204363)) (node (lf 99517413531813) (lf 837761897721184296) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393151171) (lf 112158239883340) (lf 118211393151171) (lf 118211393151171)) (node (lf 1630363545429098538) (lf 972874287541518372) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695889) (lf 6862945483724127797272) (lf 1695889) (lf 1695889)) (node (lf 90068884532267569981440010) (lf 8634031084182186917932) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448519) (lf 5903624711100845686792) (lf 14027448519) (lf 14027448519)) (node (lf 210014640652350) (lf 1044939578966261808) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 954862087519273109) (lf 8486466127796380549144) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11879653521) (lf 8486484157588052852788) (lf 11879653521) (lf 11879653521)) (node (lf 135804250415303) (lf 972867688861040652) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178809) (lf 999917878491463760) (lf 3178809) (lf 3178809))) (node (node (lf 87971467575436) (lf 85768350007324) (lf 87971467575436) (lf 87971467575436)) (node (lf 104466155454634) (lf 954865382027067450) (lf 104466155454634) (lf 104466155454634)) (node (lf 6913024035) (lf 7453205266386399789082) (lf 6913024035) (lf 6913024035)) (lf 3473779))) (node (node (node (lf 319495) (lf 9329115208) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 7896161319033439420456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1026937269984690260) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 1071984265669754916) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288604689) (lf 774702706844860440) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131685) (lf 1035922480349102124) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223439) (lf 1044925282630533128) (lf 6510223439) (lf 6510223439)) (node (lf 3244301) (lf 1071984266475061296) (lf 3244301) (lf 3244301))) (node (node (lf 2214797333) (lf 6346436651858344083484) (lf 2214797333) (lf 2214797333)) (node (lf 1482805) (lf 837769594302578742) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 7453376395475658784780) (lf 6376087579) (lf 6376087579)) (lf 3457347)) (node (node (lf 14966579355) (lf 8634031075386093895708) (lf 14966579355) (lf 14966579355)) (node (lf 12819243169) (lf 1026932871938015304) (lf 12819243169) (lf 12819243169)) (node (lf 1603336999258325028) (lf 7674755346455666966554) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473791))) (node (node (node (lf 106507) (lf 119856096346202) (lf 106507) (lf 106507)) (node (lf 26940786663461) (lf 1053934678895755304) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058124478226456714) (lf 8486529212276024311894) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 202317522141232) (lf 7674755353052736733222) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1220755) (lf 8412535036313332006936) (lf 1220755) (lf 1220755)) (node (lf 96768634421388) (lf 8633913994989921583156) (lf 96768634421388) (lf 96768634421388)) (node (lf 5839151171) (lf 972881982243979272) (lf 5839151171) (lf 5839151171)) (node (lf 3178785) (lf 8781650082664010203198) (lf 3178785) (lf 3178785))) (node (node (lf 50031738724379) (lf 8043555121041219354652) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292339) (lf 8043735279319965663286) (lf 12819292339) (lf 12819292339)) (node (lf 794709) (lf 7453223277486374420500) (lf 794709) (lf 794709)) (lf 3473755)) (node (node (lf 10805813401) (lf 1026906485001322524) (lf 10805813401) (lf 10805813401)) (node (lf 14161600707) (lf 1035947767908483144) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777123) (lf 7453250305681208459296) (lf 131407277777123) (lf 131407277777123)) (lf 819740903416971292))) (node (node (node (lf 112711552868493) (lf 126453166309478) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318121808009) (lf 8633895976193365557292) (lf 97318121808009) (lf 97318121808009)) (node (lf 114362968260804) (lf 1053967664244621408) (lf 114362968260804) (lf 114362968260804)) (node (lf 8121147479) (lf 7453367404769078444074) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980732527781374738436) (lf 83570937364504) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452267) (lf 8633995059783214399540) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530389) (lf 999917873659625480) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260715) (lf 972891882009526342) (lf 3260715) (lf 3260715))) (node (node (lf 8043492070650799079562) (lf 7822239228152575868956) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120508441) (lf 100063611977782) (lf 8120508441) (lf 8120508441)) (node (lf 122610245099679) (lf 972885281584218132) (lf 122610245099679) (lf 122610245099679)) (lf 3457383)) (node (node (lf 15235113123) (lf 8412526037910170271784) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 8412670172889455689804) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394278) (lf 8781559994178788212768) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 1026913080728420363)))) (node (node (node (node (lf 1597587) (lf 102263910105146) (lf 1597587) (lf 1597587)) (node (lf 810742502202319010) (lf 981877083783888936) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 117661570228418) (lf 1035940072535146572) (lf 117661570228418) (lf 117661570228418)) (node (lf 131407411765419) (lf 7453367401470543560740) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433759) (lf 756688306724732952) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 8634040091381441675308) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972619) (lf 7010456377123196321800) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 1044943977012838448) (lf 3195139) (lf 3195139))) (node (node (lf 14429708441) (lf 8634058094784834912280) (lf 14429708441) (lf 14429708441)) (node (lf 3959857203) (lf 1035926877187604532) (lf 3959857203) (lf 3959857203)) (node (lf 14967038151) (lf 7453250294686092181516) (lf 14967038151) (lf 14967038151)) (node (lf 3309881) (lf 8781650092559614853200) (lf 3309881) (lf 3309881))) (node (node (lf 2214846491) (lf 7822338307344378200092) (lf 2214846491) (lf 2214846491)) (node (lf 1564735) (lf 963872582892437562) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 972868789312208922) (lf 15369789603) (lf 15369789603)) (lf 3408249))) (node (node (node (lf 40133852274697) (lf 112159514951756) (lf 40133852274697) (lf 40133852274697)) (node (lf 100617059377319) (lf 8486457129393218813992) (lf 100617059377319) (lf 100617059377319)) (node (lf 113813212455107) (lf 8634103163766457532500) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411994831) (lf 972874287675736102) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10805715085) (lf 7822230218754297856024) (lf 10805715085) (lf 10805715085)) (node (lf 1351106279510458404) (lf 7822239241346715402292) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436416017) (lf 7674593206973476683784) (lf 5436416017) (lf 5436416017)) (node (lf 3211535) (lf 7453376422963449479230) (lf 3211535) (lf 3211535))) (node (node (lf 10268876937) (lf 7527028272577902870556) (lf 10268876937) (lf 10268876937)) (node (lf 99517816152213) (lf 981884780365283382) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765570287405265141786) (lf 8191291194421656813580) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293511)) (node (node (lf 1318945) (lf 8412679153700431380508) (lf 1318945) (lf 1318945)) (node (lf 12752126112) (lf 963886874261880904) (lf 12752126112) (lf 12752126112)) (node (lf 128108474179749) (lf 8781559990880253329434) (lf 128108474179749) (lf 128108474179749)) (lf 756688309610414104))) (node (node (node (lf 1155211) (lf 1053962168901124186) (lf 1155211) (lf 1155211)) (node (lf 26940786663433) (lf 1035920281325846568) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921925) (lf 1053959968602800214) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 8781559997477323096102) (lf 811059) (lf 811059))) (node (node (lf 1269907) (lf 837753098406936600) (lf 1269907) (lf 1269907)) (node (lf 7449485359) (lf 963869282075738164) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 7453376393276635529224) (lf 14295916739) (lf 14295916739)) (node (lf 3293473) (lf 972888583340376132) (lf 3293473) (lf 3293473))) (node (node (lf 85232590831888008332066826) (lf 6715425576528734748700) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16577454263) (lf 8634031089679745056822) (lf 16577454263) (lf 16577454263)) (node (lf 696349) (lf 972868788909555732) (lf 696349) (lf 696349)) (lf 3318163)) (node (node (lf 1335331) (lf 7822194198753371848744) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 126450683084872) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777063) (lf 972881983854592032) (lf 131407277777063) (lf 131407277777063)) (lf 954848892238331932))) (node (node (node (lf 918828891648401546) (lf 6715317487938654404632) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 792726454291169416) (lf 954857684640268332) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114362968211596) (lf 128650914381920) (lf 114362968211596) (lf 114362968211596)) (node (lf 974903) (lf 7674755355251759988778) (lf 974903) (lf 974903))) (node (node (lf 117108257235091) (lf 8412634115505134338072) (lf 117108257235091) (lf 117108257235091)) (node (lf 8781505959783715651750) (lf 954862083492184116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 118761551708308) (lf 1071984263790706696) (lf 118761551708308) (lf 118761551708308)) (node (lf 3457325) (lf 999917877820375110) (lf 3457325) (lf 3457325))) (node (node (lf 1286173) (lf 8412535038512355262492) (lf 1286173) (lf 1286173)) (node (lf 1405189057927249944) (lf 1053942376416755766) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 122610177917086) (lf 7674755343157132083220) (lf 122610177917086) (lf 122610177917086)) (lf 3457387)) (node (node (lf 55528357437477) (lf 819747495990444072) (lf 55528357437477) (lf 55528357437477)) (node (lf 125358554259650) (lf 8043744298613848326220) (lf 125358554259650) (lf 125358554259650)) (node (lf 9076870067985174806694) (lf 127557845647392) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 954857684640038919)))) (node (node (node (node (lf 1409359877) (lf 102263910498362) (lf 1409359877) (lf 1409359877)) (node (lf 1026919682631073957) (lf 92367030386728) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1035945575865442498) (lf 8412679184486756958292) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 130857655943338) (lf 1044943976207532068) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1187857) (lf 756688308335345688) (lf 1187857) (lf 1187857)) (node (lf 129205167055019) (lf 8634058105779951190060) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040845519) (lf 7231844327605877866504) (lf 16040845519) (lf 16040845519)) (node (lf 3514795) (lf 1044946176036126768) (lf 3514795) (lf 3514795))) (node (node (lf 14429905055) (lf 1053925882802733080) (lf 14429905055) (lf 14429905055)) (node (lf 12148170915) (lf 8634103146174271488052) (lf 12148170915) (lf 12148170915)) (node (lf 14564376788) (lf 972874285930905612) (lf 14564376788) (lf 14564376788)) (node (lf 3473723) (lf 130857454731374) (lf 3473723) (lf 3473723))) (node (node (lf 6375596059) (lf 8486421093999130017820) (lf 6375596059) (lf 6375596059)) (node (lf 4228341791) (lf 1035930175722487866) (lf 4228341791) (lf 4228341791)) (node (lf 15772442819) (lf 7453277323980437848090) (lf 15772442819) (lf 15772442819)) (lf 3506553))) (node (node (node (lf 79791760605864921497911300) (lf 981901273039798283) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875298467) (lf 8412679160297501147176) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206375243971) (lf 1053958869091172436) (lf 129206375243971) (lf 129206375243971)) (node (lf 1076488969238724782) (lf 7305793449980110340134) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11879456905) (lf 8486313005409049673752) (lf 11879456905) (lf 11879456905)) (node (lf 97318390292645) (lf 8412535051706494795828) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912791199888) (lf 1044928581165465608) (lf 114912791199888) (lf 114912791199888)) (node (lf 3178773) (lf 972888582937722942) (lf 3178773) (lf 3178773))) (node (node (lf 14563877001) (lf 8412471988117571960860) (lf 14563877001) (lf 14563877001)) (node (lf 12148048020) (lf 1053942375476953142) (lf 12148048020) (lf 12148048020)) (node (lf 122060489244874) (lf 1044957168736649228) (lf 122060489244874) (lf 122060489244874)) (lf 3195211)) (node (node (lf 10625756950164884652056) (lf 8634058096983858167836) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 5570617411) (lf 1035944469373550664) (lf 5570617411) (lf 5570617411)) (node (lf 125909249589412) (lf 1044957169676173338) (lf 125909249589412) (lf 125909249589412)) (lf 83572212432920))) (node (node (node (lf 1155085) (lf 128652189450336) (lf 1155085) (lf 1155085)) (node (lf 2751766537) (lf 8043591158634331406380) (lf 2751766537) (lf 2751766537)) (node (lf 5167996941) (lf 119854821277786) (lf 5167996941) (lf 5167996941)) (node (lf 2023603) (lf 999917875672891430) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 918817891968155672) (lf 14161240211) (lf 14161240211)) (node (lf 7449468967) (lf 1035926877187407924) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 7674755336560062316552) (lf 14430134419) (lf 14430134419)) (node (lf 3162407) (lf 1044949475913236548) (lf 3162407) (lf 3162407))) (node (node (lf 102815008792731) (lf 8043591149838238384156) (lf 102815008792731) (lf 102815008792731)) (node (lf 3691421721) (lf 963870383869182006) (lf 3691421721) (lf 3691421721)) (node (lf 53332690034767) (lf 972870987932844052) (lf 53332690034767) (lf 53332690034767)) (lf 3375461)) (node (node (lf 11208532131) (lf 6715425583125804515368) (lf 11208532131) (lf 11208532131)) (node (lf 46734412161093) (lf 1053967664244621384) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407143526599) (lf 7453376406470775062560) (lf 131407143526599) (lf 131407143526599)) (lf 85771235885084))) (node (node (node (lf 253969) (lf 8043483061248158040088) (lf 253969) (lf 253969)) (node (lf 1044931881915941000) (lf 94566053642284) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6376005711) (lf 1053968764695822438) (lf 6376005711) (lf 6376005711)) (node (lf 16577781975) (lf 8781559999676346351658) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339658901) (lf 954846690329395224) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288702993) (lf 954862085102796852) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 6272586616372495335436) (lf 1761367) (lf 1761367)) (node (lf 3244337) (lf 8781650087062056714310) (lf 3244337) (lf 3244337))) (node (node (lf 1946378261) (lf 7527109337371195686940) (lf 1946378261) (lf 1946378261)) (node (lf 1414164371814629418) (lf 102261024423994) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332689952801) (lf 972891878654083092) (lf 53332689952801) (lf 53332689952801)) (lf 3375473)) (node (node (lf 88255274414894044227608610) (lf 8043600163634562908200) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 56629748359235) (lf 981896875395989580) (lf 56629748359235) (lf 56629748359235)) (node (lf 128108541542568) (lf 7453232293481722200100) (lf 128108541542568) (lf 128108541542568)) (lf 954862086377865268))))) (node (node (node (node (node (lf 286725) (lf 1053941278180196404) (lf 286725) (lf 286725)) (node (lf 99517413499043) (lf 819747499211669544) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 1026932871938179148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076604459) (lf 972870989006585892) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187979) (lf 702645112806801432) (lf 1187979) (lf 1187979)) (node (lf 90067113590792198824411146) (lf 8043735273822407524396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 972854494452875272) (lf 7449731143) (lf 7449731143)) (node (lf 7986864223) (lf 1071984266072408106) (lf 7986864223) (lf 7986864223))) (node (node (lf 954848893111279762) (lf 8043744270026546003992) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11879686313) (lf 963869284357554228) (lf 11879686313) (lf 11879686313)) (node (lf 122610110881991) (lf 7453205258689818394636) (lf 122610110881991) (lf 122610110881991)) (node (lf 3473717) (lf 127557845991498) (lf 3473717) (lf 3473717))) (node (node (lf 88521223348365) (lf 918820090991411228) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911276715) (lf 918836585008037946) (lf 105015911276715) (lf 105015911276715)) (node (lf 7181475939) (lf 1044957169273520148) (lf 7181475939) (lf 7181475939)) (lf 3359091))) (node (node (node (lf 4630618117) (lf 126450682888203) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 8486421100596199784488) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477224663142154308) (lf 8486484175180238897236) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 909419) (lf 127557845680164) (lf 909419) (lf 909419))) (node (node (lf 2214731785) (lf 8043555118842196099096) (lf 2214731785) (lf 2214731785)) (node (lf 8633913990596238000266) (lf 94566053838892) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465229) (lf 1044923083607244808) (lf 5436465229) (lf 5436465229)) (node (lf 3293449) (lf 127557845778480) (lf 3293449) (lf 3293449))) (node (node (lf 117659959279762) (lf 8634112137980363456536) (lf 117659959279762) (lf 117659959279762)) (node (lf 12550824099) (lf 837769591081353270) (lf 12550824099) (lf 12550824099)) (node (lf 1794139) (lf 7453367388276404027404) (lf 1794139) (lf 1794139)) (lf 3277119)) (node (node (lf 14966595743) (lf 954848889352650780) (lf 14966595743) (lf 14966595743)) (node (lf 12819292335) (lf 963882476215304264) (lf 12819292335) (lf 12819292335)) (node (lf 195719848542276) (lf 8781505947684724785178) (lf 195719848542276) (lf 195719848542276)) (lf 3383707))) (node (node (node (lf 10201727113) (lf 116557561659476) (lf 10201727113) (lf 10201727113)) (node (lf 1035927981531660455) (lf 981877085797302312) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 129207314768067) (lf 1026938369496318038) (lf 129207314768067) (lf 129207314768067)) (node (lf 24696963152) (lf 7674737338654227218470) (lf 24696963152) (lf 24696963152))) (node (node (lf 7674638256168252833928) (lf 7527091320773662916632) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 96768634470564) (lf 7527109350565335220276) (lf 96768634470564) (lf 96768634470564)) (node (lf 6107603027) (lf 7305766411889671651336) (lf 6107603027) (lf 6107603027)) (node (lf 3244315) (lf 8191291221909447508030) (lf 3244315) (lf 3244315))) (node (node (lf 972865490711117960) (lf 6715389547731715719196) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 7986405415) (lf 918834385984782390) (lf 7986405415) (lf 7986405415)) (node (lf 745557) (lf 7010483405318030360596) (lf 745557) (lf 745557)) (lf 3359063)) (node (node (lf 10805829789) (lf 85769960816668) (lf 10805829789) (lf 10805829789)) (node (lf 14161584323) (lf 1026938369496236104) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219110) (lf 1044925284241145888) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 1035911484024225803))) (node (node (node (lf 81000834017453136398098442) (lf 125353654681700) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318121824393) (lf 7822239236948668891180) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724082829) (lf 1035947769116541018) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023543) (lf 972874287944171562) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509573) (lf 1026904284635660312) (lf 46731190509573) (lf 46731190509573)) (node (lf 16040468655) (lf 918833286473154612) (lf 16040468655) (lf 16040468655)) (node (lf 5704818709) (lf 972891877848776712) (lf 5704818709) (lf 5704818709)) (node (lf 3162411) (lf 972888583474593862) (lf 3162411) (lf 3162411))) (node (node (lf 120409073901723) (lf 810733702887145500) (lf 120409073901723) (lf 120409073901723)) (node (lf 3557105689) (lf 1026920777310273590) (lf 3557105689) (lf 3557105689)) (node (lf 6376087631) (lf 972881983049285652) (lf 6376087631) (lf 6376087631)) (lf 3359079)) (node (node (lf 12013854883) (lf 7896017203845363302440) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 7896161338824648720460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 972888580924456992) (lf 131407143297191) (lf 131407143297191)) (lf 810740301231980584)))) (node (node (node (node (lf 1335435) (lf 981884783653765174) (lf 1335435) (lf 1335435)) (node (lf 125905692598437) (lf 918826688061177896) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007486173379) (lf 8486529206778466173004) (lf 127007486173379) (lf 127007486173379)) (node (lf 1630363545428901930) (lf 1044931881579446308) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1302667) (lf 756688305114120216) (lf 1302667) (lf 1302667)) (node (lf 102816082665643) (lf 954857687056285740) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966989007) (lf 7453151213295266594824) (lf 14966989007) (lf 14966989007)) (node (lf 210014640521278) (lf 7453367408067613327408) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12282175635) (lf 981868288093667352) (lf 12282175635) (lf 12282175635)) (node (lf 797232803100295312) (lf 8634058110177997701172) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14564384967) (lf 1044925282898968588) (lf 14564384967) (lf 14564384967)) (node (lf 3211577) (lf 127557846040656) (lf 3211577) (lf 3211577))) (node (node (lf 86321998758028) (lf 1035913683047874588) (lf 86321998758028) (lf 86321998758028)) (node (lf 104466155454618) (lf 8412670162993851039802) (lf 104466155454618) (lf 104466155454618)) (node (lf 15504023779) (lf 972865490777276442) (lf 15504023779) (lf 15504023779)) (lf 3539315))) (node (node (node (lf 581639) (lf 981896878281670732) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 8043735271623384268840) (lf 96218610196643) (lf 96218610196643)) (node (lf 58829979623499) (lf 1035944469373648980) (lf 58829979623499) (lf 58829979623499)) (node (lf 909391) (lf 7453250308979743342630) (lf 909391) (lf 909391))) (node (node (lf 5436088337) (lf 6715425574329711493144) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131661) (lf 6863008549512073887796) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436448841) (lf 7231871349203642138632) (lf 5436448841) (lf 5436448841)) (node (lf 3260685) (lf 7305793463174249873470) (lf 3260685) (lf 3260685))) (node (node (lf 1677893641) (lf 6641584557038233780252) (lf 1677893641) (lf 1677893641)) (node (lf 3557187621) (lf 918834384642572342) (lf 3557187621) (lf 3557187621)) (node (lf 6107586635) (lf 972888579582279692) (lf 6107586635) (lf 6107586635)) (lf 3178821)) (node (node (lf 1564831) (lf 954848890963263516) (lf 1564831) (lf 1564831)) (node (lf 1564849) (lf 1035940071326974024) (lf 1564849) (lf 1564849)) (node (lf 195719848296484) (lf 972888580521803802) (lf 195719848296484) (lf 195719848296484)) (lf 3506559))) (node (node (node (lf 221195) (lf 1026940571136852058) (lf 221195) (lf 221195)) (node (lf 2751782949) (lf 92367030583336) (lf 2751782949) (lf 2751782949)) (node (lf 8634058123378647646346) (lf 1026938370838528086) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 24696717360) (lf 972888581327110182) (lf 24696717360) (lf 24696717360))) (node (node (lf 10403094675) (lf 8486322012608304431128) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 837768494790950964) (lf 3288719403) (lf 3288719403)) (node (lf 6107586627) (lf 1044939576281907208) (lf 6107586627) (lf 6107586627)) (node (lf 3211553) (lf 972886384317087812) (lf 3211553) (lf 3211553))) (node (node (lf 32437673615379) (lf 774704904257503260) (lf 32437673615379) (lf 32437673615379)) (node (lf 12282388647) (lf 954863183003811894) (lf 12282388647) (lf 12282388647)) (node (lf 794701) (lf 972867689397911572) (lf 794701) (lf 794701)) (lf 3490139)) (node (node (lf 10805813393) (lf 8634112140179386712092) (lf 10805813393) (lf 10805813393)) (node (lf 15235342531) (lf 1053962166686400584) (lf 15235342531) (lf 15235342531)) (node (lf 128108608643271) (lf 7453277327278972731424) (lf 128108608643271) (lf 128108608643271)) (lf 85771235688476))) (node (node (node (lf 112711552966797) (lf 128652189565034) (lf 112711552966797) (lf 112711552966797)) (node (lf 128104984289445) (lf 819749698234925100) (lf 128104984289445) (lf 128104984289445)) (node (lf 936861435992506508) (lf 125352379449440) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147447) (lf 1044942877098541098) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840614172431630340) (lf 7822338305145354944536) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819226791) (lf 918833288083767348) (lf 12819226791) (lf 12819226791)) (node (lf 117112149942421) (lf 127557845450760) (lf 117112149942421) (lf 117112149942421)) (node (lf 3309867) (lf 8191291226307494019142) (lf 3309867) (lf 3309867))) (node (node (lf 8043618172539944263818) (lf 7896026204447548293148) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1405152774043533336) (lf 1026920778652483638) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 122610177982670) (lf 7453376399873705295892) (lf 122610177982670) (lf 122610177982670)) (lf 3359083)) (node (node (lf 8338730055520019054755) (lf 8486313014205142695976) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377247941) (lf 8486457149184428113996) (lf 125908377247941) (lf 125908377247941)) (node (lf 8781695141208057757862) (lf 972891879459389472) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 1026913083346157608)))) (node (node (node (node (lf 1597603) (lf 981886982677020730) (lf 1597603) (lf 1597603)) (node (lf 1026915284316102818) (lf 92365419773992) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 126457663250626) (lf 1053954471044661324) (lf 126457663250626) (lf 126457663250626)) (node (lf 129207851638955) (lf 972885282657959972) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695903) (lf 8412471985918548705304) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 963864886311043116) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714443) (lf 7453178234893030866952) (lf 16040714443) (lf 16040714443)) (node (lf 3227907) (lf 7674755358550294872112) (lf 3227907) (lf 3227907))) (node (node (lf 14429905049) (lf 981868289704280088) (lf 14429905049) (lf 14429905049)) (node (lf 3959873587) (lf 1053941275965521972) (lf 3959873587) (lf 3959873587)) (node (lf 16577650887) (lf 972870987395973132) (lf 16577650887) (lf 16577650887)) (node (lf 3359035) (lf 1071984268622544976) (lf 3359035) (lf 3359035))) (node (node (lf 4228128799) (lf 8043699236229295472668) (lf 4228128799) (lf 4228128799)) (node (lf 34638576148511) (lf 981886979791339578) (lf 34638576148511) (lf 34638576148511)) (node (lf 15772475619) (lf 1044926383350136858) (lf 15772475619) (lf 15772475619)) (lf 3424633))) (node (node (node (lf 40134926082057) (lf 1035940071326973963) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338443943) (lf 8634031081983163662376) (lf 127005338443943) (lf 127005338443943)) (node (lf 120410416455883) (lf 1026937271326900308) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411994799) (lf 1044931881713664038) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879456909) (lf 8043591147639215128600) (lf 11879456909) (lf 11879456909)) (node (lf 1351106279510458380) (lf 7896026217641687826484) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027440332) (lf 972868788104249352) (lf 14027440332) (lf 14027440332)) (node (lf 3244303) (lf 7674737351848366751806) (lf 3244303) (lf 3244303))) (node (node (lf 14563877013) (lf 7822176177757792567324) (lf 14563877013) (lf 14563877013)) (node (lf 12148162724) (lf 100062001168438) (lf 12148162724) (lf 12148162724)) (node (lf 122610245066907) (lf 1044949472155140108) (lf 122610245066907) (lf 122610245066907)) (lf 3457353)) (node (node (lf 53328528744465) (lf 963856090218020892) (lf 53328528744465) (lf 53328528744465)) (node (lf 1597507) (lf 981901273039798344) (lf 1597507) (lf 1597507)) (node (lf 127558718603460) (lf 1044949473094664218) (lf 127558718603460) (lf 127558718603460)) (lf 810731505138958360))) (node (node (node (lf 1269899) (lf 119856096542810) (lf 1269899) (lf 1269899)) (node (lf 2751782921) (lf 1053934679835361320) (lf 2751782921) (lf 2751782921)) (node (lf 5436448843) (lf 1026940568519573594) (lf 5436448843) (lf 5436448843)) (node (lf 1666396739890462770) (lf 972891879862042662) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1466515) (lf 7527109335172172431384) (lf 1466515) (lf 1466515)) (node (lf 3154468903) (lf 981883680853655604) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 7674737322161552801800) (lf 14295916691) (lf 14295916691)) (node (lf 3195173) (lf 1044946177378304068) (lf 3195173) (lf 3195173))) (node (node (lf 85232590957989897477251082) (lf 810733699665920028) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16577388711) (lf 954863184614424630) (lf 16577388711) (lf 16577388711)) (node (lf 630813) (lf 8191102047635353419796) (lf 630813) (lf 630813)) (lf 3440993)) (node (node (lf 2617548835) (lf 774711501327269928) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 128649974775880) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 1044939577892519968) (lf 135805324288199) (lf 135805324288199)) (lf 981870490002604060))) (node (node (node (lf 7527046286980976582794) (lf 702645109585575960) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1044931881915957412) (lf 981879282807144492) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1695823) (lf 8634112179761805312100) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 972888581595545642) (lf 7986798679) (lf 7986798679))) (node (node (lf 99516339626131) (lf 8486421091800106762264) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 8412670159695316156468) (lf 1450033) (lf 1450033)) (node (lf 972894631594852500) (lf 7010429357724455305228) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3522861) (lf 127557845958726) (lf 3522861) (lf 3522861))) (node (node (lf 18143888236565) (lf 8633895967397272535068) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 918836583665827898) (lf 1531963) (lf 1531963)) (node (lf 122609909481630) (lf 972888580119150612) (lf 122609909481630) (lf 122609909481630)) (lf 3506539)) (node (node (lf 55528894308389) (lf 7527091329569755938856) (lf 55528894308389) (lf 55528894308389)) (node (lf 1026937276964839618) (lf 963882476886474828) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 128108608659625) (lf 1071975469308297248) (lf 128108608659625) (lf 128108608659625)) (lf 954857684640038923)))) (node (node (node (node (lf 2483101701) (lf 112159514787912) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 7822338313941447966760) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 8634040113371674230868) (lf 44535120453701) (lf 44535120453701)) (node (lf 129207784521898) (lf 1044946175230820388) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1140957193) (lf 6641602569237720039448) (lf 1140957193) (lf 1140957193)) (node (lf 129205167022243) (lf 981879284820557868) (lf 129205167022243) (lf 129205167022243)) (node (lf 8781650092566125297862) (lf 7305631303900850290696) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3178761) (lf 8781560002974881234992) (lf 3178761) (lf 3178761))) (node (node (lf 100066162573458) (lf 83570937561112) (lf 100066162573458) (lf 100066162573458)) (node (lf 12148170899) (lf 1026919679140855860) (lf 12148170899) (lf 12148170899)) (node (lf 119311374647448) (lf 1044931879968833548) (lf 119311374647448) (lf 119311374647448)) (node (lf 3522875) (lf 1071984269562069086) (lf 3522875) (lf 3522875))) (node (node (lf 6375858207) (lf 8633995046589074866204) (lf 6375858207) (lf 6375858207)) (node (lf 11732412989545260630046) (lf 102262635233338) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772442787) (lf 1044931880908357658) (lf 15772442787) (lf 15772442787)) (lf 3187075))) (node (node (node (lf 79791760605869319544422404) (lf 116554675683335) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 127005875364007) (lf 963862687287787560) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314784459) (lf 981902372954128470) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407344681134) (lf 7453367402570055188518) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 14026940553) (lf 8633886957998994522136) (lf 14026940553) (lf 14026940553)) (node (lf 97318390292621) (lf 8486322028001467220020) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027440272) (lf 7453277314084833198088) (lf 14027440272) (lf 14027440272)) (node (lf 3195157) (lf 8191264200311683235902) (lf 3195157) (lf 3195157))) (node (node (lf 88520954912905) (lf 8486258964412544385052) (lf 88520954912905) (lf 88520954912905)) (node (lf 1499191) (lf 100063611781174) (lf 1499191) (lf 1499191)) (node (lf 122060489244826) (lf 1071984264059142156) (lf 122060489244826) (lf 122060489244826)) (lf 3293515)) (node (node (lf 10625756950164884652048) (lf 981870488727535644) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6644359235) (lf 1053958868151468104) (lf 6644359235) (lf 6644359235)) (node (lf 127558718357668) (lf 8781650062872800903194) (lf 127558718357668) (lf 127558718357668)) (lf 954846693215076376))) (node (node (node (lf 42334217805837) (lf 9329115232) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288670217) (lf 810742497369554988) (lf 3288670217) (lf 3288670217)) (node (lf 5436448837) (lf 8486529214475047567450) (lf 5436448837) (lf 5436448837)) (node (lf 1859795) (lf 127557845696550) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 954846689523990552) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 1053941275965325364) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 972888579313844232) (lf 14698569923) (lf 14698569923)) (node (lf 3211559) (lf 999917877686157380) (lf 3211559) (lf 3211559))) (node (node (lf 120407194837147) (lf 810733701276532764) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120623157) (lf 981884780768084022) (lf 8120623157) (lf 8120623157)) (node (lf 6510338139) (lf 7453277320681902964756) (lf 6510338139) (lf 6510338139)) (lf 3391845)) (node (node (lf 11476967587) (lf 6862999535715749363752) (lf 11476967587) (lf 11476967587)) (node (lf 55530505183301) (lf 125352379449416) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526567) (lf 7674737335355692335136) (lf 131407143526567) (lf 131407143526567)) (lf 1035913683047514123))) (node (node (node (lf 385041) (lf 702645111196188696) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 8043699245025388494892) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 5460866824533992112136) (lf 7449747535) (lf 7449747535)) (node (lf 16577781943) (lf 8191291210914331230250) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525703317) (lf 8412670144302153367576) (lf 117108525703317) (lf 117108525703317)) (node (lf 11215841098488869093392) (lf 8043744285419708792884) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104422856248672326) (lf 7010456379322219577356) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3309873) (lf 1071984267951456326) (lf 3309873) (lf 3309873))) (node (node (lf 18143888187405) (lf 7822257242551085383708) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814629402) (lf 102262635036730) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510223393) (lf 1044949472692011028) (lf 6510223393) (lf 6510223393)) (lf 3408241)) (node (node (lf 88255274414891845003001860) (lf 819747497601056808) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 56630151028807) (lf 8412697194487219961932) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108541542568) (lf 972868789983297572) (lf 128108541542568) (lf 128108541542568)) (lf 981883684142137396))))) (node (node (node (node (node (lf 286739) (lf 98965375615028) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 7822257249148155150376) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768226848774) (lf 1035940071327137868) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 58830516477995) (lf 1044928583044513828) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1302673) (lf 6641584554839210524696) (lf 1302673) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 954857685445673004) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 1044912088490803208) (lf 7449862223) (lf 7449862223)) (node (lf 7449862207) (lf 7453340386469849055280) (lf 7449862207) (lf 7449862207))) (node (node (lf 954862087250813074) (lf 963853889584152600) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 97318390276241) (lf 981883681256456244) (lf 97318390276241) (lf 97318390276241)) (node (lf 135804653084887) (lf 972865489837752332) (lf 135804653084887) (lf 135804653084887)) (node (lf 3522869) (lf 8781650089261079969866) (lf 3522869) (lf 3522869))) (node (node (lf 720662262378037388) (lf 954848888547246108) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015911276699) (lf 8633995063081749282874) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181492323) (lf 1071984264596013076) (lf 7181492323) (lf 7181492323)) (lf 3391859))) (node (node (node (lf 2483200005) (lf 126453166161992) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 8633995053186144632872) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1477220814650114056) (lf 8634058127770183745620) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 909415) (lf 1071975469576732708) (lf 909415) (lf 909415))) (node (node (lf 3288473609) (lf 774702705234247704) (lf 3288473609) (lf 3288473609)) (node (lf 8633913991695749628042) (lf 1026915281094344748) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412361) (lf 7453223270889304653832) (lf 53331750412361) (lf 53331750412361)) (node (lf 3178765) (lf 1071975470382039088) (lf 3178765) (lf 3178765))) (node (node (lf 1253401) (lf 1035911485232824344) (lf 1253401) (lf 1253401)) (node (lf 12550824083) (lf 7822257256844736544822) (lf 12550824083) (lf 12550824083)) (node (lf 6376087635) (lf 972885281047347212) (lf 6376087635) (lf 6376087635)) (lf 3309887)) (node (node (lf 1302683) (lf 8412670146501176623132) (lf 1302683) (lf 1302683)) (node (lf 12819292319) (lf 981896874993221704) (lf 12819292319) (lf 12819292319)) (node (lf 195719848542244) (lf 7453367395972985421850) (lf 195719848542244) (lf 195719848542244)) (lf 3408255))) (node (node (node (lf 11275468937) (lf 1026938372113596502) (lf 11275468937) (lf 11275468937)) (node (lf 1035927981531652258) (lf 1026913080728879144) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8043708269824413548682) (lf 1035945568885276758) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 24696963120) (lf 972886382303821862) (lf 24696963120) (lf 24696963120))) (node (node (lf 1204243) (lf 8043600154838469885976) (lf 1204243) (lf 1204243)) (node (lf 96768634470540) (lf 7822257255745224917044) (lf 96768634470540) (lf 96768634470540)) (node (lf 5704933443) (lf 7453340364479616499720) (lf 5704933443) (lf 5704933443)) (node (lf 3277083) (lf 999917877283504190) (lf 3277083) (lf 3277083))) (node (node (lf 1269787) (lf 7527046286976412385308) (lf 1269787) (lf 1269787)) (node (lf 11437512784544503578662) (lf 8412634131997808754742) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 745549) (lf 7453205263087864905748) (lf 745549) (lf 745549)) (lf 3424599)) (node (node (lf 10805829785) (lf 8486529180390187106332) (lf 10805829785) (lf 10805829785)) (node (lf 15235326147) (lf 117655797940296) (lf 15235326147) (lf 15235326147)) (node (lf 13208400238163494748198) (lf 7453232291282698944544) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 83572212826136))) (node (node (node (lf 95118293082253) (lf 1053968763756265483) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104984289447) (lf 8043600165833586163756) (lf 128104984289447) (lf 128104984289447)) (node (lf 112713566560397) (lf 1053962167626055770) (lf 112713566560397) (lf 112713566560397)) (node (lf 991351) (lf 1044931881982099498) (lf 991351) (lf 991351))) (node (node (lf 46732801187861) (lf 1035911484024619032) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 8412634130898297126964) (lf 11745452199) (lf 11745452199)) (node (lf 1531270608053633044) (lf 8191291192222633558024) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195179) (lf 8191264204709729747014) (lf 3195179) (lf 3195179))) (node (node (lf 120409073868947) (lf 819740898920677404) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120606761) (lf 1035927976699232310) (lf 8120606761) (lf 8120606761)) (node (lf 105784551419033653416149022) (lf 1044939577087213588) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3408231)) (node (node (lf 15235080355) (lf 8043591156435308150824) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 8043735291414593568844) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805189808295) (lf 8191264183819008819232) (lf 135805189808295) (lf 135805189808295)) (lf 92368305455144)))) (node (node (node (node (lf 1597579) (lf 100064887046198) (lf 1597579) (lf 1597579)) (node (lf 125906229469349) (lf 954855485617012776) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023044291) (lf 1026932873280389196) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630361895557480490) (lf 7453340379872779288612) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433739) (lf 7822176175558769311768) (lf 1433739) (lf 1433739)) (node (lf 129204361732267) (lf 8043744281021662281772) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040730831) (lf 1044916486537379848) (lf 16040730831) (lf 16040730831)) (node (lf 210014103650366) (lf 972885283463266352) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14429659283) (lf 8412697165899917639704) (lf 14429659283) (lf 14429659283)) (node (lf 1466419) (lf 981883682867068980) (lf 1466419) (lf 1466419)) (node (lf 14430134471) (lf 7453232280287582666764) (lf 14430134471) (lf 14430134471)) (node (lf 3227961) (lf 1071975472529522768) (lf 3227961) (lf 3227961))) (node (node (lf 87971467526284) (lf 1053928081825792028) (lf 87971467526284) (lf 87971467526284)) (node (lf 104466155389082) (lf 954865383637680186) (lf 104466155389082) (lf 104466155389082)) (node (lf 15772459235) (lf 7453223280784909303834) (lf 15772459235) (lf 15772459235)) (lf 3252619))) (node (node (node (lf 1122313) (lf 112156629106695) (lf 1122313) (lf 1122313)) (node (lf 100616656707747) (lf 954855486422417448) (lf 100616656707747) (lf 100616656707747)) (node (lf 99739700883462732043010058) (lf 1053958868151566420) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960551) (lf 1044928583178731558) (lf 7449960551) (lf 7449960551))) (node (node (lf 5436219409) (lf 810731500642664472) (lf 5436219409) (lf 5436219409)) (node (lf 24741897609229) (lf 819754093060210740) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223437) (lf 7305658325498614562824) (lf 6510223437) (lf 6510223437)) (node (lf 3293453) (lf 7453367415764194721854) (lf 3293453) (lf 3293453))) (node (node (lf 2214797321) (lf 6715371533333206204444) (lf 2214797321) (lf 2214797321)) (node (lf 3557072917) (lf 954863182198407222) (lf 3557072917) (lf 3557072917)) (node (lf 6107521051) (lf 8191264172823892541452) (lf 6107521051) (lf 6107521051)) (lf 3162439)) (node (node (lf 1826975) (lf 8043744272225569259548) (lf 1826975) (lf 1826975)) (node (lf 1564833) (lf 1053954470104891464) (lf 1564833) (lf 1564833)) (node (lf 128108474425541) (lf 8191264180520473935898) (lf 128108474425541) (lf 128108474425541)) (lf 3539327))) (node (node (node (lf 352267) (lf 1035947767908483079) (lf 352267) (lf 352267)) (node (lf 22542605918217) (lf 1026913082071089192) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478159274122) (lf 8634112172065223917654) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974947) (lf 8191264187117543702566) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 8633895965198249279512) (lf 12013707411) (lf 12013707411)) (node (lf 3288719399) (lf 918833285130944564) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 972885280778911752) (lf 14430150867) (lf 14430150867)) (node (lf 3244321) (lf 1044943978355015748) (lf 3244321) (lf 3244321))) (node (node (lf 50031738740763) (lf 8633850931400998748188) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292327) (lf 8412670160794827784246) (lf 12819292327) (lf 12819292327)) (node (lf 794653) (lf 1044925283435839508) (lf 794653) (lf 794653)) (lf 3178845)) (node (node (lf 10805780625) (lf 1035913684256079900) (lf 10805780625) (lf 10805780625)) (node (lf 14161633475) (lf 119854821228616) (lf 14161633475) (lf 14161633475)) (node (lf 135805726957799) (lf 1044931881311010848) (lf 135805726957799) (lf 135805726957799)) (lf 918820090991050759))) (node (node (node (lf 774704907479523466) (lf 6346382606463792283672) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 128104447385737) (lf 7822257251347178405932) (lf 128104447385737) (lf 128104447385737)) (node (lf 114362968260748) (lf 1053968763756265568) (lf 114362968260748) (lf 114362968260748)) (node (lf 974951) (lf 7453376411968333201450) (lf 974951) (lf 974951))) (node (node (lf 86321931657363) (lf 8043699234030272217112) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040452263) (lf 7896161325630509187124) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 1071975467697684488) (lf 119311307415701) (lf 119311307415701)) (node (lf 3391789) (lf 1044949476047454278) (lf 3391789) (lf 3391789))) (node (node (lf 8043618171440365453450) (lf 8043600157037493141532) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1405189058061565992) (lf 8634112154473037873206) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 1004422578034032798) (lf 972886381095862292) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3391851)) (node (node (lf 1351717) (lf 8633886966795087544360) (lf 1351717) (lf 1351717)) (node (lf 116561924366530) (lf 8634031101774372962380) (lf 116561924366530) (lf 116561924366530)) (node (lf 9076843046387410583718) (lf 1044949473497317408) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 92368305848360)))) (node (node (node (node (lf 106663500726410) (lf 102263910301754) (lf 106663500726410) (lf 106663500726410)) (node (lf 1026919682362613922) (lf 1026913080728682536) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 126458200121538) (lf 8043744303011894837332) (lf 126458200121538) (lf 126458200121538)) (node (lf 130857656139978) (lf 7453376408669798318116) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695919) (lf 8486258962213521129496) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 981879283209945132) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966972615) (lf 972862191034384392) (lf 14966972615) (lf 14966972615)) (node (lf 3318163) (lf 972888581998198832) (lf 3318163) (lf 3318163))) (node (node (lf 12282224787) (lf 1026904284635856920) (lf 12282224787) (lf 12282224787)) (node (lf 12282405043) (lf 98964100350004) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571270) (lf 1044928581433901068) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3391803) (lf 127558248759390) (lf 3391803) (lf 3391803))) (node (node (lf 6375612447) (lf 918820092333621276) (lf 6375612447) (lf 6375612447)) (node (lf 4228341815) (lf 981886981401952314) (lf 4228341815) (lf 4228341815)) (node (lf 15504007363) (lf 7010528444612839030810) (lf 15504007363) (lf 15504007363)) (lf 3449251))) (node (node (node (lf 79790579942186610048679940) (lf 1053954472319729740) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875314855) (lf 954855488033030184) (lf 127005875314855) (lf 127005875314855)) (node (lf 129206509478091) (lf 8634112170965712289876) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407344877774) (lf 7453340380972290916390) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14026940557) (lf 810731502253277208) (lf 14026940557) (lf 14026940557)) (node (lf 1351104630041640972) (lf 8043600170231632674868) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912791199888) (lf 1044926382142177288) (lf 114912791199888) (lf 114912791199888)) (node (lf 3260687) (lf 972886383914434622) (lf 3260687) (lf 3260687))) (node (node (lf 10805780617) (lf 8043537106642709839900) (lf 10805780617) (lf 10805780617)) (node (lf 12148162708) (lf 1026920777310076982) (lf 12148162708) (lf 12148162708)) (node (lf 122610245001371) (lf 999917873928060940) (lf 122610245001371) (lf 122610245001371)) (lf 3490121)) (node (node (lf 10625473221738958618640) (lf 981870487116922908) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 4765294659) (lf 116554675683400) (lf 4765294659) (lf 4765294659)) (node (lf 127558718603428) (lf 999917874867585050) (lf 127558718603428) (lf 127558718603428)) (lf 819738704393715736))) (node (node (node (lf 1400971) (lf 125353654517856) (lf 1400971) (lf 1400971)) (node (lf 3288670245) (lf 7527082324569524437036) (lf 3288670245) (lf 3288670245)) (node (lf 44535388921869) (lf 1035947767908532314) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023651) (lf 8191291208715307974694) (lf 2023651) (lf 2023651))) (node (node (lf 1728659) (lf 837753100017549336) (lf 1728659) (lf 1728659)) (node (lf 4228243499) (lf 98962489540660) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 972886380290555912) (lf 14698602707) (lf 14698602707)) (node (lf 3227941) (lf 8781560013969997512772) (lf 3227941) (lf 3227941))) (node (node (lf 85232590957989897410068490) (lf 7527082315773431414812) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1107989974220161190) (lf 8043744286519220420662) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12839366270349736509468) (lf 1044926382947483668) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3490145)) (node (node (lf 2885984291) (lf 8633850937998068514856) (lf 2885984291) (lf 2885984291)) (node (lf 46734412128323) (lf 8053850184) (lf 46734412128323) (lf 46734412128323)) (node (lf 135805324288167) (lf 7453367399271520305184) (lf 135805324288167) (lf 135805324288167)) (lf 85768349646855))) (node (node (node (lf 918828892453707914) (lf 7526974227183351070744) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1044928033423917192) (lf 94564443029548) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5436465227) (lf 1035953266674679908) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 8191264189316566958122) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108525670547) (lf 918817894920978456) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719405) (lf 8486457135990288580660) (lf 3288719405) (lf 3288719405)) (node (lf 117112082825364) (lf 7453151215494289850380) (lf 117112082825364) (lf 117112082825364)) (node (lf 3178801) (lf 1071975471858434118) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236557) (lf 819740902141902876) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576050203) (lf 954865381221662778) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338129) (lf 8191264177221939052564) (lf 6510338129) (lf 6510338129)) (lf 3539307)) (node (node (lf 55528894341157) (lf 7822239234749645635624) (lf 55528894341157) (lf 55528894341157)) (node (lf 125358554316997) (lf 8486466156383682871372) (lf 125358554316997) (lf 125358554316997)) (node (lf 15638249700) (lf 1044957170078826528) (lf 15638249700) (lf 15638249700)) (lf 94567329103916)))) (node (node (node (node (lf 4630585349) (lf 119856096297032) (lf 4630585349) (lf 4630585349)) (node (lf 30239724216359) (lf 8043699242826365239336) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 963886876543598676) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071985919098699946) (lf 972891879727824932) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 2214731789) (lf 6715389545532692463640) (lf 2214731789) (lf 2214731789)) (node (lf 6862972516324592599178) (lf 1026915279752134700) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 7453205256490795139080) (lf 1712209) (lf 1712209)) (node (lf 3211529) (lf 8191291214212866113584) (lf 3211529) (lf 3211529))) (node (node (lf 117658348617874) (lf 8486529178191163850776) (lf 117658348617874) (lf 117658348617874)) (node (lf 12550856883) (lf 8634112153373526245428) (lf 12550856883) (lf 12550856883)) (node (lf 119311374647448) (lf 7453340366678639755276) (lf 119311374647448) (lf 119311374647448)) (lf 3162431)) (node (node (lf 10805829787) (lf 918820093944234012) (lf 10805829787) (lf 10805829787)) (node (lf 12819325111) (lf 1026922977675739194) (lf 12819325111) (lf 12819325111)) (node (lf 8634112179769926238370) (lf 7453340374375221149722) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3219847))) (node (node (node (lf 79791760605869320014209030) (lf 116554675683339) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 819750800968704162) (lf 981877084186689576) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 120410416439491) (lf 8412697199984778100822) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407076245678) (lf 7674728331454972461094) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11879587985) (lf 810731503863889944) (lf 11879587985) (lf 11879587985)) (node (lf 95119232770189) (lf 8633895980591412068404) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027423888) (lf 972874285662470152) (lf 14027423888) (lf 14027423888)) (node (lf 3227925) (lf 1044946176975650878) (lf 3227925) (lf 3227925))) (node (node (lf 119307817394325) (lf 8633832917002489233436) (lf 119307817394325) (lf 119307817394325)) (node (lf 4228309043) (lf 7822338321638029361206) (lf 4228309043) (lf 4228309043)) (node (lf 122060489179290) (lf 7010456383720266088468) (lf 122060489179290) (lf 122060489179290)) (lf 3375445)) (node (node (lf 10625756950164884619280) (lf 1026906483659112476) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 97322144410151951708749891) (lf 116556286296136) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892455) (lf 1071984264998666266) (lf 1892455) (lf 1892455)) (lf 981868290979348504))) (node (node (node (lf 80999653353768227677749252) (lf 1035953265466703883) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318121824421) (lf 8412526040109193527340) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388872717) (lf 8634103167064992415834) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859763) (lf 1044957170481479718) (lf 1859763) (lf 1859763))) (node (node (lf 29139004497941) (lf 963853888912949272) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 98964100153396) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 8191264170624869285896) (lf 14698569875) (lf 14698569875)) (node (lf 3227943) (lf 127557845942340) (lf 3227943) (lf 3227943))) (node (node (lf 102814874558611) (lf 8412526031313100505116) (lf 102814874558611) (lf 102814874558611)) (node (lf 3691323417) (lf 8412697182392592056374) (lf 3691323417) (lf 3691323417)) (node (lf 6510338135) (lf 972874286467776532) (lf 6510338135) (lf 6510338135)) (lf 3424613)) (node (node (lf 12013838499) (lf 810740296735686696) (lf 12013838499) (lf 12013838499)) (node (lf 55531042054213) (lf 1053968763756265544) (lf 55531042054213) (lf 55531042054213)) (node (lf 127008828350631) (lf 972886381901168672) (lf 127008828350631) (lf 127008828350631)) (lf 1053928084040663068))) (node (node (node (lf 647185) (lf 8412417942723020161048) (lf 647185) (lf 647185)) (node (lf 32438747504683) (lf 918828888426643500) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 5682227753418909384712) (lf 5302214727) (lf 5302214727)) (node (lf 16577650871) (lf 1044949474168406058) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136316053) (lf 8486457120597125791768) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318524526761) (lf 963869282746941492) (lf 97318524526761) (lf 97318524526761)) (node (lf 1540295950055694418) (lf 7453178237092054122508) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 3375413) (lf 972891882277961802) (lf 3375413) (lf 3375413))) (node (node (lf 88521223397525) (lf 8043618171436002656284) (lf 88521223397525) (lf 88521223397525)) (node (lf 1414164371814563866) (lf 7822338323837052616762) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1585320401457250336) (lf 999917874464931860) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3441009)) (node (node (lf 95119098552483) (lf 8412535045109425029160) (lf 95119098552483) (lf 95119098552483)) (node (lf 56630687899719) (lf 8486484170782192386124) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638249640) (lf 8191102056431446442020) (lf 15638249640) (lf 15638249640)) (lf 98965375418420))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 837769595577647158) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 837761896110571560) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 1053954470105055308) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630363545429098570) (lf 7453277329477995986980) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1433745) (lf 6715371531134182948888) (lf 1433745) (lf 1433745)) (node (lf 90068884532267570048622602) (lf 8412670155297269645356) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448523) (lf 5682263782215928414216) (lf 14027448523) (lf 14027448523)) (node (lf 210014640652382) (lf 972881984928333872) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 954862087519248530) (lf 8412679151501408124952) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879686289) (lf 8412697181293080428596) (lf 11879686289) (lf 11879686289)) (node (lf 14967054551) (lf 7453223273088327909388) (lf 14967054551) (lf 14967054551)) (node (lf 3424567) (lf 1071984268219891786) (lf 3424567) (lf 3424567))) (node (node (lf 87971467575444) (lf 981870486714122268) (lf 87971467575444) (lf 87971467575444)) (node (lf 105015911211163) (lf 8043735281518988918842) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913024067) (lf 7010483408616565243930) (lf 6913024067) (lf 6913024067)) (lf 3424627))) (node (node (node (lf 73735) (lf 128652189450312) (lf 73735) (lf 73735)) (node (lf 88859811120685952419553286) (lf 918826691014000680) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1477224663142154248) (lf 981901275053113428) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 7449927759) (lf 1044957170347261988) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957257) (lf 8633850929201975492632) (lf 5435957257) (lf 5435957257)) (node (lf 1417261) (lf 8634112148975479734316) (lf 1417261) (lf 1417261)) (node (lf 5436465225) (lf 972867688592605192) (lf 5436465225) (lf 5436465225)) (node (lf 3195149) (lf 1044957171152568368) (lf 3195149) (lf 3195149))) (node (node (lf 18143619751945) (lf 1053925883742339096) (lf 18143619751945) (lf 18143619751945)) (node (lf 6863008549520194945170) (lf 837769592691966006) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6376087627) (lf 8781532961585907662860) (lf 6376087627) (lf 6376087627)) (lf 3547567)) (node (node (lf 12819095707) (lf 8486457122796149047324) (lf 12819095707) (lf 12819095707)) (node (lf 860289795624386718) (lf 112156629106760) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1603336999258325028) (lf 7453376403172240179226) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3441023))) (node (node (node (lf 11275534473) (lf 1035945568885194763) (lf 11275534473) (lf 11275534473)) (node (lf 1384489) (lf 1035920280117837864) (lf 1384489) (lf 1384489)) (node (lf 8634004080183119200394) (lf 117655798022230) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 202317522141232) (lf 1044943976341749798) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1812111379) (lf 819738701508034584) (lf 1812111379) (lf 1812111379)) (node (lf 95119165653132) (lf 837768493180338228) (lf 95119165653132) (lf 95119165653132)) (node (lf 6107619411) (lf 7674701293364533772296) (lf 6107619411) (lf 6107619411)) (node (lf 3293467) (lf 127557845893182) (lf 3293467) (lf 3293467))) (node (node (lf 32437673631771) (lf 7822194192156302082076) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015642841255) (lf 918834387595395126) (lf 105015642841255) (lf 105015642841255)) (node (lf 745501) (lf 972865490374623252) (lf 745501) (lf 745501)) (lf 3391835)) (node (node (lf 88521223381137) (lf 8634103132980131954716) (lf 88521223381137) (lf 88521223381137)) (node (lf 13624729795) (lf 119853210615880) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012120989734) (lf 1044926383752790048) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 810733704162213916))) (node (node (node (lf 112710479126669) (lf 126451891093515) (lf 112710479126669) (lf 112710479126669)) (node (lf 128104447402121) (lf 819749696624312364) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724033677) (lf 1035953265466703968) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147495) (lf 7453340383171314171946) (lf 8121147495) (lf 8121147495))) (node (node (lf 83417800140907063963435012) (lf 1053925882802536472) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226795) (lf 8486421107193269551156) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530437) (lf 1044949471886704648) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244331) (lf 1044946177512521798) (lf 3244331) (lf 3244331))) (node (node (lf 6862900449933387776138) (lf 7527091322972686172188) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120606745) (lf 1053942375477149750) (lf 8120606745) (lf 8120606745)) (node (lf 122610245099727) (lf 7453367392674450538516) (lf 122610245099727) (lf 122610245099727)) (lf 3424615)) (node (node (lf 12013887651) (lf 810740298346299432) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 954875277631717452) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870068535266394310) (lf 1044946174962384928) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 1026913080728420359)))) (node (node (node (node (lf 1335443) (lf 100064887242806) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 963862685005971496) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023109831) (lf 8634112166567665778764) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407411962027) (lf 1044939578160955428) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695883) (lf 8043537104443686584344) (lf 1695883) (lf 1695883)) (node (lf 102815948431523) (lf 963864884700430380) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 5903651732698609958920) (lf 13893198023) (lf 13893198023)) (node (lf 3162371) (lf 7453376415266868084784) (lf 3162371) (lf 3162371))) (node (node (lf 12282224793) (lf 8486484142194890063896) (lf 12282224793) (lf 12282224793)) (node (lf 3691421747) (lf 1026919677798645812) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068487) (lf 1044926382410612748) (lf 135804653068487) (lf 135804653068487)) (node (lf 3277113) (lf 1044957173300052048) (lf 3277113) (lf 3277113))) (node (node (lf 1302559) (lf 85769960620060) (lf 1302559) (lf 1302559)) (node (lf 102816283967642) (lf 963872581281824826) (lf 102816283967642) (lf 102816283967642)) (node (lf 15369789635) (lf 7453232287984164061210) (lf 15369789635) (lf 15369789635)) (lf 3375481))) (node (node (node (lf 22541666230281) (lf 112156629106699) (lf 22541666230281) (lf 22541666230281)) (node (lf 127004935774371) (lf 8412670153098246389800) (lf 127004935774371) (lf 127004935774371)) (node (lf 99740291179273090748661770) (lf 116556286394452) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927759) (lf 7453277330577507614758) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731940489) (lf 7527082313574408159256) (lf 9731940489) (lf 9731940489)) (node (lf 26941055082509) (lf 7527091336166825705524) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510223433) (lf 7453232278088559411208) (lf 6510223433) (lf 6510223433)) (node (lf 3162383) (lf 7674728344649111994430) (lf 3162383) (lf 3162383))) (node (node (lf 10805780629) (lf 756690504137375772) (lf 10805780629) (lf 10805780629)) (node (lf 1387137825643986964) (lf 963870381587365942) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 50033349713947) (lf 8781559983183671934988) (lf 50033349713947) (lf 50033349713947)) (lf 3211591)) (node (node (lf 14966841503) (lf 963856088607408156) (lf 14966841503) (lf 14966841503)) (node (lf 1450145) (lf 112158239719496) (lf 1450145) (lf 1450145)) (node (lf 128108474425509) (lf 1044946174559731738) (lf 128108474425509) (lf 128108474425509)) (lf 702645114081869848))) (node (node (node (lf 614411) (lf 1035947767908483083) (lf 614411) (lf 614411)) (node (lf 3288670247) (lf 8634112146776456478760) (lf 3288670247) (lf 3288670247)) (node (lf 1679437) (lf 1035945570093285462) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 1044946175365038118) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 819738703118647320) (lf 14161191059) (lf 14161191059)) (node (lf 4228259887) (lf 954862082686779444) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 1044942874816839688) (lf 14698586323) (lf 14698586323)) (node (lf 3277089) (lf 7674755369545411149892) (lf 3277089) (lf 3277089))) (node (node (lf 85231410240267290920763402) (lf 774704905868115996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802505322663) (lf 8486457137089800208438) (lf 135802505322663) (lf 135802505322663)) (node (lf 696397) (lf 7453232284685629177876) (lf 696397) (lf 696397)) (lf 3277151)) (node (node (lf 725166411895472272) (lf 1053928082765594652) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 15235375299) (lf 125351037239368) (lf 15235375299) (lf 15235375299)) (node (lf 131407277777095) (lf 7453340377673756033056) (lf 131407277777095) (lf 131407277777095)) (lf 918820090991050763))) (node (node (node (lf 918820095555379338) (lf 6641530511643681980440) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 128104984289417) (lf 837764095133827116) (lf 128104984289417) (lf 128104984289417)) (node (lf 112713499443340) (lf 126451891093600) (lf 112713499443340) (lf 112713499443340)) (node (lf 974935) (lf 1044943976610185258) (lf 974935) (lf 974935))) (node (node (lf 99516071190675) (lf 918817893310365720) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040583343) (lf 8043735278220454035508) (lf 16040583343) (lf 16040583343)) (node (lf 118761551708356) (lf 1044957168468213768) (lf 118761551708356) (lf 118761551708356)) (node (lf 3440941) (lf 8781587036667273412678) (lf 3440941) (lf 3440941))) (node (node (lf 8043618172539877081226) (lf 819740900531290140) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1405189058061467672) (lf 1035927977907241014) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 122610177982622) (lf 1044943975133790228) (lf 122610177982622) (lf 122610177982622)) (lf 3441003)) (node (node (lf 29140078370853) (lf 810740299956912168) (lf 29140078370853) (lf 29140078370853)) (node (lf 125358017388738) (lf 954875279242330188) (lf 125358017388738) (lf 125358017388738)) (node (lf 9076870068535266164902) (lf 999917875270238240) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 94567328710700)))) (node (node (node (node (lf 872488965) (lf 1053944576715079738) (lf 872488965) (lf 872488965)) (node (lf 1026919682631049378) (lf 1035920280117641256) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 126458200178887) (lf 963886874932985940) (lf 126458200178887) (lf 126458200178887)) (node (lf 130857656139946) (lf 972886382169604132) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 927837191354318986) (lf 8633832914803465977880) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 129204361715875) (lf 8486484153190006341676) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040714439) (lf 1044919785072312328) (lf 16040714439) (lf 16040714439)) (node (lf 3482023) (lf 8191264192615101841456) (lf 3482023) (lf 3482023))) (node (node (lf 14429905043) (lf 1035911484024815640) (lf 14429905043) (lf 14429905043)) (node (lf 12550840499) (lf 8486529193584326639668) (lf 12550840499) (lf 12550840499)) (node (lf 119311441764505) (lf 7453277316283856453644) (lf 119311441764505) (lf 119311441764505)) (node (lf 3440955) (lf 1071978771601277022) (lf 3440955) (lf 3440955))) (node (node (lf 4228112411) (lf 8412634117704157593628) (lf 4228112411) (lf 4228112411)) (node (lf 4228341807) (lf 1026922976333529146) (lf 4228341807) (lf 4228341807)) (node (lf 15504007331) (lf 7453250302382673575962) (lf 15504007331) (lf 15504007331)) (lf 3473785))) (node (node (node (lf 79791760533807327459983364) (lf 981901273039798279) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338427555) (lf 963862685677174824) (lf 127005338427555) (lf 127005338427555)) (node (lf 120410282221763) (lf 1035944470581657684) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407344877742) (lf 1044939578295173158) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10805715081) (lf 8412526029114077249560) (lf 10805715081) (lf 10805715081)) (node (lf 1351106279510409228) (lf 819754094670823476) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912791199888) (lf 7453250292487068925960) (lf 114912791199888) (lf 114912791199888)) (node (lf 3293455) (lf 7674755366246876266558) (lf 3293455) (lf 3293455))) (node (node (lf 14563942553) (lf 756690505747988508) (lf 14563942553) (lf 14563942553)) (node (lf 99517749035156) (lf 1035927976699035702) (lf 99517749035156) (lf 99517749035156)) (node (lf 120410684874907) (lf 127557845483532) (lf 120410684874907) (lf 120410684874907)) (lf 3162443)) (node (node (lf 87046200935750735069642768) (lf 8412697168098940895260) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033746499) (lf 1026937269984591944) (lf 5033746499) (lf 5033746499)) (node (lf 1044961022799544484) (lf 127557845598234) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 837753102903230488))) (node (node (node (lf 1663115) (lf 126450683084811) (lf 1663115) (lf 1663115)) (node (lf 26940786647049) (lf 7822230229749414133804) (lf 26940786647049) (lf 26940786647049)) (node (lf 5167996997) (lf 1053962166686449754) (lf 5167996997) (lf 5167996997)) (node (lf 2023635) (lf 1044949473899970598) (lf 2023635) (lf 2023635))) (node (node (lf 12013756563) (lf 837753101628162072) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 1026919677798449204) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 1044943974328483848) (lf 14430134467) (lf 14430134467)) (node (lf 3260709) (lf 972891881875308612) (lf 3260709) (lf 3260709))) (node (node (lf 87421711769747) (lf 7822230220953321111580) (lf 87421711769747) (lf 87421711769747)) (node (lf 3691421737) (lf 963870382258569270) (lf 3691421737) (lf 3691421737)) (node (lf 1826911) (lf 7453250299084138692628) (lf 1826911) (lf 1826911)) (lf 3514795)) (node (node (lf 2886000675) (lf 774711502937882664) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021443) (lf 1035953265466703944) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608413863) (lf 972885282389524512) (lf 128108608413863) (lf 128108608413863)) (lf 85768349646859))) (node (node (node (lf 139275) (lf 7822122132363240767512) (lf 139275) (lf 139275)) (node (lf 1044931881915957384) (lf 1053936877918814252) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5436465223) (lf 1053967665184194660) (lf 5436465223) (lf 5436465223)) (node (lf 7986667575) (lf 1044946175633473578) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136283283) (lf 8043735262827291246616) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288703017) (lf 8634031088580233429044) (lf 3288703017) (lf 3288703017)) (node (lf 118761551593620) (lf 972858892767887372) (lf 118761551593620) (lf 118761551593620)) (node (lf 3211569) (lf 1044957172628963398) (lf 3211569) (lf 3211569))) (node (node (lf 15944730714125) (lf 837755297430192156) (lf 15944730714125) (lf 15944730714125)) (node (lf 32439015923739) (lf 981886979388538938) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510338081) (lf 8781559987581718446100) (lf 6510338081) (lf 6510338081)) (lf 3285391)) (node (node (lf 88253503491431971867082756) (lf 7896026211044618059816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 963882478497087564) (lf 1630279) (lf 1630279)) (node (lf 128108541542568) (lf 1071984265401319456) (lf 128108541542568) (lf 128108541542568)) (lf 98965375221812)))) (node (node (node (node (lf 1409392645) (lf 9328918600) (lf 1409392645) (lf 1409392645)) (node (lf 56628540153895) (lf 918826689403387944) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453641) (lf 981901273442500692) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 1044949473765752868) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 7527046284777389129752) (lf 3288473613) (lf 3288473613)) (node (lf 8633859947400709554314) (lf 1035922479141093420) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535523156041) (lf 7674566185375712411656) (lf 44535523156041) (lf 44535523156041)) (node (lf 3227913) (lf 1044949474571059248) (lf 3227913) (lf 3227913))) (node (node (lf 117659959230610) (lf 8634103130781108699160) (lf 117659959230610) (lf 117659959230610)) (node (lf 12282388643) (lf 1035926878395613236) (lf 12282388643) (lf 12282388643)) (node (lf 14564376728) (lf 972881982512414732) (lf 14564376728) (lf 14564376728)) (lf 3211583)) (node (node (lf 1319071) (lf 7896161312436369653788) (lf 1319071) (lf 1319071)) (node (lf 12819325103) (lf 1035930176930496570) (lf 12819325103) (lf 12819325103)) (node (lf 1876069) (lf 7674701303260138422298) (lf 1876069) (lf 1876069)) (lf 3416479))) (node (node (node (lf 92919001391241) (lf 1026937272601968724) (lf 92919001391241) (lf 92919001391241)) (node (lf 1035923583082487970) (lf 8412697174696010661928) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 129206509461699) (lf 8486484176279750525014) (lf 129206509461699) (lf 129206509461699)) (node (lf 1076488969238724782) (lf 1044942876830105638) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14027071633) (lf 6863008534118911098904) (lf 14027071633) (lf 14027071633)) (node (lf 97318390243469) (lf 819754096281436212) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1044931879700398088) (lf 1728595) (lf 1728595)) (node (lf 3162395) (lf 8781560010671462629438) (lf 3162395) (lf 3162395))) (node (node (lf 119307280490633) (lf 756690507358601244) (lf 119307280490633) (lf 119307280490633)) (node (lf 3691405351) (lf 7896125297933001785398) (lf 3691405351) (lf 3691405351)) (node (lf 120410617757850) (lf 7453178241490100633620) (lf 120410617757850) (lf 120410617757850)) (lf 3391829)) (node (node (lf 10625756950164750401552) (lf 1035913683048071196) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13356277955) (lf 981902372551442504) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 7453223284083444187168) (lf 61029808136231) (lf 61029808136231)) (lf 83572212629528))) (node (node (node (lf 81000833945388945089052676) (lf 1035953267949748324) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 92919941079177) (lf 8633886968994110799916) (lf 92919941079177) (lf 92919941079177)) (node (lf 5167947789) (lf 1026940569861783642) (lf 5167947789) (lf 5167947789)) (node (lf 1728691) (lf 1071984265803972646) (lf 1728691) (lf 1728691))) (node (node (lf 46731190542357) (lf 981868287690866712) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 7822338320538517733428) (lf 11879702695) (lf 11879702695)) (node (lf 8043744303020015894674) (lf 1044946173351772168) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3260711) (lf 1071984267817238596) (lf 3260711) (lf 3260711))) (node (node (lf 120407060603027) (lf 8486313007608072929308) (lf 120407060603027) (lf 120407060603027)) (node (lf 8120623145) (lf 8634058111277509328950) (lf 8120623145) (lf 8120623145)) (node (lf 6510338127) (lf 1044931880505704468) (lf 6510338127) (lf 6510338127)) (lf 3457381)) (node (node (lf 15235063971) (lf 7527082322370501181480) (lf 15235063971) (lf 15235063971)) (node (lf 46734143692805) (lf 126451891093576) (lf 46734143692805) (lf 46734143692805)) (node (lf 135805726941383) (lf 1044943975939096608) (lf 135805726941383) (lf 135805726941383)) (lf 85771236081692))) (node (node (node (lf 647199) (lf 8486204919017992585240) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 918828890037256236) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 5903588682303826657288) (lf 7449731147) (lf 7449731147)) (node (lf 135805122822326) (lf 127557845729322) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 117110136348821) (lf 8634031073187070640152) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702701) (lf 8412679166894570913844) (lf 11879702701) (lf 11879702701)) (node (lf 119311441748167) (lf 972862191302819852) (lf 119311441748167) (lf 119311441748167)) (node (lf 3391797) (lf 1044949476315889738) (lf 3391797) (lf 3391797))) (node (node (lf 88521223397517) (lf 837755299040804892) (lf 88521223397517) (lf 88521223397517)) (node (lf 1414162721943142426) (lf 7896125300132025040954) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859683) (lf 127557845549076) (lf 1859683) (lf 1859683)) (lf 3457393)) (node (node (lf 99517145063587) (lf 8486322021404397453352) (lf 99517145063587) (lf 99517145063587)) (node (lf 56630151012419) (lf 8634058123372137234508) (lf 56630151012419) (lf 56630151012419)) (node (lf 15638233256) (lf 1044926384021225508) (lf 15638233256) (lf 15638233256)) (lf 1026919680415924276))))))
set_option maxRecDepth 524288 in
private def p38527 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a417d4f679ece0a1284dc34121354286026819706ea42840a746f781520dd40cb82cf015e1bdc153873102e241dc80181b4a0ef013436786cb0eee1e7437486c120ed1bde1678375015202bc0cb804d050e1b943ce86cb0dee1c7c17d906b048e0d7484181b502e6353a7fecffd0dc941168228286a15f04d484750ad9ec6353a855c2fb054e39dc1368210a153013405786cd0dce06d414290a782e20a9c39850a5814a00f483382850dca1e7435886cb010206dc23984a509763ada833c0a5006a0074756803d00a20a9c03884671d6e3f8420f8ebb1d623ae424a850320cd1b66014906708321a6c2de879b0db142360098011042e3e040835067806a00748338eac9fc342342bc8fe0a14701340288287054e01b2850c6c50511427e2b885732097135429f46c5a0961b1284ec0bf096d1c963a88724a1370b5c014819720d6426c7e35099849e426284dc6dd0f1a1c8284cc25319752a362ae8a8ca12f11544cd50958f361afa7f8cfc704fe3fc2849c19f012d42460ec82129fd73fac1444f2d80aa3cb2847c0b700854236056847901011ad635a8080a1170304844c489012d421e06090858916025a841c1310081420615382faa0ff13b408146fb8df6020283ec2d31f8d1ce63ce87388893015c224507b869a0e9a226c057089941e61a08fc6a0ef0a24002814ea0eb005c0305073a0321b9a838c6af01013f2e7e582228f0b1e7c3c28652a0df076c164506d804e093400d8034a0d70dd41cd5069a0321be2833c3bf08211bee37d82268e471ddc3915065857e0c2a831c57920c302047f0cfe10379417e3a886eaa0bb06b4283811c8d8f065c025839b029e1c943a886c6a0b70af482cc1db0421415e3588080a0ab406c0da505383b20842828c0270136017401b904fa0321aa2141c04d050541363d287158f3e1c52825c7770dd1412605c8044a08f0a14822c05d20871bac3a886aca083014405982bf00d940fe16f823ca07b04dc28a503b810a010234cc6990e813eee16f8fbaa0730afc0c647478f3e1d1a3c9c7950f251ade35b80808e7f1e7c39f4f678dc63d9c17d5037846a0d5281ac66f0aba1a2a819c1a7074d40c60579002a05f0c4c1ca837a9fef02c47fb47a18f461e847d3502d826a011a815c48d012d40a624c8570a04f02bc3985025810a022c036502380521ad436f80810c5e08a27f5c0811fd61b92810c79b0dc5407e04086fb1f8d40763c686dca0371b3480cc78d0d3d4056014825120291c4e3d18712a02f024c1d35015803200d2809c79d0d4d40467928758a01f16947ecc6531fb21d62806c0b500d9402e026802903ae401414286db20131e7437246fb8df61b72803c02920091cc6028806c8d671acc04046d98db24012370c6e10ea21cc2802c1d70445400e0928042a003017417d8fff8d4e3ff63ce86f69ff7015c7fcc487012d1bee3c686b28d2b1a5437d4ff780a2060c0364ff5806a3f0e0408fc30d353fce3bb86c49fe33da417d4fdd9fba1b627f7c79b0db13fb63ce86c08e5b1e6c3964feb8f3a1ac27f4c04d059602a47f14fe78052093c11081b51fcb1b643cd86c89fc706d40408fe19f861b220b5c05302d53f7e064811a9fbb1e6c34d4fdb836a039c36586bb8f3a1aea7ecc7a30f053f5e0548fc49f9301547e44fd5826a010a7e9c32d004a07da7e8c6950dc13f3e3d2876d8f3e1db27e6c0ab03693f2e37080810d2a1ada7e4c2e7054105be029816e9f8f075c110416f81a205ba7e2c2fb01021bd47e1c79b0d5d3f060428fbf810e0e9a7dec2eb1f77076411e477f85d6076411f46978d2e1dfa7dcc6651f6f1a24793cf270d013ed600982109f6702e41854fb1893a11a27d7c20d06653eb6029816e83cb078c0f286608d331a643cc4fab80ce11c27d4c6670d013e9e332868a8dff1e7c37f4fa581f23e8a27dc67307fa13ea7d1c31506693e867ad80149f3f19c43454f9d81f23e6e18b83349f33071c7cbc0fb030d3e5626685171f2703ec2784f91862e3e3e07e83349ddf18941fe8eee9deb0ff477a47878f0e194a3a1c7a30e853e361c5838d06460a7a380c7950e013e2e00780110b393e260f482e9053d3e1e0e5806703113e16173829c9f070b9414f4f8187d611a27bfc43b08d13df63438643097b1e843d18778896712cc04484bc9d1b00441f64d259a4a0abc7464f7b83ba076c1c74f7987160e3c7bbc05503b60b9c14f4f75817209a40204f7384da011a7b8c331019a04027b7c057091e0f1c2264f6d825e03240804f6b801e08527b4c6d91ecf1e6c37a456d892a06b4288856c8e3b1e6c38e4f658112024c0e74f63816e04ec0214f618826172c2e986609ebf0c5c1994f5d811e00527adc1dd03be19827acc48f08213d5e24c80969eab122c0d1856c9ea702dc0cf8135039d3d4605b814100853d3e09e85209e9b03240814f4b891612ea7a4c0b904d201127a3c26d00893d16077820300293d0e171863c9e83122c25d80850ae13cd602b83c11e693cfe244856f877e104a2b5c56f012615aa79ec48909753cee0d1848b0ae13ce624484129e6f02ec0214f3588c2121c2224f3389121042798c4d709b2197c1998f2f840e0052796c2e905413cae0f0829c9e531e443adc79f0eb53c9e3c78f258f461e82791c0d902d13c8626884d300293c7e0f082e504893c7625584af1811) (ReplayFast.packedGroup 6 0xb541ba81710d8d1ac66c78e351c560b541ba8e2f00da0cec37b8dc5033e3d4c35881711a9e031c363479d804e419a3cdc0ad1fc11e560c88fc68f1b00a47f8478b81523f9a3c4c2cb1ecd1e1e02490008df700a437d478385b2408a3c0c2d521411dde02490508ee3012483a476b85a6402a01cc027007100d601380348077009c01d4037804e00da01ec0270079053e025814e844300a4110406180920182142c04d05090546025815082ab012c0aa44038056100a02ec04900b910be027842e880300ac20044078056101a202c02b0809054e0258152844b00a41124229805208a2111c0290445089e0148226885b013c216405f8092017a031c04900c50a260268288850f013414347678f2a1e1a3aec7950ecd1d163ca87448e0f1e5438347578f2a1d72376c79f0dd9001e3c680068e1b1e3438646d58f1a1b5235ec78d0d791cde3cd90708d1f1e6c34747278f361cda38dc7270e351c1639387048de71c9c37947558eae1d523a5c7570e951d063ab87408e6b1d5c39a43bd8f020ef23b4c7810ee11d8e3c087688e671e04399475f8f021d7a349c7a30d251d463d1876a8e9f1e8c3b147118ea21c423a6c7770e9d1c3e3bb870e8d9f1ddc36746918f3a1a42369c79d0da5194e3c586528e531e2432946938f06194a2aac74d0aa90ef639483bc800f1a4c00346918d22001a347c68f000d41160518027208942961ba819705aa0e6a83ec02920f91afe0c886be9f9702bc0204f8980aa3e227c1c0551f053e1602a8f849e7b02ec79e4f59817e3d2a222c057088901d6028807480e30144038444780ae111a225c05708950a9602a82a4853b015414e429f80aa0a7a150c05505413cae02a8f2a85470154151406f80a201ba039c05100e53c8e0298f2282d3014c0b4416780a6059a0b6c05302d91bae1e38f588dcb02ec7a346b1830604ec85f408185de40aa036c06d1c6a3a146ce8e67059a012c0eb86eb1b9e02a40408d1d0556093c7b340819d0a1bac6e78d9d0322399c02590b9198a1a7c6b080810d5f04cc75c40818192094405481d7059a00a408d811f010a06b475d86b1054e40940b8812d0152429434d879b0d5e0202358c1d7059a00a414286e50f3a1ac4040c08109023f2a34fc1910d3d42e674286eb1b9e02a46ce81911cce075c02582cd015e405409281311ac205cc0da86cf0eee1ba41429079854e411e0c38730a02b02bc0214fcb9d72142c75846eb9cce075c6ce804b1d0a0b348658d610dd6347404f82ab003e05dc82346eb8dd604dc75c46eba19635846ce86a7198a3a140cf8e6702421bac0cc8ebb0a0e3ae2375c01904a2029406381d700960b340148eb90a16141c7588fcb1d751a9e0588fd480db42e403690c9059e1a9c3758d8f192633f46cb8d8904a2012415581d7050a3ff485946eb832e405401486eb196e34446e480a504a2005c0ba812d208941562c783d0a08b415401a46eb80960b3c1ba81d705121bac12890788dd70b3c64e86eb1901405602582cf1c5632bc6e28d0d06ea02940ba801705564112353d0c11b2e344465b90cb1aae04ac0bb8e2b196e029401481970096006416790150d361a743cd879d0d5e1a9c040805f089e11cc251909d1ce13f2e24080811f961abc358879b0f3a1a6c348803907f2001a860c2cf009a43046c78c9319fa075c0528251219b0aac7b350c1809a432c167819706ea43340eb82890dce1e3486050cf991605dc64050cd809a34346a782ab018e05dc14386c5029d432e0cf812f1fbd01b685c806d2193366471786dd9cc2012c1ba82d703ae1b7235fc04b018e05cc0a7406da1721afc6cb8cb700da0ec2863c61b218b166400a500d88ce12da34fc0a5024e05cc82a901480db38ac12880a5059e0144058900d024a04bc6ab90150d3e1e3437c82fb054e0724036500d9c56067c08d80c91aae006409080b104a200a40cb804b059e39cc05280510a16141c7368e75090202047e286af054e1e6c038869b0072107c20e8e7108ce39a2378c7810de11afe35f83b08dbb0a24373878d0db91b8e0c980a503ae00a402682cf00a2049c80a869b0d3e1e6c3c686af0dc61b340408285037a06d415384a902e240346d44fc7824e05cc360d07703691afe02682cf21721afc0eb86c1024a04bc860878d0dce0a241ba8c931a7e40147ee8fc6a1830b3c36ec6dd1f8f00a41a090991f8d401605290148d83075c0cf804d059e046c090800f0022031406980c90d82324c69f80a504a200648609005050a0cd415382a9068204ac6c688cd042e430e2c6861aa183066c6d685071b5540160eb8029009a1b9c372878d0f3a1a4c34f86dd0d62001c01c900501020fe42de84730826369a360c0b1214205c40e746bf8162013416790b9195e363c01380a5032e0dd43608125025e353c12d8019018e00d434d879b0d7e1b8c0a7817121451b060cf811b0192353c12d8019018a0dd40cb80a5004e02c402682cf217e05c40a786c30d821e343ce869f0d6200e40408473094e12ec72450bf8162073a85ec19f026a046a85dc2d720d7012c0eb837505121b943ce871f032e0d0483550b9a15e0ec2375c09f055605d437550b7818a032485090b5a16a05d40b98cf4a16b340c0bb8d448dd701341ba82890dd61d4435690a100020172859c2cf216141e6373878d0dba00a41679078a163)) (q (ReplayFast.packedGroup 6 0x1b160a786c5051143563ca86ad0f0e075c165806d1a8a401434d8fef20420884142828906760a9c1b981ab1f7e411a869c11b001e085c10882770b5e186c49350d19eb6085a863c4970add1e7e35186950f3d42ae09b90051ae5428e0529005006a00746b3505f814a0b2c154900a8dbb049484746b18dba1b9a201c3b508051ab635680ad0f0e01b43ca8c9d1bc21ac46df86e51bcd1ac60eb82cb05520a14373901d04420cec35890d11a891ab63c381d7059601b485190c71a06327415582850dce417c80e86ad04420cec85590d1826243260d58fdea157340c85a90ab1a89431e0eb82cb215e320415582850dce417c80e86ad04420cec8658c81219e42ac64550c18dbe1c3c1b54d07809a3d9c3c482ab1a0d42ae00f805ca1471e1c85190ab193a42e605790b38262010a855c1d7009a3fdc1538788a1471e1c3ca8c9d03ae42860268fc70f1142760cc908d89021ada839c00f01a60cd410b507185de025a742c04d0f111e1e3ca8dc50f0e3a1412382551c9e37e483881251ee541c60548191059640346868175036a1b2c8099009055601740018284a01b02bc02246ab8d563fc636781b48f0f1e546e280a91fe232bc3c3802701520644165804d025a3d9c6fc90511a9e41c41539073003a38ec80681710e6202d47248e41007a41d634d86a10e6e1b3c25481bca01b04b401380a91fd206d423986cd201a406401e500d9c824032839c02701520b2c0268035208a1a6c35081710e6e1b3c39881bd016a12a472450718596013417d87890df2000c833d019006941460c8817300324112821c0b51c97119c0384e41883e392c7278e41204b13b42d89023877e0fc2806ce49016a4032805c1d500360a1483980349fe31e546e280a91fe21e1e686817505560b2c026878700061e22800c02103aa017482182849fe340540928ff1027e392a7f8cdc5015206441658d4f02e606d4368869505f63f1e1538187204d3f0e1538171204d3d9e02682a91ecd3dc609580349ecf07543c44e8584b632ba5d6c3c5078619823cfc0b1039242043984795875a01b2358c2cb05520094251c1d5065a0a140fb86d50dcd01b6036833b0d62128c3ca46f5816e04ec02046a782ee1bda251c4a30761158e1668249094b027c01082af0f0d128e358824f00da1ac43538d97094a344404f8e67032e012c1668029215e32dc00b84a30db63f442b190130d461adc700803908e618bc253805f1ce2113c84e44a39cce344465b8017033e027c166833b0442089c0e8800503a638043178787054e128c6ab812f0192047433e83550cbe19741988211020a085c13b85b108de186c73484ef0a1612cc7368e71083a11745d644a3813e065c02582cd005204ac2518fc3200918be0cf817102ee355c09780c91ecd158e04f8fef0dea0b3415782fa8947005c04f81970f3e1a6c34e90952026054402f866d0c5e158c2518f7c8f3f00e47e38e728d4f1ac416684a500da0cec0eb86a719fa0aac3cf82848d4f075c16686a70f3f1b9c80e824f04411b7680e907c8d4f0a24142837505563472252c6b10d4e129474286dd1b31129635386b100da12946cb8e67196e065c3cf8dc90d3e355c7b881331ce53dc6096833b1cce029412882cd1fe2088400181d3208a00d470081710d463dc434a82a721653fc673380a504a21b7c7e88fef0d9e1a8c37a81b520da42cc0b88e01054e3dc23cfc0a504a2399c0cb804b059a0144014833b0f3e0494085812f1aae401434d8fef0e6e0884113847303a216f43178e79218e18d23cfc19f0d5e355c85f817102561e7a7f3c2a704213f1e23985bd07f639b428584168f3f00640638e67032e401434d869d212a1aec3cec1510a8603a2371d0051aae1abe0c190be894b1ac416686a7005201b419d804d03ae1e7c3718cc51b3a373c12880a503221a7c83e8d610db61b7c7e890090d9e1a8c35b82850552383435782a71ee205c409680a50f3a00f40db80b5094a3ada371c1d7059a0cec371825119260dd4852828920121c7a371c1d7009a0b34014833b20fa1b6c36f8fd120121b3c144828506ea0a9c1548c931b12363405286e3032634fc35b8fc71fc304cc6d54fc781923dc40b881bb0abe36ac82e8dac9ee303248128f679ee21e8e08e867d06a91e7e0eb82cd06761e8c662825120fa1b6c7e890090d460a141538ff70f3e35823d1c33b2132075c166907d0db63f4480486a305120a141ba82a719263fdc69f879f82564012353c6b100da0cec35387959d0a366473082d506ea065c0eb86c78f3e0a22353c6a70d6201b419d86c71b92093c0548d9703220b3480a81250262355c0b980c70f1606d40e8800303a61b343688e010d7a1a540738721865242aa363c2cd015e075c3638d9d1b12064c054824f20fa407480190a88d8f093c36346f7818e1e02363c1d7059a41f436d900905120a141ba82a71b9e409c0c88171202a04943c546b180da0cec6c78e351c5638bc1ba82d50d62343415582870dd21c8c85246b19b1e38d40cb8e2b05aa0dd4717806d067601443588caf014a1bdc6e2839b0f2a1c8438f8d4f0e1a40240648289050e074400281d5054e00543638df902e2428c03a80b5211a0ca4096825b06d51bde6c7819706ea1e8c37b81831a9d1bde6c78375032e1bdc3d1c0b105aa428c3cfc6e90e460e6a37bcd8f018e) (q (ReplayFast.packedGroup 6 0x93c0d581910152012c0148391067e40540988d57018e05cc0da86cd0d961b44364901d1fda1a5439b86bf05f611cc1bc80970e320bbc3788e79056a009407543d7837a0f5c04c80a51faa32da1ebc06d03421e1c0de8d97215e0f5c6888795033239d469686e291cf126483c46e3849e32dc00b80350d3a1aec809869b1fde0b34371822103a200140e98e0111ce355c064905d1ce5239e65b801702ee039c02e8329054e084410b82770b623d647b08e691ce2108447347958f2a34b609b8e728f2b00a4166804b049e32dc00b80350d361cdc2398fef212a06843718221044e00142de8795023a004406484191aae39b40bb8477090205447388e750a463d523cac7951cea1204736850b1ce51e562de84730a2239b424190791cf11b8e65b8017006a1a8c34a869d0d760cec08d90cb018a355c0bb80e7065a1e5470043d7837a1e1c6cb90af196e01b40d0805101621b8c0cc8e750f3a0f5c73c479f86a20d2433043d78c8235ac73840eb867e0d0c36986bb0052074c19681fb04461a44075858107ae16fc26283bd877a1ca23cec2ef1ead1e6e24a8d2c8f2b0ca419d835b2102434a371c2cd049e1b8c0978d570f3e4012371c1a10dc61abc85f869b0d3a355c0b890950d76031c00c879c880b1b8420246a980ba039c35e86a88f130ca40e882108d5b164c2f64627a0fe39c43728e76837b1e1c0eb81bd0556027c026824f0f1106f63c3806d0f3633f412781bd024a189c356812d202a324a313c125034202c43578d3f025612a60218c92837b1e1c3cd824f19fa075c0368795036202a40de81951b5a12a46498d670c4d35ae245909e9acf03247f0905d1b55189e0de818f049e075c054804d0f120a9c1668d3f200a1a6c7f7902120fa0a2419d83731f7e06c482344a9815e42cc85041bd8152093c7b38d8d03ae01343c482a70c4e324c0de8d3f1ae202d46d48d6b1b5e00d401e8dab003a107c6d290251b4d06f605482cd0052006480290450d361a840b887370d9e1cc40de80b5095236a2313c24f03ae02a40268789054e01441668029015e409c8548171203a3fa480384730356025c31382ef1b611e563cd87951b1134be24585729a5b144420b479b809a1e1c166802900da379405481910f36093c6978125025234ac67a81ab0192046c08e905d0676142c696907d20be34a2697c24f032206ac6b38c810d3e33d4697817121c204cc6954d67849e06ac0c881b11a5e05c485a813121c134be12780a9059a00a47f481b508e61b3480e90070b7a189c83c8d2e8f3737943c3806d1d0a42e40968251032202a40eb804d1ace1e241538d71010a022405a8d731ad61e6c01a803d003a107c0648d750266047482e850b1dc935d67688f011dc60efc86d4d7384a2075c16680c91dfa04cc08d90e1067605c43c54d7184a202a416680290e6201c40b88fe9036a411423986cd003a406480e803d200e0fec2de84a70c4e35c423390791da935c6767856f1dc135ae054804d059a00a483a4d6784a2064405481d7009a0b34014869f0f120a9c6b380b51ae235cc3cd8d7520ea35aa3cdc04d059a00a43cd4d6780a21cc403881711fd241146bb801d08ce359a85cc191015201341668029049e42e4092812919b6322c0d580c90236047482e833b0a16337483e905f19a142e61278191035642e40b88173191643840998cdaa1c3032408d810106760ca486fd0c120f942e612780a9059a00a47f481b508e61b3480e90070b7a189c83c8ce09d0b42e40578787049e3a12800c2ad2001437618883788f0f363c3c38e2aa1b7144420850d9816a0b4c0eb8029003a3a2c2338071054e0a143b586e7201216f480c90571e7e00f41fd8e8ea14702c425d4d6b8132022401e90a3083e35ac86bc3bf0a06104286ac3bf07d9433600983ee8d5b1ab46c450ab88f242ac0d78e96a15711cc23d909d812e0bbc74d507f88f241fc0d78e74a0ff11cc23d809705de39e2329c71b0ca541e6177863c9d0b37943c381d7036241e40548e84a0e33dec1084d7788e635c423c847b1aea35dc0d790709fe33fc43744f618c3616342cd82169bcb1e1c12786ac9a0f0a9c03846ad8f0e075c165806d0d5a02946f28d071a060aac00b82850dce40646f180349a0f3794356878700da341c09781a1014a075c01482cb009a41fc69590cb01920cec08e905d20fa142c6968fd1213a34a26f3c50d1ec1341e6f286ad0f0e341c6f382ab026e34aa6f3c12503ae0b2c14286e7203242aa683cde50d5a1e1c0eb907f19ea341c19d907d1fa21a8c6f390049a0f1e1c0eb86ad20fe37946f38d06a0ff0294165804d2199379e0958cf49a0f01b43c381a1014a00b40eb82cb009a1e2468382a7055633d4802811b0d36003c06990731fde0cd4110821121a609dc1ad85af0c3622ea6f2c6ad014a1e1c165806d0f2a379c6f1c04d0256351409280291bc606ac064811b023a417419d850b1bca41f46ec819920bf3f448464de78f2a1ab4052878700da417c6df90d50356435c86c80c902360cec83e8fd10d4600d46f3801d00ce375483f8de2a1af032482f8dbf014a0b2c86b90d98266378a86bc1ab00a2075c08d811d06760d441a4907d0db63f4480486a3050a00d401e82a7003a01c46ea8467175a378400a841f1eb6378c27f8dd89bcf00d400e8dd51bc6379c2d884ed07e9) (ReplayFast.packedGroup 6 0x415c239819f026a025c1c687b6893f127c813469f849641f224fc303205903ae0b880eb00fd0a1e85990b484fb065c0c88dce81d701b416981d705fe03ac68e815586ea065c1a086c681d741048138ca5198a092c84d407f9c5601b46c780eb195e01fc68681550d3e37140c8828705c2026c00b8027009641140da82470d9a1b2c36782592032404c7f68df9006e017402f82a7093e1ad413e86bf1a9e0c2c36e80c11c91127e2278473093e392406084b68d3f01b41d48154850f05d41d48dc482ab03ac657807f1a1a026c7158d8f1c6a0b541ba8155050e1a7c6e2428781d632bc7158e3505aa01fc686809b02aa40046fc80171b1e053c34d80370f3a091c352805f00ba0a9c1438d4f0dba39242278197004e012c036871d08e61ad438fc7230f351c7605e84b48dbb10847208e3a850f053c35c80c70d4e1e2407341559b1e38ac0758caf00fe343404d801700da05d40bb8dc51a9e1c7401a81551b1e34340bb8d4f048e01b40ba8dc5017a38ac71a837505aa1e6c38f9009050e0a9c18541559c6a009c3cd8e35032e0dd416a804b0e3e1c8c7f690090d6a0a2436e80050a46055238ec1751b8a05dc6a78e350d361c743cdd0a50f0f0cec86546dd85c6394423d84851c923cec726407f80da0eac6c78e2b00fe371471a879b01d632bc051878a80ff1e6c36e824700da03ac6578e2b1b1e32ec0c18d4f00321e1c063814f0f021ae40e881d501ce01fc6fc479b8dba01b40758caf02e21e6a65dc0eb195e1b74036879ba08209646fc46dd80da03ac6578d8f1c561e546e280a30f361b743cec14f0d3600d400080030f01053e1ba82d5212a40840a7800505111e6e05180b302e241046fc8731054e402c16a86dc829f0dd40cb814e8f2b0ebc036478b85aa0dd434f4787875238d2390c3291fcd03ae0758247209201b2371c3a1012d1aae30d865d03be163419a821487731aac02e40eb80da363c71583b91b8a03ac36ec3ab1c691b4617081af210d1b0e0d7879c8d83040c08480cd06651af631e863b067f164c30d40eb85aa0dd40758d0d02ea027434f40eb8a021b443608375018e1afc19f87810d8637e40e880030d7a09a407546d182e61b060988d4e8d3f06443604683876a10021dcc06d07520ee2280c0b900850ee67158d8f00da38d41dc8d0d0a0237e4313c269205914060ea86a721590ee609a8e2b1b1e38d40368f751f9637e419f8d4f06063fda19fc1d505aa031c01287811f86128a075c0e700ff0afc194821080db01b40758e2f1b32398401482d3009601fc092833f19764264096812b1b963a546ad81a10d5e432c0648d170676417408e809b20fa3a5c2858fd103324234747433f824a0cfc04c8042867f04947178e6105a640c468b86dd0c4e372a03fc0eb1b323984717806d0d3e32ec84c83b91b96064403f85631a2d01fe05181910356012c169802900fe02d474990511ab63a5406481330236047419d833f203d01fe02880a3032206ac02582d3005201fc74786d10e6e1a6c01a803d21b2107c749407f80a2028c0c8804b05a600a42808e9321b2020401a8e9b0d3601fc39b4501814606440d5804b05a600a482890ab1ab61adc0648fd120fa0cec28081228777032409143b99cc2075c02582d300521b8c04c80a701363a4c68b805101023a6c3908e8f0b7e1dac80382a70db63fdc8048d5b0512031c00c83770d223d641dd83b91d2e192c34186970e511c8624490a28dc7075c02580290dc6345c00b80350d361a747f790130d7641f419d90cb1ab6031c0bb868f01d2017c1d984e1089e0f541f68e8a8dc706ac0eb82d30052014405886e30b7a1c8474b879d0f363a6c2df8e8e8e4302c4028804b03321c84239848521391c8682b873720121a6c1428035054e00647fb8d5a8dc70b4c3b59007054e3f447fb86a31ab6006401a407f85a601fc24290d91d2e00d43cd869b0b7a3fbc80340818356020234fc0eb215e398434f80990dc6010a34fc69f0dc704e474a46d188e6120c84e469f9c5e36646e582d3202a345c313c1752002381c023826d1d3114062858e94867f11dc23c8e8f0a223a5a0dec025065a039a075c06d0f0e00a416681bd1b2e012c12780eb024a0cfc65b80a5025a04ac6e48e731aae068435790cb0192344419d83510692047482e80170a02142c73a86611cda066424086b70e6e39dc7e8869b044200e40e9841d1c0239a42d784ed07af2eb41f8433f824a093c6cb804b059a00a436e8dc9015206440948d571ce603240d5811d02364174285833b1cea39b424086b71fa2088473b81d31ee63802075c787037a093c6cb806d07ae37240c880eb196e0cfc6888563802e05d4822433f80520b34025824f0152064434f8d570ac60cfc7384563819239cc099905d1cea11e4831433f815202d419f8171036a4114368801d0d2a39a417d84671a0d0cfe05a873100de0a9c23382fb1cd21be400e906681d737246cb81910152093c16681ab01d605d40da85630d9a1b44700870d0d2a0cfc3c5836b03a21c8219fcd971b9202a40c88175036a1b3435e86cb2026189c19d833e8c4f04e4739433f9b2e37240ba80a9023603140648d57003e017c2a780e881d70b340c880a9009600a46888051015e03ac19f81311aae05cc0da878b0d92074c39b86271c010cfe80a8d1081d734440578051059a)))) (q (q (ReplayFast.packedGroup 6 0x65c84d8d1c832f409c1818fca829f075c66280e786ea0d04358828880bf35840b98dce800301b41d58000800b06442b14001829e00046cb807f00da399c16b819704a60d041148e011cee09ac00282d704a60d041148e01032e031c00c80350d361a7484a8fef202608840e880e71a2205dc02f40e784a6006401a869d0d76031c15f9041042205c419480e6800b355c1438d11002e00d434d869d212a3fbc8098221000a0ddc02fc1510a8a017a1bbc1751b9218bc865428785ae094c1a082291c020afc8208ff702e2372482281b500061b3413ed01d044108a60e9906d1fba08820a7c06d0756053a0dbc4970825066618a8332829f01b40008cb700fe053c1258228829f00040368cb700fe0664036800100fe365c73381b71c0209a468880b9205a37240ba814e836f0d0416b81d304421b7c38780b9036d06660cc8cb684533d2470041f7818e06f20ccce67017206640fb8e0104d241920fbc34105ae074c11086df0e1e06de1b5832d2166355a0ccc0b906020bfc7e590270392420c0c3400180da0eac00040e984d60c2a01ec1ab012d0006000803d00da01fc0748d9d04a633f400b80350d363fbc36340e99b3a03a412981931b12066434d906d006a363400c9041030634fa0ccc2d303ae3fbc810907d07260a22074cd9d01d2362412980b305a6075c1a0907d0db61b7c80486cf050a429c0da40e99b3a0b4c0eb8253068241f436d8fd120121a8c1428035054e00647fb8d3e807b000403f82d3009a00a403680e9016602f4060827d007a34746e78eb7002e094c82880351ac23ae434d80c90266417439b84791d75052e00b842108ba00dc827805e807b09f416981d706ea0a24129803c81d3000403f825301d1051e0d6811a81d3000403f82d303ae0134014806d036e065c13e81991a3a005c01a869b0d3a3fbc81090130d7641f414482850676051c0a582ad2196017c3478e0d1ac2113c1d980e909c20f5475683f30b623af20ccc19704fa066416981d7009a00a40fb8ff71ac2031c00c80350d361a747f790210d1e1aec83e90070512161c33a8377028e03a426287850f4a3e7a0dbc07f00020b4c0eb804d00520a1c01e828906ea0ddc68e8017006a1a6c34e86a11fde1cdc80986bb0d9e41f48038473067619d41148d612196373c0ba805f036e113c25084b91d6d08a684a8228807b0b4c02680290dce402480c901d20ae00d401e900708e6007400b83fb0b7a348c2b78d28850f01b403f8001050e0b4c0fb83bd1b9e1cc40b882d3009a00a40da90450d9a1b2400e9019203a1cdc756803d200e11cc1fd85bd0ade3ac21dec05105a6075c0268029033e3fdc6b080c7003200d434d8fef0e6e1a3c803847307660ffc04b8eb105c61b6475f8511090a3aea143c2d303ae013401483750f3a0a240b886e72012410480c901d20ae41b401a803d200e11cc00e83fb0b7a38442b78e148453031c0bb868f02a2017c074858707fe132c1ea83bc83ef0a9c15f900b1c19000603683ab0001053e1349083030a1aac49e40eb8b1a16ca062c24b1b7d000603f82d303ae0134014806d018a02e405980bd0182324c6628c9d190209f466c837502ea41dc3628289029e06dc00090090d4a415c250805e818b01fc16981d7009a00a403680c51b3a324c0758d8903260a1c67e81f7068206d436686c90d9e407439b822908e616f43c18f431b6107de0eb817102f634fc06490830262091c13481011b1a0ca41a08021055a07dc1b5870f0dad0a1e0758d8903260b4c0eb90a9203a0a1c1a0869e81d70b4c0758171093e33f480086271b19127e0c18d3f068204d48168f75048e363483e832d21810a1e6c68f471b5d03ae16981d7050e33f409a8f751b1a0ab4075428785a6075c82090271b1a0a9c075c24b050a0d0435840c580fe0b4c0eb806d01d6031413e8287093e331464e83750f02053c83b80010d4a06dc2a5805e893f0b4c800849f1e92383224fc2d32002075c35386dd02623dd43c58dbe850f016416981d702e205d485a8c9d1b9e0dd414486e70daa42dc09890831eea04041238dbf0652008415681f6818b0b4c0eb8153018a33141ba86a70d960a22062c2d32002127c16981d706ea1e043538289018a1b9c80e8135217a3dd419d8d4920fa091c37a415380b20b4c0eb817102ee054c66290cf06ea0a2438f86e882a742ec6b086f50276091c0cf90e081d701fc16981d7009a00a403680eb050e09f438e8cc5190232741ba805120ee0a240db86e920123fcc82b815308e6148c2ac8cdd035a15b404b8cd105c6120c670471d8e3a34743c58d028e3b01fc859827d0e3a373c16981d71fe23f1c142471d85a6075c1ba87810512031c373901d0e3a1b763c58d44850f03ac03f82d303ae0a1c66283750f020a2406386cb8dd21c7c645428780da01fc143902d04de3af224fc6271c190a1e16981d706ea0a24373901d0d9640b2075c07f05a6075c026802901d6127c13e8287198a32041ba80510512402482b8473012e06b466e84850d7a3382143c6dd050d1c7636590828dbb1b746e781732166358236ec171204e0a9c02281d705a60a14373901d0d97091c363c34120f9127e075817100fe0b4c0eb804d0052127c6628c8106ea065c02882892012415c2399092893f01fc16981d7009a00a4036849f1a3a0dd40cb82892012) (q (ReplayFast.packedGroup 6 0x211e127825b196921063d0878e8a1f135c28783cb0cc120ce26a83fe9047160c2d448018c8a1f6e34b879680bb413c02e47c380aa0b9c04b428381ae3eb20ebc2ab03ae0a0a3dbc5950f5719ec330479d8112021c31d479b860e01a4162479585960bec7fe82828f17069406881228f13125420b46c7891e1b1a3c3c3871f091e0e30483910f0309ec1c447498e961eac3a487690c46181c3a3c64d0d0d1cde05980708e4b0e7418e83888e4701ac0c6471f85c20e9a38ec4991e851bde2578f7c8deb16042d246e98b861b9e3a787588dbb160480746d981f20cd236bc4d50a751b5606581668da3188c34446cf872240d2365c65b0b651b2626784ee8d8f0f1c20946c58b461afe3ab876e8d7701ac16446b983da0cca35bc6970c951ac623286a787820fb2027c04f10cd1a9632e85b88ceb133c278404f809e0b4e3c88404809f19d442e876d009e0b4c43243f9862e0e3a027c67510ba1d1c3ad83f90cca012442b85491082013c27a83d30a96168c34088330afe1e5c34b88230bea12bc321861f0c2a11942308d32809f012c02784bf099e133442788470d3f15842984691899e13d233ac67510ad1a3e10783368ceb0fe433a85491081161e332858d087614e42c386148ceb15042a5884f1066194e267862f87d613d2313c4cd09e5176610683388b0f187c2b6c5570d0d156632d85b307860fb2288c4cd09e1132e0b084b9887614fa1fcc3f91082152442b43f987f212e43ed44c587d616e225cc54d10ad12a6149838e8947188c30544a18b1a185224fc7930d01121621d8538880b199434043ff82c214ea1fdc59100290fe607f80fb10020d9c3e143f3841206621eac5910b1e00521dec4cf0a710e6e07f833687270a4c30b43778b1a16d21bac31707110d0e188837e85ab076c14f42d3809e0134142428981fe0ce2143c7930edd0a162c1860c83ef0b9c1c39032837b0144058809683673e1c04b80510311065e3b1872882ab068c05f908482a7164c30a40e78d6e1c941cd40c585c6123431c40bd8ace020626a853880ff0694068816680fb035c18b816680f702e40aa406d8236048c283814280c3032c0ce817d02cd017e10c821306320cd2012c0a100461174030400782ce05ac06c8538800301b40008025000e32dc1d7812d1b9100be1858095096d0096000812500da01ec012809900fa01fc01780310146029c04d83af1b1237846818051018a017c6e780c905c2020401e81ab1bd2122408d811d1bb20cec27c85bf080a41f203fc0250132000409284a900fe009403e8079013201ec000812500da054c07381bd193a02f404e81b305c232040cb8051019206ac368811b023a337419d84f920fa1b7c3a685290ac906f60128099200600020a9c07f004a0004092806d0a0232740558cd881cf0264092804301cd009600080250f2a054c0968d8882a71e54012807b0002054c000807b004a1e54096805f1b9d06ee2cd90c482a70b4c129812d1bc5054600880cd019e10640a7c5d90bbe1982062c12b025a351202fc2530189009603d82d303ae00a40268001024a01b403f8025192632740c880e700be030405e82e119b603240d5905d0236047466e833b0a16334424090570d6e40247e8828520fa0a9c123830a80bf064416981d7005201340928cd900be331466d80c90356417408e8cdd09f211e42bc90570e6e1ad480486c90e9a0a242b281490375017e0c881d70052049402f847908ee337466880c9035a144408e40e7993a04a464540c585a6053a03fc07b000201b403f8c93075202f616981d7018901fe05e900280f700040128caf0f2a04b46e2407787960f24330405f809a0b541ba8fea804b01b40008007824a1402000c06d0002001c0128cb701460ebc6e44025800e000403b807900f601fc036879502a637246cb80291aae3d2406381731c02074c01281f70d7242547f7868f0d7e0544265824b03a60884111858706260d041a1865306f1001e000806d00be028c00383af1b11001e000805f0136028c03d807f00da001c68180e707523472073c253029d001e02f807f00da094c1d580070002017c051807f03ae01ec0de80e71b9d06f60eb8ff7054e0a14373901d0f0e41f2003c00100be01fc036800704a60b8402880a70146075c03b807b013200a41d48d451bc2031c00c81ab0102422c6f48dd90b7e401c3b586db054e1a441da8e4b1ba900ee5d683ec800f000402f80a7014601fc0eb807700f201ec014806d0f2a373c6a28de106ea031c00c82890d8a1b9c0b89019203a001c82083b31b7e093401d900707f216f479c8dd880bf000403f806d00be06f46494229891a18f20dec1bd075636720dec1531a7e3d246c68341065a092c86f405f80da0eac02f4197848e092c8328ca482ab09bc022405f80be01fc0eb800100f603140a9c099216503160aa8cc480bf01fc0eb800100ee01ec04c806d00be03143ca815320d635846e780c701563adc7a48e0d0496075c0148025094606f415386b900e23fbc3478467200e0ecc75685bd1e720ed4758415382a6031c3c08d1d013a373a0a9cd45013a33d20a7c1d701cd031666286f71915017e0b8805f029e42d4820815302e603120a9c24b1a91053e02f824702e2054c0a7902d1901053e1239041205a092c652405f829e075c073805e829f053c0b88153026a) (ReplayFast.packedGroup 6 0x13d2758c29f012a111a756c1610a793a6e0b0853b0cbe0e3a74cc08701120a7c00984469d2f126474ac2e9012d3a4e24a90d69d1f19641c44e8b83ea0ad2742c1611c5d3a0618e83549cf307cc2d24e7783e21bd273ac2df048539ce0ec82409ce319742f64e6d862e0e2a6c5c25d1f7533fe09083bb028532ee67f8cbb1b1539a633e867b0829376620f8dd89ccf18943118bdc9cc319ec2c585e69ca333ac6e4cdc91de5017600b805c9c9b16ac725ccdd0c8939260e982d704413906057806e9c77032409881029c6b076c1094e2f899e14ea715c1a90da938563308bad1c23165c00a4e0d8cca3c9c3434e07877e3cca0dbc5cf036d38060f08f828df70b5c1a086fa80bb026c02e80349bf304b405180348a6b124429a85709bd3166421c86149bcb0064052803486a7015c1a9834b03ca19841e780148c6f076412246358c6a025431b4de385260b0a374c5810dea189437441fb83a608840fd86db8da61b6a6f0c17b077302741dc4cff82f605cc67f4dd99d9a10847764dd58b66374632d84f4993f148428f8c9b899a13d264ccc99193e106c64d4dcf8fb6190a39ac6250b81108e39a84229b97107476e4dc9883e3c2a6e2c58b0b6932fe65f8cb48e6b1cd43cc4dbf8bfe17f42c585b88bdf16042d145eb8bde19542f54daf802e3fd2647c4cd0c5d32263328686990f10ec30a4c7f80d611c263ec3b7085931ee63e8c8918f605d46434c7d98fa31fc0bb8c8e98fb05ec0b98c7c9b5b07d42d54dab898213ea200c69b0e5a1002124c249049a32f26d4c1cf1a8d369e77b85bf1e3532fe1248cbe9b4b05840c34da3841e1a9635283329b43162c2f64d9f8c22184c2f34d9d8cb6197c0f54d99854a0c741c54d97801a004c79084f29b2b3d742094d918c62164c2f34d8f85d641ea6c6c465088b0f042224d8983263f8a6c3c1e5047935de058817f0e6135d626b8d73879e19826b8c0cd063204026b5c0831acf0f0400a412f825e04726b1c1810da9358621980bc9ab70514214853c9aaf05141bd4d4f9a9e355c43e80e11349355e06e80e511f5353e45b895d01be2bca6a4c11d0012025a6a2c23f0016025a6a1c4cd1a7f19f43304d3d87ba34b62c185a29a5306843e14d2380e2062268fc43b08dd1a9e35385b29a3b19f428a4d17886a11b2686c6230d8b160c36286069a0f0c6c07b83369a0b188c4118d038b061d643a886069a0318842c2860699fb01ac1624cfb80ae015419f4cf585e61912670c6450dea33763ab877c99b7014402a82c699a3014402a820f058d331610482c0830b014402981c9030932563a184fc901b023c041805700a22032648c5491085216625586429027015c029853c9013155c29e47f98c32186c2c9863c8feb3c9434447df80a2014c40a47d18cba0cca3a0c7410f321a023e3c5530a8e20aa3ddc75f0e051c5e2c185a48d4709fc304414d80ae014c0a6433d867a1a8c3d980e50f751a8e06f80dd0ff10cf63d787c701c21f420a6c4cf0a7d038e046808b067a204c07186a3074e05321b8c01700690536004808b02360494028805500a61f7c40783131012365467d837b0e2e1c04383814d01b6432c09883b11b0e324404e80170ce20d1412987ed006a0c0c35087f50e1e0ab41978370829b014c004808b0236053409b8da0901300240458123029220222e4c5c90cc120262b188528d47038c351833c8fa71a5c32147c984fe0dfc30487118ed21c62351c395101d053602880530e221a8a071c0e30116204c19e808d074e05342a387c8829b150442c40e38012022c08d80e3024604dc099856310260cf4047808d01060144029880b0fa6212440e8395074e12ec38884af1b3d038e04580090246158c409833d011a053407187d3074e022c00481230ac6202c1ca805119b6358c0bb8d1e8e2333146a181771a011a8e6688d8681c7022c0048123029a1444409833d02360494028805319ba42f4670814919ea20246a08cff192a0394071809b19fa0dac01a87110d4533f6046800b00a6091c129823d1b2133d6670866b062605241ca837b19e7127c38b4ce18f921f64047808b00ae014c1d6909f19e53376045814d10260cf4047808d00ae014c67083a7213e33743ec8cf3872a156c7624ce18f9233760a4805100a635046c5817b19fd0536045808d074e0532406c4bb08d90536004808b0246158c0a6884910260cf440688598fb2023c046805700aa014c0a486bd0c320e5442c86231b450536004808b023604c4865812310260cf40a6854d0f9105362b1805100a605341ca87d31b4237440ba8d1e8ac7015c029904a829b04941ca805119b605346e88d1f19920d7c2b14cdb80a6368240cc017006e413c3b8481583920622409c05100a61814403d0cb031518160288053031114be028805303150cf640388190cd6201c047808d0116015c02a8053074e427c35e88150a7a186440988170ab6188c7408ec91b763c143438605067a14bc3b387a699b3023c04184ba99a334f40bd8cfa998b05cc0ba8cf2997705dc6824cb785ca078411f4caf85be076412e823e88ff079c0f48660880f11fc1db85bf080d329616b819b0d65327605982bb00e1324e0d3838702cd322e33686889903068c04b4867892e105a432c2dd057221760ed829c90af00443db8f210205211e4238cbf04a638ca427c0b70081))) (q (ReplayFast.packedGroup 6 0x272e5008e852172272c7c1d15d133715342a5899a9397015c21b8f830a9a0fac8b389cb1f5218944c687970fa712bc3e951678b1616cc2f9836512793e0e00a8591098a08047c14a0194023d5c5008c70a2c7156c8014f578a823192500cf571402458c1e985411532457c62e51639eae0d6c1b3854113722d7c48891618e4a0e7407d8e0109ea195c7404a019eae2ffc1f5835b06ca0d9c50084f509de43bc2dc85b322c21134009821104d6458c8b2c54116bd458e18e839d1a860ec409b851ea2c30fac04a8089090e3f2c23887250e6203ec4664a0187d6015c32d84d10b72113404a8fcb0e4a28041008f20a1df0fac27a865d0b220f3c8a1844d0196024c243914502d13d5e7ab8c69154243bc1e9915fa18a36b2877d0ef089a0f3427a84ef06ce04cc48c50ef812643bc27a835b06ce2d9c48c90d901e203ec0b450ef8cae197c1ad8b670e4a0e748774f57a2be1124225809500260a7c7ab515f87d6457c226801300220f341e784f5098a16cc1ad821116ce09ac86c839d076206740be8168a2bf0fac04a8fcb1eaf1c947ab4bff8a9615045ff49b98a9a15044dc515d980e154c4e04c3d8ab630f25fdc54b0a822fea8add15b0a8a1504604515b98b2152c60051598ca20cba8abc0fb0a3d45568708388a2a7454c2a08c8b18dd454e6458c62a2a319ec2cb8660a29f317c2a08c6aa29b02cc398514b8ac2156c6235149937631642a389c2937715042a689baa28f2b8c2a28b04a263196c32b9130a28b015c00a83c108e2060427a5143871e0e2c173829ea2832c1c2a08b0ea27f44fc4ad8547160944fe2a0854d12b144f61b388c8a2770d6c89ccb630a822d724fec35b06ca27f289bc5a5226b3ca43405133863a350a898c2390be144be2b08c42a25b19741c445a98e021d5c197911d0b5144ae1ac8b46a23f133c88f512986b62d0a893c591040216d2892cff708e1448e33c8660a24308bc2cb81eaa23f13bc1e083eea23b0f4c06d84f4a2372c542a68962933b44644ce854b138544662a9854d1811265e88c854b0a9a265a88ccc030aa626f288bd11715c6154c4ad51178a9615344aa4c8b8c5a34047e78c8a9f973f2c14f5115969215045a54a839506150454249a1934215042a389a29343307c2a689a0a227181c7e78c88a22334047e79100a21f130462051038aa2440a886c361116d442e0e4818ca2130d6c5a04fcb8b223f2a883c5430a92315a882c0db065d440e2a1854913694406316866d0d0d43fe1ad8a66a1fb0d6c5ad50fb86b6299287cc39d21af08d486b50f793d20d7c55c50f58a86152458250f38a86153c2a48bf8a1e30254009829ea1df38041aa50ed8aba1a1a875c54912dd43a63cb87630b813f562c2862d1fa90fee1fd85b4a1cf0d6c5a54d29a17210cc0b08e9b0a76196c32f8f79071616e4232818920ce34a268ec4d51a394396392839d21c1419e033818920ce062a871c62d163d43867008e80a1b70d6c5a64eb186b62cf2534c35b14d135ce1e68d729d333ac474c81610312062c0e48104a1b30c741ce838aa1af19ec7404eb1801e00447584991a1a6435c4c8854b1345435e2a6855317cd434e2a785490aa22652867c20b058543167948404a1830f3c2ce50bf9a3a044c29050bd84f2390416450bb828a1b5a85cc4dd02ca14ea85bc31d0f6d42d61e3848f088d42be32f838aa15b121c25d50ab8cf217c2854c30304e5429e02b8f2109de13c41e08ef981ea0052628cc6518a22f8477c8c78a14b2c848228b1c9e673ccc68050a386ca24b2850c36514014276226848708e1426631190958ac23832846c011089930f62ae8c3ca10b0aec1d850838ede1d5c696504f8122024c82750818022041277cc6251df141fe0078faca0f7244c1ac8b60a0ef0c0c164507589ae0052839d021162941b62d985b9041617f2835c7510ef1419e0e38104a0cb05640c4506386b62d7a82fc24b0b85415e0f481db0b69414633d8354a09f0a94009844ca08f0f4c2d950458c4a3ee2819c1a501a205a2818c0bf09754096249863aa0431504586501f9aea1132807c76d20171dec3215007895e190a802c30304160b2277cc5611df1400e33686250d0d39e62c18e78a00312bc56d4ffd84ee0ae413a4ef987fa3be27fac625186930562ad855d18293a1e7508ea50d0a3a1a7f9c015064a3fc626c86609fdb0d7c55b4feb977a30dc7688c1c9fd315846224fe798b2311c63785610c5a3c5a7f1c62d1c193f8655e835f1641225e1b38365112d3f7618382c89fab0ff42e04fd18c463832306c76f0c193f2e0ed85b89f8f188c7dc4fc38ed21ea43444fbb8c4a322a7c4c19d012d3e0e1b28a489eeb0d6c5b14f7198e23d5e1ad8b669eab30e461a8ecd18353cee2518f33850e3ea235fc6bf0b493cae1af88aa9dfb193c3064ef586b60d9c1b288869dcb06c41d84ee3895e192a770c1e105ca0a9276ac35b16a13b463168ef49d9f41343444ecd8c4a3b262ae8e0c9d7f0ba431d4ebd964227b41af8abc80db06b40364dd9819241ca39ac66d0e6932960148ca482a3125c0a84dcb893a376200cc0191ee11a7e6e58ef281d30304074414b898e1a7a050c0a10295049e09390508eef005c3bb4535835214d2097c19f025d363e0d58d8e8ee3026c3b84ebb8c1e3e2275cc2e51e553a6674c80709d6f112422384cf0782) (q (ReplayFast.packedGroup 6 0x463426684f5236e463c2d984c508ae03fc8d98323042217cc8d851b79fee072c2378471213a46d621884baa367133427a80ff098a19847bc867902fa17f48d8c26b07620e448d6cfc72149468e22b918d099a13d407f8f950ffa22d458a916122660d8455b518da346115c07f918d235946be0c3818b039601c28d6d19f234146ae0d882f30761468e27b91a30a3d06860d08186a34746348d18f98a34f0b748d2c0b30615468e0e491a3031946368d2918d234e46a628f84eea34f196c32f84d1098a3de40c0909ca34b03ec0e4818d030e468e8a9878aa3432c1457e8b1321322c528cfc54b0a822b828cec38b071a01548c9519b80a601541c65199a32600548cbc15d228546563358b40a3270c8c1928014a32316440f5518f8b1e4584028909c91db152c2a088ec9f3303ec0c58f9900e12d062a585411681463664f84f6a13b4274237518b88de02d425d518985ba0a7a8c3c27b07192d5e334866b16ad44261e880149917242c2a288ee88af115c26781610a7e3a142488db109ea05343a5857309de14148aa9143063a03d47ca8c8b2212005421b854b225623d2884d143063a44248c2c35b06ce45fe2a588c2a2ef0d6c1b388cca21310dc00a4c8b88ae3a1426781610a7e12440a6874b0ae636c47ca8c8a9b630fac1e08446991713bc282915522860c74292891b17e30d645b4452586b6322a22bc52508ae2fc46d88bff22b615048bb4db188ae155c8848db11fa231626d8c52508ae2fc46d85155864616443304db1a2aa456a5f8cf411f01115e6d8845717e215048bf51838aba19bc3118686a303244c7ca8c40a2ff152c1f58c0097e336c41f58bf108ad45de8bb917b8c4612b43a45177974a3cee31184af0e9136c68bb8f3b08ae456c2928f8108de1274632862322f636c45b0917d8ce23df28bdc55d0a4a11bc6208db120f73e5483d517986b2244a8bbc54108ad45d631186429e77115c79d8bf18a822ffc3118e0d0aba0d9c2a58bf11f2a23b28b8c367122145b63128f7ca1fb03ec88550378cf608d42c585f30bd13cee29284571f0211bc24e85411e76188c32187791e4a32241ad83670aba454c4628f9516a93cee6d890629a4f188c644452d8cf640da22bd1090a5a188c22b83eb17f22f1c2558c590e93190c22cc77d0f26101222bcc590a4a2a54311874917f243f431190d90e4a09ec70091630cae19ec27a863518aa060479d845908ae349a8b1c39d1d011d264248f8108de127402c9161098a07b4321877b0dda0ad413d87250e91458632d85910b1e3be427a452d8a5a45541f5915a9b7716442c58d948a5b44248aa852522b63e0423780b51e0a1274311852d0302323c6dd866f188d3c1624684ba9b77323c8a58f7c9b63014486c872503023f2c27a82951e4114b62968f050a5236c2296c5270a5a36ea8aad15507d60d6c1b38545168623bc392839d01f607240c68c9d07614556292915506b60d9c2a2853122c223ba8aac46f00a20d6c1b3836522a627ec46380fb09ea196c79082010989454e86c8725073a05fc7e582dd0761442662b910918e145161928660a21344241f591118a8a301a884c35b06ce2d9c8b08918a1df189432150b98472419e2f685e90fa7125c208452580ae149424885350ae21d2e04881af1f1914961948524829714948b188810a4a052c2148541184e1d2c3b9c35b16911d2e311872504f6128c3b48e990f523054644414b8852307c61790e721b20e74392814504f6380425187730e96052c60b867d1d011496440852520ce3a142a585410fa644248ad47d38c460fac85c85b903da43bc7ca8c9b01b64444187835b065e2f343e98702a2232d84878c367118943be31190ef0ce20d6c620855d1efa12bc5e650ef96c23b245aa50679d0a419a84ac359123514c65ad85451685149674290670a621d247ca88811d0a1494225c4490896024c008811a8a4b3e54266842907d642e42dc85b3212a0c3c338835b0a4a31bc2f9867921c33d6c108509596d2322e1b388c68a633a1483385310e9343f462c453191023a14311906700ae10a42a28c8b072242542248bf3012a131c2b08f8d0e920514298509591023a14311906708520fac84a830f0ce2149485c84c50b660d6c6378c47229617cc26387490a62051483845259a021614888876f0a4a1d9a84acb69212a2d5a645c545191644a48ad4c8b87d6322c2c585b30be643841ad8357149543867dc8b689917322c8a9835b16c9419e3929067089243c422550b98cb643ba833c3eb21b21c940ae8fcb010e025414a844d079a12ec8a24e9b863a4552440c88122e13a661ce87250cfa43824d4c9a918592206440916d22d63a6c74c81611d3610cc85c853b0cbe0e2c83383a10f8545b68b6916918e145ce4cd90d3185945c6440916fa2de15244d4c54d135145b6440916d22e2152461c51718a920d6c1b38b5111fe0e743928e011d02044c33d8f54a2db45b4440916f985a15444e0516d910245b48b1ce9b1a523a62612cc2522c630d28b6c88122bf457c8b5c5490a8230928afd1071859280600a83231c29272e2a58c12910328047428881138f31c42a689ce9103280474284cf139645a444083d30a9a25348af89c6910313d4277854d06ce04cc4405169954231a40fa835b16ce0e743928e011d0219ec63691678dea1d7c8aec7971f51) (ReplayFast.packedGroup 6 0x7248e785710a423dbc28a4773873e0e8404b84311ea91bde2f987730ded309662885b30b6a0f9c8c98f788ee717cc3b991da8d332d3c628812908ae1a6426a853f086e41c439e85b9075a1ac40c4469988ae1a640fd4a018ce21a2234ccb4f18a2203483885b907ce16d42fe81290cf2280425f873d075a061c06d83d3184a101434c84e4984b2d3c62890710b720f9c39e839108ae30948d04a01a28a2802612d0d91b612d3e0298ed1169e16d42d983e7184a08048cc4c2582c22d3c02981291da216cc1f391d90e4a16d422b90a51f7a0e441cf83ab184a18d47478ebd1fce27bc53090e305ee3aa27f3d1df23413a3e09481611da22d3c02985b307ce476439285b5214a3ef41cf8c2508ae47747688b4f00a616cc1f391d90e4a3a3c6d84c258cf217b42f48f6f184936c622b9072984b103c35e4b4f82c2014c09484571da22d3c8a983e71fce17cc74c8c2523b6477c56e8b15161a2c848718db1157d477e20287970d2e150c5828ad3161212bc8774c25984a477642086f7986e30bc6138c39177a19b4316855b0ded30963b986650d021e443b685430a92464c1c4827b18aa45f462b47738cca1a043c78f2521ce30943118e0d0ab61dca7f3cb4f1da2454c0b084570bfa3f9c87a91db95de2bdc57c8af1239b188c2ad8e0c9fcf058422b8fe703f721040fd51b586ca284a8d6c2f705613f9e094805307ce3f9c33c8457235a3a0474751ada0e619e4740515380a616e4852826b04020ec48cc817f2392454a852d059211308441918388969f058422b8391073a42242f98b4f214a3f1c56e8abf162a2c348718db1895e19c42ad8f7c969f0e741c881611b6205840fd835b208a2d3a844c39102c2115c84490f523432bdc7e38af8a1130e740b0908910823a3e2a48e8ea1130e7422b907316a60d5c51a507386ca3fae1ad89f49b6321041ad85491b613d567aa846f07a2019c8444f559f5611a421880969da3014c762c5910b1e4662747c3651a530d6c4fd4c518cba16448a148418a92150c62c47a18a8228b239ec38b239a0c8c8cc41fba3aa30ba094c12902c2115c420874b0aae15cc04780950866125424c848b1f1a14fc1e98391097e195c32d865f071e38042f890d903f6036c39e87a123591cf628c8c511a52139439e8f25206a3e7c5ac47a186b636c474784e50f421cf2747cfc71ea936c67e38b669a532f546388c471da231ba628c5191fd630e23a5c08b0e95122e245843308d121066948eac83f7115c0948161030e062c0fd86b10a7e197c3a9c3ad07151416420840483f704a40b0818b00ce061c29783ad239e0e3421b9072829712442b941298a0a052c0948753073a07ea3a9c3e7239a476474341fb87ce3a3c0fd80530116023404781b283f70f9c8ec91b48253052c22b85050a320f9c297875323b21c94094414b8ad6115c2828519029646848c78c5107ce16c4710859f1b620cec18e90d9073a47440c08fe71d8a34d472c802105ae092c0fd4c5198a204a68d0918f0ad63bf409481c3024104a66be818d1bde119c0948f09095e22b20a5c505029636c43a951cd80a64672747c3ad02fa46726d8c3e71b621e2c8ce47538a0a0f9c297875323b2476c1d68e8f2399476e0a58880a3b3415c8cc51d79e1637c42bc8f14a39b115c29791cc8ea714142d8852f0296115c1f38efd110206c41d781cb075a010c7f382710bfa473432c86630b9a0e2c0bf8752a39b466400784df22a93f9e7008e87a3260e2214ac1eb052a025a3a9c4570a32052c77e856b1d0e4734236849d1fce1d4c3c986810a9247562a08c269fcf15f42a48c149d0f14947438aa305ee292a77ec1c911031e2c0c3414b88ae141428c83e707a60c7486c839d0e4a474413d8e0122c6198c33d8e692332415c62880db030205f40a583b108da0bcc24e888098a343640ae839d238e07241d8807b028522063928e0122c619ec33188810a9218d428c8f551fd61adc34048818e4a38048b1867b0c6a198c2b585190d6e1a047f38c508d6f1adc3cb414b8ad6115c28c84290296220431a85491fce1a043c8873f0eda3bf427251d3882217aa8e8c0530016450a8e4c0bf1f5546d68c9878b071d454e8e791b508e1141628291c922a5473e237846902fe12ec04a8f8ca39b15ac2a4814aa3970d6c44e51c98022471c08f4fe78ad63f9a8e3d0d902b204728a9c505213a014483991990e4a003c08f50739f960a548cc450588ae14640e485050026163c2d985b9042209ac13683b102860e746d8c3a10775141684e805100ce454c6d884690a0a12ea6d8d09d22a601442268505a332024c007812288af46e42828457099e3a140b0853f092236c222bc4570a0a0fac83951c5895a12bc56651c3956a46f61b088b2a31b2adc1b088b4a2fb16143108608a2af13bc8ab84f48a0b115c8c684cf029a3a140b084ef09ea155c29f874b01fe12442b9850522aa450c18e91bd22fa46fa8e0c5ed0bce08cc31d517da2fa2b747e88adaa2fb12bc8e08fd1157e188c8be51c18a962ba28dfd1b1162946f68a191bb886e464a8dcc317236f03fc19a518f8aba156c57d518d88ae463426684f501fe463c839d073233e46c28d9c4ad0c8546c65718b1315aa188c20291a38956373a8c7d18d099a13d407f84572346463c89991b116422c3455f8add0ab6188c33886f6a363))))) (q (q (q (ReplayFast.packedGroup 6 0x47e68db86b9a2e2202435c8b1323e61b645b391e986c2246235cc8090d722bc48b88fc721ea0e448e5c161071546fe45a8361237e2ada35cc6b922e146061f284f4a2e320246308b14a0c70fbc7f1c013042531868db876695df0d9c8e548098a82202254cc3611d322af2534c1f10fe9202654c8a6910123e5414a918122e2202474c8a9910120a545348f95230219947f38a6506c2228a54cc8091d3247e4404829514d23e54459918106c22ad2534d1f923022024534829515320d6c74c8b5e9533202474c91810cca47e44048a69052a3f8a546c2cf015a3f12534c29515de0a5458584050f221d6c69e8ad2901346048fc880923d629a483187251c02458c33d8a8d153231840fa91669fc73f9c87d4a69a31e3f445854809a30247e44048a6920c61c9470091630cf645ac546c6651fce2a347f18a96a0c7418c87d91d18cca3f9e0fa87f494d3463c5858a690e4a38048b1867b1fc62c22534cb0b15de2bec2608665156a3f9c3a2c7a70e8a13f2404d18123f205841c5838f1012058486c91d114d209ec1c88161050947460b090d90cca07d42a487f51da920260b090d904f615245588aed15ee15748e84285880a1e443c7876d1e4a0a147d384291011325664a878ea30315048c051d18b06420a8c0c76723f247a414a8b0d23023a645b0518189f20d648c04295a3a205847bc9143071e380414a51e98ece47e48f58a9b18ca31042c18b0d03ea15748f48b610e4a09ec70091630cf6318c3168fcf220147a63378583061e3f9c3d287a723d21e128fcd1b70a9247e28fec6690cd62d528fdc1ff002947e63b386d923e647e447f836116a147e63b386b98cca1ae43fa476782521d9c8eacc6b1d8b1524619484187fe155c7f347678ece475476288410cbe216c0b0853f0a9e46ec6044ec5a3aa3b1458a876710822a8c0fa885b18e2058486c838f1ef2450c5b48e01061e19c414a8693188d0a560b0838f03d2004c1c583a1106613542b3853f052a3e1c22351f78392479a8c3c8051f0e025c1cf9187210547d631186089d8b1d9c7628840a3e70c5c36c9197237d47562a487669087135c2ca91229047135c3db4767985e47cc57c876716a6208c86c4767987247542c181610ece0e2c1c6865f04f60ffc2ab90828ecf0584421839107420e7c2a58bef1f0e025c2198d610a7e307425f87670f4e40d28f9cc2f1d8a47528dfc39d1d3619f48e350838c463f9c7e7cfcf0c113ca684191d8904705848ea47f58d023ca438b474d825205847c38c69188646fc26086570cb6197c1c5838f07220e8470087c30d1210cc3d28ead0f0a125424c85850be2319a37ec7f50ef11ad607d818c8acb1ad43a685648d27160c26086930eb21bf441184e3065d465e0079196a3e315845f951ef943e151451e51ed80ae025a8f5c4cf0e9547a625f85a88ecf0c3c33b8766a3cf05140c351e5a0221c5a8f1c00f20e51d1e3a38608a3c30f4c23746bf8d7e47628efc549222947762a48a82951b156c54651db8ab615744814fc39f8647662c186088e9705841ff853f0e96052a8e7c1f51b5a0ad43798760a37f058429f83ff08661d2c2b94c218a92150461051a18a9215045d951998a9215045775153843e395a8a2c55707fd41c60b09070a25310cc29e50f38026137a873cbad07dd438e03b8418a0e704140c34fb185da361a22bc0890ae504a609484571d8b058483944b5812612d2612c4d71e5d29ce1c8827b06e91ade2148fb08d1b0bdc35b840488af309418b8faf0d1a29cc22b8c5717962a6452086650d021e5c34b90e288af1a3422b85410a8630b2539c68d08ae1e0e61c854918e11a363468783184a0c5c7d78a73147a3b1454a4f3b85ee1912539cc251e7629ca871c2f71dc529ce18b8faf14e62844762c4050c460bdc40047498c461d223c1c68d08ae309c2a48c588ee7135c330468d984a0c5c7d784570d1a15042a18a2d06d21b6447c468d984a0c5c7d791d121c61e0c5518a4b1d8a1dcc31182f70bfa1914346914b0cf23cc43304783984a0c5c7d7855b0f0612bc311868d0c851e0e18b8a791432188c17b8782a1c7115c5a74773862e1dcc0ae91d11d8a16cc2da83e71e5d429621483d308d141ce18b90719ef23d7a7e5c55d20053ac63a787788f071914346c77b0ef21db479286870d1a19343c141299f96115c0948eb115bf15242a58ade9f9704a48df8eb18252115c7588f8d9f1a15247e54fe78c4619c43434fcb8a962fba7c6cc2f0a9e3022758cc2502523e340b090d908ae15242a58eb09f1b3e34612816121b204a42a791289f1b30940b090d908ae439a7b7c491088d3d5606d81869da343bc3edc7db1f513af62c585b6969f43cc5a74c258252309422b8e8fa33e3146578854316093096612812908ae43cc6284db180b20632628cc510a822d241ad8c2698a3439c6174c258252115c3928e0121b205740ac839d1d0219f408e81c907620b747e5829f17cb004c1f64b4f969e152c2a08be4969f2f9c2a28c1e8ee731447bc85b48e7b162c3d546f79742152c5da46998b2208042dc4129969e3e1c094880d0d3220cc26a8d610ad214fc21b873d073e025a34cc80d0d322d3c86c812908ae309437b877307ce1cf41c888410a92150c7e38c568ee720346128f8718a2115c2dc8f7904d6197c32c91930ee63e341d88091012a) (ReplayFast.packedGroup 6 0x111c0af8f5c850b0a148878c26a42b025c909c5692423056c29d520f941a152450952059e5e47cc902520d8cf6482e8f58660a4130efc8f940d581aa1982903cacb04fe2c82902c0f30669480e33e8ff08fa31f442da52018b6a19742c78591066e47f60798014a3e70c6418d8014a3d70c7c8f5410d821a04447d651eb864200528efc17f0302050a8edc4cf0a7e060433a4c418aba310260fcc15183d47460af853e89f715ac2b981c182b607040c344d98cfa13641908660898f131c2b084faa39b27e42ad89faa38f3c8400a80f509e1470e0c6818b03823eb28dfc06b08d946ee07c8338a36f197c1aa5197808609c260fcc170ac2307a8c3d1db12161584482517987da041418a8baca2d3056c29f5165819a033c33040d981b2062a261c665098544f619083548eef33ac3bb8d36a27701940c4511389ba14ea886c5571c194406149858d0c36185c24990fb00ae1b8c1c68159012e0bfc162817f07611b8e1cf86e2a1ff3d0c83c83b0a1f7019418382c4a1b7188c7be46b980121ae284cc6d911b5425633c85e8a0f70b541ba507186ae402e1ac88989fcf0d5c5214147828e145276ac1611da93dd60b0853e9ee319b46274f57955207d458f4ed58cbe05348dd853e9d3307d40f989d69d0b0efc20a4db18b06181a64ec04304ed31861b088fe98bb47ec1994b578c4620064008404852b0f8414a474b81b636c2349c1f50d251ae6082852e8cef1d6c80544c38cde19c45ac429587ba2eba142c4c3098e3072094c285025219dc635874b052a0a14094867718d61ae45878b571f2a0d9c48a4b5782520a1433b8c6b0d722c3c14a91eb232e21542b5835b16c61c947008c9c8e9b0d6c5874295850a04a433b8c6b0e960a1433b81291852150c6298b570e520a541428677025230a42a18c53161e153c6018c6b0cca31a45b1830f0c461d325abc2850cee04a4614854320e2314a3a5c317063a3dd458746b9850a19dc0948c6b23e61b645b18361122919de14281290d7215042a48c5d186204a414286b918ee133c0b08e850a7e124433b80ff16323b548f5472982c2436235cc74b16ae0c7418b86b9050a04a47ab854916ae0c7418b86b9050a04a4394474b96ae0c7418b865f0d720a14094874b227645025abc28502522d5c8f5854118c22d7474c828516ae47ac09486b9187a3f42630c6b9050a04a45ab91eb18c20d6c8a04c9da1b205648b1867b0cae1c941ce91c701f6072427a818d07620b7464e80b307ca119c23280970c6a39a424d4f579f2a1d9a630d1b716af1ae414281290a92308414a8841983215747e847678ece44f455c476786b64432394d0db15e51afe1b088fa8d7304a414286b916361afc32f831d229e0a140948b6b0ece1d2c7ca835912411afe14281290ece47ac8a746b9862e3182142c285062e0c7435c86bf1ee22c4a35fc6bf0e521ae4142831d23a243fa35fc7290d7e1ae41428317064a426435c8285062e1ca435f83250cbe46fc3a547298d720a1418b8b150cbe1afc18e8b6910b60c94191872922b600541f284f501f64252394c6b9050a0c745b4865f061a160c35f8317162a2a8c0fa85a90f4e210235fc7670d720a1418e87290d7e0d6c54ccb4b1013150c5ad47298d720a1418b8af121ea1afe3b382850cbe1ca41ff46b9850a1ae440486bf16ae3b5418e8a989dab0c7432f816107fe14fc248867701f645da5abc6b91eae1ae44358285064a0c8c32f81610a7e00542a5843718251afe35c82850d7e0c5c577c54116151afe14283170d722c84404865f0e963e5435f4a9986b64592404c285063a1ae43b388090a923b52404c2850d720c5c2a48af68d7f2a6445d46b9850a0c7435c86bf16ae20248e88f9515dd20265ab88090d720a1418e835b23bd2d5e1428317063a1ae435f880916ae3e542a091c29f9f0c2404b4b5790120a1418b9198953f0d84456480982c20a1432f853f08521afc41985570d72160c31191128e53155c7e846bf8d7e0a1432f874b0d720c7439491cd21f51ca68e691fd1fcd1afe14283170cbe1d2c8c78fd10d731ca435f86b90ece0a1418e854120f51ca6142831720421afe35c8767050a0c7418b832506460c3432f8e8502c214fc2ab85690ace19dc06d86bf029a1ca400a84370a9629fa394c1f5065e480438146bf8b062afc8c3854b15d51ae61428317063a1d9c32f874b20420c94191854122b6214c5b0801507ca13d407d91788cef13d40c584651d6d0a1635c8809050a31c40949168850b1afc74c82850d7e3e5433b88090a4a1ae235fc6770b06202414291eb0d721ca4392827b1c02458c331867b0d7e2a3c54a8a9f0ac218b47e786868d7f19dc35c88090e521c9413d81f50b06188c35f4729a1fe07d45ab87f48cef202414286b90cee3e5448d8e9917e119de35c8809154607d414291eb18b2311c263910116d219dc394510190120a148f58c590d722a8c0fa87251c02458c8a5867b18de1bd480891008e53160c187872924031d7c38b51ff89a2419a8fcc67922e31984708c5951c210a1635c880902521d9c8b482850ece1ae4404866522e2150c7f38a94a2e319947f38a84850b1d9c0b0838f04f60e2c1c88284845f165c11785ec8d73202435c9171236e2c4a8b8c6b923d620248fc9171232e426684c91bf9f2a46fa84ccb0521322bf28f5c29523d5)) (q (ReplayFast.packedGroup 6 0x459c4de82b10c4a1f5c3ea820b12960bd417c87db21de4114706819b08f2039a377cf2109dd117e3c98fa8856307b4322877b0eb61bb437a89bd04160ac44a5427d926e270c332827d137a4b6c8ae82f306060c24180894b254e25bc0cc895b06ce07d443d845f0e4a09ec158849f893e1bba22fc94b08be1dec322861f0c4a188c4df89c10cf6054c94592e182261baa22fc1f50eb61bb46d68717056e0f4c4e0805908be265423884bb086a11ba953c9c30cca1f641b0835b10f6256c19983391ebe0c6418d865f01fa25fc14e801513460e549538715205e215c8698145086e14fa953c77b0f4a1914368861f0c2e27028aec27d137a24dc4e192db22ba4a9c13892e312de0d841ad887b12b60ccc19c8f5f0cbe03f409d92e107614b8e13892df07220e744bf92e5138619943408fc71f721e444e0861f0e2a185c13d90dca54f270c33287d7126e1f5410d92e3046a26fc2c086250dd2170c3b1875d0f521df48018fbb21de19140cd82cf254e07d4972c19912b54b8e4e1896f06c20d6c43d895b06660ce47af865f01fa4b74970c3a7035e069c29d8856a5bb432c1d8515d9386199496e821b046626fc2c086250b861d8c8ae52dd84e24b744b783a325bd4b764e1835b12b60ce47af8f6312fe0ec41ca82e705de185c96e52df9ea60ec296dc9c30cba0ccc4ad835b12de4b6c32e865506aa0e4482289bf0b264b767e389c0a5b724dc13e89c30cba0ccc4ad835b12de15fc4de86650fae1f5410d8235137e1ba431281f50b861d8c3ae87a90efa400c7dd90ef0c8a2a3623c819b15194b4e0e29127874a0ec213ec9370fb24b4c13e91270b6a19742c5858d0b1e3ebc31a895b1c520cb46c280c9002932963b187a884fb24dc4e185f3137e09f42c685ad1382329476892d98d6e3cca652c98925b2270a13ec9370be626fc4c492d30b7209f465292d9932a4b562558ed0994b19943ec84c507ce268c82286810f2e1d8c2a187350b8626d41fe8341135e492c4b7427d87a624dc2f989bf131219942c2858913821a043cb878f0d2e3c9496b8763132a09f465292d4a5af12ac8774ca5898a268c2a189b509aa161a13ec9370be626fc4c486650b8e09f4211c4230d0109f649b85f3137e26243eb84a70962411470682d7068209f465252d587fa26ba969c6230c4a27044df858d25a317cc2da52cf841a0662966c7d906ea3e6c7af8e6d04f607fc065819d23b200540b489c109b64b2e2218538a0a309ec1b98eb906f20e441ca896f062a4142964cfbb20221bd2963c1c9076127fe4f5835b13fd4a9e05684791f89403e2c1875f0ed24a9c2d24607a01e181a962cf8f01fa197418c831b09ea346430a44fb81f63e5427d52c3a33a034400a415582aa122428a52c185320a2c0944ff9833a014c05f8ff88fc3079412042c180aa014416087e0a57f01541728096a57b0a8414e81e90c293afe3088ebea577163430b52b98aba141295bc593072542be0b090ae9aaf0c4c6ab52b586220dea80dc0a3036a406c01b4ed9883a3b62959c5570a094ac634b8cf4a55f1914956c49f0ef94aae1c885f10c3e3ee2954c79107a64a72953d1d903da09ec16152a59ba216e2951c393052644b2881cfa304291ba633686e8934301ac2374857a2062682097c0c9025d1e3600988568d570ae4355428185021e32724c3411c91101e2df84070dc2089a111c421003a00da001c0350006088a950c30705fe025a94fce8d02054a763ad85aaa5370824199529982464a5e18d8334a52b02fc815529383da16aa948c2091ebd4a3e16482c705fe0a92446c88d06ce0da44f0488d91620d944464fdd80ca3f72946c091012618ea945c6171d7217c2944c05100ae11ba943c69f19d5480e8f59202a50b0fac2d952838cf608d48335281815e01c28a3d19f228d49fe2c7927d87d216ca93dcd190a7d49e61df85b2a4ef02140e38d66a4eb16ec2da858f07d949ce11681ea9ee319947b8527183260ee22f0c5e10cc149be09f8276a4db14e429f80bd0352025a37bc6f70a92153c5d3526b8cf617b2905c67b1e42482a934c4cf09a63eb2933c591040a16d2932c0ed0319415e82b82a4a4c706747d65261831a497e0c480cb020931661908fac9883452c6208c58a4bb158c8878014a4b730dc3168c38a4b3142403b5257802a05748ce525589ae0f423b9c67d0ee541fe0c6818901e641fa929c3150f6d494613f82b0a49f155c345524d87d2134427a4b8197022e4c2a28b82970315042a58b809fe319e47f8507f80a60052731c05300aa0e3a701d07f0539359e7d681889a33015c6b34d13835e0e2a684cd091cc634641568e089a13342415482af1a25342668482ab1c05492e8f58d3ea493412c697853ca48f155c36b52458b1e0f9c2d952438bd64254375511382be444a920c2dd054134fe26a8d3ea3a742548e9523f85ba0b8c30b523d8d4e128291dc2dd053912d604284b4a473069408e523783b60a8a91ac35d06c62afa919c1a501a2046a918c1a71f5948be0078210941b0d94506522d85ce0a92903d20714c148ae07f84f52453197c19a522786aa06ac08e4c25a432480c6124f718cde3dc2912c2eb047d052e0a5853ea4471b1c7b78514a4431254209521f9f5a061a90ec43708d1486e22184a0a4330c5469f510f89ba057c88792179ede14fa887c5390a76) (q (ReplayFast.packedGroup 6 0x3da624c863a814f06b408e4039814e00e22e6cf69044d17262e685c8a6cb01940c64f9389e23e4c36a5363a6c6333420f8ed6a6c7106c20e8ce28c6f040c7d144ff8a1213fc33042438c6e090a2e2c5810b8918de31b82789137226c9b1894701c225029b1c0dd01be295a44dc8a110da039444d53618bc6219a0cfc19f02394d7e08985189033026c40c41a3833a068c29d4dff9bfe096465a535d871e069c1c4487f90fe269c070895e926715242a68932a6b715c49a880969eb3035c0b34ccf883e106c6674d1187e20f042364cf9899a448a67bc0ff0a5d32ee31d9036902f0834869442b9eb211b20a4c27f00ae014402a805300b6344467c842b0292205a424ccbb19ed20c61f59288905721244188541105521262a2854b1091075605681d4a6b3196432e85e6a6af0fe40715355846a09da9a9c05100aa0b12738c6591ce14d4602b80530a7a023c045805700a6427a9a7d19b01c50fe602a805307f14d360098011064d374610491ba92ff0fac6e884c492f74d344bf854912f54d362a6855117114d2e00884db25c714fc9718538a26b44d469653498c4619943408b57201e1e5a4d5c9ab0a92270a4d2c54d0a9226924bed349172615344be53498a8e15044bf534788e211b41e984291a19421e0e480fb0e4541be035815f02b60054843906f19f94d169a1828f1d0d4d0e00a8165233944461f2843708dd421e17f92a1086614e4843846c9dab058476a87530311315e2a5855312fd2ffe5ff911118ad4d0602a805721854cfe059806e9383164410284c4937326e44e0854718ad4cf610482c2a6774c647af53398be21bac30a5337892641e299ac2350be94cce2f885f4a6632ac41af89e0a65f0d947f6532d86ca27d2995c36511254ca614987249fb33f642d1516386b62bca396c78b22c601fa395c72d0e55088e0538222a64f4a040a15325917a07d44905323935603844b153218392050a98fc92501c22c7a98ec31104fe0dfa8f2d1e50da14c6e2c98616a6330a4c14d8212a62f0f744705315860a0b22807c2f3201d361e2f88d87068e19826c3c2eb1b0d4c4e8b28014a6230d540d580d51a860472987c4cf09e238ae29f8e2b0a714c36147838ea617187c3215309816e073a901c3eb09dd3ab690180149c6710ec7564d13893212440a94cbf8352344a126c24d197e32a2126ce3304a209347054e339bfe095c7194035806a095c97353078ab632223a2c4c10cde40d42ae8744a60b0e541898378a607032c067853aa60318943368f7ca5fb0d0497e52ff80aa0ba494a52fd85ae089a8dbc657236d08be33c822f1346005297dc2eb04794be617482a4a5ef122420b4d479a8e092c12a8e329a8f382c1278dfe9a8308d413946ad8c761ab431e4cf799ee35040ba8d46a5eb07bc0f88b1a806b006c01a52f385de18ea978c00d07dd4bbe8b28100852f18cc14b8616a5db11fc14e4007834e0e1c0034d6f9af6107c6b7501b8322406a975c2ab05960bea974c47f1f094b9e83482fa806b095c01a4ee587223b9201bc017006d4b96189837aa5c706a40b352e1835a048296dc01507d2085a3cac34d07610136026804b19f107560ea82a90f294b4600883eea59b004c008832717594b1605d8040a563121c23752a783c20b9411e503b819240ec08d523981a248e28aecf63031238ea86bc48f078e1062869c58b25a118ae80a82708abf18ac2af8686a0a3032408f4fb785da090a7b7c2f30c953c9e07e83389c9b47cc00a80ef0669338618b86609347165420685ec8fb703fc7d147d98cb614ec29f83cf1edd1eae31186770e2d117e25583db04fb190c66e85a2837b2e5c1ca8b6281cf09f4073895b126e07b410689bd138606f48b389be837b24dc10689bd03da117c0de820903fe26244e186650fb21f5c4d18f210fb6188c4e085930f551f6e4e186651e4e3224344855707220ec434087f50f2227043ad87150eda164c30b85a5259a1944828897e8f574b1443d836112de0c543d547d787ba1f5689a85aa88bf06f410689bd03da1f64179826b04ba270c3ea89bf0bd61f5c311845f138225bc2c981530c2e0d841e3886510f647ec0778f9a8faf1f544df86651cbe19143bd87790eb63c942d286890afe0d042f4867b12dd1f563128ce08f271ba4158c341259106f630f820d137a08240f68989056226fc4e186651e4e1a241c887d5037a021404984bb0e621e4c179819f07611e4e3c98e4c8fab18cc3fa89c0837b270c30f81bd0d020ec49588796837b1f6494a86810fea1e444e0875b0c6216ac0de879387a60f6c238899485631bd43af87971f52270a073c27d126e039c1584197832e1702158c93713860d6c1b3896f10f60ac43c989bd0402270c1b3887b06b625bc3ec810b002a163c93f85b313460f9c86947938562117c332879307223eda3c9c1ed0faa0ac422f86651e4e1e4c34347d5843608d437489be8f27155c089807f135e15848b389b5137e19ec1aa865f0a75117e30f86250c4626fc4e082350cf6164c2f442b184c20ac44df867b08be187c31189c10b26054c97085f088bf199479386890d0e0e442ab811306aa01fc4d7865f0ac214ec4da42b18562117c3d342b183da1f6480185570226042c03f89af0ac2459c4da89bd0a7614f410083cd0029039e4e1837303da0d6c4b7839d0e4a09ec86b89bf0c4a) (ReplayFast.packedGroup 6 0x197c23f8ee125f217a20b6cf011e1234d467484551031035e06b816ca2f30e547cf5151895e12ac5fc510f81e200520ebc2cd03ad43b633790eca16b10dc9a54c7d813e4baa2e2c6670b891a0e007910e88fb11f463e447788ee1a0a838c2bb234d41be33c93a6a0770af471a42978b2e0a5a01bc09b006d4006098903a934719e44d14ebf89263afa724c24b1c913b2e0c193bc809b0124026416f834a05ba3c6c00d0f193a567469178880f135493640d58642035216cc2d9080d36ee1ad9070978f163c6dd4b21863e454258ec3bf079213d2589cbbf0aba2f1a585c6eb1c0e11b2580c6150c36125c74a4aef857e4692574c1c507612b6e1e0846507dd2b261c38085010e48c470180cb26c91846174861105a92af69b193a31d95297e32a865d277527b607a8e1092c303f498b4803a16a0ef2323c2f3093a192a11bcb13046e2c042ae8ada846f08dc590900112c22ba44018a5f080a1e4438a8647159227b4585808109aa444c29d8437028a40bc55e91eb23f127b62a08b128c8f2c4c52f900112c220cc577423796422c747d4878f1e4a191c11b89ec9fc30e548224237963a2c84800896115d22c4c4018a5f0c4a41149838391161613546b09211046e3f3c1d84237846e2c82323cfe11642044c3234ae9a7d22ba2800c54d16252c6631286fc95ef01940614a5f8aae2b6a11bcb130a922bdc2a08b0b0a9a258456d85571c5e152c57483bd099e05f427a83eb163219d47a883d31006444c9c584370866484480083af0cca3b440e5906f0faa2c7404b8a5f03da07c411b827113d940068008b1289fb12fc27e53e98a962c4a8d5c23903d52b6e5898adb095e2c84282840507221e5c3cc86970eaa192c8d5857c992b32543404fcf86023f3a45dc58b0989191e1b488ba897b1a2425e8646a7cf34541f753a3a7463ba2867c303219d4f969e88f1f071149ee32f831d063e059c93d47bb8b4a1eec9e953e38c46189463c4daf886e0f9c23740278092009c04d8daea7c306ac1a68fdea7bf06540c98504a42b49b422092149c970bdc7254ca58b26165c15247358b02400c65287348cef188c33b8d2ca7bb186c30a82e90c791bf637e8642a7b7189413e508189da42029ecd34d00ed4f5e0648146a6ff4dfc36453d5853607aa9e9c311065d4f461758244866f197c26884d31e5e15bc2758336984b0c5461253cf86261e128acc1f50eb61bfc8ac85a4a79b4e3c32d84b8a7970abc2f453c9971a15245cd510989da4422970c50725c14f1e267843b1c5613d29c6c58d271e15bc68f81db057a4e327dbc5d11f6d4f160b3816d035214e2840d08107e14f0e03b8410a78303cc708487f90fe4f0406f80e511714f0647e80dd15e9100631191d8807300e423b8400a1d309fc8be5075819e41d2388c3fd21d23ea2304c6090e220de29dfc0cb02d14ef6058806ea77701dc20a53b989ba136c7974d8d8c360b1c2498d8ca76f37fc129824b19514ed6009829d05460ba46f453b38b364e3a9d8c00f0425392e3128e4b1ced16de1ea85b6a75f0a4c16353ad994615e467753ab81a243629d4c4cd09a24a0a9d3c595081a179a984c551130d345600881009903015c2488c8085570aac68d8d0b0552345261fcc3f0aba31520cec19d2611316618e8c58a74b0ff42e34ced99d233b43428cc8a7474d8c2108cd4a743164c2c685f484fb160413e539f81823d2a9cec4cf0cca13d41e99134a7370c440fa931d04fe3a2c0bb832ea733133490153178a2e1442949c31b01e61a3a310c6210c854416328857f07d6131427a81ed220945161e98429134143d613f93049533196432b80ff09ea0cdc1e992928e8303b439145a18b4219ec32c874106661b64463836913f63ebc5b1833501fe2d2c0f686630fea153c54c8b67208e2d0a3a0c67b0cf2168455b852503921d0407d88808e8319ec2d08b4b0cae2adc29281c90a9e2a645a1874107620bcc8238b5716cd411e33c8657097212140ad93988e830e442828fc70aae12145b345a186b60d841af8741116a279c33c867b0b422c3c77e85f30cf22bf406d80fb15e2130433186550d021e4439f904709c916861ad8361116a072457e86630cae1a043c8878f0e7e1d0c98b888101b603ec57884c109ca43d42d08785062613f48a28ac6a62f198c34087910eb6195c2d583d3262e13d457887d715a94c5e33186810f221d6c2d583d30e2e2c4c32b80fb15e20f8487a8ae30972060468f47418cc6196419a86d901b603fc47c88911f5e24543a08679120a130498b84e4a733344c2b95397835e15ca9cac2930c354e4e68f83e5272300542cd829b271f10ec30d538d8e62021c05a8f7f053d26ae4d585510a9a30ba9c5c0151e424602732c46908de381605a8730855f197432a8354855b082c86942ab855639941568e0a85570abc1558e04a71318d431e84930c354e1e0289256a70b10d40a9536f85ba4dba9c1c59f0bfd00e620f8038a70307dc1d8440388ee106c201456f8b1a16e20dbc5cf0ade06dc2fa83cb0b714dfe1df81b6a6fb12349bdc0c1097540ae060902aa6f30e2c15245e18bba179433045db8bb61782898c31f22624542815c2e320554dde0ed82b9053d1a0e20d8682a6eb11fc15253738126021425d5371995e0ec29b7c2b906154db60d58122a6d7034c06a53698172025a9b3cbad0029)))) (q (q (ReplayFast.packedGroup 6 0x1c545bb902f028a150c46f81c928712dde2a18b7697674c245d9898496632cb42a18b30976715442a38bb2a8e718c431980969b2318c46c8848f02a551c623f82a2a8df03ec0e4946d82de061aa35c23105e151a628f86748fab0f4c3ea546796661504598546584f64e3aa31c36111c151861b0887292d703f44b5817291832ab41b388c0a8bf517c1b0835f1115517e460836913e147661ae8b3a8ea31d643a891d8a8bb0d7c50a836111c603f44b5545b81ee516626691f8a6074c0c08054578a8e154c5d2517189d203dc8b849838a8a260a985c49d261551564b2854d16652e9e4b28547166126264c485530a9a2e9a4c4c9890a96260aa29c1592541514633a84f109a6498aa27c1bb0c39498e931818a89ef13c427b84d107dd510ea2188e2a89b10c49bd46478c8e31faa25c4b90876057c0dd9422a8934b341f75447963a39c2a22d11f07792f265e885411791140613a850104e54ea632d93a8a74f196c32f93a68343069c0d0544386ce2b5a1f0c3e111b150d65d78295286a2f52a20c5510a9e260aa1fc5510a922622a1ec1f50f753fe6035872318fe26847fc818a941b283456751b5a36a2b52a1dc57f190d50e607c8186a86f0c549e15435895a3b5aa19c39125692a7e54f943186ce0d6c4604a9f953e2ab2560cac116454a2e2c9928aa613150c98446f38de61c5a9c8c06b058d403e34b900f0c891bce3798760a25b0d6c56750f3801e43ca857c3e527213dd6149912d2729239e8578f74870f239c1c384b8a13f126484f48e788764e3c30c859311cd001e2428e330cb610ec9c780070a790a565de829517b54b2e92992cb00294e461f784b902ca4e42a17c1bb0cc150b61928317020150ae0a681bb0fb1509e28b867495a70d6c5694ac186b62b02931d263031950961f284eea8430e1c0b551a3a3461a024f4ca4d06ce27a29fdc0c902394dae9b5811c9c7b107471e531986ce08da3e8c20f0fa14aa603083b0a53b0e9c1d8439b87224aca0dfc0ff284a0e6a0dcc2531cb101e60df80790371465613f8f28a27703fc27a510b81fe13da7c8c5f704993e3e98c83749db3321c32d848484af095c6594dbd839644ea667c65f24a62cfe14d838e92d73e3c19c942b063647ec9ff8f8f0cbe4604a10899d27fe3e3c32f91812842509c28b8fa3199e19a43358b3f0aa625aa667c33927fe3e3c32f9181284207b4a1593fb132e1a04954941882e705cca158f8f06364fec07e8339002a493402f46ad999e339c76c8eec82e750ac7c7831b27f603f400a8b1d0d5a0ebc0b942839c5a094c65c417381fa0ce435682bf2216083c7c7865f0cba509ca1593ff0bfe0a0c18d93fb002a46047c888650c2e3e8c7d8851703da0494091807f031e50641e9929d27c6361469d8dbd02e637da885c0fd22151ab67c7865f0cba50ac07e8339041e4ffc2ff82831f463ec4739831b27f600548c081ed1f221ab40e4902d108e506468c861525c64652356c0fd284e145c7c78fa301a60ec2141c0fd1f460ce49ff8f8f0cb2083c2ff8fb11ce650b414180890d590a0ea1680fd1f460ce49ff8f8f2856083c2ff831b27f600547c88045050546568ad89b9132e47bc8ca87f48507187c7d88e730cbe46040f6865d0cb21ab431a80930932124c35583bd07a2186c423828307a640ec0c5942f253b10143c8929d132d50be5288a4d1432289c2c0845ea85b3e3c32f80fd063650ac9fd80152302021c17f82ef05d20ec416281c900dd3ec632e86590cbe17b47d89358a85703f47d18f9101c550a62ff85eca84f03f47c794258cbe13c2999c2612665508e30a861b05d24bb26e5c2e71e01335e1ed87d4999f372c6678cd696e7152c5b9542181fa3e8c7ca941f8f1646ba9fdc3191f1d45561898311156d37561f58dd49fe745547f953f9a2ca13ac7d052518b2207642da518f95ae0d6c59a4f8980a63e22582d18f27f62c12379c6f324a11cae09d83b0880701dc72643e39dba3bcc20d8f0a80471174011841b076a100c39583e284bf097c0ec93f91e9240b43ca541d98b20e247d6541b80a60694a0993be8fbb188c3ee54199e4213d2a0bc7731d595056176823c8e43015c3908e4ca8271984929c4dd09b600520bbc01f02ed1c861e6925282e705cc063809d003e3f6c39083b8a82309646fc540f8b1a0dc49ee540da72a124c1c9506d8416434c2c6906ca8172c549e98b9aa813152c2a980e6a80f3c7c13854058a3e447aa01c59b0522185aa00c29305894ffe10483389f933ae47e483549d2f015474b4385834e0e147ac53fd97562fac1ee8c0aa7f7158457e517d8b32166c88742879f520a1c8be4e6b9dbe39ac3018ed2a7f30114043823ca7ef154c2a78984a7eb0d349e853f38b32110c30e53f194d629841ac88a8a7df0244042830a8d5306ac08d4177818e05dc35453ed8cbe134426991fb07354fae32c865d0bd14fa6398846ca4e70a442cd9272a77710ec0a953a7a78617c29d1d2030cb613129b1c61f190d4d2e2cd81eaa64717f41bb5307a3d600542cd8d4299e733cc1a143718c66054a072c1fd0029037e74681068137026c1b840dd81ca4c8c06f80dd15f10396480888301ca22f24bccb830a9a25e24c0cb9b0a9a2602975c54912b549b678f824505da4aea8d3c507234b01fc36b4f018cb2197c9ba40d381a64db222ac65d0cb2) (q (ReplayFast.packedGroup 6 0x153c5714b3d967a2d0c2a78b4aa98747f40ff90ea96a32d9c2a48b50967b152c2a48b3ca983464c8e554bf89ae051aa5ec65f0636051a8fed1f3066543ae8f991fd06692dce5b9854d0aa62d0a4b4d0eb169615344b454bb8a9a152c49854b9862e3d7c16a8388a96f024414f949987420dd25b9c9670a9625ba4d2c9a516e630a2499d499126628b2a5ac0111c9952ce0ae9257075a061a5d5cbd10a962eaaa58c5450a963152a57c367119552b635d9274a957025420841bf81fe49340df84f109a63cba95ccd270946155c95c54a98b164a12a53c3e906324262a0fcf9501f6507aa50d4a106b60d8444254a5a3e6528e84c8334a94327641b38886a93f133429c853f288215a47ac4173841a05caa4ec6650d1127c61ad89f0a9374a341d354998aa2152449b507b81220e8483d50eb8aa243aa520ca490a822902a4bd01504f15256043823319392a7e18b8f5f1f3607fc0778e11153d17a670885e8a9270d9456b549187d2471aa3dc31528f547761188c9c95074774541854315290c16182803f04f151fe65b947ea91f4594081512d8b1636841df906692af44b44ab854d15e151e61f49478a63b34fc2c8925c9ab7134ca42460b84fe4c746ad860aa4f3162c11a92791b414a0e1ce83b0a4f349e4941548da36e14e2a45d2530a7152260359004a90f49e4a424beb97d630142a78c2aa90b080400a40cf819e0412a41c58f0b224262a3bc0c9023a02440d59476a903021c037547f847e0b7c1614a31948e1524518547da7de449a756c3e71d5951ee1038f210e7951e62c5920a9e0b1e747824def8b1a13626dacd351b6a05d46f754778b2251d611f82aea8cf01bc162546383323e8c07b8f2e8d970fac3659202984b3cbc2c78c2487f716ec1f383fa9bab49fc1f58dd50b66164488754618a2e4e62a2ecf3908d5308e2a0854918452fae2a4854b17d53e2e7c584d8a8af11fc16149eb93d60d9c44a512fa25e314aa2ace2f09224caaa28c54f18512bfe5878365148928e651c836515fd348e0e1815b1a45484e26a9212a57b4af430c544b862a06648488354a657133c7154b05a30e0d9c58249e98a92153c50f4457810a115a08ac67b06aa08ec08a8d4891274cac1b489e911254cae99588b6a883133c330543f85ce3292644cc1f191150e618a811d01920cd29fbc65b0b2a426427853ed9e4213c427783e5221d4f2e2cb93caa79f15cc0d4853ea797196c2ca910f09e14f0610a82c2a6130f5c2344b938a8615245c952eba3fa0632972c65b0a1a49aa95cc4290779479e07d938aa31f133c868512d8aa24baa819d03321b1448e08b8636a13303dc00a500f86120ec27bcc67b05c20b8c9e54907920e0d9c57f4d5781ea50625f4c54b0a922fa25e5cfa301922ed25e2c10b00292f0606d93d2976b47ec0cc4b73934a15444de4ad39f360c5c19981ff252241d454f91f92782164c07b80ef13152a7e83a912292cb259454f8b7315a62de60e4888181f63e544404b7392ca2cb41ad8b39959e152456a4b2d966615245964965967226144b589650a9a518ca2a4965a8c2259259cc5291f3a3e6c07f8b390a9223841b08b329673236c1b08b2c966f135c8fc4a738f1e3c943c8876d080229cc368498b862e0ccc7bc8f9b130f032c0814985a87e262c4c24983a8ae260c4c34b3583aa190a597c6e31d0d2c8e9f684f0931750fc4c54b13888618522b0cb130ab615845e0497780d60622294c52912ee263c2a68bd492ef25dc2948b7b16760e545918add06b223a407d8f9503922f140c38bd5206a05143d28715205d23061ca8f250e263e7c2ab88c125c92c8e4bb852916f62f6c59d8395105203fc4b588e906ba48ac19c833514320f4c0f681ff06364ffc2d5938b0eb246bc3898d56918305147174529918214a4569d45506b62b064a9854d15a923064bb8529158223041ca835b06c222b47ca8ad125722b52460c8c11f2a2ccc597855d1c1a3f442a594670c3e189459b48d196e62de2294c52911a2515254cc27f0801234654c852992ee234433586810f221c541ca90451f7214147e3902f260a187c2ab8529028a09ec7178bc926362f2a54cc977164633dc07f84050f221d6c54c8ad31666519c2a584cf273a2caca258b3895a725dc4b580ff15a52c8ea2e8b3491a32c8c4bb896b11a12e86181862b20ed23461b088d089ef13dc035945095a74ffca2f4977966225dc569912d16592b4e5d08977176a403c56983950cca10142a785050f22155c38a902f260a051413d853b097e4f3c2c1835b159a4f3411b4ad392ee403c2a18ad2a01f15245994bb592ee463a5d0c97715812dd63118db092ef25dc598cbbd131b15245ea4977a01e25dc598498b8a9a2ed24bbc9770cca10143c8878f0e2a3c944c58b2d072a4c147f086d104f62ee45dd93f70b264e3c5d0498b96ea0e547dc861f080a1e3c79286651fc21b442a8898b131a4eeca204b758aa225924bbcb750aa225da807d00f166210143c8878f0e2a3c948f38b2d072a40bc7cf81450aae14ec32f83612131479e20287910e2a15245998395205e4c147e3814504f61bdc9e68bd2966f2ce459b93bb1655403e5ba854916f12ece311900e96ef3744104830304f23f740214b3197662cc45de854317992cc65988361080a1e4438a8b7716ea236c81781c901f2479a5bbc4050f22) (ReplayFast.packedGroup 6 0x19741e845958cba165442853979f4618dc33d9164a02f09fc5454f4d812a405a793c1af272e02541d34bd39e9a0cd20b9c1731e4d2eee5dd854917a553062d894a7066552fe7b29030a9631b0419c54a987aa47ac6a150a590623e061f5916097fb52c45fe8541180926d62a585450aa626d2570d1e91e022fca4cac83107d6493484e941913821cc404480b5089a3e024aac9550aa62b8249bc75b0eda34b48528db08e4f151c2a289948aab287c2a98936885b1554393842c937f26fc2a38c54a93f24dc2a38a3ca9070c7485a91ea8f6f1edca10ce11241934ae35d939105ba4dd2533c66928411146228845d1a55298e531854914cd25be4b7854716b525fe418897f098a03c41ea4c078be616ca298cb410a612fb65f6854f0a92301aa2ac0db28a9516e1f589c128314d96107945a838f071c9b2545b8666197418d83190b7230a61f38014971f30a4610854318a520ae0a6882a937b314c2a389bc92b3295c2a48a5a80f7403403d82c892ab25542a2895896ff2dfc2a58b8e958b2b142a48ac6a8ab0f4c34854218b0a1c427ecc5831fb11a3e668868f249a47ca1fdd2451e5e0feaa08d48521a5485e8f983349877133c90b8e2e971304a45c449af935e151c61d53f78a9a154447c516ba2d60cd29c9c3e724394d162c58cf88b7736fc2dd5343a45633dc1f48ebc987b30f48fe531592fe1314961c0f507a949ee63f8d19237d485614480ff00bd4816156820b1ef148062a68b668c8f191c35d4a6594c6150c5324a8d8c462d5c7e38d27151a190a5f6cbed0a9630b28f4c4af0c41300e2578c02a38334042298620a30333449004d9d9e420a3c6ce4fe9841616e495286990b1e3be27bcc2c305923c7c3154dcb898a20c4a41897e93273fa44c94155812a05524b5d19b298113ae16f8f78837f33dc0df40cf89d6033a0b9c17312d5069e0d394208037006ca08468380221a0a1c1c3831b95034e1a480d2a21313448c044e989d244226c6cd8d0c2d4696190927a836f125c0db4155811e05528b9c4d5242900e620f8038a27305349c94f93a4d23e4a883d19b268500d60528034a0a3466c9614337a6820cda7d3d19b26893a1e8cd8e869e0319cc7ea4ebda40a47f269ec5f329512b862a38ae0998b1034630c521028d2f2e8289297023d2b4e9488ad2966b19943fa472b8be63af20dec1bd166a4a6c9ff929104120c0c1618ee11b961cac1384b35837a08247af8b3496fb01a498a45ed87a2195c2f64b35837a2b4e1818ad28ac719e432e856323e52b4e10482c31dc24a6c1048271202a010c66280871e012a7e32e86590cbe0f4481285f094e74cac22380930daa51524d4c2fd04e5262e1ee83db11d5258624684b6837b205c0de487587ba0f6c5be48518b2e528a35fc3f9062e516c7cd41bd837a19ec18a823506aa0e4435f8fa5033225ac0ff83d70e423f1c73291728d7f06f418a867b046a0d540d58391033243e4a1c8dd9246e3ee47e385050c3e127c91886bf00ae214429380008d7f08d433d8bcb1c22158e20685f0893f158c26a91f885530c5408b882323f506f64b2849f0cca06f44b582a91f3a3d7c0f68681134a29cc3eb89a8855325ac56980f91df906f624f89650a3e06f4094898b12ca127c28f81bd02520c5c1fc86650d021e443ad84d306660cd427781ed03fe0f4c84c85ab07ca265a0dec6650d021e443b6875b048e21d40de8b51169a2d5c2008d3d0fea0aa453141bd837a31842a491e8837b2cd47e386bf0a9206f243ac24726ae134c27784f101fe03dc89c930f078244ba24fc67912ca21d454f896115a61b6407c91bb0cba0c6c29781ed23f6127c20681c9031a3e9c25983f5250201c4356879d26653e9e20686791ac210dc03391c101023d1c0364ad390ae26449ab90b522c521d633c88750a422b4c9ab910695a721d442b856315a625a433586810f1e3c9442b897b234a155c1ca8fa690eb21d48e1c3f915a521d6266887519ee03fca61918122e348cc8d74875a6ae19e41239409227245c432e83190636527c88a843710e944e64dc897d2272101459a879112861db454c51718cf20ccc8b88cf903fe4fda4dbc5410a9a26da8b5c65f230247ca4a6caa10a9a25325a6cb4d0a922d8a543ca9d0a922a1a591ccf701fe2c8a54fc3f9153d127e5c391c310122a0c02c866b093e0ad288ad09923f60ce2883d4c300221034a5f4943928615345334b939cfe437c72d4b8795062e1c883827f17252e1e8b5827f170e15045c44809a22a15244044c29984230a28b5d16b18592cd633586810f2e1a5c3c8876d0fea160c7e3862316ae47d41ca8b34a2c747cca665139a2c644e243acb7306c221d42a688ee89a7197c26984d118b945c68b88334a9ab0c0c13c54d3a52204a2a68d28d0235458e1b08d229363310c2a689b09a4724542a6887c8e9b458c2a4874c9437021469149e993d228b42a58a1aa99f2c442a48af4a99b39340078c5ca9970afc39b54af835633fa897d1f318b943ae1ad94ae934f269c2a48551137d269e615854d134d3fa62a0899492e32d8c2a68970997f03240a14c3d840643aa512cc3d225d27560b189d50a7a197c65f49d582c614fa121c24304ed24f649e89d500b6289261fcc3f0ab63fa2a28cbe928a2300aa64cb7306b6445a1c2c385034e1b5419a54c786b62b7e56f94c595e2))) (q (ReplayFast.packedGroup 6 0x3ac72390c3094217ae174829c818b094412b80c484a353e428c8257000a050c65f833104a2100c1d8879506a2211c90785eb26821f441fd85590f9517ae19883d70bd64a1c101943684a3146465f8257000a219412893410b1a0fec66f425190ca050c65f825101d2424410980130b36329c91f938919790946432820305fe0c1c1288d35997a3d0c9c485991eb9094665e833119f60944318814f0f6e12ec728852899bf1a9c8614cbd8c2e186402b81ba994f19ec833481b8d5a14a212bd4f904ae17fc1078207000a4d042fe81c51c9a1fbc1988811276a2642408d0c325760f342e44257a9f2001412b83b10bfe17f42018207041e0e8c390829d2185095e00288650a3217fc2fe90c3040e083c39080e884a3164c67d8f45079a186a124c2570492329c1288e0884af38c412b8dfa8fa7329c70e841f1c2d177e3e985df00ed1fbe7d192988f973d6c3308fa10b1e084a0a4c827103620443f787cb02922072659c09d20c1117622e85bf8b7e4ff212dc25b049e094c65e425b9966096c7184cd99966391420f8e529957219c1e8413b827653aa63ec209024a091c194833b1f460dac38786a129e23fdc820879504ed2e4e71c8caa903329242a48a328f0311ec1d8477194be3a142d94005800a45ba398c4150d591a767f183f08d373b74675928708424bdc78545d387da12cc275c3bf1ca10b5e04382d6800b0014a7c447b9e9a4dcc7df84ba85af02440e7407d88e22642002c00500fa0b5c098833885af04941948f4904be146472d8ea3049e398410494f326ae458c008936d07623b1c7b183411f3648dc5c9407d800a26aca7f807d03323d7c19c813b253a0b5c022407d935600147a4826d205a0ec41c88fc6800b26ac002833303320c6403e847b037a09e413a83010489006e097801a88f7001419c807d025e0ccc18c81990037006c201c3b105e31464a57401ba07e14646758df11c46396ca57801b1d8e1a6c7f78e4880fb00140cc89ab29fe01f416bd35722c6264411ec3e70d4901f64d594ff000a2644013c33306323d7c0cc94e6800b04941948005041a083c103851900fa009c0e6873119d653d416b8ec7075e3a8c12d94f1047a1a8472d870f06820daa16bcd3707523ddc7de8ea31cfe211c63e906929e1009e106820f01d232fc1038125065233ac6f880a11e160bc41d88ec7208213ac0c98d37195e18d472d8f1904a60b5c23d802685e30cec7bb834d1cb6094c5c940a1896633641fd407d8a320014103820f041a26ac2d885af0bfa02840e281cd0d3a1dc440c83ad0cca1a043c8807d0b9e174c2eb82f107f20c5c20142f1a46e038c1788e4d0816025a03ec76d040e2af47e885570ac24d4472693b900220f4429d842900fa059c3c084a29033073439884b3256240c23b8c3af01411a76a7a80a18a320014107820d014203a6a5794e3076102860028207135608342fe8519197e050c19894e50b5e19ec05083b10f2a4aaa050c20d0bfa19ec10385af02860cc4a0d8cbf29ca16c41078125208203a4a708abd05be0c2c0418457282615846748f091a6a3b6c6da80a0800b04944d5832929fe00140e281cd0a32031412382090e6253c4350870f06d60cec9ab91630022048a062c51919d607141d78ea304b603149d881230bd70494194833b212238d45c940c59d46029412d82a7040653d411e8e5b059a0bec37c9019003204bc6bf4003814a0b3417d86f92032407400140259ca22062002c9ab29fe04941948025037a07fc28c80c519d600146f840c584ee4fd41d84005848e410412e83011a6e4ddc0028b931b6e0cec3c5403799be39ac20e8e6e804b146465f89ab29fe04941948ceb004a38d48488e7f1cb6094c86f833b06824db47634025935653fc6758cbf028604941948203004a0ec475194af04b60cec3ca839d07460a945c94025854e26aca7f8ceb0662049482082b91a6e39fc01283f107ea0f5c72383bf089e3c0c40c80370c0639440628f18806f0fc433d8d8b0bd5009669b8ceb006e3b7434e9013004a1dc4785844f096553fe2fa81bd0bfd53f69f58e71081618eaa7dc09505c6474aa7ccbcb29ef0c545e94e61a05a01147a4808901760ec497994cc847b08f41768e60a9eb04bc7d14e61847a025481894cc89d71f4433d84eb286e0c2c3ce8e608bd70fd41e083bf08da3c142f554f382623e8aa78cceb013634da34fc5192999088e109830b0026077c044879d23a500de28c8edd1a6e33ac11180371e161a7ca77c48926f550e618a867b06aa0e94a1c54ed9ebe0ce47b194eb808a4a76043808501724a72a74c33306323d7c0cc84b329cf16ec1f380e31c9953962e993c380ee3d749e15437862a50dc03b8f5c920324042a4891aa9c74fbc67f54e1862a19eca4dc3ab06a9393e4c785611b6903a62ff820f01d202549bd42838506337a723cd190782081c1f84e4384a6391c20f8e568507094c1418e5f0c06393a658c2531cbd32ae6558cb09c7b0bbca4d4d03942215145054cad9a061c5a655ccab083632b271cce3d0842107c71c4e3d9c7a390a66fccdf1972180c678402f818200ba773c41f1e2539be77d8ee70c0639baa6fc6230df9537627694db87ca485aa6cc4b319b244be26984ef09e20f9407b912ea9af134c2ec94c109dd533678c8ea30c823c2a6b8cd8b207e0ccc6b8833890a3) (q (ReplayFast.packedGroup 6 0xfa425994a51ca205341fc8148805f17f49d885e31ca24dcc08e4023800a100c01181bd005e04ec9aa81028277008c0028173037a100c130943902074d5c897899c805f05cc12e802e804700140b9840300fa008c11182070b620fa41f5813b294a023c0a683f9082239440a4402380fa0e0c2c585b3080601f40118383040e001408186ef066203dc36481510baa539455e825b1a051bbe27788311e4117562c586c90bae175455e86611e420fe44188148870700140b98223a12200bea1c8bca804701f400281b90b2a008c017820707d25292017c5ff0426424400994fb0445008e002807d0372165482084030d92008c1c1802f0b661bba0dcc083011a0c2a011c403000a01f4820810307061b2401786ef040e167c19880f70b7a1c84a728abd004615ac2b081b91a051c866c582df0616020ca3d46ef8bfe084c84885df0d5a004ca55822287071b2427784d1213901f6002817315a601f41c186e586660c640cc8f5f01c652940e285fd0fa211542948e8507ca1b6e2598e508707001403e83828c23197c0cc84ef0bfe4bc49048fb08bdb22442a0888e87070ccc18c86590cbe3d7c0b9928f0bda0b0c1c193750bf30b5c1d845ed86660c6402894a50cba06640b98ad305fe40fc99f94fd098a17fa03ec07d0406083c002817315a617e420184551d0a178c728851d0965178e31a85bf9cce3c6228ec3e5101a529222ac6c90d36177a03ec07d000a080c02b94a507823c84228c40309dd01f603e8451041e00140b98ad30bfe14747d18f9b066a11547d882c500a2482228ec203041e05cc19884f321ce19ec5e544f387ca203484c413b8966381c782813a88bb1f943dc83691051114603e8203000a0544201845100a21bba228c20f02e62b4c2ff81030662080c16280552132165479083d1029e5332201c005038b05cc28f4151800a05cc25992890a3e1bba03ec20305fe0c1c03e413b87ca20349ac94a280fb00140b9807d1795040e91484f280fb00140b98fa3062a1e3407b90991eba022c6a4401ba2a212bc8f84005800a0ce471d813a800b04ec00d80051e92097c136820d03fe0824813807d0086423c0e28087010a022405d83b10a3a11c408186eb02a218f472d8d371e163b74779845d1e3105462c99397248639c41d38611066a261c1c741038276006c03e8043017608248138005041a07fc0e2847104da1474044808704be040c201863d1cb63c2c76e8ef31e3211442df4103827601f4021801b1e92423c22b826d0a3a0ec405d8085010e0014104820d03fe07148138593272e054c30d83a70f0e3e6c29e810302a20f8c4b28e4e80fb04ec00d8209204e001403e89848bbf15842b58f148b9f11b425ec0570872458a03ecf490a3209b4106807d097a12cc1fa8f0b1dba106c7798867299912f6136820d0a3200fc25e8d111e163b74235841b0dd63bca25ec4bb011e12346f4916280fb3d24136803f041207fc106825f0b2653cc9ab9163097a0fd403e924328e606ac574407d8b2617b4205807d15d22c0203ec6e300f912f62c984391bd20dc430d9473053a0e8457441c587ea0fc41e08de90022166430d82e90389100e375886714be18520e2c29d02063e6a09dd4f9003604ec0cc9357066647cc18c80050b9e09e41388403039a071425e926d0be9173e00d813b03324d5c19991f306320c6c32e8f5f000a0c0c180923b05da05b42e78275048a14a428c81d3157a1bac2f1861c8b9f001400d813b0666197418d83191ebe0c0c91d82ed02da06649ab91f30a5217d428c81d3157a1bac2e7861c85db15bc68c90c282db346430d413b8036001409d816d04ee146463e840326ae07340e29163002212f41218f1f05da32f225ed4730466054c21f809682db05b428c801b060204ec104820d000a32fc1d58c7d26ae33fc3c581bb26e639b4294885d1ca20bc6375861a84a312dc2468ffb011e513a0fcc8670c39074e259937d1bd104ee00d820903fe0834002826b274217d409d816d838a04bc3f7413b8762100c66a872100fb3e1430d401b8036011c00d807d02760494806902d1e92097c02280bb08ae146478a91d71a6e3a8c7858e5b1be2065423c8049059a00a4659407d803617fc03e813b83320ce47af813a80fb006c80686e50b6201f2074ccbd00aa38d40dd83fb2479031667782531cb9006e00d80c52961006e062819906660ce418c801b018a0ccc18c831b000a17fc2fe93410ade346425083710c6203a40e681c5012d03a600280c50666196432f85ff0cba3d7c18c8339063615bc68c9423054e17f425086310ba2187c653802729d24d042cf812503320ca420182f3267e4a8428c81ad1c5603a42b0816c81d333643e981d3049603a40fc86db1c9103a612884ab098612f2062c0e9018a04bc7cd40e981d253e212bc5df10cd03a60628cd507f200147cd80ef037620441788207041e03ac72390c30532320c12b80e899ab4a0c20142f1818a001499d83750e4a0bc2666d3890c2d320e10780eb0616391c04493dc804733346718cd50046320a653c6eb0b9e1282408d4f90bfa17fc2d78207018a0c5c1fc80051c9a204414c8ca7039a071404b8631087e1852653c0c50bfe081c2d785fd04ae083c074c51901d1095e7cd83170cf6506c86c42519f72289a062d4f904ae094400281c50fde03bc06287d1040e) (ReplayFast.packedGroup 6 0x187644a888911323f8444344219ca243540fc402f8c3a00bc20e84211d6518767578cc1083e3aaa308c2070b1617920e2c4b307ea07122f2cff1166e0052240c48108f2334a1c9c3931f1e503483c45e38bf612cc3568965023e2cec09d915317bd177e2c98cf88ba719c4a6f44b78bfa16d21c1c4690d8e1ab2111c4af0956287a0e2c1f9096d047e4b28a18800b047c002822301f203cc07f8f63008e3cdc0e290150086021c0428309076211c42368e47066d088e08f80051f460ce419a8f490636088c178d36d0761088e0e4908e838b071408f800501f203cc07f8f63008e3cdc80a80430106021c04280890612530c1d880130312115c19b826d041a1844111839d07063eb420b92cb07c6178a111c005023e010c04194c30026021c042833704121e1c106826d038a0e9c11194d307c606ec178433783323d7c1d3411f823e07160e28518823f00142f2811f066e0f9c4068ebc866f00142f2811f037e134c19b83f100220f0c1e0861d1f4604bc91c80a70a7e461c78a412f99d604b40978df0837f33dc07f94da823f0cdc2f2800509a618440df8e8d17ca1b94106820f1a3215642e9811f0bbe51f408e45df9f4600140be853f0bbd047e00285e50c2206fc2698e8d023d1b962f280050c2206fc74684d30dc918461fa92f1219a03fc79084f0866f179430883370b620f9c40691fc8c23001426985e50c2206fc2d88e8d0dcb066408f46118bfe2c8c1fa45e5800a134c2f286110c3a3e8c96785b30b1651da30ec00509a62f2a308c00509a617945e581991f464b3c10780f30bfa50e4097811d27de1e522f2c337000a442c2f281f902e2088c7d1861108e206040c18ceb1dba36dc6f8801d025a406a308c00522160cdc2f281f90ded088e2948965044631fc0948f7f0bbd179600293730bca3e940e48cfe8bcb001488583370bca4a1c9b986111f4603cc08e461192ca2cc22f2c4b30dd6122423785db80ce12ea19bc005066e134e07c9320896f259411143378bea17fc1c18bca84a32d4c2a48b68844712cca1a41f99dba3c2c2108cea82772ebc2568bd482070c5c8a194b7277d01f646c84ad11c100be661841b198d008e4b28a1914f22f6c7258bde800b00140b98023008e010c04184d30a3e021427880f70239008e0818023000a04ec19b802f00fa341c0cc83331ebe0ce41bb827926ae0c6490491f30a5248ec276830106120f940fc8e5080fb00bc0818005041a07fc03e935725e213cc7d1407d820604ec002802f03fe088c03e8277066e008c0b984d3294a16641288257292a12d418b85db02a512d642e861a84a316640088fa3062a1e349b3834f07623d949ee422380ae0f04a52407d800a05cc03e8bca83f312d4128407d82060c0412e81ff00461b94002402f820604ec19b8023000a03ac017819906663d7c13c827526ae197c18c852906020c24a52824500fa1bac21f8439096e1ab2017c13b0206008c002817303da07fc01781f904ae088c02b84d32351095e13b824327a217e2111c277043603ac12b800d00a2020c047841508de12dc356822284af3e8c07b84d3294a06ec1e893610c2907e6081813b005e09dc0ff8023066e00140b99355292a4d5c26994a500fa1bac21c844309661ab44c1407d8b260f442f085e526c20c5c976861c805f040c0ff813b004603ac002817304ba0c04184802f00ae1bac26994a50b3210fc21c84b7012e1ab40fc807d004600bc002810303fe015ca52843f027603ac3758439061212dc356817304ba1664180809703f2004430841f98706490c2948ebf293100be081830104ba07fc09d833700460014372935709a652942cc83d104ae07e4017923a84af16641e881530c36095c18b923a8dcb05cc7d1943901ee184628e88651a69147691c90d8866f0824a6a413b8206008c0028337274204ec683819906663d7c19c93570cbe196418c94a71a3217d428e94228b9315ac22891871e11147618181530ba209c209dc005020607140b9820d02764d5c26984f1066e040c002802302e6083409d935703fe52941e084d30bea0cc42e4815288a312bc25588ee866f001419b83330cbe1c8219bc103000a05cc106813b26ae134c22841f98dd607e2081c005066e0ccc18c865d0cb2197c7af8d0700461bbc1bb81031a32508c19c84ed06660c64372851d0c21040e19b81028e43071427746ef867200142ff9341298215ba365c6eb10ce128219bc00502e60cdc5e545d5a54e3edc95d445591c2150446f4337804600140b98fa3066e115427685d50d964d041f494628d97424483182131c6a50e49d9859b1d0a177c30d8f351ca1175600284ed01ee083c10184f31a3212cc97883ef19d606ec1df8dc9272a4cac2ef4455800a008c19b817301d61754848943902e6147c22a45d5862a3e8c011800502e6080c0e284550b2633ec3c6920a866f0c542ff85fd066e1cf2201c43d012d0fe64e7854718c90546a2f8a1928be05444744383846a50e2111c8210dd220920a8d45f23b104ee2ff85f504c250e2011c00500460ccc18c833903323d7c07194a5027613b41e083bf294e0f94995852909663944a7f91488277008c081c3330cbe1144002407d8a5200be33f8ce0804700140118403005e0834a6c85f508aa33ac2f18e851b9100be201800502e6008c03e85fd08aa3a1401782070d96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe4a5f878080734f8401c4127835e0e9a01cd125076100be9ab817329a2200a00cc11317a5000600284b3000206647d1802f003200e408994f680730c5433e8077099a350c07b8f5b1f422f1c6ca805500ae4bc42ff85df0bc2053c28581f90fca0a0c4134019862a001433e807703324b3c1f981ff003237646ca402f800200140899123096600040178199000a00e40898fa30bfa049c33e8315099a350c7ad8005022619f418a814905ae08fc1d68354829306647d180f70bfa001433e831500e60e743bf838528560eac4238a110a82284a039d37106a900e600080051f4600bc0899123062a208c2598d430d7e4d142ef85950bfe29cc093881d0a82207a017c02f02e62642017c001259e00642fa8005224612cc0008fa3024e0fcc03a8315000a350c07b802f1eca0b5c31e80390106022c0e74039848e001427c8bb503760ecc7338d3b1df63c4c01c8cf0805f00040cc802f04ba1e52017c001062a001433e8355075609da00cc3f3259e06640f683151f46001487c82a90226015c5e9932b0bbe05240de886b10c63c743d540018966001400c800126ae0c040178073031e06dc10681ff04d608bc0e282458a4213fc1e58e4c845f001418b85290a1610820dbd357066602ac90486a50be9063e01780730d8e0064000830306120c049ab8005031e07fca5284090796025c0db907b1e8618520dbc01900024d5c0398005031e07fca5283bf041a09ac2598986831f0014266807326ae0ccc904850b09dd01ce039899081af04cc55e4073805e00640008301096605cc03980ab03da362c10680d7066a049c4b2813b17be2cec5ed82b11cad049e35687211ca1035e0008019060200bc03980ab03fe4d5ca528011041a362c00284cd02e60c0c12384b30cb20c5c19892ed0a521ab468c93c507560ebc06b8d6f0dca04ac09384511b65035e65c8cb5192e426c66540ab866609d418c824480e700140b9935704d617d47af83390666535ca60865d0ade47cc92a91a7089500be0009357003212cc00291c3005e10340188073015608340ff83f50a5239343dc40aba6ae47f2039c00526ae09ac13281b70ac60cca018c59519f20c6c18c9114805f000400291c3003212cc0178031102e01361fa881a806300148e18679096609ac2f9833906660fd4294865f06362af40998c60805f00049ab8019000a165467c831b005e362c135822e805f00049ab80050b2a33e418d8319222a19e40b994bd238600641808303099a4bb42de830900e6091c17984b306520ce4276872b24aa14a4356826510062e4c30f8493153e025c221818f07560ebc06b802f009a4bf41a086df0e1e0dac1b68e0d080a1e5c34b864908f21bec01880ab1931180e2fe84b3044634cc73e8eff0c063c4a30ec50b0009000600089908c07180c49e45138a421e32000c0050a263e6c19a80e30002178e90486268003144c7cd868f01c60ce42fe83350636209429483190cba0064432904102e635c400284cd0966178c4108d1905fe1aac9e283af271216dc1418e430002339c63d9097190916de111861d19ce04b46f645138d1e17f400c80f70a261f440dc83d510ba0cc4a5385b690bb17f43e881b9066649f479745138d1e17f400c81731ae212cc00285130cb20c5c18c833101c614a484c8895077e260a289c01901ee1a3c002833310ba22241018d950a2601da444c6ef1fc6104a42ec68f0bfa00640b98d710966178c410872105720eac72883750a511a3e00c800511120ce419a831b10ba3ec44e7868f037220924e7c3350c4e4bc490446278a16189a444c00501ee1afc444833101c65162444c00506660c6444485ff139e282a444c33306320014444840d1417038c84c488981ee001433c8173099a051c27686a4803300644c846bd866609c418c93d125b91aa650c8a171416284c2568ed0848304cc28a4019896600140b9801911120ce47cd85d903fe14a435e86a904811af67b28f4d07611aa619c9357066a47cc206831b03fe4ffc7cd86a904c23ae4119906f0d5a346435e46a9866a0c6c32e86591f3613340b985631936346435483b128460b5c31d46a986361aa2444c01911120cc413892dd02e64f82444c0f726ae05cc00283331f5e51640ff82418bea095a00cc1730032024c7b283b11e9a3f7c7cd40198966001412083391f360cd418c8889054e083c44385ff0a5252944e78e73108e088c74f8e5719ce35ec16680a525ce00624e7c40d1f61222619a831b06724d5c44485fd104a3f8c209882091130cd400284cd10ba3ec490484f490bb0ce400284cd0bfe16c427a424190ba0c5c071885d06620c6418b865901ee05cc2598005213222242fe8241112a0efc2db89878a52260e28581f8912b17f407b84cd028e13b42db85e291131964266840d028e3ec42768dbe90bb03dc25980050666217410782030bfe221ca2c90991ce6211c08f82231e1613b492c85e2910f0154041946690bb0ccc07b8005099a4d5ca2c87cb0bfa195442e8413077e16cc7f1485d8bfa2084412d27f1e5d208673990630bc5204686583350cbe196481e48038cf238442f84039802e00e23f7d0cb252e046a233c46726e6359a275c4eb07e11e1e3c387b98a4207e23c6c5ff0389140e28188028f0f133489d472189da4a7a377c09501120c2a063c0c71fb51b966f6841f1bbd) (ReplayFast.packedGroup 6 0x3184a779209081a17d40fc4001804e001418a8019004e0664017820f07e617fc1018001000a19f418a8fa302e613346a180f709e64a2401884ef0b2a06dc0c78635218252fc82e846f00e60ef4820903b244a211c01c8037137100e64978547142100be00280271f460664000802f0cfa0c540898bd3099a03dc7ad87cb1062084a017c02f004e001433e83150332000496781ff00720f5c06b92890cfa0f5ca0b90c11cc9035e002867d062a4b3c1eb8e65097a448a01cc02f004e4b3c0cc81ff000a0c547d180011a8603dc01890c10b3a0f947324031901a06ea017c027062a06640008005005e2034308402f833200140179091042617fc9728b20805f066418a8fa3000a0aa48e1800900ae044c31b932b0bbe06f48a44027804e00bc000880d006203a406b803881d31b1c2448f3f2315035e06b86c708d20efc8118413041e02249f440d78d8e20340028333063248243608e4d0812462c2344031800220340138005081a485c0028027081a103c018802f01ae03a41988611204603bc9b984bb2062021c1d883a702063d145e941038cf2084c9d88f5b1ef6127c79140ef8662035c2ff80ef040641d412285e103f2096c08f40ef8bfe4244109884703be047c27f81f881d3001420691fc81af035c19881ff0bca172c2ee827681af09e42eb82708063009c00094ef26ae00c419c8f9b066a410418d920908d60f1c8fd8f2f0bfe14a430e81f880630004017802729de4d5c06b86c7006203a4820846b077e408c209820f0ddd03a6363800506660c6490486c11c9a10249bd846880631b1c1808303229a00c4106902308d64dcc84540318d8e0ccc018920928b9035e013802f0002001433c840f081a4dec07491fd20820cc406b820f07ae11c206bc3310cf2035c9d8850d23f103a601380050cf200bc40b91c30a5203a419983d703fe09ac12281f881d30014013840d23e5035e1988f3101921f2a013c02f26ae009c00080399f360cd401c91f2804f4d5c01380d70bfa000407480c907f503a60818331005e4d5c01380d71ce617f40008bd301de049c331814907e23d1401186ad250e3d3c0a78847076239941c8933701d208bc202878f10323c94368414f8dde4dea0a4c6551ce607b42fe8fe3054e0524423814f02da0e4c11784050f221e5c3c7875b10321a5c79287170fce1fa4546422f946a1524525416d88f64b720a7c5fd1ce60524423811f06622f4c0998e508293001419885fd17a605249bd8d6110ad05267f182b9060e0bfc820865501de0524723846c8293001492a86ad086247b4a4c8528824f00bc081833126ae009c06b85fd17a603bc7398001000a0f5c09380151f423d1426a8149108e047c94386ad1e9e4dcc1d88f231ef611ea0a4d0410dde4dec235901f1e8603a2093c3d709ae35d47f18241045e063a081c02f26ae009c06b85fd000200147af83390666197c32c831b0fc2432c63083fb048247cc85a8103076206bc7a68570820742d429485fd276e4e7c38e8de90206188c52041039df63b9c67840d7805e4d5c0138001000a035c1998faf03fe17d45e99163020609dc12193e527a2025485a81488207001406b8333066a2f4c8b181ff25360c0418490410072040c0e985ce820752e40818d610dc5035e18b80050636196432f8c6122c600e685a885680630ce435e823d060217d40554027800a19e401780010062009c06b83350072081c0ef81d92851035e000802f0062009c00286790cbe197418d83171f6231842ff85b11e5e495485a84390862049c9bd80d6824f001433c81271b0e052657483b10ae22042093c0051c7a4a341d890291021035e7d885ff0b6241042384027800a19e4199865f06363ec463080270bfd00c60028679005e000440b91c30a5200c410481ff00720cd432f865d063647cc63093b501ae39c49ac8233024e3c1425e84b4824f1ab4723816d024d035e00291c304124ed40f688170cf24ccc30f80d70c363c14093c79d27d1035e8e190b5102e10a421c81bd229e32b41fc40398cf20cc483a91f901de14849eb4031902e00148e185290cf20ce4199865f0cba0c6c18c90cb18c2458c12090b51e8200e41808303229a48ec018814926b205b47b44031806205b406b403984e20ec4119812680630c041328f69100500be0008005005e00c440680390bfa1b1c0a781b70bc60cd20dbc00500721b1c07b83fb036e104c6ca8f390112080c9f441b787ca3f8c204846908de01a425d414f901a05cc0028f5f066648248f9840908d252fc9bd8780807310342ca91f319f100c60178001000a13340b99357225e53742848c9f01ee00c401c8fa1066201da01cc1730666372c18c85f504ae0c040554031881a00c2017c00126ae45ac9ab8173000200bc01c815101ee17f40a781b6845f3d2c034846e836f3944a6e86ac831f3d6c9b386611f420f3c2344039800a00e40c785ff1f6233e44068594831f323c198934480730ccc6e585ff1f6100be000817326ae44bca6e8c9f01ee00bc01c820d041207fc8fd85f504ae41040a4814fa6e6046a0a4c46b0d5a10e421b81030a5100e69ab912f29ba001426681731ebe0ccc6e5865d063247cc29485f507a2095ca2686ac805f05cc0009357225e537464f80f7000a133440b91c30062165429483d1087210c4569802f00724dec13286ac8073)) (q (ReplayFast.packedGroup 6 0x3be00880ee822348cc864838a821b0e248c483b0820742d49a8801481f3189463640f7853a3332077c44325c503a618085f881af19b458c40bd8b3232f47ae863c81574f8c78b40a18872186a02fc14b0a75013622080bc8073484c201840680470ebc0c4401998823c6a002cf8316ae2672000c001000a13e400c833b03323e8c18a867d03da3d2412f8f630762044c1c8839d202a011c0218f731e6e045c12392cf07e607fc0418089013231749b38f85282e0aa483c80771aea166401180391df619047484039807211dc20d872f1cce01348048e831cbe3aa469d828103ad00e671f8ed305b23b7a011cf131cae3bfc16c8eec8033000400c8023008e40340e480f90319008e000800526ae530c0098011004607247ce803f01f246ec6e88f471e92097c1d8818d13460e447c29281030e3d34918907927e610dc040855702723c6428293e280474d5ca6180110002001480a908f0086021c042830907620cdc1d38189041204a48e18161159206ec66640198002001400c8023008e40340b980391e92097c8168045041e081c1d88083010e022494e8e4d062e3e6c008858f166e04fc2fe907907f61a9c25082d50bfa028402f86a8814317f4301805f9cb6093c7514039a9da0002011c00126ae3ebc10685d90cb2197418c93130262523c1f485b8803300040118019008e40340b980391e9240b402282c507624a740fb915d1f3500e6806904905910066000935704120c0c94893ff1ec60ec400c90bd267a3d345be81ab0f85008e00080050072028402382131fc601142ff902d00be05cc09f8319010a022405d929d0d3a040c011841307c50286000803904be3d249ab800504da02847cd83350cbe19648f989a3015605cc96f80d72412409c79e86c708d6264206bcf530a521e047a68111027214542b883e3216a0fd2055c0011e92423c0218fc1076102860008131000200e47a48f63024d00e60008f5f06723d8ca75935700020ce47b18f5f003200e41398d8f076100e60008339017242ca00cc33300020ce47b18f5f000a099c13785f50ac60ec417781ab074d000600c8199000a19f400087db1f4a0c5401c83f3041e0f5c05080570106023c4d084bb0bfe1e1c37b40a180320c54002867d00021f6c0cc8039041e0f5c1018fa301e63e9461e94171046028201cc00100323e8c07980050fb63e940cc8039259e3094046808f268218ec041808f097606e429094cd0b5e16c490c845d0a1a2af201cc019000a00043ed8fa5062a00e402880570cfa0f5c041808f097611ac00685210dee2af46f3811e8073006418a80050cfa00043ed83d71f4603cc7d281990156512c3e590911c6a0e8c32d850d01d249ac66680388157006418a80050cfa00043ed83d71f4603cc0cc8fa529860aa43b980a180ee166401c404d97b24b245ee40398c6a148407492870b7d00660008005007200649a1820f2526368c6688f3123760ccc8fe83bf0cb2318200cd3570072000461e8013002200647ce91b91f364a44289927b26e63f7a00cc0390002001400c81c902e603e42698dd10e4617fc28584b3009900662948039014200642ff80ab0002070c3f740ab800200141d88781187a004c00892fb24f6211c4d185b6803300e40508001075e02ac00c851323fa01ac101907e8033001405085ff002640fc4d1801105fe14a400080ab0a42144c00c8ceb1cb61c8c199825301dd02ae07f90390511028600080052986082494d830316ee004426b82890cb203da01cc03926ae000475e8011000a4d0c0558f9d062e3ebc59b80a08157000405581c303921fba050c52102a217f405083fb084102ae9ab800100723af400880ab07621e0406b818d0342061c1d39231010e4e4c03840d781f24322055d357000200e475e8011000a3cc408683fb015603e48dd94cb031902ae00880a100024d0c002852101ae10840a88301041a02aa086d357000200e4002810d06720cd42ec8d8b0bfa158c1718aef031904369ab800100723af42c780051e624d0c07c852101ae17f41358faf0cb252f490485b881af004433c8cc4807300e400080d7066a04340a4817d0ea5052600083350db2049e86483b0821b000406b833501fe1b6401c810d0a4214a40b6811f89d607e2086c00101ae0cd40799357000a03a62ff85f5166e530a06bc03926ae0004002831701ae072407c84d3076206340888507030e0e9c8f9810d010e020421b807081af0c6418b831b0cb2197c9ab8001000a035c08f852118c214a40e292090f0e122407484bb2062103405a92ea823f17fc06b831b0cb2197c9ab8001000a530c630840d0be903de1388c610bae17d206bc00101fe48ac0df917080e712bc2be4039a6ae00e40398001000a035c36c80f70d3a053c2ff878702a103de000833501e61b646c581ed000a091ca61830104d62cdc29080ef1cb625945ed8bdf05622cea077cd8b0a42071407793770872074c6f48469218e3942077ce5b1cfe48cc8648db721363b1a06bc03906624d5c039805f06620c5c18d8001000a530c180830900320724088818d012e532c6b0921e80e7000400280ff245646e490a8335037e0fbc1e0830106120c6ca65840724c500e60008333000a4d5c14491bb1ebe47f419c80f3003100de5c382b3150500be1ed83dd17cd009e3118f288033196432f85290a42) (q (ReplayFast.packedGroup 6 0x9c41a783b0810b100c13884ad010a4b4c02144ad80fe017a222c56f015a0fa49a0822b23d6133c39e932281ef06b471740ad815a08ac4c88b4f268215bc7468be521a6163407b90770d620f841e392ca81ef1ca407b444186ca2b7a176ceb9236d05a65768fcb15e1037e1ce87250536441a056c56f0b1a4d041bb822b00022f9474680ad0bfa264488080df02d2363415d824884b704140c6424982de008a0b4cfdd075e05a40829073031a056c2e54169821e16fa06fcfdd0ade4d0416486b1094251cc061c1c3224d02b62b78e8d17ca16341bb822b0bfa19ec056923f0dde0c2c06184ad088a0e7474085d10941030e29b923b1ad6186a056cb4f04560ddc05685fd0ade3a345f2858d0a6e037c061852081bf02b411583770b1a17f429b8a1b0ade3a345f2934101be011c2be81cb28e64aec75c824913d1037e1bb858d0a6e030e17692c6815b15bc7468be50b1a0ddc115800101be01d499184b3018614dc056923f06160eac91d80852576059c30f85d1236e443429d40c39d1a12b486c81a502d102b62c6856f015a14642908d3f25a64692056c3770b1a14dc3008441008e030c16b829d257634242e8889b04b635746bc8d4b1ab202b47b340c3a682449c1d880c31f0a51cc95d444186ee163429b867b26824b4c2be81cd28e6185490d928b02261104208457d87620bb67c282ec8a6f19ec18e839d21b23a0433085d10a6e1852256c58d0bfa2f942be86310c66111414e861a845700042ee822b0dbe1afc25686110d3a0d942a589f28dbf12b459e45f993f615244fa44ad84561774000866b06be0d6c2fc82370d82192435f89e713be276c256839529bd1afe86783030d7e481236ccfc7046d17e61ad835f0456177400085f90d4a0ab486783031ef21afe0e493811f2d17e6000856f0bba08ac880934106b60d7c74786a5055a189c5f28e8d0cfe0c9c929942e84571774000822b0db21b7c2fc86bf046d1b7e59e86d98bba08ac00086c10cd61a043c8871506b608dc1b081290db2152c5bc88ae8db30d6c52d90f5158d1b0600094c68b5f279c2a489e0845708ac00085dd0b5e1a742fcc36716f245fc29245af967a08ae2ee85af000208ac1ad835f0d4a434c2fc854b0c063b4458845af8b5e00041ad835f01ee1a922d7c0010bba0d6c33586810f1e3a3c79285ae8d3b2abc2a58ab6845715bc1f493412202464c115869c8d7f2abc8bd8ab68d7b0a945f286988c93336c32483e90d560a3c16183ab1d0d1aae8e3801509da52ca354c76d11a24ae4329854b170918de31b854b0a8229ea352c9df0a96279a34ec3e9238e0054276868f82ba46ba329cb8325aa2e6207bd0d30b1a15bc7468be501ee025432945afa6820584120896b199e0e4492783fe845716342d793d521a608aa329cd19281d19262dc92c3254918de54a854514f9189e9098fdd009a45cc950828d058518869968ab08c3b15345884611a65e34a44f3460f86be2aba301c4ab238a2b522fccaaf15863f8457345e38aea190a2eec001299108ae2c68f1f24da08ac66645d99eb2017a2ebc47f25d248ec1d840e9a8d20404007829d1f0a03a22eac2931b1916be19185ae8b9f10ec64393dd03f212349f445cb80ca16fea3983e08b6f4a3ca4082a48b5f0ddc2ea93d4808316b402083d48b2b315c4bc457da576128414e8095088915c61488d8c849b274c2a489d08083022c02a8083011a023c6a280410499158e3348c9483d70f540f5941285830f54a09424d80a20aac12682c08aab164c99c4515886a025a289c5190bfa3a8a287c7510e2d11ae23591ee80bb33ac02e8d3689ff28ac2a48a3c89e74a9c98d44eb96e60d7c24444d3994e17fa25ec9290a9a274a25aca450a9a24e2244d4bb0aa911ee329899480b72a4c02d8bf688f3150449a446b8a82152c50e445d936e26f2228c94f0a9a2a8a225d253086e14fc29c9169030210c6697846c882727242a68c6a852b12ac601420d87fa08320dec1bd0529100e116823101ed06fe0df801487f7187c322407d88a201f21fcc6810f221d6c3fa86f5181e153c61a43f387223ee20dfd253037d0f8e00683f1251107fe0dd81ff00290f8665e805503762c4c00a43d98bea14021ebc57f03890f3e96c8620879716042e143c789324f721d9c4371cc90e4e24e8936870b15245cb437198aa150c615436d914a1534436433784f605149e64333a23e4c3a198c6c7077a48842878788853f220c2a6891a8123024414f935c863716340f582ec8633358421d93dc862b075432242d98aae187c76c42d58d8e431c30a42b18c46249a154c8db07c2238a05ec59b01790a260d68cfe850748cc9708e2e850319e424f901e84bb164c1b884b484af021c8cb4245a15a11ba05ec1bb017a015465e424380ee3d74871424182c2136c221853e841b16042e086e70b4903e610685490c4603e211ecc39202e2e32106c6231fe908260c0853e840f197c42842038b3207fe9da80a083f3021c044863c817b18d40dd860f011a02f20a0d281028206320ebcabd04da0f8a0dfc44307a106f60de81bf1865074e7209406838b186c2f58614837f0f641ee8c0c837b0f6c1ee8bee82773c7409d41b7a21203bc971843d1d6d063e2a4887682db31bc2ae8c4e82a317d4121414b9d82332420f8eb4829315345fc412788960f4208fc3dd1bad) (ReplayFast.packedGroup 6 0x1c8415383030e4e153435887cf0f9a133c546899b1bc641dc2ca82c304f60a341a190dd028a0e4429d853f076202c4640472786060a9c35184050f1e3c943cb8697048e0014416882f17f22a347c18de320ee165472088c104e209e499a8b728e431a8c3ad87210a9a1ac438889448e431d6c53e8bf90e234564a2a8dac8df70d9c47746e78002445a154c98b0551029e11a913d014d1b7e4fe90f68c1f183c4ef46bd9dea52841b48f2a8d6b13c49f384ee8073003401c40ef899e03ba358c9b513251aa67ca91568543165c15046a38a821c9a107c20f230102862cc80a08d3f1344a124321a66617fa08ac321022913a607a84e88d3b0004868438790264b2a003c387000d069e56481a68cc319a43884649a60619d231bc0f5037510fe2c9920b0022054c68c843f2832025c76591268bbb0eac2ec83af05fe500c2ee82bb0c2e4c6ca3a45dd8312063406583e102dd17661498f75071a4a8c24994528ba332dc2fb8d468b9732dc7c845bfa69a35ca2dbc14d099e1b2459094788b6b0534267920c8a4f124c855450d9e0208da25bcd192915111e8e085851e6617041db85270859103e9a0856f1bde08aa1a6c6c90d22443c28f4249912e08da115c3e9295107ae96980fb03923e4c0c3408581f6072499390fc8083133c042401b899e1764a204005800a010400d822b0a1a07ac18186490b760fa4124946f069a014415d840f001e471c08b851e881f0f5400a85b5054217f21a6c30305fe0b1c22385fd20ad09262dd83e90d06053426783d5241a12da0f5c0050a1a010400d822b025249040f58309060209241a684050f221db45ff8bfd170218b42c286a30c6d0d3633d840e84931a0c0a684cf00e243f4124851f22ae0fa4a4891eb069909260a68039295107ae0f58737025209220f5c6ef0372286c0f583e90b7507ae8f5931d03d5163e0e48184881f17cc11a872b081e44b2286c01b00820bcc5ab8bec888f0b1c02a858b0b7219ec1f4850d23d63b84a4d440f8cf617cc11a903706023684207863a88830c741ce8e9b0a3a19546a1400580360104179800483d715cc22383bc830b4d7c0a14041803608ac020858b030a07ac16185b926a6110432483e91dc247ac33d9441262212b696980fb0392042c90f44418cf62f941f683c3077e42dc77092f90be107ae1158041054616ec11580410036061422081291056162ca3c81eb05411106020822b00020a8c208c44113d1061611580410b16006c0c282c3059216e49a9806f095a0fa48f5850d1dc219ec044879d0be233e4208450d851e482a256cbe507da16dc1e190b6830b08ac02082a3030a16ea1becfc71f05061611580410036162c0c2899106fa0fa4115801b0b16061433d882b23d63f241508bc486fb08ac000858b03d60a84a3c814d12aa1f1c1b387ae854717cc6a042a1863e46aa0f5c67b1c020a8c1508f2d28e20254898850d274d061633d831d0e4a43648198e011a7e1cb2020c01b045612b42df804105861924164827b1dc206142fe8271202a4b4c07d92c70392061c1c8922d028a003c7d686650d021e3c79287910e2a0df435441859dc216d4933922d055d010600d85bf045612b4020882b030a16e432d858f09ea455c07a94a8830b061409483e923d607ac9408043010e072c150818d01ea00541a6c22d232107ae1f491eb04e209e411685ad238e350c28f418581f607240c6928101d1010600d85bf045612b409485fd0b7616d432d865d0caa51c40c2804101ea03448d7418581f64b1c7cc810b030a0d340f5816e8b7f006c2df8001080a1e5c34b91171f06188c321836700f916fe00d822b022619942df8681048e1e5c3c787630d2e3c947c189892812188c5708bf521da30122dfc0010afb445c1b284888a6f3a1472844d38a22045c08044ad803608ac4c884ad058652b416485fd09a64b1c1d8901502fe09c486c8ee089a70e8c1ce86bc895b006c25684050f221e5c3b687630d2e2fb437b8beb23822b82256c22b0036264425681130a4219f400084d30b721a6432d858f022e488c29b93f504e24a0408283ad031914de1d882af0d72072c1188407169d134e25692750456006c4c88129022600045f28e8d020a16b415184d30a6e4a0402181cb031914de33e8271068e00ea269c3b1235e072c0e1941d008634fc1a58270828304fc0a044ad803608ac25985fd095a044c31a869e895b12cc00085211c463a8c785825500fa088c222c36713b9100e1ce922c86ef02b413841359dc248b41aa40e98f2a09c2056c135076102167c9805e8037006c11583770ade02b4869858d07d24d048f58d4309a6482c898861f241a08e41f991b6803708ac2c680ad0ade0fa49a091eb1a86021400d862517f9006e33286810f2e1a5c70685610c86468c00d40df873a0a6c828408584561634056856f07d24d048f58d430002133c06f873d088a02142568a1b080603a402f830907560ebc0af80710d6a1e8a256c58d07d24d048f58d43219e0a4400a94910637042c28f40e9800208ac9a0856f0b1a02b41f491eb01be133c39e8445010a510433186810f1e3c943c887151a86286c201805f04e205140af9281063609ec87e87a3072203a486e836711a6152c46a40e98e2a0df45bf9035158d0216a2084cf1a86021491f8303199a12b408780e8810b021483b8e41277a)))) (q (q (ReplayFast.packedGroup 6 0x6c2090c0fb1df900de0d8803703921ae40e581c305660484119c42b0fd104860d8803703921ae415981c3039608cc09084f9084a0c3414bc593103108ce0d8803703921ae415981c303960ebc2cf820307e21af42cf82ef012e048427c8425061a0a5c119903108e2085c3154425880a1e5c34b87630f221d6c33285810dea17bc87790450c4a170c2e08e490dc211da177c095086a0a2495e42b3836200dc0e48382806f0acc01b83d3080a1e443ad85a30afe0bbc1d0c4050f2e1a5c16c8c870722187c67a83b085df10143c8875b0b560bbc19682e685df2094173d19918a10ace01b83d30cca44d40abc23706b62d4201ec18d031203b49184037836200dc944803d0d7a199434087970d2e055c159881107621f6c179830902b2191430f851485670e441d08fb905b2411430f830d0b26206430b81a71f0d055e0d88037007a199434087970d2e1af417383b105e60bbc0c6818700b2192c24e8f7f084e055c17986650b3e1a043c887970d2e1914325861f197a09ec4b282b3095e1492186d0eb06190bbe179866501b61a043c887970d2e1914325861f0c4a12747bf8825020a0c3400785932476185a173c03d0d7a06c401b859f07220b9c21280db03420e9c17582ef0c2e196c32a85930d3a0f62212c6651f721a0416c90450c3e1e4430b88250b260c32173c2e7053a07dc8f1403d836200dc944803d084a06340c3806702ba05640dd881910360a2487f4425807a06c401b928901da06ec40d861f07e61e341d8843926fa11a2144c435091a11a201ec1b1006e167c01e818705120ec435b928902be06ec21246b7836200f4a36442786024a247e78e03086a11a42468618851306840fb871f074e0bac1778cbd0c2e003c10b88130c4100f60d880372512167c06d80ed037600f41d882f305121096944871d0fcd0c365848541162100f601b9289036203b47a68fc107223ee430f8cbd05ce00f2144c59f12ca10143c88797104a1a5c7718c508503188c35b8404806f06c41448187028a063403380590252167c31080e312ca1e2c01b83b107223d3471e81a109760e9c23482eb0db2057c140802d1f72141420287970e661e4438a80f91006127c1fb830d084a109c1bd83dd0aea2e2236cd08d1f5900de20287910dda04a417982f1006d0a261448383880a1ee431186b68513036c0d88129051221441d883911e9a3f0425d84710302101428287910aae1b5c41286d8850311a41388383042e07741404851836204a431080e305e62144178d2131ac23f3a144c1b101da0bc428c859f12ca06c4179885107764dcc0ad813105122af4375853c8c4318442a4862090a32d5c8af482586b6456453243838bea0e0a411c1cb03860c0c67e828d012e10d44d091bf252a37a41f845d98bb25002410d28d205640948df481f86060ec240ec1f719f91ade3c8875b1a5a0f4c3cb86970eda36c435b8642903737a430b829b00292066a398514836718c431994730366019c40b92651f59205e03383f11a3d204e9d0827290231974731859b0b32495a28ac6170c2a4b0428a47ef8876321c719816113aa427a215c65b0876121425c817f08551fa621d8c87271e51cc74b92ff27ba14f46bb8d168e3b10ec643938f038a126438e81e7208e4dec98447e78876321c24287a30cae197c81593088f4710ec0ad853c85671bb415987a28fcb004c10a47e1a1f61b8a3c6c78d24ad1f6e1c5832520e51f4621d930e8f8f4caca3441b1800206c43e3835b227d1f1e0d8875c8ea743c455a416582ca381489c41b18e2200042cf8753036202d43e3835b046e0dcc0ea47c78ea606c4388859f016a0dcc0ea87c6816b133c0a6848509721e1c0b28f4b016a44e2374c24f0dd11f363e6823683ab10143cb86970f221db433287f50c462d5c200864304aa07523e6c35b0f991886310835b26611f3685082368e2300043ed896883630004388835b06be06c430887af8a9a24aa388c00103621f3430841b180021c443d7835b03624d2411b41b18b3e1d4c38887af06b60c0c000843b0fa20ef44b28557080a0b643cc8391072a1d541d88ac7036201ca3e8c7af06b600044ab47af8e221ebc202879717661f1a3d7c7530e220c0c21d8969261e0ef42ab82d91c1a0e4430f83b1190e18640a98f5127423c7c7fe471180021c441ad87af046e1f6c267939d1c5610a43e847af8ea61ebc3edc35b12ad1c4600087db12d210143c8871112851f6e3a987af12d11f4620287910eda2dd2388c76d0eb61c4411b8a9915551f3e6d684e322b11f362a690a312a11f2e799861d8c3a257a3e3d20112e51ee68bb823685b33ee416c85048f5f43141eb47a394ae150c52c478d85363a1a3c3c4cf215e3dfa1ebc4cf08764f1c97183d3001e0f5c2d147818a3e0404278477f9ae60f42003c43b272a3dd432d80068ebb25bc2a6875c88f3527c2a684788ee71dcc2a0854712951dce54a854d12911d762a0896c8ea7167c00091170ea60d6c5a1854d12cd1d5e86682168ea702c40f689650ea3199466b47378b264832275c365115902c605884eb033215f2397cae306ca287a275c0b109d51cb62c087570eba417c37a460f8c1e0d941ad89f28e5700043b3472786ce23c2373c525231902c60588005132d1656602854d133102c63738991048e10143c887970f1e1c5434b8f252812) (q (ReplayFast.packedGroup 6 0x90c33d823521f235049aa80ad03da00fc1d182fd022616f415385190666396c1528e7f166a1daa17ec303014a090c9aa8235015a0e4401f8d410cf6042c87c85cd25a64ea4089833305fa0df40818305850226e217ec1c901f61aa430282fc8487044c121427388960392121c0a5068e090c406844f0cca1a043cb87630f221d6c28c83031d464b4c12382a7069e07b418284f704e60b0c35d8097043609ec23989a70bde0a1c2e283cb076a187c31494cd1a5e3fec78a8f03085e1cec34a868521623b1c1d68df0869f02941a3866504861a043c8875b0a320c0c9698247024a0a9c37a85ab07a6269c0b892c700d6268463f83a300ba00fc7fd43478606090c28c8ea309663c2c3ec864107e64b1a121c1131022203433286810f221d6c18185cd27da090c09c827884870c0c2e693ed03da16942d58f210afe0f4c27a813d24de03c488783b1069e0d1c121877e90230c0c96985cd0b3e1f640e492c701f618140c38391073a50649688d191f5a4acc1de47d9816207b433286810f221d6c37a898919ae1652280c23513461404357c11701c9173611681fd04e515e69e5906704724fb217ec0e5288e4d9a13bc23105fa09da299d1730072497227bc2311351018e17d8fff00c5137e0698cda81e703cc93d40a5814a4e0a0ebc93306ca255a069c00b0429029605280010b3e17d411a90f90226034c0eb880d174207f408b811901ca135c20690bf100640a40828499216a1c8c818927a83af14840eb40d3814a044c2cf85f5046a0c0c0e381fd01a620342568cfd0856142c08b88031c224e2c75f84e8895b20342fa81c70002045c072832182024422069c59f0bea029408981c703da034c67d86650fea20d466b8826838f08d45d040d3814a044c266859f0bea43e4181867d03da07f40e381171c220394206832101861e7c1d881cb28e64be416286af01a613d2154c0c320ba40a485384f10a7e1e7c95441c783fa07b40898001022e0404a0c80d387a643142d540a5814a071c03580d30002167c28f830320ee33f40fe8055085606c42fa826da1f248b40cf41c781a600040e3851f03af075c1b38ade83af12cc2cf83f5055201f476b41c7814a0c0c06180d30a3e167c2fa90f927f613da069c0a50b3e034c0358303258e0724843907707c604c61ce8723031207f4085923108960052069c0a50002167c18180c3258e072425985f507220e8c1ce867b046a042c25683f50a32034c7ee827105860ccc9ba922d21e604c40c381450a661bdc0e384050f221c5456f832d256a21d46b440d38a32167c2fa81c9060607b40fe826d01a64f0c0eb84050f221d6c38b8bbb15ee0cca256c5f50cf64b1c1ce83a3039203ec0c28f970c0a12b419992690d220fbc7088b2126ea0efc25b82c31ed20c82245cacd0a9e2b3a0e3cdc11c3a384c7108579005d061607d81c6814b00042cf8185014a17d4130818e833f08d433d83b1227a067a130c2351742147c406869f0cf61d4c11a80e51e4244f427883a527f507362c9920a814b061419d80b104c209b440985bd21f202940e6433399f651cc2aa41cd8002063a052c0010606091c153859f0a3e0ccc582856b1cb23a8467482cd014a173417d41858606167c3ec881321f2042c40e83e3030a07340fe810310ad073687c830325a608d433d810b02ce2df416183770f8648b400983f108fe137c2459128830b08d433d810b25a600042aa881128e607340838184903b1f6440982350cf6042c87c830325a620343f78819269226e240cc55528e62df43f380e49027167c2fa47d9932202c4130859f0bea042c87c830325a6059c33d881310321f6400d4819a6922ffa409c67b06064b4c67d85550c3e51cc0e683f3201d204601f810f28e51fbe26790b528411fa61f28de9087232aa3f3c0a107ca10e415e846e88b70004202878f1e4a1e443ad845b298a152c3dc8ae688b70d9c5f585ef0f723b4422d88ee831f255c1b393f7031e21ea3edc42515e91ee67e584248ea7003c18f822d244d1cce3ad86f517f91c7e0af80ed235d1c763c686e787ca10e423446e18376321a36cc06b24be1c8a35cd47327091ade840818c8c57085c0ed8f608c4305741c742418482080a2e1c1db042d0f1e1e386148b8310e400a451582ba32f2265c4cb0cb61fba23bc001006d0fee94489a1087230f21c9d113070d0e0e029802326a506c6035882324c100de1fd8383006e0fec35e83030dce06c403586bb03da0e4a215c69f238d0e4e33286810fea1e443dc875b0b560f4c2a08d1f07250fee0d881c911020fea213c1ed03fa50641e985aa87f70fec56f823307f700dc0d881c9210e1884159c06b03120c0c40e881e806f00dc15983838dce46142a588af06c22aba159c1b1006e507c01b8adf04670d6c59e403785661b9c1c181b1006e070c0e583ad0a824d3c11983938ea60d6c8de40378566199434087970d2e0e0c01b81b10b3e18141c980b5084e0e441d8878d05e60fec6f444278dce3ee428290450c3e2c142ad8de90ea6464c1ad83610bbe22e21c9c03703620acc33286810f2e1a5c37383830b3e0e4c1d882f30c9612bc4b243938c0a1af41c883ab1f823ee430f80430726068407a81ff197a3ae40ed827087273d347e083a70f860bac30b93a119390e0e1598382861b188c36894df07261e92159c03716f2) (ReplayFast.packedGroup 6 0x97621d825c84871d6c2f794ce83b310eca4641a3899604a20b5c55d0ac504ce34087910eb644d46d68236817f15547bf8d1f0512176a05bc59f07a644d411b824107e1029626787ef063a1eda012c623046d004600080250606167c26f8133004a0c0c008866505e602945ab8248814b0c0c17985dd0c3e4aba008c133031e0094181859f09be04cc01283030022167c0528155016202dc1408248816f164c0b540a5814a04cc012830305e6004433d840516ae1e5c12486970b26191430f81530dd6179a012c59f004a02fc9a980b708221aec67e8f6b0fca076c00a40b7804a04cc05f9353018600442cf80b7099a055416182c90d763f7413d8b210346092420186231e520ec41e98ecb09e9068e1469473087d0556266837c816f04cc05f80a5004a030c008867b0b3e10143cb8bb30492364405b8573099e0ef42429404817f00940088133014a4d5405f8083008502fe11a8c9d0a0248e46de40258266063c09980a5002200949a980bf02aa02c40b581171c2105ae26684d9064248320aac4cd0b3e0df205fc133014a004401286650cf614743408797176609242c980b7099e006c0d19126816f2c142b580638a3e3c52012d35526a64054280819f074a0e8c87c867b058a32949b5401182660044179830305761894400401182660094008859f0586174415d86250b02109470686610aba284a012c011059204cc0529496802304cc1828303004a05c409980a5054e167c12381fd0022113c0359353016e06c4930863500c63e2c072852109ae49ec33e81552061018e28d8ea31e3234dc168809f00c502de9a98cfd03fa10ac790851f0cfa012c1d88723073a0e8c07a8fa10fce0a92025c1fd075a423c13b86af22121f9c0be8d9880230094052813308b607f49a9804b002205ac0ec83b1073a02dc6de90fb03f202fa0ecd3530186072c8ee867d009600440fe8f21012e10240ec8507096632741a58353285e18d424d41d99e4213bc64e834b175905ae099802508b64d4c0258011025f030c08e40bf834e0f84916404b81ca03d4121402582660c1418180250266063a012c1d926a604cc052830503fa07b401284050f221d6c01583b1073a02dc034879b245a1f9c98384d90afe184c8f085a68057045c7b6910901c900960ec80a502660c140fe8247054e3c843c08011004a449c1d8839d017e022404c879b03f2115c20c922d1db22c140b58df51e363bdc7538db909060b44015804b03223f1205fc133014a02de3ca8c9c804b07f479087810022113c15382d71eca10648498069017e02dc28f84f11a6e33ac097802483b304cc0ec830583da459c15dc9eb06d20d9445c41d9910e04cc22d813303b219f486281ed0b4a109c2bf92ee83b307f47908133014a07b40ec9127080a1e443ad84270202032c02f87328487431421341d985ae3d9431e84b30a3e5332099c113060a090c0528133039205c40ec8125054e167c15082bb0a32104403580219be2388c69b83ab004249c476342bb8486167c05281d902660c141da82a199b6421c87e80fb069e0aec1508f2128324b441f787b7163a0d2c738434f830a4b4c963834f05850c1608982430b3e076406987e51ed619ec05282151c2242e217ec1c921fa03ec7cb82bf057a440c969872524d22c82099c113026508e6a39931a8267090c0eb81d9014a0bf40588cdb060a0fcc1d581330cf647ac1aa8239178904ce099910887e7336c18292d305920b0c0348137069f19ec1ce83a30f8650fc6c893751dc247fa182c69f07e50bf60ec867b048602942cf8f6b0fca034c1a783f305fa0ae415f87250fde043c9508d91213a139c8f58e1485fb02940ec859f04861f94069834f07e64b4c09b830505fa1e6a09bc13707610c1605281d90b3e090c069834f1ed619ec1ce83a30fde025c6c8830487e719ec2bc437d964208521a7c2430af90bf60ed821483b3044c17e83f303b2029417e8243024a0d3c179837c869f146471182a70a260b24161900d196e33ac72d82cd00690bf60ec85190486049405282a70b3e07b43f283f105fa05c41a78f49057e1a6c3bb43f387e60bcc121866503b21a043cb86970392192c24e8411272201ac3918647237e336c0c480ed1a32043c14792a108663eb21f9c24303b20ed635d841086fb199434087970d2e191431289a6869f167c33281ed258e0e8c10a81df03b6333467e83f885fb459c4d341d98226090c052859f03b20bf484381c921fa03ec7cb900d0cca03440d286810f221d6c1a382ff05760eaca0e869107a643342f78d2d28fe34d49db8a4e868f07247cb8605258e0e741d1834906a20b0c934942f26e90bf612182fd05e6199434087970d2e1914312861d06ca0d1a17ec24303b21994161859f059240342e586810f221d6c17e83d30bde0d1a17ec1d904860b0c65b8cdb25a60bf41ce8d9d076213bc09e84f485fb167c164900d0586172c23c84cf0d22358c02f41d98486167c0f68f6b0fca19940ec82ff195e0ae415f810f0e4a43f40b3857d075646dc157805f199a1f5484e41d98b3e090c3f292d303b2421c0e492c71f2e0e741f792690d51076612186650afa1a043c8875b03da02942cf91670b560f4c0ec900d008a02ec23841d985fa076442383479276153452342fd81a61f949e0834d196e211c23c4243814a091c18192d30b9a))) (q (ReplayFast.packedGroup 6 0x347c11b41698a922bb42ae9035072213f40b494cf0cf608d4053913d242204720e0c8b10a9222d20d9c133005e00441b381b3150610143c8875b22b236b427188f70a8223e20d9c133005e1ca41b38011036622842a488a483670d9c0fa81b311f210143c8875b0f9d06ce00885490a9622344758665080a1fd43c888ff0eb60b6421d85a50dea0e442bf88fd038a19ec11a831f06a904ce0d98133005e44fc1b28367038209de0738547121507062a0854d10f106ce099802f036607040ea8541049b22d41b489e683ab27941b488b283830d941b385ec836704cc01780110366070452d854114b107061b388a30a8222920d9c1b3026600bc00881c103aa43e41ce81290e3a12741248541080a1e3c3a18ad51622131c21242499da22c220eac02f026606cc0e0824d09f21334124854100220a0421281d48493133427c801105021094124424d805e04cc0d981c1080a1e3c3a1866500222c14706824d15fa0a0431284fd03ab08dc0ea8b10849b10143c787431e4a1994008854115f613f414087b9049308dc58481d584061cda0e0c4050f1e1d0c3c8875b0cca0d9c0fa827705ae1bd458286570cb6197c988823509fa24220d9c133005e451c1b388ed0df615144854133899e00bc008859f0266086433284050f221d6c0d980b103aa0f5c124824d14d20b5c3d789e6836700bc09984050f22133c00882db03820b5c0d942db805e04cc26780110502092415d843b090a147c8b491db086106ce352836902f322d42a588ae826700bc008859f026605e40ea84050f221d6c1eb82db06da0d9c0d942db880a1e443b684cf05ae08dc9ce8e2b08522dd20eac0b5088105e6099802f002205e415d82db06560d9c0ea432b8502229a16dc4050f22133c16b81d5850208da0bcc133005e10143c8875b099e167c28f915708560f4c1168b210b5607b41ec4133805e00442cf8133016207b48c78663042e003c08087d50d2104ce20287910eda1c543ad80110e52133c01781c105ae04cc0bc81d5053a2a6411b429d81ea19f439484cf260e06ec221942283ab167c33e918f143614449ce8691046e0f4c8d7804d0b4605147e7865106f60e441d881cb1f123d441188270838307041b38a5b0a9629520e0c8a50a96227a099c0110e52286c0178665026505e6563854b158504ce267859f0a3e455c1f7944507a643342b98133012a126414e93f2805f00040bc802f03ae05e401782b5080a1e4401780110b3e05e410c80b1099e07041b282d70979070620287910eda167c0e08725016a09ec0ea42b588f20d9489f424d897a0d940d9c9410a9a296a0bcc1b3005e215c0898247002205e487c89a7080a1e443ad86f50b0219944ab824d065607d4212878509822a120bcc4050f221c5437f86ed0eb6255c4c8897b049a039c2a88a8503ea45649cd85a502f245bc2bf9465068509364c884050f1e3c943c8875b0cca15242a6899f128e43b40fa861f0fea1694a1d916e82931ac4351814883670044089802f036644fc819816b880a1e4438a875b048e1dcc4be81f505ae456437a84bf0cbe05ac07389bf02f250cc296416b8a9a15040b589ac836710143c8876d0b3e0044089802f03660704392827b0b8602c405a81d5880208da0e0c4050f221d6c88b83d7046e4e74078932b014a10a43e541b3899e10143c78f250f2200442cf82d703660dcc87c872503aa070405a829b042e02c20e0caa715423f2c54841b3880a1e4426782d70eb6091ca04872107ae06cc969805f0daa4e744a641b3880a1e5c34b82f316ae192c55084af14ed047e21a92bc805f00bc008811f080a1e440d98a8305ce1d6c1b28dad22b213fc27187a083671ca420287910eb6199408f802f039200442cf8411038216bc4ac81f114d239dc2d28237299e15fc6438203021e06ca0e0c4050f221d6c33281c900220d9412681f51b5a45643fa85a509c628cc2bf83a0823f00bc0e4801121fa0704a37839d0e4a41c41d840a9839203ec0c3910902de0e743c68128805f044c1a98171002200bc54181250152314420287910eb607d48ac8dad0b4a138c3278c1f0ac6305a054c4050f321d543c78f250f2e1a5c33285490a82468460a8c890abe20dc41c84af0a0a01cc16d864b01523622017c353048e0044394802f080a1e643aa878f1e4a1e5c34b87910e7e199408f8a8514ea2a3c3eb83dd098213941968a5a823f152454087f30fe229b453890350aba157c2578399072e01cc7eb864a805f0d4c33281c9048e05c409280110676146401782b506d602dc38686cd06fa152456a8079023d0df6202878f1e4a05a457a82810cf608d405f8236856b10143c78f250f221bb43ad8665039207d48ac8dad0fea169406d84e30afe063402c82b5056e09ec179938f258e306c3678c2c805f10143c8875b0cca2b7c37b81f51b5a0f7401791370ea2193c0b58be286a700441a9408581f602149f68675001e037a1a9c1c106420d3e08580de864343f40e4946f00e20e7480741c1880a1e443ad8665039203ec0c390fd1f2a167c3948691273a070433a815f07a62b6c2f783bd08ae15cc7498071012a12649c592bd226204cc55340df81f644240e48187021e3eb439280df02510c1633d85930ea6071216bc75b22b244746d642bb899a12e4120815f260d09de3ad91591b5a036c1e98c9f0a21) (q (ReplayFast.packedGroup 6 0x8b47ad847f26950dae259813b0bea3c4c0fc91dd0c790d4e637854b18210d0e2cf83432292267421d80b50f8d0d0e0e6859f06860cc21a7cb0d18c62e5454d858128790d0e2fa851f08561d4c2cd8657035215ac6208f14866712542b943318bea147c25982a982763c2a0e6c59f046a19ec2c99311063e197c06a90f906620b6c8ad899d0666484c02681cd288a3f3c20682a910050b6e39b8593081a10e416d4333846a19ec2c99311063e456c4ce850707250cc611a867b0b264c4418f865f01aa000428f84ef09e207340808d190d3e0efc8ad94450be245a43188572860b0c64177c4b902be02f216dc3e507a10a064828541120509ce48c8541122103de91c80f7036509a634880f5037606fa12fcb210855090e21c89a0844b133ca3487d10c6e06a20e8c4372495070658a81b78a922be2001c003001604ce42d854110a60534648409b9f1a042c09940038226026c00580030b3e042c00c8133860626ac0fd81c900d61aec0c681fd04e5026e0058125048e0cec1b7870d0d9a000c2cf81b7013604942a8854900f214642fa89ab039237c204dc59f0a3217d460e8bbd186e026c09941b7800606dc0058125048e0cec1b7870d0d9a000433d810b0a320704092859f0aa226ac2a481c9162a2f54551807907ba07d46e08dd70d3a0f0c1f841c1983a2ef457c8c2f151612bc0fa8541184e38442ae866f0f563df49b18c38836f167c005801989660fd428c8018803b00748f4416b9a3e0bbc2ed8f7e827f157439a41338a3230bc5de8c1d186e0ff4257869b1de63cf478540ef8dd62c2c23740ada02217ba04dc3fd1d0a3bca00eceb11e0100660de813b1dad000e00c800b024a091c19d836f0e1e1a843848fef02d6167c04d8303000602b413a863527c617d42e693ed027e13b409e8cf11dbe37dc00e8df8803712bc3d540038006006c0cc40e5851e1c9200dc30325a603c4123833b0b7a19ec11a90f90226384400d84b3027606da001c30325a6090c99480ef022631042b58003096604ec01fc5f51e1d000e1538125048e16f433d8235066612cc09d803f19ca39540018e9c813700640058125048e0cec1b787091fde1c2c39c816b01ca026c056863527c6113c123859f067617d48a4852329060cc477d847d1e0e10dc219910f03a208b40878e5f1f9e08841668ea8813705ac00c80e50016167c0cc80f10cf643e40898e11021e006c04d40e5803205ac00582db015a07048a440ad81e204ca04dc4b302760c1200cc09b00160494123833b06de1c247f7870b0da605ac2cf8019060602b488480e50bea17345e240e5a62e44241538247067616f411a810b014a039400a856b188207441128d531fa637f2056d2d3048e0cec259813b033216f411a90f90226042c0b380ad036f15ac6208e551d3a0b3411340ad899e06dc61d40198016167c04d8125048e0cec1b7870b0e7205ac056844f22124c5c12f85f50c6a4f8c20a8efb0032148c348847d07a61b144e3425f821604ce0529148815b026c0b5800b027612cc2cf819921f20c14085810f284e059c0d9409b85b6442404d91eb04262f1204dc00b0b3e0b6c98b9109024a091c19d836f0e1e1a843848fef02d6000414085f5082a0cac2b58c411b0604cc713809b19de09a412f80ad0c563a9c72e9337059a369c113409b9bca026c75390411a710cae26784850876115c7a593e885034c5c140914885b705ac16d4305824a091c19d836f0e123fbc2de823521f2044c620856b1caa4bf483e82251d8639ec0e88f8485b7002c4ce42818cf643e42c9810f003509d6089917d0486097626887e8833318d425985f50331090e078910f01ca47ac93940198ad60062109c1fd24e5077e267917d035107162c181f5099e38ac4c08429062209fc2d4860c83531214643938f0972115c0d48e96826707b4196813314c107068be85ce829326d40a441b3899e017a0b5c59f01f605ac0e48303210e061c89392c7073a49a427a83ef078a1e7a0ccd3e302763c4a0b5c0fb024a0004123800b0b3e0cec87e836f0e161ce40b5844f221247ac0cc8217001e077c0ed80df28824e3c2da85230d2239a49f186350bea2b6c77d847d1e0d06660b580850b3e0d3c0b4c0fb221247ac0e48187099e057c8f387b7045a17d40b4416b8002167c0b58011064105ae0e490fd250201c6074830900e105a609c8274826715ac2cf8c410bea389c0fa8b15163e2b742579300805f121421d83c6802303ec3ab8690801700bc005800100120044082852f031d0046017800b0002053400883670f7a15043df40118ffa15043fd400b8b3e0044017800b0266084c0cc816903ae1f7c0174169826600bc028814d21fa167c008802f0016084c0cc82b4826704cc01780110002167c00582170fbe0f8c0584133805e0044089805321b2053402890fd000205ac89f402f800200ba05bc8f90a86242a017c133005e063c09981b305ce1ca40d98133005e00444ac8adf0cca10143c8875b03820da42d7816915e207141788243016e09742d540b783da2bc411a82710a422b5405b901507ba34920e2c1c504872bc42028791048609761ee8ad4838b0a0411b843b060905a600881b302661994394802f03820da42d784050f1e1d0c7928adf0a9205a427c82f10fb607140f687f504ba08da0e2c665046a09c405b90150502) (ReplayFast.packedGroup 6 0x1eec38185830ebe30e416dc5ab07a6347a072c1c91f2e421c16d8f2101ca07a216dc0fb0006002c2cf84f50bfe433409d84b3220635ec1968e1e83d30694934416f801626ac0058033000645244ce812d02de042c052416f82de153412a89cc82df095463740b5816a05bc00581c082df02d4019816f001607240018e9903d207ec394822f05ee097c322877b0dda45643a582b684bf07ec7c6861f0c461e0c0f8cc870876196c32a85d70c3107a600581df95461524545416f816a002c4d540b58016000c05a89ef14c207c458a82f70b3e0864019911b1f2a03ec0e48b03030e15742ff8e271c160694377857282ab17fc70540b58016000c74c859f043200cc0aa8725073a05bc05a90fd20e24b1a0b7d0e50cf617dc31a93e31c5102d60b785f7206602d409d84b31c3d05be18e867b0b26510481941558016000c74c84e10b3e0864019815502e23e5407d90fd0392061c2ff8dc3034a05bc291869120862b6c70f8e1b077a15ec23a8453085a15cc24a83b71c3105560aa800b000604b42288e991302271c17b86f282ab002c0018e990b3e086401981551f2a03ec87e81c9030e17fc06881a502de49a434890430376387c0d4813a82ab002c001803302aa45244ce84cf05b60caa0aac59f0bee3a6410c815501b645244ce9317065505566a69149133a044c0ef412d9496153449f4033801604b400189ef060a06dc0058033025a000c4f7830504aa2c7c0aa854b0a822bac12f8b0c82ab002c88d412d825a0554005812d060a00cc1b1800b04aa24942a58541053e23d412f8912825b00cc0f480030016292c44c859f0bfe286425785411e16290c2598d61008e40c4675812d1be107a6001800b149600cc2cf8a3b0aba17fc50c8f15095e115c7a58f0a806700cc290415580160d8c48040338006002c2cf851f03d20c1418f80330a961504199911b15d62c3490982551ac22c7c95081550d750cce2a584cd00160d8c0f988f50036095449382db124900ce00581e900660c7e56e836311d100ce00580030b3e17fc10c81e9060a147c18f88bd14c200cc0f8804719510c7e2a0854b00160d8c0f9829f122623d400d82bb124d0c1658a8363123507a628f80030b3e002c52583050a82290c2a5854d144e24fc6b0806b24264444950924b0d7633f40f48214860b292c50c84af113227bc28f859f0bfe08644eb81f51c3e12cc9628ca9025a370c2a090311ac2290a177c2ef145a150c51e42ef8a82152451542cb8cee4514303425f899e097a12ac66d0c4a1cb43be864504aa1ba2157c069012d09165428551129504ce12284b28007002c099800284f305740dd425ba1ca19f428e425795f24f4c5c641c78a42071a0dec521037a0fd409d84b31dad084e09d84b31af107162908304833b15ac6208d7c833319ec3a9851f0d3e3c8400a80c909e105fe16282c903b6100a08ec17f0589040e620856b00c717d4031404d863e084a015c56b188212cc09d851f1e11000e001800b009a00ac0fd8f8d13561ca4081830319fa1aec06181fd038a0a949298095023a045c25d927a820726ac0fd87291f1a0004081867d09aa35841789213033208341d1819d012d08361d88635039651c4a3580968333484c6b081c5012e0e8c0cc41c5800206767c381cb00ce057c12d4199846a0bc46b083b1055e072c25d81d1209605fc2364103935607ec3948001014e040c92d8a8b15f230dc60e8f7103ea08345de41038a922c546388b9b1546311c1888f710d25029e05383a5020602ae11a81990cf602ac2f841998cb6047691c805e81570ccc0554103a5e61264055d1130239029e11a867b014e46dc91c853a80570134001800b033200ac8a4859f0156040c1818cfd0d7607f4215804b88060ec40ce85f500950676201823521f20abc97c850b2155040e22091490156133433e80010b3e040c31a93e30bea1a747c583d91c52086c1168f57271619b406d83cb069e1d942a0876d18e22e6c8748aa2820713342cf819d04be167c11a84cd0cfa000434e82570205067611a84cd00020c04590842b020713345908103210227b4906840d07a240948554103822e4e2a055c51f188215ac21587530cf618d4055402b809a066400180010016167c09a80f7038a0c0c00084ad0b9a14047c58103073a43641d8819d005609e20e2c67d0016446c4e390e508a207148d38674826b133c39482ef0cfa0bc4165806b1a5633f488881fd23d604d2165c2f10cfa1ca40b884cf0002091ca38918f04e218d49f185f51d5209e47148e83059640542528d3a84e30bc42678235164209c421590151ea206341d889ed0f3d0bbe267851f08562c8431a93e3038f17d478c41998006002c1b6899d22b6167c07b834305de066409d81c703da1eaa1b6c9cb18e10d0e28186c9219a0efc92e42ef8cfa00048c78683033208d4177827100861e7440142ef846a484c184830107563f3c20382af0a4d0136001800b009a0bba182c5f51afd0bbe2cf800103f63e344d581b10399080e18282ef03510736394820307e205aa026c00b00060734000859f068613340269149133a121428384d2809b19f4266836d0bea01341b9837d00d60c0c83b82c500961e521bec11700620dee89981fe86e719f4266836d00020f6410b836b8fce045c983404da2b60d4c909804d0c4a3f3c1b5436d863e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e3c3a187970d2e215c052837101a7189482280cf8c8a0e4417992c6814b0b9c1b38b0511f20a046d589168123004406a807900c2029426780f70122001410080cf22ae1c7c96d40cf800a0804a04859517e618945338e0d1f06155c085838681230fac0cb812d0d320d3418e8091086e034a052c01101aa01e403080a5019e0c840a440cf814e0fac09686990d023c843cb91570ec626bc4df8f011371029628f81350966451c1b385c8802301e40308003188619a434087970d2e1e443b68715161e0d9c48a8a9d019e43e45cb8011171e2694a2881cd18d202167e886230aae182a008d0f9000601044cb829528de004404281c90c96050417980e88083043c33d810b21f2000c06f80a5231e05a402040df81be1172067c0030cd21a043c787431e4a1e5c34b876318ce09541fe8f01098e43bc31290030722171c6348c53052a155c10d81d880f301840018c6b00f2035455180e10226033a070c9ab1f1a07ec26a8729173603842ab90bf01031b1c04040e198de189433686870f4a1db4874820318e1033e06a829d18de18943368aa3162a2e6c06780e1027626743218f7d0ef6155c38a876d0c1602048898c71088652a2070c13507d61a642858c8f07d6469c8b081d109d1033e5cd8aa32292456c1f58c8f214a1a642dc80db01ea07b40ff940b18e21c0c3b490e880f301840018c6b01aa31bc62383fd000631ac06a8c6f06761894067812506de1c34366812501aa038428c89ab02e2072403c8ddd10ce37ca070c0d5045e0384267824907d613d40cb812d0d3204f418e839d02190926092813b096644644ce80790392455c7428dda832f133c1f584f50d32455c85a910e81c345248ad80fb07d61a64a0c40cf98de311c3398b151236147c11789ab1f1a07ec6178729098203845cd8311032e15fc2c28c710d9605ac01780cf1ad908be09a813b0966456c7858f0d26fe3ba2108c4c5000904b62c683eb0d323c84a0c87e9221d029e33486671889018600180610a82152c0968549095e029c33e8211145e24cc177888d0e5213540e485d705de27a42028ed10f2e28c434b858b271e190c3118a32842319f4266821121c200141f585ba8423000c0898892814f000c03085410a9604b42a484af014e28a4202855d0f2e01cc34b8f6e814f029c00180610a82152c09684af045e133c124800504223b445908a22849301842a080030a9604b411784cf014e0fac90185bb22ae147c91780a5024a013a117c46b08f227940548367111d029e00180610a82152c0968549112612d451f8a2f144202d405384cf00be2c8406891e6825b2934096822f1486289c1f584cf214a16ec8ab8fb52495018e33d85f324f1018603184af01aa15042a5806104e2101476882490f2e1e3ca678ae70d2e3c9426786430b0e0092138c0d50a9615242a084af163e446c5868aeb15f209c406b8729242613546b082bb05e219f41c8820c80c303540308367009d0b461f586a8809f152c2a68541095e101476887970d2e190c32582d10c460bcc03985570aba1a1402782f909aa044c29c88f30876248a17cc54118462ff4a30890e809f013c5fa82d9189901ce20287990eaa14147728072809f1994202878f1e4a157c3cc8755009e30fc54b884d0a0a01cc17c8d8880c315242a6854101aa09c40308c63139a0d4c61b9213191e0fac852924b243a10dc6d7818124910186257866d0c4a45b406b86430aae0e443bd86ff0eda0a8c26a81130dae14e406884290d8e340485f822b0d22018414ec25b0b1a44ca030c07f00c20a741d882f106d90a8e2a5854103f626ec6008c8f07d6458406d85b9226607b49e98b9484e3152c2a4854d0a8212bc7b8827122da318c4e68353033230da138cc410aba2fdc4d98c1d0333133c1f5915681ab19ec2f9858b206e08d4935849701aa0c047e7863b023244b407540d5846a162c33d85f301aa49aca4382a2826b1a7c9d18d5b2405018e257800300c62c6c20287971da21a5c58b86430c3e188c11b80718b26152c8a08c8715c9018e03185410a9a15242a58135022619f4001832b00e20d9c43e890d11f6463c138413580c6044c2a585490a9a12bc001832b00e20d9c768891c80e3000c8a78c3313920aec09a40638006018c2a480a7021601c461089a517d230cc0e68841186101c608790f90cf60664267918f008206cc590816723ce072487e814100e1066622e80df17f5029e25780a718923b4462540a78a9615342a084af0cde15747be90db0c3e18946398c5b138a302c0e484cb03e1018e25780030a96018c1958199184226940e680a686571c9c60640638a92147c2fa8f0b26e634bc03185770aba28946f889b118321ca433a806103650bf62c68c8685b7123c58042a18b5a458212acfbb18cd05be7b29031224900ce31a93e31cbe32c41278cf11e9200ca072c5fb008a4eda069c4db243a34bc29c40338c6a4f8c75440038002000a005c443078e0e4a001c00b000600cc2cf80d3100a1fb40f9882910b6023c04185ff097612bc70f40b5a7de4b4a019c00b01ca167c0018033016a2c544f78255163e05bc0db82579f2a0bf42ff82a081cb02d40b780330016039412b872903f5095e01980b502de03940e4800300163e340fd822f00d61c8c0f980db04ae15245cd940b0f761c0c2c1875f05b631c212bcb8d04ae) (ReplayFast.packedGroup 6 0x44058820b200a001428f802b0c92115c03740b18122004405a80b10a3e07f479086b4816b03dc0154091816a004428d8303054e040c10590cf055a2df45d081e104620244202878f1e4a059c92994830282100c15293790762058c0e7416782122c142b58d7d200621fa048c1090a3603740ce809124a605062c6802e8207042428d824700060cec6a781c51aba16f411a819f1aa20e941668227203a1be417d90b1013236a205ac0b50022098400181032886241c202851f0f2e1d8c0a09329044a1172081c01104c203dc08141418cca05041b3850d162d050648f8fd51239037e3c490d7082a0f2429c40cf8b1a173a048d3e30c6a3602030d0ef0aea400a020c305149500ce0308a4c802301040088091006602a408980a481530da422240a589d6222a048c011008200cc8da80330022010406785410a92152c0528a0d0006004402080a701220ad40548ba4814b152c2a485410022010401980cf0006029c2fe80a502d2075a052cdd5014a2e9206aca0f06ca2b42067c003014e04f428f85490a8222342db8a1103aa0d8c46f40a7a9262852019c01114f2010450c8add03de0c7c0018bdb17aa15240198bbc8083033c02080df00222b541b388e1022603545e88625014e38344c4898501a61582067c0410022000c5e740418082035406f8011019e2b643128ed10aea3832067c1410082035406f801106ce152c2a4854d019e26140b38169814e2ee2067c11311ca115443980cf11b1059e2a488da8283010406f80110281055634087970d2e0f3a0a7d0a52509050606a85410a92152c0a08ecd177e2ec40698ba282832eac5e480d3177104f633286810f1e3c9409e836715a23f2c56c413d91ba3f2c47240418006004406f8ad706ce238c2a48bb702262f0c2ae8e0d0a9618945d4804117ad037e0088bd500222b74008813d01aa004453c8141027a19f45ef80df17c2053c8728b7a829f16143368625062243a43e4876f0ed2051438087a90546491c34340df8a8215245e680df177905060a080110293152c2a08549175e2f340698bbc8283004409ec00317b504d6126836506ce2242097ca2f06ca2bca096c367004904362c68ccc81d318b411b40e786562b92070c54d1a460d9c4ae40b58a3e04d2052c0b51baa06cc002922f014a4164392816721fa532c1a892c681bf19f4267858d081e37bc899942308865212069c4cf026a0fac28f86990d520ecc1a640798b1a01e42f9928480f35184096404f8b1a04d41f5851f0d3237bc1bd401180060044123807906ca013c1268b0f14b6034c17b8365048e10145ab8797046e1a5c3258f3b0956187c17e872e81a70ad417380a9228d013e008807906ca0da4123854101be12bc1b28369048e000c069804f06ca1a344ac404f8122013a06fc2b505ce451c05488b281a71a3452e40b792fe001203cc011000601e41828c6b162a2a8c0f782f7006626ac0fd872903922e6c12f86450ef61bb437f82b70e964f4a040c0db031900ce17b8081006604ec4ce864b21fa1dec02c86ed056d00ce123897f006619ec0524081a29202a48ad40798022000c2578549010201e44d58f8d03f62a2c57c872905ee07bc325877b0dda46b413d823d0b1a4e3a03cc011095e152c05b84cf00f2000c04080d305ee192c3bd86ed0dfe037c88d82d115d5037e17b81ef235a0adc13d80590e4a43f44ce898107d62f0427a40d388a20b4453f4081848e17fc10c8aa525ea0bdc70f814f02a901e6123800300c2020433e80a500f223d41b18aea80f322ec03c40b78a8226ec8ad8b0d06c602a448940a5899e4382019c2470bfa0fac019897e8103133c28f86c9240616dc02384b30bfa14da03cc2470bfa0fac2dd803381d6414c019406196360d8c4904011800601840088a4b148a279c4e98367112201e449989e905de1ca45038405014e1e3c5238f250b160214524858709aa0202042c4050f221db438a808481030b640d4938f07220bb203cc0790102044c51b4081899e279c52580910102291a048c4cf0cf6162c8708210810319a434087910dfe18940538661220a122203cc46b015211e2008c06100f2004404880d5014a044c04040a781a61012040c0e10a4218947068557014e020468e40a785ce0d9c05b40a580c201e4008809101aa13e408980a501c2029c2918729019e18943328ed1208a38348d186530962129c0cd882d105e0e5c2b240cfa4261ca4266867d1ac20bc415d820d07224112053c01100c201e408980a7228e0d9c64540a780c201e4008809101aa044c0708625014a05c433284e107d6323c34c916101ea10147688e0d226607fc3c88797094e029c3b687630d2e111a053d31904e502960488113281210143c78f25014a029c4778367222d029e08984cd07d6323c0b78d610b0e04647e7825b0daa0ec41cd8e2e814b44fc1b382768123000c587836702262452008c06100f2004406a80a70676024434087970d2e029406f80e70e5207240748beb021a033c7dc410d8c3e07c407c40e9814e1a04069c7970d2e034a073c0a70d021e3c79287970d2e1d8c12289a701ce189476890452006154432284b1094e066c41e883b182e0bd43598661274a40742c4822081bf0294053818f01be038648b83671621037e340878f1e4a1e5c34b8625200619142ab82f3222604ba052c0a70d02)) (q (ReplayFast.packedGroup 6 0x162c33e9133283203d400a840d24aa179401e921304d202a495080410be23afc97982c503060ec2020c23b1dc243ec299403d8cfa0d2c08c85f11f5a124c6de9473089100ee020807d00de04ea019c06b18fe26840998487010e0c1c0e58ff901be498407a87e7260d00ae009800b009600442fe858b004216c401584d9045604145f280e6805722ec36c83af0d75008600880130096008433d858b005601cc019809100e60084009804b0022002c01d900d007a41241ce81c90b160b240bf818d040a3d1c2d88ca701da06fc93b403da58e0c1c022403b8026012c008800b004200ac28c8073006612cc2c5867b0b1e042c087803d0f3e0d2425f803b01ba0b049e1856b157a158478480d5027500f60e4867b258e4a8401e872901520fb405383c107860822054c0dd002a0b04205843d040d029e2d88be5096e344c947403d8966146433d856b007a062415f800502763104784403d98b2507401d82b91b7d00ce085806b01de072402e867b021e00cc96386bb0f2a05fc1ce803d0b6202fa019c06b05fe0c1c95086b9104244c40558032812316cc2ac912d06961cf2039c013004219ec2c58073074a4daa039c0110026012c01580210cf6162c0488b4f00e60ec418380a70126056c08a9072814f19ec9b540738026012c010867b0b1601ca052c0a511d10246035926100e7070c9b54033826649ea015c0130042162c0258011001600ac0e480fb21fa3e5c926900d23be483490584e701b900ae01080130096004400580410a3e16dc048856b006612cc0158f0900fa01be25780a88067270421540218026012c008800b0bfa008428c80330392017425981c90bfa499c037900d008a02e40c6818921f607e4963817f01da0f840d3406f8bfa072402e855924ea04940b882a7021610841ea879f0eee0afc963405da48a1d0404d40338a3217f40208047006612cc210813d055100ce035926100d6070c91c93fb031500862fe926724fe471c18d8014802701cc0058003002601742a4806e8027004c025800b0022000c12b80328027012c0b8800b00220a9c00180330bf604940e480a70026146402e8df100421a6c76e900d07be34dc1dc93df0326312c3a28c6a804305c415383f500d60fc43f280210d75004e001800b0022012c05385fb0066421c87e80e50966403400990cd0e61029e0538bda81cb000c0058033009607240088f9701a206940c29087042a0d1c17f823f01ca29142a58a2081cf148433e801100163a3407385b1007600541a589a281cf12cc6e2800500f604ec6bc8e1d19c60cb412c89ee8097012c07340d599d23b6c7788563083a0352073c00b01c3075c4d5409ba4ce0052025c0110096002c04d8113016a162c266920d1a2a493205ac5fd24ce49fc08b80148137012c005809b099e02d439e94830afa267205ac011009602d400585fd24ce49fc5e240dfa24e0ec40bf83a3055d03762c882050b71026e005809a816b03dc008804b0ad6024405a851f1e2a037445d8005005503762c585b1040a482c061cd151b2d02d600580910a3e15ac2fe8f14808304d4020409b856a4522048cb051881012e02580738016000c089803280df2bfc635405d825e30ca019c8930065012e005800300962bfc51c855d080a1e5c34b80a7009b01cc2578f6e8097000c209400b8022012c026820b000a52240258011001601341058005041601740898ba080bb433c116823100de017415283d5063a34fc819404d8016044c0258003009a02442a580e6809b000c332804d0136188c0489443095e373c340409ba632247a026c0110016026c02681b08137000c070809080970044005804b0226082c5d0822d022e0f541a5941680df1634756906c8097000c05880110016000c6358ec50226000c181854d13921aec67e81fd0856012c026c30306d61aea01ac6bb0009007625f802f0509002e0378011003a002c10580051f19002e037851900220074156820b0016013431a80f9013638347dc8f190aae38941c88125054e0c0c1bb8ea504ce0b3c01a8cec809b004400e800b009a41b4055c3e7178901be0058011003a082c4bf800500de2fdc2a58c4680df0ab47b8820b12fe001409d84b300de18d49f18f7d188215740b680df1dde2f52037c04d20da0fa45e2401d803a01bc0019450803b01bc008800b015603ec0c28003060607249638f97073a07a40f586a925a243341f78d1924620f1458e83bd0d860f8400e867b046a17c2055c003132e01be005801100de01ac18181c9258e04c483b406f80062694008800b00de02ac87c810b0fde000c22e40ab80060c0c2fa85cd27da007600e80ab208a0e4409b40ab98ce31245eb855d00e500766358c4b17b631d400e8c7680df0c0c969806f0cf608d4085881880df013413a91091789017686793ab0549002e008805d015601bc1058005055a0c0c8678ba10056030c11682310e52494c02f82a502be163400580148157004402e948900dd0246587891506ce31aa02ec06f0022000c18180c300ba02440cf839101623ee4282861f01562c12058cc0d0a9631aa048c4b30a3e17d41988f0b052a510a02ec0110606147c0378171048e0a9c0358cfd0d76076c21581b124c209b431a908f0bea071c02e812d27c501be008809100de146c08480b10416001406e82128163000c4cb406f8122) (q (ReplayFast.packedGroup 6 0x47c0958115025a30dc63788690a96304403e854118c5045608a8c630a8231ba08acc6f0232045461b812f099e080c1a94115822a04c4194812f00062dbc3388395026a1c6c090902f01b647dc98f41358f5a1a24345854f0c3e155c76c8c10824331d40018b6f0626048409541318aa22732090c7050e360cbc0909304825f31d463c858300062dbc18993e30ce20e5434487a50e2a1db43c28db1097e10a42958c630a7e051495a8114825b1524637412b8256047e08f89cc82570d4c63785410a92318c61b812b099e080a095caa900062dbc63c8129173e4f8c06ac67101a9048613d81ed03e60b0c1818a50823f153463741198a9a273208ac001163d044e67d9472803f005c00f8c8c821f000c3b3410b86ca2aca084c35706be2c0a07bca3b06b6278a051c0f704de028c0e4803b273e000c3ef81090216141c77e80fb0a31042e6ee8ca1083e37aa07bc1c900764e7c05187df02121b9465181391be1028e051826f273e042c1318f49024a05c47118e5b01ee09bc1d58ec681ef3c2c0c980f6821704e4051c3ab024a05c408981150146043c0c9810b0369043e0898495012600ec9cf810e822b044c24a809300764e7c08a810f8006043c0a541158226024c08a812502e2064c7e6810b8d9a407424a809300764e7c001810b0a0e394413582650fa6392466c4115a73e000c085850719c5044e1808309035a4d6a084c4950211043e283810b87763bf2084c1ad1f9d03de7248fe51f990396291856a8077000c072803b01ee0d6c595854b1665041615690cf200a0c0c10586bf03a5040e2f986a681ef00ec5d7854b17a9034e0e482b280770394001803b12ca14a4073898d177a2f542a68541131e2f340e480fb1b4900ee01d800301ca034c1ad8b2c81a72cc401dc00101ca02d40738003106225fca3080ed0416034c07b8149007503de001835b174d03b6a30812081cf000ca18800316760d6447440e58002000c3fb8aad15ba0d7c1b089650cd6277445680e715b203b407b810301ca01e41f583cf046d040e0008b3881ef000456e8953006a22b4a0f848a81db05c40008ac081cf000456a800115ba000c556835f13ba25941b08001115a15344a980e70a922b3a073c2ad0be6162c942941e81cb4ab456e40e18c4a19c4792874f1f760d041e540df872a182201ac303041600d206ad0f5072a3b3a05fc0570886443c34840b5817e000c05a40bf86ca000c4f840b980062ab205acb3b14320d5c56e40a59406402c4f7408195d60d5c5a34063840a0052027c39511ad012e0ed8001042d004e009806f16c1004e0088012808f1b8c1c5401394d604a40528b2880230044055897516d2132c0098a6b00022afc2a48b530096013c023808080272da400980418a922d4a009c01107a6018c0098b6b015625d421d91bf093a09f45b78593271e0a440a9848d00d6203c1f28041238e40c400086b6802302ac4ba843b0021004e00983eb04a102b60569002815715345b440a986064812053c3db10b233742d540a596e209fc3118b3b16d212bc32186230ef61de438a876d1e4a47d43a391830ca2155c2ad8b5906fe42ec5b04091899a0fa47f9407d80d636bca2d89c11df101ce0008abe80df15045b440638c3e188c3128b7127762dba027c3d307d62dac0fa8dad0ec21c149e98b290a9a150402589751daa2d82025c05907a60fac2328b3b16d612bc9ed8677239e2dbc5b8827b067d011e5b48a6b101e072c0e1804700b23fdc02583d307d62cec5b584af03ea4f6c3d591cf16de2dc413d823880971a442a08b60808f29ac59481c9008e48cc0c540478396036c0be804716d60fac0998470808f2da40fa93d30e061da42a08b61099e14fc21d8a9916e101067ca84cf22ae0f4c5b480fb0392369459d90fd210e11941f583bd16d612bc27d84990cee025408f8b70807b22a413f88d68077000458a803d03da00ea01ec3eb10b6000458a803d20da01e448d804f17e100f669e8c6f00022c5401e803b92fe00ea01ec3eb0d32000458a885b0416506406d80410ede1c0401e4041954631c41f58d0121d210a45cd81291cc900f6001832f061e2da201dc91b0067000c5f8402b80022c52010c35716d1004e21d938d0023132c4d0816a80174c94454400380020044005805100a62054008800300420382001c00b0026008400580030ffe1fac1b288628043044c0158063004100ae005800310aa15042a4884b029a20fa010c00b0042004c9a8880d169d0086005800310be218c089800b000621544228fa90f1e3c94004805521da18b430f8cbd10c100460058021002200040154011801600449a0808f011a32ea010c001004100ae015803306d20d943d940338f8a0d8c402402b8fc61ec41b387ec8043002c00880090042004c08240218022002c9a0808f011a18fc00985210a5e022c041805100a6073c19e88490fba3602009c83110550046000800300161ffc00580030f820d9c431400b800200840898011002600ac93380210cfa002c2c585b3006613641158e9501cd00ce92281170135002e015800b002600449338021016a148408b8015248a12cc01d8f0a8057004400580210026012c2fe858b005603746df8047006612cc01d803d0a4213646718105002a35e4206812b157a029201ec0110096004c010800b005636fc01980dd0bfa) (ReplayFast.packedGroup 6 0x4c6874906b23d102a600180a8805716f4015801306c2000409880e7095e035a098c00100260d641b0839515960d041c8802b000648cc1c68f1f1cb614849708283161a156c72e402b8026047c1ac83610055047e001891b0a4a000445a40138006047c0098b6900060d9c0008ab6825f0004096c00308ee1d9a095c54d022d004e08f854b0a9a007409580130a9a152c08b9343029e0472009c01d023e152c2a6812b002315042a6854b0006045c5a38b6116d6004c000801100d602945b8907703da006c073412b823e000c1b3811708ee1cac0019343029e2aba08fc003118e1ed400e88cf08ee23242a5854d118621c47c0928481cf039c56e411d800644ac57540a580061af491a80030d7a029208bc11706b20d840008962822f000c4ba83670002254204fc0030d7a22f46dd88ce813b027404f8dcc82270a2c1cf838c82031a04001866b1155032e0658181020103e60018b4b00022bc41ad8c2e81bf09fc18980de80432c540108a4a81374f3c2b54085a4a2505203ec58300d64d1c24e82ca80c710ec1ca80630c3e3b6430c855704f63e7c826930480bf13547d0401d8006017c0008adf0466007203dc00308ed017e001807d26a2026c02f807b054e007404282410876020c2c993bb0c36187c13d866501f2504400086810f221c54089812d0bf1044e02f807b054e068c08b8357260a047a07cc07d013602149dd861f003a11dc0894085803a11dc07c8085022704745a640f9803a0004311815681df03bc5b2409b80be01f403d82a70346007400180f9000204ac04d8113025e163421d8665271e0f1c29e827b028a33ca097c00301f20216095805f00f60a9c03e801d03460004089809b010a2d42095c07d003a00041ad811780be01ec15381a3158a0e5408b8313046e048613f812a81f3000c00e8477169a017c03e807b054e068c071811d00be03e403e411d80be01f403d82a7034604741ca801d293a018c3d281210e2a43d207cc61f01f2020c3704037800600dc36f412d803a01ec22c8f3a803b007400081c082272adc2a48ab0803b01f400e807b054e017c7c681a32791007603e801d1f1a04b43c18117022504b603d827f062204b4095401d803a4752095c62306f2182438d864d0255048663485491861007603e805f00f60a9c7c681a3003a4f2403d878304fe04bc3ba871b260a0482097c78327922a6403d412d872a04860018250803b017c03e807b054e3e3412088170039044e0018010803b017c03e8f8d01064d440dd8c87271e187c02f807d1f1a10ec03d82a703464f2418880551d720ba475d85eb22e6079c00e91690f46195c0d7835500c6004a00ecf8d00f607d4089810d003a19b436e411f940e1524502409b964a1524593407d80020b9c0fd835b0006202203dc003013601ec02f811f00fa10ec8df84cb26a20484246806b1a3e020c096938f27ba0a44823936700020c9a096c65d0caa166c9b3412180d6347c0418c872806197432a9366823f017c04d807b00ba07ec23b8b8e80fb01f423b82510ce21e0c09093c9072a047c0a2902f0e3604ae3d686d08243017c0b0811f80be026c03d806b100e25da03ec05f013601ec02e807d169904761c28b8a823333f41d7897680fb017c04d807b00ba4754000874c80f7026c02f8a8303be068c03d800314c611dc071866b150e0e5408b807d29be12741ad93931d7a256208bc2fd0c3e018a077c6230bc6349a04dcf8d00061b0459e4095a4a6474400a408382be137425c407d95421524544407b94da152453740638ce20e5434487a50e2a4c1419b902e80bf26ac001871080bb017402f85b1134231fc243903100d6017c03e872312ee032c0318daf00ba16c44d0897718fe121c9bd8cfd0976069c1d8405f80ba01f408c948900d64e4435d931505ba20841d7872312ee032c1ea85b907ce01ec00a828f03ce17f402f8fad08ce413c236405f82b6127c0778519226233fa02ec07d023201ac1079267248a017402f9315251e495c1d686d880fb015c041808f023d017e922809b00be1c8c065897680bf017c1d78cfc80bf0174a44884f0386072c922809b24ce083c08c827b0572047404a82e505d2211c08f844d00fa494c0af911300be155c08b81210a425332090c4610b6615fc35e8a532106280a08fc4bb237d047682b83ad24ad0466035858d26824d9408e928500ba046493083af0396070c67e828d012e10d468b8229094104769a0811d0e4625dc065811f272215bc1488c28823f4d042d8824300c504761d781cb03861aec67e85b1051a26847fd8c7e82334d042c6806b248a4a1402e9261075e072c0e18cfd02261ae495f91d280bb072402e4115851e0a6c094410d823e043408a8b9f0256046414582ff071a0474086812b02320bfc1d84119821a04545cf812b17be04640498159071a31bc9b98293095e18e40958115173e04340ac838d052631bc1c5865f27c606b41ff8f110ab6318a08cc10d022a2e7c095886918de150463191cb02c2197c6de805f07fe159c04b410d822a2e7c095800316de0e441cf8671023231d40868c7927c61b443d4869718de401c5ef410d8526043208cc115173e0e7c095886902320a4c666865d071e09e408f4119822a000c5b786710722000458f8c7927c61b443d2875b1cf21b443d486971f86479418a94de822b)))) (q (q (ReplayFast.packedGroup 6 0x1ac7ca8003007206740068001031601ac7ca8003001e01dc8ad4039820a0292006c0430006003401c80ff099a13bc02880f5017a038c33c80dd259a4fe4313404380a2000c7ca819d099a010c00684ef007203d405e82d5028e196408885290bea394405281850966054467e41118006003401c84cd09de0144071939929220814082932281bb000c26686790bbe063c19340518072133400684ef1f2a067402180ff0006014434f92cd07d20efc33c85290bea1b6a028c003001a00e407184cd09de03fc07a8f95002a01447d0847f1a56512486780a480a319e4266819d01ea000c006803901c6005427790cb12ee433493386bf0bf900e6006819d1f2a000c01c90c9233900e626684ef1f2a03d41df81470cb20442006c05109da03d40ce8039001a25dc8e480ae807302f49ca8293281a015c3f0838c801b014407a819d0006037409d800d233a060c1c8886b0ba6203a006c0dd027612cc02884ed1f2a067426680f50006003401c81270c6a067c9f18f12824f0034708840d024d00e66de81130071037607f8f95000601de23b816c80a33e5407f80f50006014403b8185034901de0718e1080a313b40ce8dbd015e12cc0288f95099a010c07f80f50006038c0cf80dd0cba19541ea85290d5a4f6403b8fa1032d037600180e309da037429484ed033a36f405784b31f2a133402180ff01ea000c0cf86ad0a124f6400a8fa103ca065e85480a480a306746de84ed1f2a010c07f80f5000602f402880af096603742948197034a067c28586ac81bb03fc07a800301ba16cc00a83271086067a0d2c003099a19e467c832703ba515a057c06b026631fa021cf63008602bc0c4419f8bea3fa42fe419d9f2a000c919419b8a96246a0cbcf9503090546001828d0bbe05420c7cf5b0b3615c20c2c3030149060e00a9193261901de03b81e50bc216720c0c0570b8105fe0c381a102ba0e9a0bec1f912c1003e267869115b614fa004c00f001252d20bcc00316d505be257803a8217000c0858b5882d7235c001816b117d05b604f80a9021d04be097800102d60b4c0b68003013e02a444e416d8dfe1c543b6816d04fe43d400e854b0a82000c23b88c3118a000446484cf020244148fa416d80061534153860102d621c409488be82d70d6c000810082d30e54500416382c624c42a2893482c7151c2a98a1c82bf12bc337855d22d901f6731807c810b3edc042405180a20e0a0adc8311ba905263189384820f20ac00e4049809232ca05ec593017903b60018fea816b000405a89dc81d7332c1298e36819f033c0a080ed16222c540018fe1156d033e58a800308ee2c3c0758237019e0a4c867861081db2c540018477161e041c06740eb8006033c0758b0f162a03b44f382ad219e2c4413d828681db3fb458a40eb88ee2c52067cb1500f7033c001807b156e2c3c1b088b5003a03b4a0f40cf80f62c3c0759117227e033c0ad815e81d7058c0018a5b156e03ac11b8149028245540b3c395024105260ad80eb829203ac2f9861082bf057c0b1c07b161d057e0a08a5b003a44fc88b823704fe11ec9958429080a1e443b684a282b7007411b814914b61994094911702aa2d5c58882f71a7a279a0a4c14b236205244ad814b0aa62b8a0a4c14915c6052e1f5801c82931994227814b02924aea0abc0030c21052e0a580050b620f4c571866515aa180c768842316220fdc2d08d9e82972b8c2c686650c2a052630f91a315a9041e1568610819b133c3488d1f278e060425c4091862e033432e86590cbe041c04884ef0a2e50b2019c033005505060018b2700022b1c1ad8b9a80b7016c4d9413780064fc209ac00316c1040645e8137116e05e409a812b0202221209ec6232329032e68f84cf0d22032c25c41378b3e04b209ac86f0a9a22d2080c8ad02021e5c34b8135116204dc30f802505fa150c45941378c8612bc45a413580ba1ecc69e83eb029e0a8445c83cf0b721a6411b941901ea07fca42881b26161b9a095c247013d039e0018a5301ce08da08ec357161902060408a2681cf0d5c5b840e180062dc2052c001013f029404f40a7821a28ec1fe8a1880fb1b8c1c440738c4601f2032c00300e500ae092802b00c90296092806580020292015c001024a029c58d80e1023a019401585f3021a039c0018abf0ce22c54257916d0ab62c340d1812a8057000409280a7163600ac070411d80022b2c0708125014e2c6c08e802b8056043469e801c823b00040018abf072a029c58d812501ce17cc08680d7095e2c52053c0a701c3000407040a78002029c032911b162a068c81040a78002029c070c11d0a962c52053c0a70006000455f8acb162a15040318b0c814f000c0008abf15960e541898065046e481c2c186230c110196000911b0606000c05381cb00ca0ec40c481f70589029e00081351596000458a812501522c6c1818003157e029c08680e10c4a1e4c3bc81ed236604da053c001162a04940548b1b0606039c05382370b06188c00d845f03da04de35d811c814f378ca0092b703da01ac30f80a7023904d60008b15024a02a40018abf0ce220141ca8135026e039c25785410dfa2c3430f93bb02a64c6c0de828d22e6501209bc125015204342fa802a826b000409280a9163608dc0018abf072a2c5418186710da2188c3d48fc30d2e09ec67e91b30239) (q (ReplayFast.packedGroup 6 0x1961e9877b00a6019454d806b00e60b1463282f300721912032c015172a1e9409e8c650072012e0b48134802b1dec429805300960054032805900d6119454d812900fa028430d91930c4202f203ec3d304f6473c036c0011619019600a805f00a6214c9a3846d18ca019468b806d053201bc04b406d80a6005402f934718ca345c2368065275e2a6c2cf885300721914179806f00fa0aac04b865d0bea18cc30b4065a75e2a6c029808700ca04542cd8323007233348908f3b148501967c3815d1ad5017e1e9849d1e6a45d432193db18ca187c0a9810c802b014c42986470252017c08a829900ca187c3128de9021a05240a9806d08c601bc7fd8f8702ba0052037c1c320c901b6429805308e23eac371938680cb214c0298643093a3eac2348439086a1b8c3c6405f90a6014c05080390c8612747d58469086a2cba01cc61f0c4a00e2025c0530f4a1dec2cf885300be2a6c094804b01421e348c98391071e3eec0ae810d197a187c3448f3b0ce2290c87c8b6080bf214c029806b00e63194149940101420bcc8c986450952187c28a405380064524029835b0eb9014e000913e809301cc094404587ba00ea021c28d247e0b12020c0db1ff100f60a784c507d617f41008d57290900b61918b3e8057088c05a40298116023c2b9401f819e00742a5854d0a822b9c4af8b0907d6133c354802a802f134482a40098002002410d806506be01041238003003e033c33880171cea40fc016859703c600f467c8313072a00c481a87a70e0e0d1200bc01f00ca0d7402081010012000c00b81c901f63e5401483b102fe06840914039a6360432016c009048e000c81f81e300ca0d7c02080cf254e0e3c2a0804302c2446a014c2eb05be0ec200fc041019e01941af8041036d0026000806f00820004123806506ba040400e80cf099e00241af911b0a9603ec27a803907d617fa00bc06506be010488d400980ca0024127824b0682005c016801f01d63d24744401f8012092c0328341002e00b41238003003e211c8008029252e48ba014c01f0012211c12781ab0006046c09c8ea2803f002412580650682005c016821f04a60d7c123800305c24fbc37781b907520c2c9b4809901660304642801f01920eec08686791346000402f806e803f00241298ca300ca0d740208c8d003e05ec0148c970322031a014c00904a6339c6518065043a00a41ae80030f160344919806d028603149d6850b032a1204024402d848e351c9db8e0f05c23eca00bc0650012092c1af8041048e000c0168d47276e40b48008339002e403416340179a9a370c83880171a1500b6153806500120d04127835d0082091c001802d05720af44238e891a3640b4800809d1abe05dc0fb8d9a805b0004123802d108e4034162402d8756019402080090682093c1af8247000603ac744902d20020afc6e98d651a42005e0c6808080130114016884700120ebc6e340098002091c032835f008a00b46ff8847011a0024183801701d601041ca80531595005e00090588013011401688471bfe091c9b78009054e0afc00b8d0e801301140168847048e37fc9b7830b00ca0d7c022802d108e091c04682e3196201fc6ff805303724fbc716835d0082000c00580090caa48fc90393e3066a42541dd40098012186495d86171ae64ec432d8fa08013481c9f180090bd101fe171865d27d648fc9f1405386ea422200bc045002e00b404680eb032601946ff835d048e000c6f083b91aaa05c40ba8d9300a61e2c03f837507123a1c04887e4811b011401683ab108d0116000803b008232d402280bb1cae12bc0674045848e011465a408182f6258a032c00100ca010405c406580ca01061b2804080cb091c0008081095e0234052800300ca199434087490f2e1e3c11b86971e4a01342ae803109aa161c2a5860e814b091c0018001006e2afc020c329048e000c010800306ae0d8c467804106ae000c0528b7912e902960b982470006153401040959f2a0072046c043048e1504040406f8086091c03780838a82055a037c083000601bc02140838086091c001835f0a820082040c00302ae2da2021c08106be0004021408180062d841b28001156901ee001836506b627e203bc0431485015600189fe809f03b44f04043800604745b0403d80062ca45658357141100e60018080806300c408480f68063000c08589f6805f0044005c91b0016152c47a400b853e00c4490802f0562249c00080730252002c01e850e806300bc493800102020a7c02e88a9025205ac1888121009e00e2017c29f033623d400087c5003a246c2a089130876032c04184cf07ca00c401781a928b202540f3938e8073000c4674033886a0a2430a402b80220402009c001002300441ac83610055004601c8367024a027c0098043021a17cc00880328087000c01c8367008602ac08b404380720d9c00180771652049404f8043015204dc01d8003101e16f4092801300660074098815f0a961504150805516e101de001803906ce049404f8013008602a401d880f0b7a014408b8033003a04a40af854b0a820a8402acb59168e0c645b04051800602aa021c1250b7a17d40094039819e000c01c854d12a100e601c800313b20494009802b025a00d42f98aad15763b44257807a80730494095400f80aa015c046808f0ff100360ce800d0316) (ReplayFast.packedGroup 6 0x6c348942707a619dc2d18d0d095e1d6421480831e4a0ef4337856c8037014c00e808b00c6001c0268005029a036c078801b013a01947d381830722324c392830d0ce2013a00dc0530116018c00e8001000e01340508005007607d400d871700fa1d84382832f061e0142003c4cf029a001c25c81650f0d018e04f80050006013c045805300c601341ca86710619013e027806c80d318bc4bf80f12909019621b911107ca0ef40348f4b2439013e2a6804e80670c441878064800b0014019400b800a002a028c00500a1016e002805a8043001401040a5800a029a051c0050219006600280188143001488d409f800a260204ec00508a10266002813a812300149f1408d800a452a045c0051339021e0028b58810b00145c84083800a311a040c00517ed01fe0028c0880fb00144e1407b800a2b2a03bc005157d01ce0028a4a80e30014551406d800a2da2032c005165101860028a2680bf00145494059800a2982027c00512e9013600e8005009a31c44e5804f00ab000402e9087003d013e02680050002039c00280e1000a31c4000804f0676150400a801f003a0194a0f404f809a013c0028c71003a15042a580150332304a027c04d000a004c04a800a809b00144e34035800a00d2025d113002901262678014808719fc2df400580060012020c6bb27220a3c0208c7f018202ba020c3e50d5500f629c8014806f38bc00a4033a29e00cc20940358026002a019c00102f200cc05881a3173a2c6c1888aa502ce018c63b40338162000400f80030012034c526402f80d600540378161022636f44bb8097075a10cc473401f825a00ba008c3eb10624584019803d08724f72002c01d000200dc0208035000a34f420287970f1e1a5c7928011046e0d6c5b3806116d900460028037008234f433283eb000200441ad8155003d00460028037008234f41f584050f1e3c943cb86970cca055407740058002010401a8037003a0014105801100865324a0f811f025e2332021c01106b60404a0f94c8806b00dc9a0804100020044024835b0202010c00080490cd600ec1ad80cf0d021e5c34b84af006e163402086430c3e128401a81030c4a007a01ac03700020124335803b06b6033c34087970d2e12bc02080050416190c30f84a12576080400881010b1a4d04768801f0be649fc921910f1d7200d4a644049803a00dc9a080410002004401d80491a7a01e408f88cb095e3b42024c041006e00042c682110402082ca6485310726155c706861f09420f8429a80f5235d010600080410cca00dc01d86810f2e1e3c34b8f250092012c3e6835b02ae002402685570aba473401884d51066161c49685530c1d012e01b8001009208dc33286810f1e3c943cb8697008200ec0ab804d0ab615742ab8015006213544198587222d0126000803b00921d22020c0010cca00ec02086810f2e1a5c3e69175009312bc0ab40418002199401b86810f2e1a5c024804b00820fac066808300290106000860f006e027c05b858d0cca002401d91a325ae187c02a92bb0942010482d81db248643f42d880bf02c5012e004804e809300042a48156806f000423b810f08ee016402f8037009600740248065002a0d6c23b854116c5019687e80fb1f2a07240d1869115b60ef40518f270761017e01b805f283e007202fc477132d00de01b847700b3012c1ad8970806f012c0008477006e05b41ad80d316c6152c5a2404b88ee000455c866b00761a043cb8697019e12bc3a48ed10c8608dc58b861f00e1012600080368083021427940398626059a01ac2011e424934317868f2909005600a8053000611dc01c8001002201044628b5d006a01245af862316b615247648b4916aa5184a0f404988ee2d744058b5b1682010e03c801c80830d6c01c8001000611dc583803b0002033c2578ed1003a467c69e8b088073002403d800113c900568ad801518be00e4029805d025200e4632862300a6005462f805d15362e5400180d516c100e6029801518be00e42c6803310a6000c0008b61161a01046038fe6808316349ee8439007a007201cc0150296317a00ac0150eb600e45ca804300920f4c2d185ab0afe07b402085d5153501260218039172a014c0248a9b00d631fca0080c10265012601d80150eb6014c02085ab07ba309c9158b0d22b20b5c001801101b6133477e800a808700e45ca80530092319201cc0150eda014c01c8c65153201cc54d4039802a1c5437f875b00a600ec01c8a9b008216ac1e983dd184e48ac58691590006004406d8b61001647dc817404183ea01b201cc03900da07b40f9804b148500e6029806b007216942d58b0d0afe0f4c9e980430081012e029806b20ed00e62d583d307f500563bd80530096005403989a118fe319424e86430c3e00e4a01828d1ff2060407a801c802b00545ca87a515360004586831100b204d40b381690072319202ccb95161a2a6c029827b000600445b0800b260a1c643788e8b003a016487e404b802a2e541e9806504f6012c54d806d1b5a1d640018713260a2d82025c06504f61dec02f8015172a214c0298073237e319421c86130522012c312810d00fa1aec61e830300ed01f602991bf087201ac1e9885303da34642d587590e2601f45b08313072a43741c08b0d028a03cc0c5407d8cf61cdc8b280d8809700545ca87a50095))) (q (ReplayFast.packedGroup 5 0x74009800d082a005c01281c9000d009604c80a307620e4406b401781460074009851f0966026477480b10102152c041400d803a004c2cc800d00c6009400b861527ba0074009848d093202642fa803d011a3c3a012c01d0026021420b400d803a000400983c1004a000c33f85bf001a147c0614025803a00841e08025002610e405380e5011a009c8368099007d009e1e0801d09a21aa401280130872029c072808d21ae028c03a80991dd6009c6984025887212ca010c021003a004c2fe87710049009e058805a804b009400480a30bfa00740098625014a00ac77d817d1dd9009600e815b0069008600080a3000a0074009800900620084052813e803f02a405a80ab0cb60f1a00cc54700f9005605484688027001c7ca803480230034003400f809a01dc02c807b01d2037a006c01d002600340078003003204a40ac801500220a5c03390fd2465004e001801f0f160062005c013283e002a00fc001012a007a00ac00d025202dc0838014804705bc0384015813a00540168ef9235d006600c8187006a03ec00e4019839200d2007c00f0251005604580a701550036006809d002a01ac0119353005d0056006809d022636f40298015008202ac014806e802b0054006809d022636f4029804700ae1b8c248803700310056006809d23360e2c32f8014801b15040128541001201cc1818047000a012c0068cfd009a03e413d8045004d00560898dbd01560054640849103121b8c842838c80a701a4043801480970a4c0358cfd0756014a023c05d013a012c0898dbd010e00a40238491015601be04580790305011e025809d022636f40438029012e011c371806f0cbe19741928323071a0af40558d190b71021e04f80a126b5017602e80b680970274020804b002a015c1e6818280830274057400d901a0104006806b00ba43f428f80e50856023478a81fd0bfd02160498089011e0b6a02fc08700be43d4042401b8036016205bc541004b151403f401b804a006a01ec049007902d605480ae8077106c01d40b3894e00ea058c3fd0075005629d8014815f14f400a40ab8a7e0052054c43b0029029e22180148143159c00a409f8ad2005204ec1610029022e26d801480f3137400a406989aa0052032d34100f1018e2cc825c8043000c010401787d2005a029d19b0bb101462a080ce8037013403d80d50035013e2a580728037000c03b4007800e014c045801d07d64e3402684cf0c5e036c311803501fa25fc05081ed0036190c3bd86ff065e000c187804e8037133c31780fd0076053424e84af2726000c0348020800f000400f80530116018c00e8007009a188c00285830076) (q (ReplayFast.packedGroup 4 0x1e9403e8715205e4c140a2827b023202da002c0110006038c004801d0026001c046800d0a8201b4038803922f200642a2804d0f4a01fc38a8357205e4c14039814504f634f47c38005047245640e18f548013001c00885410281001e003800300120074005801d002200040048003001a003c026801b00660074024801322ae0fac0028583089e0f4c0b884c309c2168c7ec87590e26017c2648677004605bc05981f5085a3412004c00d000e005400b82ad0011005e003801501320074024801322ae0f4c0068005219a4b4433b804d1a320124009803d1a26026a00ac0550039003e0a48014801300240278060801b00d4008802101460034026858500020074009866d0c6a024400b801f000a17d4001867f000e034c07d800f1b0a00cc19686dd1c5212fc34e401f803a004c1f5883112fe1a64105941901f6443c00180431cc9005e00e8021002e000c0828026802f00340488635096602642fa8f12802b004c02480a901360092006c0350006008400e801700ca004c00684150bea0014051801d0026005400f808d01ca3bdc01d80ac803f0074009878b003d005600280a3003a004c014845701ca3d2c00a83d327b500a6051801d002600940469300804b02a401e401780060074009800d082a005c01080250606009ea0f8006804b) (ReplayFast.packedGroup 0 0x1200740098007011a000c0008051000a150403691790a8e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38527 : (runProg 6 (evenMask 217) (s38527,get4 s38527 0) p38527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h44 h46 h52 h56 h63 h64 h66 h75 h94 h96 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s38527 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4295,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,Z5098,Z894,Z894⟩,⟨Z1787,(R Z5730 u124 124),Z1787,Z1787⟩,⟨Z2719,Z7506,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z317 7),Z4747,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1038,Z5268,Z1038,Z1038⟩,⟨(R u7 Z1995 7),Z6725,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7686,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z487 u66 66),(R Z4866 u124 124),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u96 Z1213 96),Z5386,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u75 Z2219 75),Z6937,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3566,(R Z7837 u44 44),Z3566,Z3566⟩⟩,⟨⟨Z683,(R Z4977 u124 124),Z683,Z683⟩,⟨(R Z1473 u61 61),Z5534,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u57 Z2509 57),(R Z7169 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4492 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z938,Z5142,Z938,Z938⟩,⟨Z1831,Z5762,Z1831,Z1831⟩,⟨(R u56 Z2826 56),(R Z7561 u44 44),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u7 Z338 7),Z4774,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1073,(R Z5294 u112 112),Z1073,Z1073⟩,⟨Z2032,(R Z6789 u44 44),Z2032,Z2032⟩,⟨Z3355,(R Z7727 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u75 (R Z544 u67 67) 75),(R Z4892 u124 124),(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨(R u121 Z1277 121),(R Z5413 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2294 u100 100) u112 112) u124 124),(R Z7007 u52 52),(R (R (R Z2294 u100 100) u112 112) u124 124),(R (R (R Z2294 u100 100) u112 112) u124 124)⟩,Z3609⟩,⟨⟨(R u71 Z739 71),Z5013,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u96 Z1582 96),(R Z5653 u100 100),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2570,(R Z7366 u44 44),Z2570,Z2570⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4571,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z967 u67 67),Z5168,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1911,(R Z5794 u124 124),Z1911,Z1911⟩,⟨(R u56 Z2888 56),Z7612,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4801 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1123 u94 94),(R Z5328 u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2086 57),Z6848,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3443,(R Z7787 u44 44),Z3443,Z3443⟩⟩,⟨⟨Z590,Z4921,Z590,Z590⟩,⟨(R u28 Z1346 28),Z5456,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7064 u44 44),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3713⟩,⟨⟨Z785,(R Z5038 u112 112),Z785,Z785⟩,⟨(R u65 Z1692 65),(R (R Z5673 u100 100) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u52 52),(R Z7407 u44 44),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4028⟩⟩,⟨⟨⟨Z270,Z4680,Z270,Z270⟩,⟨Z1000,(R Z5206 u124 124),Z1000,Z1000⟩,⟨Z1951,Z5828,Z1951,Z1951⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7637,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z456,(R (R Z4842 u100 100) u112 112),Z456,Z456⟩,⟨(R u71 Z1163 71),Z5365,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2136,Z6873,Z2136,Z2136⟩,⟨Z3505,Z7818,Z3505,Z3505⟩⟩,⟨⟨Z635,Z4948,Z635,Z635⟩,⟨(R u28 Z1404 28),(R Z5486 u124 124),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u63 Z2413 63),Z7139,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3783⟩,⟨⟨(R u65 Z849 65),Z5078,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,(R (R Z5703 u100 100) u124 124),Z1729,Z1729⟩,⟨Z2657,Z7474,Z2657,Z2657⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4332,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z901,(R Z5113 u124 124),Z901,Z901⟩,⟨Z1802,(R (R Z5736 u112 112) u124 124),Z1802,Z1802⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7518 u44 44),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4754,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1049,Z5273,Z1049,Z1049⟩,⟨(R u71 Z2010 71),Z6733,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7703 u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z492 u66 66),Z4871,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u96 Z1225 96),Z5392,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z2223,(R Z6955 u44 44),Z2223,Z2223⟩,⟨Z3581,(R Z7843 u44 44),Z3581,Z3581⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4995 u100 100) u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5544 u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2522 57),Z7301,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4508 u100 100) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z5148,Z943,Z943⟩,⟨Z1871,(R Z5768 u112 112),Z1871,Z1871⟩,⟨(R u56 Z2832 56),(R Z7566 u52 52),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4782 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1077,(R Z5305 u124 124),Z1077,Z1077⟩,⟨(R u56 Z2038 56),(R Z6804 u52 52),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3375,(R Z7732 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u28 Z558 28),Z4904,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1288,(R Z5429 u124 124),Z1288,Z1288⟩,⟨(R u46 Z2299 46),Z7016,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3627⟩,⟨⟨(R u71 Z746 71),Z5017,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u96 Z1640 96),(R Z5657 u100 100),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7383,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4624 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z971,(R Z5174 u112 112),Z971,Z971⟩,⟨Z1921,Z5802,Z1921,Z1921⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z7618,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4807,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5336,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2097 57),(R Z6852 u44 44),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3469,Z7795,Z3469,Z3469⟩⟩,⟨⟨Z609,Z4929,Z609,Z609⟩,⟨(R u75 Z1379 75),Z5465,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z7089,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3738⟩,⟨⟨(R u96 Z796 96),(R Z5045 u124 124),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u65 Z1700 65),(R Z5682 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2640,Z7428,Z2640,Z2640⟩,Z4064⟩⟩,⟨⟨⟨Z289,(R Z4704 u124 124),Z289,Z289⟩,⟨Z1008,Z5218,Z1008,Z1008⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5839 u112 112),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z3021 57),Z7661,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z462,(R (R Z4847 u100 100) u124 124),Z462,Z462⟩,⟨(R u71 Z1171 71),Z5369,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2166,(R Z6878 u44 44),Z2166,Z2166⟩,⟨Z3522,(R Z7823 u44 44),Z3522,Z3522⟩⟩,⟨⟨Z647,Z4956,Z647,Z647⟩,⟨(R u28 Z1414 28),(R (R Z5492 u112 112) u124 124),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2440,(R Z7148 u44 44),Z2440,Z2440⟩,Z3789⟩,⟨⟨(R u65 Z856 65),Z5082,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,Z5711,Z1746,Z1746⟩,⟨Z2661,Z7478,Z2661,Z2661⟩,Z4167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4376 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z911 u66 66),(R Z5130 u100 100),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R (R Z1813 u67 67) u100 100),(R Z5745 u124 124),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2761,Z7540,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z330 71),(R Z4761 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1056,Z5281,Z1056,Z1056⟩,⟨(R u71 Z2018 71),Z6770,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,(R Z7716 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u75 Z526 75),Z4879,(R u75 Z526 75),(R u75 Z526 75)⟩,⟨(R u57 Z1242 57),(R Z5398 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u75 Z2233 75),Z6976,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3586,Z7847,Z3586,Z3586⟩⟩,⟨⟨(R u7 Z707 7),Z5002,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1553,(R Z5557 u124 124),Z1553,Z1553⟩,⟨(R u121 Z2542 121),(R Z7328 u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3859⟩⟩,⟨⟨⟨Z159,(R Z4528 u112 112),Z159,Z159⟩,⟨Z948,Z5152,Z948,Z948⟩,⟨Z1898,Z5775,Z1898,Z1898⟩,⟨Z2863,(R Z7584 u44 44),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z362 71),Z4789,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5317,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u56 Z2049 56),Z6813,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3384,Z7776,Z3384,Z3384⟩⟩,⟨⟨(R u75 Z574 75),Z4910,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨Z1322,(R Z5446 u100 100),Z1322,Z1322⟩,⟨(R Z2321 u61 61),Z7028,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3649⟩,⟨⟨Z758,Z5023,Z758,Z758⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z5663 u100 100),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2602,Z7387,Z2602,Z2602⟩,Z3980⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4636,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z976,(R Z5185 u124 124),Z976,Z976⟩,⟨Z1925,(R Z5812 u124 124),Z1925,Z1925⟩,⟨(R u57 Z2946 57),Z7622,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4814 u100 100),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u7 Z1139 7),(R Z5354 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z6863,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3473,(R Z7804 u44 44),Z3473,Z3473⟩⟩,⟨⟨Z621,Z4937,Z621,Z621⟩,⟨(R u75 Z1386 75),Z5469,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z7103 u44 44),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3756⟩,⟨⟨Z811,Z5063,Z811,Z811⟩,⟨Z1706,(R (R Z5688 u100 100) u112 112),Z1706,Z1706⟩,⟨Z2646,(R Z7457 u44 44),Z2646,Z2646⟩,Z4084⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4736,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z1017 u92 92),(R Z5248 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5848 u112 112) u124 124),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7673,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z470,Z4853,Z470,Z470⟩,⟨Z1177,(R Z5375 u112 112),Z1177,Z1177⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6883 u52 52),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3531,(R Z7827 u44 44),Z3531,Z3531⟩⟩,⟨⟨Z652,Z4960,Z652,Z652⟩,⟨(R (R u28 Z1420 28) u32 32),(R Z5504 u124 124),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7158,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3806⟩,⟨⟨Z877,(R Z5090 u100 100),Z877,Z877⟩,⟨(R (R Z1762 u66 66) u100 100),Z5717,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨Z2665,(R (R Z7484 u44 44) u52 52),Z2665,Z2665⟩,Z4213⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4416 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z916 u66 66),(R (R Z5136 u100 100) u124 124),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R Z1817 u67 67),Z5755,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7550 u52 52),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z334,(R Z4766 u124 124),Z334,Z334⟩,⟨Z1064,Z5288,Z1064,Z1064⟩,⟨(R u71 Z2023 71),Z6785,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3337,(R Z7721 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u75 Z538 75),(R Z4885 u112 112),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R u121 Z1270 121),Z5404,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),(R Z6988 u44 44),(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,⟨Z3594,(R (R Z7851 u44 44) u52 52),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z720 7),Z5007,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 Z1569 63),(R Z5567 u112 112),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u121 Z2550 121),Z7347,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3863⟩⟩,⟨⟨⟨Z164,Z4559,Z164,Z164⟩,⟨Z958,Z5159,Z958,Z958⟩,⟨Z1903,(R Z5784 u124 124),Z1903,Z1903⟩,⟨(R Z2874 u120 120),Z7605,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z366 71),Z4794,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1103,Z5321,Z1103,Z1103⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6827 u52 52),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3412,(R Z7783 u44 44),Z3412,Z3412⟩⟩,⟨⟨(R u75 Z581 75),Z4915,(R u75 Z581 75),(R u75 Z581 75)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5450 u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7034 u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3663⟩,⟨⟨(R Z781 u32 32),Z5032,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u1 Z1674 1),(R Z5667 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7395 u52 52),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R Z4004 u100 100)⟩⟩,⟨⟨⟨Z247,(R Z4660 u112 112),Z247,Z247⟩,⟨(R u28 Z984 28),Z5200,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u46 Z1933 46),(R (R Z5821 u112 112) u124 124),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u121 Z2957 121),(R Z7627 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4838 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1148 7),(R Z5358 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),Z6869,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3498,(R Z7810 u52 52),Z3498,Z3498⟩⟩,⟨⟨Z628,Z4944,Z628,Z628⟩,⟨(R u28 Z1397 28),(R Z5479 u124 124),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2403,(R Z7114 u44 44),Z2403,Z2403⟩,Z3775⟩,⟨⟨(R u65 Z840 65),Z5073,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1723,(R Z5694 u100 100),Z1723,Z1723⟩,⟨Z2651,Z7468,Z2651,Z2651⟩,(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4743,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1022 u92 92),(R (R Z5256 u100 100) u124 124),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1986 7),(R Z5864 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3058 121),Z7677,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z478,(R Z4861 u112 112),Z478,Z478⟩,⟨(R u56 Z1198 56),(R Z5380 u124 124),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2189,Z6920,Z2189,Z2189⟩,⟨Z3547,Z7831,Z3547,Z3547⟩⟩,⟨⟨(R u46 Z659 46),Z4968,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5525 u100 100) u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2463,(R Z7163 u44 44),Z2463,Z2463⟩,Z3826⟩,⟨⟨Z886,Z5094,Z886,Z886⟩,⟨Z1768,(R Z5725 u112 112),Z1768,Z1768⟩,⟨(R (R Z2715 u100 100) u120 120),Z7495,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,Z4276⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4300,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z895,(R Z5100 u124 124),Z895,Z895⟩,⟨Z1788,(R Z5732 u112 112),Z1788,Z1788⟩,⟨Z2735,(R Z7508 u44 44),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z318 71),(R Z4749 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1044,Z5269,Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R Z6727 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z3228 63),(R Z7687 u52 52),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R Z488 u66 66),Z4868,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u96 Z1219 96),(R Z5388 u124 124),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2220,Z6940,Z2220,Z2220⟩,⟨Z3568,(R (R Z7838 u44 44) u52 52),Z3568,Z3568⟩⟩,⟨⟨Z689,(R Z4991 u100 100),Z689,Z689⟩,⟨Z1484,(R Z5535 u112 112),Z1484,Z1484⟩,⟨(R u57 Z2512 57),(R Z7170 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4495 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z940,Z5143,Z940,Z940⟩,⟨(R (R Z1839 u44 44) u52 52),Z5763,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R (R Z7562 u44 44) u52 52),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4776,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1074,(R (R Z5296 u112 112) u124 124),Z1074,Z1074⟩,⟨(R u56 Z2033 56),(R Z6791 u52 52),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3357,(R (R Z7728 u44 44) u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z4894,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u121 Z1279 121),(R Z5419 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2295,Z7010,Z2295,Z2295⟩,Z3610⟩,⟨⟨(R u71 Z740 71),(R Z5014 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u96 Z1584 96),(R Z5654 u100 100),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7369,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3881⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R Z4584 u124 124),(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R Z968 u67 67),(R Z5170 u124 124),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1914,(R Z5796 u112 112),Z1914,Z1914⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7613,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z386,Z4802,Z386,Z386⟩,⟨(R (R Z1124 u94 94) u118 118),Z5329,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),Z6849,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3445,Z7788,Z3445,Z3445⟩⟩,⟨⟨(R Z598 u92 92),Z4922,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1350 28),(R Z5457 u112 112),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z7073,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3716⟩,⟨⟨(R u96 Z787 96),(R (R Z5040 u112 112) u124 124),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u65 Z1694 65),(R Z5674 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u52 52),(R Z7409 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4031⟩⟩,⟨⟨⟨Z271,(R Z4688 u124 124),Z271,Z271⟩,⟨Z1002,Z5212,Z1002,Z1002⟩,⟨Z1954,(R Z5830 u124 124),Z1954,Z1954⟩,⟨Z3018,(R Z7639 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z458,(R Z4843 u100 100),Z458,Z458⟩,⟨(R u71 Z1165 71),(R Z5366 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 Z2154 46),(R Z6874 u44 44),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3517,(R Z7819 u44 44),Z3517,Z3517⟩⟩,⟨⟨Z641,(R Z4950 u124 124),Z641,Z641⟩,⟨(R u28 Z1408 28),(R Z5488 u112 112),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u63 Z2415 63),(R Z7141 u44 44),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3784⟩,⟨⟨(R u65 Z851 65),Z5079,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,Z5708,Z1735,Z1735⟩,⟨Z2658,(R Z7475 u44 44),Z2658,Z2658⟩,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4340,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z903,(R Z5127 u100 100),Z903,Z903⟩,⟨Z1803,Z5738,Z1803,Z1803⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7520 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4756 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1051,(R Z5275 u124 124),Z1051,Z1051⟩,⟨(R u71 Z2012 71),Z6742,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7706,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u75 Z522 75),(R Z4876 u112 112),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R Z1231 u120 120),Z5393,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u75 Z2224 75),(R Z6957 u52 52),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3582,(R (R Z7844 u44 44) u52 52),Z3582,Z3582⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4997 u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5545,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2535 121),(R Z7303 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4524,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z944,Z5149,Z944,Z944⟩,⟨Z1879,(R Z5769 u112 112),Z1879,Z1879⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7572,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R u7 Z343 7),Z4784,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1079,Z5313,Z1079,Z1079⟩,⟨(R u56 Z2042 56),Z6810,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3376,Z7769,Z3376,Z3376⟩⟩,⟨⟨(R u28 Z560 28),Z4905,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1290 28),(R Z5443 u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u46 Z2300 46),(R Z7023 u44 44),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3632⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z5019 u124 124),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5658 u100 100),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7384 u44 44),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4628,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z972 28),(R (R Z5176 u112 112) u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1922,(R Z5805 u124 124),Z1922,Z1922⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7619 u44 44),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4808,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),(R Z5338 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2100 57),(R Z6854 u52 52),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3470,(R Z7799 u44 44),Z3470,Z3470⟩⟩,⟨⟨Z611,(R Z4930 u112 112),Z611,Z611⟩,⟨(R u75 Z1381 75),(R Z5466 u112 112),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z7091 u44 44),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3739⟩,⟨⟨(R u96 Z798 96),Z5047,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u65 Z1701 65),(R Z5683 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2642,Z7438,Z2642,Z2642⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨Z293,(R Z4716 u124 124),Z293,Z293⟩,⟨Z1009,(R Z5220 u124 124),Z1009,Z1009⟩,⟨(R Z1973 u118 118),(R (R Z5841 u112 112) u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3022 57),(R Z7665 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z464,Z4849,Z464,Z464⟩,⟨(R u71 Z1172 71),(R Z5371 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2171,(R (R Z6879 u44 44) u52 52),Z2171,Z2171⟩,⟨Z3524,Z7824,Z3524,Z3524⟩⟩,⟨⟨Z649,Z4957,Z649,Z649⟩,⟨(R (R u28 Z1415 28) u32 32),(R Z5497 u124 124),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R (R Z2448 u112 112) u127 127),Z7152,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3801⟩,⟨⟨Z859,Z5083,Z859,Z859⟩,⟨Z1755,Z5712,Z1755,Z1755⟩,⟨Z2662,(R Z7479 u44 44),Z2662,Z2662⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4392,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z913 u66 66),(R (R Z5131 u100 100) u112 112),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z5748 u124 124),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2764,(R Z7542 u44 44),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z331 71),Z4762,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1058,(R Z5283 u124 124),Z1058,Z1058⟩,⟨(R u71 Z2019 71),Z6773,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3321,Z7718,Z3321,Z3321⟩⟩,⟨⟨(R u75 Z529 75),(R Z4881 u124 124),(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R u57 Z1248 57),(R Z5399 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u75 Z2235 75),(R Z6978 u44 44),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3589,(R Z7848 u52 52),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z713 7),Z5004,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1565,(R Z5559 u112 112),Z1565,Z1565⟩,⟨(R u121 Z2544 121),(R Z7330 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3860⟩⟩,⟨⟨⟨Z161,Z4535,Z161,Z161⟩,⟨Z950,Z5153,Z950,Z950⟩,⟨Z1899,(R Z5777 u124 124),Z1899,Z1899⟩,⟨Z2864,(R Z7586 u52 52),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z363 71),Z4791,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5318,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z6814 u44 44),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨Z3385,Z7777,Z3385,Z3385⟩⟩,⟨⟨(R u75 Z576 75),Z4911,(R u75 Z576 75),(R u75 Z576 75)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5447 u100 100) u112 112),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2334,(R Z7029 u52 52),Z2334,Z2334⟩,Z3656⟩,⟨⟨Z776,(R Z5027 u124 124),Z776,Z776⟩,⟨Z1659,(R Z5664 u100 100),Z1659,Z1659⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7390 u52 52),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3988⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4644 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z978 28),(R Z5188 u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u46 Z1926 46),(R Z5817 u112 112),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7623 u44 44),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4815,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u7 Z1141 7),(R Z5355 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),Z6864,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3489,(R Z7806 u52 52),Z3489,Z3489⟩⟩,⟨⟨Z623,(R Z4940 u100 100),Z623,Z623⟩,⟨(R u75 Z1387 75),(R Z5471 u124 124),(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7104,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3760⟩,⟨⟨(R u1 Z814 1),(R Z5066 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R (R Z5689 u100 100) u112 112),Z1712,Z1712⟩,⟨Z2647,(R Z7459 u52 52),Z2647,Z2647⟩,Z4092⟩⟩,⟨⟨⟨Z297,(R Z4739 u100 100),Z297,Z297⟩,⟨(R Z1018 u92 92),(R Z5250 u100 100),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1977,Z5853,Z1977,Z1977⟩,⟨(R u57 Z3032 57),(R Z7674 u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z472,Z4854,Z472,Z472⟩,⟨Z1182,Z5376,Z1182,Z1182⟩,⟨(R Z2186 u122 122),Z6892,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3534,(R (R Z7828 u44 44) u52 52),Z3534,Z3534⟩⟩,⟨⟨Z653,Z4962,Z653,Z653⟩,⟨Z1447,(R Z5521 u100 100),Z1447,Z1447⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z7159 u44 44),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3808⟩,⟨⟨Z879,Z5091,Z879,Z879⟩,⟨(R Z1763 u66 66),(R Z5718 u112 112),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2696,(R Z7485 u44 44),Z2696,Z2696⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4472 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,Z5138,Z917,Z917⟩,⟨Z1819,Z5757,Z1819,Z1819⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7555 u52 52),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4768,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1067,(R Z5290 u124 124),Z1067,Z1067⟩,⟨Z2024,Z6786,Z2024,Z2024⟩,⟨Z3351,Z7722,Z3351,Z3351⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R (R Z4887 u112 112) u124 124),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u121 Z1271 121),(R Z5406 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6990 u52 52),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3596,(R Z7852 u52 52),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z725 7),Z5008,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1574 u32 32),(R (R Z5570 u112 112) u124 124),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2551 121),(R Z7351 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3866⟩⟩,⟨⟨⟨Z165,(R Z4561 u112 112),Z165,Z165⟩,⟨Z961,(R Z5163 u124 124),Z961,Z961⟩,⟨Z1905,(R Z5789 u112 112),Z1905,Z1905⟩,⟨(R (R Z2875 u120 120) u127 127),Z7606,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4795,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1105,Z5322,Z1105,Z1105⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6833,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3413,Z7784,Z3413,Z3413⟩⟩,⟨⟨Z583,Z4916,Z583,Z583⟩,⟨Z1341,(R (R Z5452 u100 100) u124 124),Z1341,Z1341⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7036 u52 52),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3668⟩,⟨⟨(R Z782 u32 32),(R Z5034 u124 124),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u1 Z1675 1),(R Z5668 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7396,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z4012⟩⟩,⟨⟨⟨Z267,(R (R Z4668 u112 112) u124 124),Z267,Z267⟩,⟨(R u28 Z987 28),(R Z5201 u112 112),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u46 Z1935 46),Z5823,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2961 121),(R (R Z7628 u44 44) u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,(R Z4839 u100 100),Z440,Z440⟩,⟨(R u7 Z1149 7),(R Z5359 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R Z6870 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3500,(R Z7812 u44 44),Z3500,Z3500⟩⟩,⟨⟨Z629,(R Z4945 u112 112),Z629,Z629⟩,⟨(R u28 Z1398 28),(R Z5481 u112 112),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u63 Z2404 63),Z7122,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3776⟩,⟨⟨(R u65 Z843 65),Z5074,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1724,(R (R Z5696 u100 100) u124 124),Z1724,Z1724⟩,⟨Z2652,Z7469,Z2652,Z2652⟩,Z4103⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4744 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1023,Z5260,Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z6713,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3059 121),Z7679,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z479,Z4862,Z479,Z479⟩,⟨(R Z1203 u32 32),Z5382,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2210 u44 44),Z6923,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3550,(R Z7832 u52 52),Z3550,Z3550⟩⟩,⟨⟨Z663,Z4969,Z663,Z663⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5530 u100 100) u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2469 46),(R Z7165 u52 52),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3827⟩,⟨⟨Z888,(R Z5095 u112 112),Z888,Z888⟩,⟨Z1771,Z5726,Z1771,Z1771⟩,⟨(R (R Z2716 u100 100) u124 124),(R Z7497 u44 44),(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4308 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z5105,Z897,Z897⟩,⟨Z1790,(R Z5733 u112 112),Z1790,Z1790⟩,⟨Z2738,(R Z7510 u52 52),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z320 71),Z4752,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1046,(R Z5270 u112 112),Z1046,Z1046⟩,⟨(R u7 Z1997 7),(R Z6729 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z3231 63),Z7699,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z490 u66 66),(R Z4869 u112 112),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨Z1220,(R Z5390 u112 112),Z1220,Z1220⟩,⟨Z2221,(R Z6942 u44 44),Z2221,Z2221⟩,⟨Z3570,Z7841,Z3570,Z3570⟩⟩,⟨⟨(R Z699 u94 94),(R Z4992 u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1485,Z5538,Z1485,Z1485⟩,⟨(R u57 Z2518 57),(R Z7172 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4496 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z941,Z5144,Z941,Z941⟩,⟨(R (R Z1842 u44 44) u52 52),Z5764,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7563 u44 44),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4777 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1075,(R Z5301 u124 124),Z1075,Z1075⟩,⟨Z2035,Z6800,Z2035,Z2035⟩,⟨Z3372,(R Z7729 u44 44),Z3372,Z3372⟩⟩,⟨⟨Z546,(R Z4896 u124 124),Z546,Z546⟩,⟨(R u121 Z1280 121),Z5421,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2296 46),(R Z7012 u44 44),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3611⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z5015,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u96 Z1585 96),(R Z5655 u100 100),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7371,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3882⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z4600,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R Z969 u67 67),(R Z5172 u112 112),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1919,(R Z5797 u112 112),Z1919,Z1919⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7614 u44 44),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z387,Z4805,Z387,Z387⟩,⟨(R (R Z1126 u94 94) u118 118),Z5330,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2091 57),Z6850,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3446,(R Z7791 u44 44),Z3446,Z3446⟩⟩,⟨⟨Z599,Z4926,Z599,Z599⟩,⟨(R Z1367 u11 11),Z5458,(R Z1367 u11 11),(R Z1367 u11 11)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7076,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3719⟩,⟨⟨(R u96 Z790 96),Z5042,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u65 Z1695 65),(R (R Z5678 u100 100) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2637 u52 52),Z7417,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨Z287,Z4695,Z287,Z287⟩,⟨Z1003,Z5214,Z1003,Z1003⟩,⟨Z1957,(R Z5833 u124 124),Z1957,Z1957⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7641 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z459,(R Z4844 u100 100),Z459,Z459⟩,⟨(R u71 Z1167 71),Z5367,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6875,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3519,Z7820,Z3519,Z3519⟩⟩,⟨⟨Z644,(R Z4954 u100 100),Z644,Z644⟩,⟨(R u28 Z1409 28),(R Z5489 u112 112),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2423,(R Z7143 u52 52),Z2423,Z2423⟩,Z3786⟩,⟨⟨(R u65 Z853 65),Z5080,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,Z5709,Z1743,Z1743⟩,⟨Z2659,Z7476,Z2659,Z2659⟩,(R Z4144 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4344 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z905,(R Z5128 u100 100),Z905,Z905⟩,⟨Z1805,(R Z5741 u124 124),Z1805,Z1805⟩,⟨(R (R Z2744 u54 54) u61 61),Z7533,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z325 71),Z4758,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1053,Z5277,Z1053,Z1053⟩,⟨(R u71 Z2013 71),(R Z6746 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7708 u44 44),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u75 Z523 75),Z4877,(R u75 Z523 75),(R u75 Z523 75)⟩,⟨Z1235,(R Z5395 u124 124),Z1235,Z1235⟩,⟨(R u75 Z2230 75),Z6965,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3583,(R Z7845 u44 44),Z3583,Z3583⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4998 u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5549 u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2538 121),Z7314,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3854⟩⟩,⟨⟨⟨Z141,(R Z4525 u112 112),Z141,Z141⟩,⟨Z945,(R Z5150 u112 112),Z945,Z945⟩,⟨Z1893,(R Z5770 u112 112),Z1893,Z1893⟩,⟨(R u63 Z2836 63),(R Z7576 u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4787 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1082,(R Z5315 u100 100),Z1082,Z1082⟩,⟨(R u56 Z2044 56),Z6811,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3378,Z7770,Z3378,Z3378⟩⟩,⟨⟨(R u28 Z563 28),Z4906,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1302 28),(R Z5444 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u46 Z2304 46),Z7024,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3642⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z5021,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u128 (R u96 Z1642 96) 128),(R Z5659 u100 100),(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2589,Z7385,Z2589,Z2589⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4629,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z973,(R Z5181 u124 124),Z973,Z973⟩,⟨Z1923,Z5807,Z1923,Z1923⟩,⟨(R u57 Z2939 57),Z7620,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4809,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1135 7),(R Z5352 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),(R Z6859 u44 44),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3471,(R Z7801 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z615,Z4933,Z615,Z615⟩,⟨(R u75 Z1384 75),Z5467,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7093 u52 52),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3742⟩,⟨⟨(R u96 Z801 96),(R Z5049 u124 124),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u65 Z1703 65),(R (R Z5685 u100 100) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2644,(R Z7442 u52 52),Z2644,Z2644⟩,Z4077⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4734,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1012,Z5225,Z1012,Z1012⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5843 u112 112),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7667,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z467,Z4851,Z467,Z467⟩,⟨(R u71 Z1174 71),Z5373,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,(R Z6880 u44 44),Z2177,Z2177⟩,⟨Z3528,(R Z7825 u52 52),Z3528,Z3528⟩⟩,⟨⟨Z650,Z4958,Z650,Z650⟩,⟨(R (R u28 Z1416 28) u32 32),Z5499,(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R Z2449 u112 112),(R Z7154 u44 44),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3803⟩,⟨⟨Z864,Z5084,Z864,Z864⟩,⟨(R (R Z1760 u66 66) u100 100),Z5713,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨Z2663,(R Z7481 u52 52),Z2663,Z2663⟩,(R Z4184 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z4396 u112 112),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R Z914 u66 66),(R Z5132 u100 100),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5753,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7546,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4763,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1060,(R Z5285 u112 112),Z1060,Z1060⟩,⟨(R u71 Z2021 71),(R Z6775 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3326,(R Z7719 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u75 Z531 75),(R Z4883 u112 112),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u121 Z1265 121),(R (R Z5401 u112 112) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2236,(R Z6980 u52 52),Z2236,Z2236⟩,⟨Z3591,(R (R Z7849 u44 44) u52 52),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z714 7),(R Z5005 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1566 63),(R Z5564 u124 124),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2547 121),Z7334,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3861⟩⟩,⟨⟨⟨Z162,Z4540,Z162,Z162⟩,⟨Z952,(R Z5155 u124 124),Z952,Z952⟩,⟨Z1900,Z5779,Z1900,Z1900⟩,⟨(R (R Z2872 u120 120) u127 127),Z7599,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4792 u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5319,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6816 u52 52),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3386,(R Z7778 u44 44),Z3386,Z3386⟩⟩,⟨⟨(R u75 Z577 75),Z4913,(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5448 u100 100),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2336,(R Z7031 u44 44),Z2336,Z2336⟩,Z3658⟩,⟨⟨(R Z779 u32 32),(R Z5029 u112 112),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u1 Z1663 1),(R (R Z5665 u100 100) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7392 u44 44),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3992⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4652 u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z981 28),Z5197,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1928,(R Z5818 u112 112),Z1928,Z1928⟩,⟨(R u121 Z2955 121),Z7624,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4819 u112 112),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u7 Z1143 7),(R (R Z5356 u100 100) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),(R Z6865 u44 44),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3491,Z7807,Z3491,Z3491⟩⟩,⟨⟨Z625,Z4941,Z625,Z625⟩,⟨(R Z1389 u92 92),Z5473,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u46 Z2370 46),(R Z7105 u52 52),(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3762⟩,⟨⟨(R u1 Z817 1),Z5069,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1717,(R (R (R Z5691 u100 100) u112 112) u124 124),Z1717,Z1717⟩,⟨Z2648,Z7462,Z2648,Z2648⟩,(R Z4093 u112 112)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4740,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1020 u92 92),(R (R Z5251 u100 100) u112 112),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1981 7),(R Z5855 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),Z7675,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z473,(R Z4857 u124 124),Z473,Z473⟩,⟨(R u56 Z1186 56),Z5377,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6895,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3545,(R Z7829 u44 44),Z3545,Z3545⟩⟩,⟨⟨Z654,(R Z4964 u124 124),Z654,Z654⟩,⟨Z1461,(R Z5522 u100 100),Z1461,Z1461⟩,⟨(R u46 Z2456 46),Z7160,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3809⟩,⟨⟨Z882,Z5092,Z882,Z882⟩,⟨(R (R Z1764 u66 66) u100 100),Z5720,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),(R Z7486 u52 52),(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4484 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,Z5140,Z922,Z922⟩,⟨Z1822,(R Z5759 u124 124),Z1822,Z1822⟩,⟨(R Z2771 u125 125),(R Z7557 u44 44),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4769,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1070,(R Z5292 u112 112),Z1070,Z1070⟩,⟨Z2030,Z6787,Z2030,Z2030⟩,⟨Z3352,Z7724,Z3352,Z3352⟩⟩,⟨⟨(R u75 (R Z541 u67 67) 75),Z4889,(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R u121 Z1274 121),Z5408,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7003,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3606⟩,⟨⟨(R u71 Z733 71),(R Z5010 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u96 Z1580 96),(R Z5575 u124 124),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2556,Z7364,Z2556,Z2556⟩,Z3868⟩⟩,⟨⟨⟨Z166,(R Z4563 u112 112),Z166,Z166⟩,⟨(R Z964 u67 67),(R Z5165 u112 112),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1908,Z5790,Z1908,Z1908⟩,⟨(R (R Z2876 u120 120) u127 127),Z7607,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4797 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1108,Z5323,Z1108,Z1108⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z6835 u44 44),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3415,(R Z7785 u52 52),Z3415,Z3415⟩⟩,⟨⟨Z585,Z4917,Z585,Z585⟩,⟨(R u28 Z1342 28),Z5454,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7059,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3707⟩,⟨⟨(R Z783 u32 32),(R Z5036 u112 112),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1680,(R (R Z5670 u100 100) u124 124),Z1680,Z1680⟩,⟨Z2613,(R Z7397 u52 52),Z2613,Z2613⟩,Z4020⟩⟩,⟨⟨⟨Z268,Z4675,Z268,Z268⟩,⟨Z997,Z5202,Z997,Z997⟩,⟨Z1937,Z5824,Z1937,Z1937⟩,⟨(R u121 Z2962 121),(R Z7630 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z452,(R Z4840 u100 100),Z452,Z452⟩,⟨(R u71 Z1158 71),(R (R Z5361 u100 100) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z6871,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3501,(R (R Z7813 u44 44) u52 52),Z3501,Z3501⟩⟩,⟨⟨Z631,Z4946,Z631,Z631⟩,⟨(R u28 Z1402 28),Z5482,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u63 Z2407 63),(R Z7124 u44 44),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3778⟩,⟨⟨(R u65 Z845 65),(R Z5076 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1726,(R Z5698 u100 100),Z1726,Z1726⟩,⟨Z2655,(R Z7470 u44 44),Z2655,Z2655⟩,Z4108⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4745,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1025,(R Z5261 u112 112),Z1025,Z1025⟩,⟨(R u7 Z1990 7),Z6715,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3060 121),(R Z7680 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z482,Z4863,Z482,Z482⟩,⟨Z1209,(R Z5383 u112 112),Z1209,Z1209⟩,⟨(R (R Z2212 u11 11) u44 44),Z6926,(R (R Z2212 u11 11) u44 44),(R (R Z2212 u11 11) u44 44)⟩,⟨Z3563,(R Z7833 u44 44),Z3563,Z3563⟩⟩,⟨⟨Z679,Z4971,Z679,Z679⟩,⟨(R (R Z1471 u30 30) u61 61),Z5532,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7167 u44 44),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3828⟩,⟨⟨Z891,Z5096,Z891,Z891⟩,⟨Z1773,Z5727,Z1773,Z1773⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),Z7498,(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩,(R Z4288 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4316,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z899,(R Z5108 u112 112),Z899,Z899⟩,⟨Z1791,(R Z5734 u112 112),Z1791,Z1791⟩,⟨(R (R Z2740 u54 54) u61 61),Z7516,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4753,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1047,Z5271,Z1047,Z1047⟩,⟨(R u71 Z2007 71),Z6732,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7701 u44 44),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z491 u66 66),Z4870,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u96 Z1222 96),Z5391,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u75 Z2222 75),Z6953,(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨Z3575,(R Z7842 u52 52),Z3575,Z3575⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4994 u100 100),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1487,Z5543,Z1487,Z1487⟩,⟨(R u57 Z2521 57),Z7298,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4500 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z942,(R Z5146 u124 124),Z942,Z942⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5766 u124 124),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u56 Z2831 56),(R Z7564 u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z341 7),Z4780,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1076,Z5303,Z1076,Z1076⟩,⟨(R u56 Z2036 56),(R Z6802 u44 44),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3373,(R Z7730 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z557,(R Z4899 u124 124),Z557,Z557⟩,⟨Z1282,(R Z5424 u112 112),Z1282,Z1282⟩,⟨(R u46 Z2297 46),Z7015,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3620⟩,⟨⟨(R u71 Z745 71),Z5016,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1605 u127 127),(R (R Z5656 u100 100) u112 112),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7377,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3883⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z4603,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z970,(R Z5173 u112 112),Z970,Z970⟩,⟨Z1920,(R (R Z5800 u112 112) u124 124),Z1920,Z1920⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7616 u52 52),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4806 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5333 u112 112),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2095 57),Z6851,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3447,(R (R Z7792 u44 44) u52 52),Z3447,Z3447⟩⟩,⟨⟨Z602,Z4927,Z602,Z602⟩,⟨Z1378,(R Z5462 u124 124),Z1378,Z1378⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7078 u44 44),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3735⟩,⟨⟨Z795,Z5043,Z795,Z795⟩,⟨(R u65 Z1698 65),(R (R Z5680 u100 100) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2638 u52 52),(R Z7421 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z4060⟩⟩,⟨⟨⟨Z288,(R Z4703 u124 124),Z288,Z288⟩,⟨Z1006,(R Z5215 u112 112),Z1006,Z1006⟩,⟨Z1963,(R Z5838 u112 112),Z1963,Z1963⟩,⟨(R u57 Z3020 57),Z7654,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z461,(R Z4845 u100 100),Z461,Z461⟩,⟨(R u71 Z1169 71),Z5368,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2164,(R Z6876 u52 52),Z2164,Z2164⟩,⟨Z3521,(R Z7821 u52 52),Z3521,Z3521⟩⟩,⟨⟨Z646,Z4955,Z646,Z646⟩,⟨(R u28 Z1410 28),(R Z5490 u112 112),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2438,Z7146,Z2438,Z2438⟩,Z3787⟩,⟨⟨(R u65 Z854 65),(R Z5081 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,(R Z5710 u112 112),Z1744,Z1744⟩,⟨Z2660,(R Z7477 u52 52),Z2660,Z2660⟩,Z4165⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4364 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,(R Z5129 u100 100),Z908,Z908⟩,⟨Z1808,Z5743,Z1808,Z1808⟩,⟨Z2758,(R Z7537 u52 52),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z326 71),Z4760,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1054,(R Z5278 u112 112),Z1054,Z1054⟩,⟨(R u71 Z2016 71),Z6764,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3317,Z7712,Z3317,Z3317⟩⟩,⟨⟨(R u75 Z525 75),Z4878,(R u75 Z525 75),(R u75 Z525 75)⟩,⟨(R u57 Z1239 57),(R Z5397 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2232,(R Z6969 u52 52),Z2232,Z2232⟩,⟨Z3585,(R Z7846 u52 52),Z3585,Z3585⟩⟩,⟨⟨Z705,(R (R Z5000 u100 100) u124 124),Z705,Z705⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5552 u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),Z7326,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3858⟩⟩,⟨⟨⟨Z158,(R Z4527 u112 112),Z158,Z158⟩,⟨Z947,Z5151,Z947,Z947⟩,⟨Z1894,(R (R Z5772 u112 112) u124 124),Z1894,Z1894⟩,⟨(R u63 Z2842 63),Z7582,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4788,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1088,Z5316,Z1088,Z1088⟩,⟨(R u56 Z2047 56),Z6812,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3382,Z7771,Z3382,Z3382⟩⟩,⟨⟨(R u75 Z573 75),(R Z4909 u100 100),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5445 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2313,Z7026,Z2313,Z2313⟩,Z3644⟩,⟨⟨(R u71 Z751 71),(R Z5022 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R (R Z5661 u100 100) u124 124),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2590,(R Z7386 u52 52),Z2590,Z2590⟩,Z3976⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4631,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z975 28),Z5183,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1924,(R Z5809 u124 124),Z1924,Z1924⟩,⟨(R u57 Z2945 57),(R Z7621 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4811 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1137 7),(R Z5353 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),(R Z6861 u52 52),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3472,Z7803,Z3472,Z3472⟩⟩,⟨⟨Z620,(R Z4935 u124 124),Z620,Z620⟩,⟨Z1385,Z5468,Z1385,Z1385⟩,⟨(R u62 (R u46 Z2365 46) 62),Z7101,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3754⟩,⟨⟨(R Z806 u112 112),(R Z5052 u124 124),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u65 Z1704 65),(R (R Z5687 u100 100) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2645,Z7455,Z2645,Z2645⟩,Z4079⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4735,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1015,(R Z5228 u112 112),Z1015,Z1015⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5845 u112 112) u124 124),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7671 u52 52),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z469,(R Z4852 u112 112),Z469,Z469⟩,⟨(R u71 Z1175 71),Z5374,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6881 u52 52),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3530,Z7826,Z3530,Z3530⟩⟩,⟨⟨Z651,(R Z4959 u112 112),Z651,Z651⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z5501 u124 124),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z7156 u52 52),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3805⟩,⟨⟨Z875,(R Z5086 u124 124),Z875,Z875⟩,⟨(R (R Z1761 u66 66) u100 100),(R Z5715 u124 124),(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨Z2664,(R Z7483 u44 44),Z2664,Z2664⟩,(R Z4208 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4408,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z915 u66 66),(R Z5133 u100 100),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R (R Z1816 u67 67) u100 100),(R Z5754 u112 112),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7548 u44 44),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4764,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1062,Z5287,Z1062,Z1062⟩,⟨(R u71 Z2022 71),(R Z6777 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3335,Z7720,Z3335,Z3335⟩⟩,⟨⟨(R u75 Z535 75),(R Z4884 u112 112),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u121 Z1268 121),Z5403,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2272,Z6986,Z2272,Z2272⟩,⟨Z3593,(R Z7850 u44 44),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z719 7),Z5006,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 Z1568 63),(R Z5566 u112 112),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u121 Z2548 121),Z7337,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3862⟩⟩,⟨⟨⟨Z163,Z4557,Z163,Z163⟩,⟨Z956,(R Z5158 u112 112),Z956,Z956⟩,⟨Z1902,(R Z5781 u124 124),Z1902,Z1902⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7603 u52 52),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4793,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5320 u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6823,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3388,Z7782,Z3388,Z3388⟩⟩,⟨⟨(R u75 Z579 75),(R Z4914 u112 112),(R u75 Z579 75),(R u75 Z579 75)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5449 u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2339,(R (R Z7032 u44 44) u52 52),Z2339,Z2339⟩,Z3661⟩,⟨⟨Z780,Z5030,Z780,Z780⟩,⟨(R u1 Z1672 1),(R Z5666 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2610 u122 122),(R (R Z7393 u44 44) u52 52),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3996⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4655 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z982,Z5198,Z982,Z982⟩,⟨(R u46 Z1929 46),(R Z5819 u112 112),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z2956 121),(R Z7625 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4824 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1146 7),(R Z5357 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),(R Z6867 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3493,(R Z7808 u44 44),Z3493,Z3493⟩⟩,⟨⟨Z626,Z4942,Z626,Z626⟩,⟨(R u28 Z1396 28),(R Z5474 u112 112),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2401,Z7112,Z2401,Z2401⟩,Z3763⟩,⟨⟨(R u1 Z823 1),(R Z5071 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1720,(R Z5693 u100 100),Z1720,Z1720⟩,⟨Z2649,(R Z7464 u44 44),Z2649,Z2649⟩,(R Z4095 u112 112)⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4741,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1021 u92 92),(R Z5254 u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1984 7),(R Z5858 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3034 57),(R Z7676 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z476,Z4860,Z476,Z476⟩,⟨(R u56 Z1195 56),Z5378,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z6897 u44 44),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3546,(R Z7830 u52 52),Z3546,Z3546⟩⟩,⟨⟨Z657,(R Z4967 u100 100),Z657,Z657⟩,⟨Z1464,(R Z5524 u100 100),Z1464,Z1464⟩,⟨(R u46 Z2458 46),Z7162,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3823⟩,⟨⟨Z885,Z5093,Z885,Z885⟩,⟨Z1765,(R Z5723 u124 124),Z1765,Z1765⟩,⟨(R (R Z2714 u120 120) u124 124),(R Z7488 u52 52),(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,(R Z4268 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4488 u100 100) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,(R Z5141 u112 112),Z926,Z926⟩,⟨Z1825,(R Z5761 u112 112),Z1825,Z1825⟩,⟨Z2825,(R Z7559 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z337 7),Z4773,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1072,(R Z5293 u112 112),Z1072,Z1072⟩,⟨Z2031,Z6788,Z2031,Z2031⟩,⟨Z3353,(R Z7725 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u75 (R Z543 u67 67) 75),Z4890,(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R u121 Z1276 121),(R Z5410 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z7005 u44 44),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3608⟩,⟨⟨(R u75 (R u71 Z736 71) 75),Z5012,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u96 Z1581 96),(R Z5579 u124 124),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2560,Z7365,Z2560,Z2560⟩,Z3875⟩⟩,⟨⟨⟨Z184,Z4568,Z184,Z184⟩,⟨(R Z966 u67 67),Z5166,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1909,Z5791,Z1909,Z1909⟩,⟨(R Z2877 u127 127),(R Z7610 u52 52),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z369 71),Z4799,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1114,(R Z5325 u124 124),Z1114,Z1114⟩,⟨Z2083,(R Z6837 u52 52),Z2083,Z2083⟩,⟨Z3441,Z7786,Z3441,Z3441⟩⟩,⟨⟨Z587,(R Z4919 u124 124),Z587,Z587⟩,⟨(R u28 Z1343 28),Z5455,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7062,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3708⟩,⟨⟨(R Z784 u32 32),(R Z5037 u112 112),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u65 Z1689 65),(R Z5672 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,Z7405,Z2632,Z2632⟩,(R Z4024 u112 112)⟩⟩,⟨⟨⟨Z269,Z4676,Z269,Z269⟩,⟨Z999,Z5204,Z999,Z999⟩,⟨(R u46 Z1942 46),(R Z5826 u124 124),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u121 Z2963 121),(R Z7632 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z453,(R Z4841 u100 100),Z453,Z453⟩,⟨(R u71 Z1161 71),Z5363,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2131,(R Z6872 u52 52),Z2131,Z2131⟩,⟨Z3503,(R Z7817 u52 52),Z3503,Z3503⟩⟩,⟨⟨Z632,Z4947,Z632,Z632⟩,⟨(R u28 Z1403 28),Z5484,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u63 Z2409 63),(R Z7126 u52 52),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3780⟩,⟨⟨(R u65 Z847 65),Z5077,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1727,(R (R Z5700 u100 100) u124 124),Z1727,Z1727⟩,⟨Z2656,(R Z7472 u52 52),Z2656,Z2656⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4746,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1032,(R Z5266 u124 124),Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z6716,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3069 u124 124) u127 127),(R (R Z7683 u44 44) u52 52),(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨Z485,Z4864,Z485,Z485⟩,⟨(R u96 Z1210 96),Z5384,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2217,(R Z6928 u44 44),Z2217,Z2217⟩,⟨Z3564,(R Z7835 u52 52),Z3564,Z3564⟩⟩,⟨⟨Z680,(R Z4972 u112 112),Z680,Z680⟩,⟨(R (R Z1472 u30 30) u61 61),Z5533,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2507,(R (R Z7168 u44 44) u52 52),Z2507,Z2507⟩,Z3829⟩,⟨⟨Z892,Z5097,Z892,Z892⟩,⟨Z1777,Z5728,Z1777,Z1777⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),(R Z7499 u52 52),(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩,Z4292⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38527 ok38527)
