import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s26522 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117659019706454) (lf 90117) (lf 90117)) (node (lf 127004935774371) (lf 116560715481146) (lf 127004935774371) (lf 127004935774371)) (node (lf 5839167571) (lf 8560289137286418513952) (lf 5839167571) (lf 5839167571)) (lf 3113082)) (node (node (lf 1663115) (lf 1144039659879252068) (lf 1663115) (lf 1663115)) (node (lf 1433767) (lf 126458870415456) (lf 1433767) (lf 1433767)) (lf 12765696389844702937114) (lf 3350935)) (node (node (lf 1812127763) (lf 16107503728) (lf 1812127763) (lf 1812127763)) (node (lf 8523341883) (lf 5903588682303826657288) (lf 8523341883) (lf 8523341883)) (lf 15772475619) (lf 3408249)) (node (node (lf 1279039888305635348) (lf 13691682892) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 99740291233317385788735498) (lf 7969849200743446724620) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 17114734767) (lf 128655075401834))) (node (node (node (lf 1204359) (lf 116560313385044) (lf 1204359) (lf 1204359)) (node (lf 127555161366694) (lf 8486457139288823463994) (lf 127555161366694) (lf 127555161366694)) (node (lf 1531272257522515988) (lf 8560172049193664806954) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3178761)) (node (node (lf 385041) (lf 12215091228) (lf 385041) (lf 385041)) (node (lf 1080961229026295952) (lf 8412679184486756958292) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 105785658228184424664121374) (lf 3490125)) (node (node (lf 99516071190661) (lf 1144031964371599446) (lf 99516071190661) (lf 99516071190661)) (node (lf 1597507) (lf 7969849198544423469064) (lf 1597507) (lf 1597507)) (lf 1892455) (lf 3408255)) (node (node (lf 6375596059) (lf 1053958873117704276) (lf 6375596059) (lf 6375596059)) (node (lf 42336231399437) (lf 972865486348091414) (lf 42336231399437) (lf 42336231399437)) (lf 202317723664464) (lf 14630838362))) (node (node (node (lf 9463472261) (lf 1144016570135068730) (lf 9463472261) (lf 9463472261)) (node (lf 129205167055019) (lf 9371981919621785370682) (lf 129205167055019) (lf 129205167055019)) (node (lf 103367511432038939215151174) (lf 8560226106682844512324) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227927)) (node (node (lf 1302663) (lf 11544100908) (lf 1302663) (lf 1302663)) (node (lf 105015642841255) (lf 8486511200076538052698) (lf 105015642841255) (lf 105015642841255)) (lf 140202699579551) (lf 3211615)) (node (node (lf 119307817394325) (lf 119858310889516) (lf 119307817394325) (lf 119307817394325)) (node (lf 55531042086981) (lf 8191020978444014092300) (lf 55531042086981) (lf 55531042086981)) (lf 9076843046387410583718) (lf 981870490002604060)) (node (node (lf 123705863954585) (lf 1035953270701211748) (lf 123705863954585) (lf 123705863954585)) (node (lf 6376005711) (lf 7010483408616565243930) (lf 6376005711) (lf 6376005711)) (lf 811059) (lf 1144026464867303500))) (node (node (node (lf 1188959098322862084) (lf 1080980469002928212) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 96768634470540) (lf 131955623329876) (lf 96768634470540) (lf 96768634470540)) (lf 6510288983) (lf 3211559)) (node (node (lf 5436088337) (lf 128654941421674) (lf 5436088337) (lf 5436088337)) (node (lf 12819325099) (lf 972862190162477082) (lf 12819325099) (lf 12819325099)) (lf 123710025179297) (lf 3457383)) (node (node (lf 120407060603027) (lf 1491124) (lf 120407060603027) (lf 120407060603027)) (node (lf 12027664488512300269574) (lf 792710503452672012) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1630370142498865226) (lf 1144008872681259052)) (node (node (lf 15235080355) (lf 15436529766) (lf 15235080355) (lf 15235080355)) (node (lf 12396644407632502292496) (lf 7969903251635556663322) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 17114783975) (lf 1053965467436007520)))) (node (node (node (node (lf 155659) (lf 126455112728678) (lf 155659) (lf 155659)) (node (lf 100617059360931) (lf 125356808634426) (lf 100617059360931) (lf 100617059360931)) (node (lf 14698586323) (lf 972870983906312228) (lf 14698586323) (lf 14698586323)) (lf 14093884496544902398014)) (node (node (lf 81000834017446539126980612) (lf 11275567132) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703085) (lf 126459138850916) (lf 7583703085) (lf 7583703085)) (lf 122610245001371) (lf 3195205)) (node (node (lf 12013756563) (lf 1008918477992099916) (lf 12013756563) (lf 12013756563)) (node (lf 140200551866527) (lf 8559955857719852957704) (lf 140200551866527) (lf 140200551866527)) (lf 15772442787) (lf 3506553)) (node (node (lf 88521223397517) (lf 15033860192) (lf 88521223397517) (lf 88521223397517)) (node (lf 120410282221763) (lf 1044916484389912596) (lf 120410282221763) (lf 120410282221763)) (lf 17114685647) (lf 918836587893719098))) (node (node (node (lf 1597579) (lf 126455918035046) (lf 1597579) (lf 1597579)) (node (lf 127555161366664) (lf 8265105217603160948794) (lf 127555161366664) (lf 127555161366664)) (node (lf 119311307530389) (lf 7969849220534656024624) (lf 119311307530389) (lf 119311307530389)) (lf 3293449)) (node (node (lf 385055) (lf 116558702215196) (lf 385055) (lf 385055)) (node (lf 3959840787) (lf 9371927890719907987540) (lf 3959840787) (lf 3959840787)) (lf 140202833862875) (lf 3342673)) (node (node (lf 117110136283269) (lf 1053965469382164576) (lf 117110136283269) (lf 117110136283269)) (node (lf 13356277955) (lf 5682263784414951669772) (lf 13356277955) (lf 13356277955)) (lf 108203214755541699262988326) (lf 12080840839)) (node (node (lf 10805829787) (lf 1026938374865059926) (lf 10805829787) (lf 10805829787)) (node (lf 1495239061920055308) (lf 792726996127137814) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 16175145169) (lf 15436144742))) (node (node (node (lf 13221601413) (lf 14630977626) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695816810634) (lf 119860458373196) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 135804653084887) (lf 3195163)) (node (node (lf 1695903) (lf 1008900885806055468) (lf 1695903) (lf 1695903)) (node (lf 135252682399922) (lf 8855473103149164445786) (lf 135252682399922) (lf 135252682399922)) (lf 9371954918371161129118) (lf 3375457)) (node (node (lf 972865490711117960) (lf 128654404042796) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 125907840311491) (lf 792710503452557324) (lf 125907840311491) (lf 125907840311491)) (lf 7584161895) (lf 94569275416620)) (node (node (lf 123705863905425) (lf 12483739706) (lf 123705863905425) (lf 123705863905425)) (node (lf 14027448523) (lf 765696601867190298) (lf 14027448523) (lf 14027448523)) (lf 2023635) (lf 1035944471856726100))) (node (node (node (lf 92919001391241) (lf 1026938372986011734) (lf 92919001391241) (lf 92919001391241)) (node (lf 4228259887) (lf 125358687682646) (lf 4228259887) (lf 4228259887)) (lf 123709622509721) (lf 3326247)) (node (node (lf 11879456909) (lf 12483625018) (lf 11879456909) (lf 11879456909)) (node (lf 105015911276699) (lf 972881981371777086) (lf 105015911276699) (lf 105015911276699)) (lf 123709958062240) (lf 3441003)) (node (node (lf 120409073901723) (lf 123157517598816) (lf 120409073901723) (lf 120409073901723)) (node (lf 98531217821735768159698950) (lf 999876089398722572) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15772442795) (lf 1474699)) (node (node (lf 1315075282931302404) (lf 1026932877441138764) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 132505178595533) (lf 8191327230915257237530) (lf 132505178595533) (lf 132505178595533)) (lf 16577781943) (lf 1144040758518464614)))) (node (node (node (node (lf 548883) (lf 11543969836) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 139650460008506) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430134467) (lf 1044931877552914468) (lf 14430134467) (lf 14430134467)) (lf 140204243140798)) (node (node (lf 112711552835717) (lf 1008898685977493532) (lf 112711552835717) (lf 112711552835717)) (node (lf 132503030849705) (lf 128658296356966) (lf 132503030849705) (lf 132503030849705)) (lf 120410617757850) (lf 3260743)) (node (node (lf 46731190509587) (lf 1026937274548125780) (lf 46731190509587) (lf 46731190509587)) (node (lf 1144019321196298414) (lf 7010456377123196321800) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 1603338648727339076) (lf 3391869)) (node (node (lf 10805813389) (lf 16107602032) (lf 10805813389) (lf 10805813389)) (node (lf 8043708269824413548682) (lf 8560145015501272629268) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1144046262452797646) (lf 1035930178205564986))) (node (node (node (lf 7158066364012550996100) (lf 112162401091660) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 8634058113476532584506) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118761551708308) (lf 8560289146082511536176) (lf 118761551708308) (lf 118761551708308)) (lf 3293453)) (node (node (lf 1187979) (lf 131951865233436) (lf 1187979) (lf 1187979)) (node (lf 12550856883) (lf 8486484176279750525014) (lf 12550856883) (lf 12550856883)) (lf 123710025162911) (lf 3539285)) (node (node (lf 7822230220957683957892) (lf 12215222316) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 13624729795) (lf 6272559594774731063308) (lf 13624729795) (lf 13624729795)) (lf 128108608413863) (lf 131951596986480)) (node (node (lf 14966579355) (lf 1008926175378800730) (lf 14966579355) (lf 14966579355)) (node (lf 114362968260804) (lf 999903577189629974) (lf 114362968260804) (lf 114362968260804)) (lf 132506722107568) (lf 17046790270))) (node (node (node (lf 188423) (lf 15704719466) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 128656551526476) (lf 26941055131685) (lf 26941055131685)) (lf 999917878962176198) (lf 3522845)) (node (node (lf 1140957193) (lf 12215287976) (lf 1140957193) (lf 1140957193)) (node (lf 1531963) (lf 9371981942711529554020) (lf 1531963) (lf 1531963)) (lf 53332690018385) (lf 3514795)) (node (node (lf 972865490711117960) (lf 8265096202707324796972) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 125907840311429) (lf 6272586616372495335436) (lf 125907840311429) (lf 125907840311429)) (lf 128108608659625) (lf 837764098019508268)) (node (node (lf 1008894837821472912) (lf 1026922981836488762) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13893198023) (lf 7969741122048971030554) (lf 13893198023) (lf 13893198023)) (lf 1728691) (lf 1080981567642140758))) (node (node (node (lf 756688309946753158) (lf 1144031963297857622) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11879702699) (lf 139652339056726) (lf 11879702699) (lf 11879702699)) (lf 1008925627905638552) (lf 3309867)) (node (node (lf 14026940553) (lf 1144016571208810554) (lf 14026940553) (lf 14026940553)) (node (lf 1532085) (lf 1044943973456347206) (lf 1532085) (lf 1532085)) (lf 1859683) (lf 3408241)) (node (node (lf 8043618172539944263818) (lf 139650192015486) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1035945575395639430) (lf 7010528436916257636364) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16175161575) (lf 125356406268004)) (node (node (lf 1315106069726666756) (lf 1035947773277290586) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 132505178579089) (lf 6494019613846566944800) (lf 132505178579089) (lf 132505178579089)) (lf 974953) (lf 98966516727836)))) (node (node (node (node (lf 1138821) (lf 12215287960) (lf 1138821) (lf 1138821)) (node (lf 128104984289447) (lf 9371864826031473524794) (lf 128104984289447) (lf 128104984289447)) (node (lf 8043744303020015894674) (lf 1044953867785797668) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3318163)) (node (node (lf 7527046280383705464964) (lf 837768497206870044) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132503030800529) (lf 139653681234026) (lf 132503030800529) (lf 132503030800529)) (lf 69825498701915) (lf 3195211)) (node (node (lf 117108525670547) (lf 1008923975550238806) (lf 117108525670547) (lf 117108525670547)) (node (lf 516129) (lf 891787497707962376) (lf 516129) (lf 516129)) (lf 15571132642) (lf 3506557)) (node (node (lf 2214846487) (lf 981901279079645268) (lf 2214846487) (lf 2214846487)) (node (lf 8634058124478159274122) (lf 720660604922314774) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1144046262184165550) (lf 13690830855))) (node (node (node (lf 4630585349) (lf 954865385785163834) (lf 4630585349) (lf 4630585349)) (node (lf 102815948431523) (lf 8855464078357723643962) (lf 102815948431523) (lf 102815948431523)) (node (lf 52232775721031) (lf 8560262132181328658494) (lf 52232775721031) (lf 52232775721031)) (lf 3293455)) (node (node (lf 1695889) (lf 8486529180390187106332) (lf 1695889) (lf 1695889)) (node (lf 12550824083) (lf 8486529212276024311894) (lf 12550824083) (lf 12550824083)) (lf 140202699612375) (lf 3440987)) (node (node (lf 1252047976952643590) (lf 8412553061706957799468) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 15235375299) (lf 7305577262904345001996) (lf 15235375299) (lf 15235375299)) (lf 16577781959) (lf 837755301926486044)) (node (node (lf 6509830173) (lf 1144034164200161370) (lf 6509830173) (lf 6509830173)) (node (lf 114362968211596) (lf 1044953867785797654) (lf 114362968211596) (lf 114362968211596)) (lf 974899) (lf 1008918476045942860))) (node (node (node (lf 1368199) (lf 1144026465739718732) (lf 1368199) (lf 1368199)) (node (lf 1351106279510458380) (lf 123159530176596) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 1108007568553951430) (lf 3195173)) (node (node (lf 2214731785) (lf 117659825143894) (lf 2214731785) (lf 2214731785)) (node (lf 11585104751532957909034) (lf 1044912087619141644) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 1585320401457315872) (lf 3457381)) (node (node (lf 85232590831888008332066826) (lf 8265123224305089069100) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1026932878448541828) (lf 6272613637970259607564) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 128108541542568) (lf 1008900883859898412)) (node (node (lf 2885984291) (lf 14362787926) (lf 2885984291) (lf 2885984291)) (node (lf 1695943) (lf 7969849208440028119066) (lf 1695943) (lf 1695943)) (lf 974951) (lf 1080983766396960858))) (node (node (node (lf 614411) (lf 1026943870544150624) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 128657491050586) (lf 11745452199) (lf 11745452199)) (lf 1794139) (lf 3359035)) (node (node (lf 7674638256168252833928) (lf 14631108698) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1482909) (lf 999917872787210328) (lf 1482909) (lf 1482909)) (lf 15504023779) (lf 3506545)) (node (node (lf 18143888236565) (lf 1008908583192756282) (lf 18143888236565) (lf 18143888236565)) (node (lf 50033081294923) (lf 7674638245168773726220) (lf 50033081294923) (lf 50033081294923)) (lf 17114734823) (lf 1491083)) (node (node (lf 1324114368157466630) (lf 1080990366620844134) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1080978823360118928) (lf 7969885240535582031904) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1040507) (lf 102265856917562))))) (node (node (node (node (node (lf 155653) (lf 119858042962010) (lf 155653) (lf 155653)) (node (lf 100617059377319) (lf 117660227125306) (lf 100617059377319) (lf 100617059377319)) (node (lf 6107603027) (lf 792726996127137828) (lf 6107603027) (lf 6107603027)) (lf 2089087)) (node (node (lf 1155085) (lf 1144040759390879846) (lf 1155085) (lf 1155085)) (node (lf 1564847) (lf 128657893703776) (lf 1564847) (lf 1564847)) (lf 12765696388194831515674) (lf 3408193)) (node (node (lf 10403094675) (lf 17047027838) (lf 10403094675) (lf 10403094675)) (node (lf 105015911309487) (lf 630578717038575624) (lf 105015911309487) (lf 105015911309487)) (lf 15504007363) (lf 3424633)) (node (node (lf 1279038238836817932) (lf 14228553812) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 113813212455107) (lf 8191327223218675843084) (lf 113813212455107) (lf 113813212455107)) (lf 17114685671) (lf 131953610252400))) (node (node (node (lf 1335431) (lf 119858848268378) (lf 1335431) (lf 1335431)) (node (lf 1044931881915957384) (lf 8634031091878768312378) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1531270608053633044) (lf 7969903260431649685546) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211529)) (node (node (lf 647185) (lf 102265050841116) (lf 647185) (lf 647185)) (node (lf 1080961228892078224) (lf 8486466160781729382484) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 105785658228184424395685918) (lf 3178833)) (node (node (lf 117108257235077) (lf 1008926174573494362) (lf 117108257235077) (lf 117108257235077)) (node (lf 4765294659) (lf 8191327221019652587528) (lf 4765294659) (lf 4765294659)) (lf 57731273252903) (lf 3441023)) (node (node (lf 4228112407) (lf 1144030865665278036) (lf 4228112407) (lf 4228112407)) (node (lf 44535388872717) (lf 93461307228182) (lf 44535388872717) (lf 44535388872717)) (lf 202317723664432) (lf 14630871130))) (node (node (node (lf 10000343173) (lf 13691453516) (lf 10000343173) (lf 10000343173)) (node (lf 129205167022243) (lf 9371999934020294885434) (lf 129205167022243) (lf 129205167022243)) (node (lf 122610110882003) (lf 8560289157077627813956) (lf 122610110882003) (lf 122610110882003)) (lf 3277079)) (node (node (lf 1433735) (lf 954857690277511212) (lf 1433735) (lf 1433735)) (node (lf 135802505322663) (lf 8855446081551400173658) (lf 135802505322663) (lf 135802505322663)) (lf 9371954918371161194702) (lf 3277151)) (node (node (lf 119307280490633) (lf 123156845821996) (lf 119307280490633) (lf 119307280490633)) (node (lf 55531042021381) (lf 8559955859918876213260) (lf 55531042021381) (lf 55531042021381)) (lf 1908841) (lf 1053928084040663068)) (node (node (lf 88521223381137) (lf 1144039661758300260) (lf 88521223381137) (lf 88521223381137)) (node (lf 5302214727) (lf 7453205266386399789082) (lf 5302214727) (lf 5302214727)) (lf 679987) (lf 963886877818667092))) (node (node (node (lf 145136138895364) (lf 1144030863786229844) (lf 145136138895364) (lf 145136138895364)) (node (lf 1433647) (lf 139652204838996) (lf 1433647) (lf 1433647)) (lf 6510288981) (lf 3227943)) (node (node (lf 5436219409) (lf 139650057699454) (lf 5436219409) (lf 5436219409)) (node (lf 12819325083) (lf 972865488697360416) (lf 12819325083) (lf 12819325083)) (lf 123710025113761) (lf 3309929)) (node (node (lf 120409073885339) (lf 112162401321036) (lf 120409073885339) (lf 120409073885339)) (node (lf 12027736546106338197510) (lf 855760899175383052) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1630370142498865194) (lf 12215287943)) (node (node (lf 12013887651) (lf 15704965226) (lf 12013887651) (lf 12013887651)) (node (lf 12396716465226540220432) (lf 8560199061995336056858) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 17114783959) (lf 1144037459983581280)))) (node (node (node (node (lf 286731) (lf 128654135984234) (lf 286731) (lf 286731)) (node (lf 127005875298467) (lf 126456320278586) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295916739) (lf 999892582073188388) (lf 14295916739) (lf 14295916739)) (lf 17114783967)) (node (node (lf 112710479126669) (lf 918826693429919772) (lf 112710479126669) (lf 112710479126669)) (node (lf 11216124826914795126800) (lf 128658162139236) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 122060489244874) (lf 3162439)) (node (node (lf 14161240211) (lf 963886879764824148) (lf 14161240211) (lf 14161240211)) (node (lf 140200551833775) (lf 74769206788104) (lf 140200551833775) (lf 140200551833775)) (lf 8634112179769926238370) (lf 3187075)) (node (node (lf 10805813403) (lf 15302295652) (lf 10805813403) (lf 10805813403)) (node (lf 129206375243971) (lf 7969687075554907602964) (lf 129206375243971) (lf 129206375243971)) (lf 17114685615) (lf 981886982677020730))) (node (node (node (lf 1335443) (lf 128654941290602) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 8855401027962940342330) (lf 1400875) (lf 1400875)) (node (lf 117112149942421) (lf 7969903263730184568880) (lf 117112149942421) (lf 117112149942421)) (lf 3326217)) (node (node (lf 647199) (lf 123155772080156) (lf 647199) (lf 647199)) (node (lf 12282405043) (lf 8486511196778003169364) (lf 12282405043) (lf 12282405043)) (lf 123710025195679) (lf 3391829)) (node (node (lf 6641530511650192507012) (lf 1144039660952993892) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 13624713411) (lf 5903624713299868942348) (lf 13624713411) (lf 13624713411)) (lf 128108608643239) (lf 12080840843)) (node (node (lf 12819112095) (lf 1035945574119817302) (lf 12819112095) (lf 12819112095)) (node (lf 114912724082885) (lf 972870983906312214) (lf 114912724082885) (lf 114912724082885)) (lf 16175145137) (lf 15436177510))) (node (node (node (lf 13221666949) (lf 15033630816) (lf 13221666949) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 123158993305676) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 135804250415303) (lf 3244315)) (node (node (lf 1695919) (lf 1026915284315570220) (lf 1695919) (lf 1695919)) (node (lf 135252212596902) (lf 9371981937213971415130) (lf 135252212596902) (lf 135252212596902)) (lf 9371954918370892693662) (lf 3408225)) (node (node (lf 118757994471572) (lf 131952938975276) (lf 118757994471572) (lf 118757994471572)) (node (lf 125908377182403) (lf 972854491231731724) (lf 125908377182403) (lf 125908377182403)) (lf 7584161893) (lf 12080971915)) (node (node (lf 725166411895472272) (lf 954865387798429754) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14027448519) (lf 792718200034066458) (lf 14027448519) (lf 14027448519)) (lf 2023603) (lf 1008923973604081750))) (node (node (node (lf 6198790635083801870468) (lf 1035945572240769110) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3154468903) (lf 126458199326806) (lf 3154468903) (lf 3154468903)) (lf 123709622493337) (lf 3162411)) (node (node (lf 14026940557) (lf 954865386858905658) (lf 14026940557) (lf 14026940557)) (node (lf 105015911211163) (lf 936856482887630916) (lf 105015911211163) (lf 105015911211163)) (lf 123709957996704) (lf 3457387)) (node (node (lf 120409073868947) (lf 125356540854372) (lf 120409073868947) (lf 120409073868947)) (node (lf 127008023044291) (lf 1044912086343516172) (lf 127008023044291) (lf 127008023044291)) (lf 15772246187) (lf 117659824906326)) (node (node (lf 1315106069726666786) (lf 1080976072969683020) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 132506252353743) (lf 8560262112390119358490) (lf 132506252353743) (lf 132506252353743)) (lf 16577650871) (lf 1080992562758418538)))) (node (node (node (node (lf 548899) (lf 954857689203769388) (lf 548899) (lf 548899)) (node (lf 8486322024707362447494) (lf 7822338323837052616762) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14430134419) (lf 972881979022753828) (lf 14430134419) (lf 14430134419)) (lf 3187075)) (node (node (lf 112711552966797) (lf 1026913084487008284) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390276241) (lf 131956831289446) (lf 97318390276241) (lf 97318390276241)) (lf 999919527894007962) (lf 3293511)) (node (node (lf 86321931657363) (lf 1053958872312397908) (lf 86321931657363) (lf 86321931657363)) (node (lf 1144019321196298398) (lf 7969687068957837836296) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 1603338648727339044) (lf 3416479)) (node (node (lf 720662262378037388) (lf 17047126142) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8634004080183119200394) (lf 7674755343157132083220) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1144046262452797614) (lf 1053944576715079738))) (node (node (node (lf 1089541) (lf 123157517369440) (lf 1089541) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 9371927876426256826426) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 117112082825364) (lf 8560172060188781084734) (lf 117112082825364) (lf 117112082825364)) (lf 3162383)) (node (node (lf 1187975) (lf 8412670146501176623132) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 8855419057754612645974) (lf 12282388643) (lf 12282388643)) (lf 140202833862863) (lf 3490135)) (node (node (lf 7822230220957885309060) (lf 102266124582956) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 14161600707) (lf 6493920523659648335884) (lf 14161600707) (lf 14161600707)) (lf 15504007367) (lf 774704907143184412)) (node (node (lf 14966841503) (lf 1026940573888315482) (lf 14966841503) (lf 14966841503)) (node (lf 936861435992506508) (lf 1044942872669356054) (lf 936861435992506508) (lf 936861435992506508)) (lf 1007735) (lf 954875280517398604))) (node (node (node (lf 319495) (lf 16107372656) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 131955086458956) (lf 26941055131661) (lf 26941055131661)) (lf 1108007568621101266) (lf 3178785)) (node (node (lf 2214731789) (lf 102266662355002) (lf 2214731789) (lf 2214731789)) (node (lf 34638576115739) (lf 666609718919331852) (lf 34638576115739) (lf 34638576115739)) (lf 53332689952801) (lf 3375461)) (node (node (lf 1269787) (lf 9371900847131911159852) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 7453178237092054122508) (lf 125908377182341) (lf 125908377182341)) (lf 132506789404841) (lf 11543863340)) (node (node (lf 1008894837687255184) (lf 1035930181091246138) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14966972619) (lf 7453250302382673575962) (lf 14966972619) (lf 14966972619)) (lf 135255098540210) (lf 1008926172627337306))) (node (node (node (lf 106507) (lf 1008926173499752538) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 123159932829786) (lf 11879702695) (lf 11879702695)) (lf 119311374647448) (lf 3457325)) (node (node (lf 11879587985) (lf 13691584588) (lf 11879587985) (lf 11879587985)) (node (lf 1532077) (lf 972888578441543754) (lf 1532077) (lf 1532077)) (lf 6913040483) (lf 3441009)) (node (node (lf 8043618171440365453450) (lf 12483723322) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1035945575865442438) (lf 7453250294686092181516) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 17114734827) (lf 139650057461886)) (node (node (lf 1368103) (lf 1080983769551077466) (lf 1368103) (lf 1368103)) (node (lf 132506252353681) (lf 7453250305681208459296) (lf 132506252353681) (lf 132506252353681)) (lf 974937) (lf 100066028355612)))) (node (node (node (node (lf 1204357) (lf 102266662223930) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 8043735281518988918842) (lf 128104447402121) (lf 128104447402121)) (node (lf 1744981) (lf 8191327237512327004198) (lf 1744981) (lf 1744981)) (lf 3326211)) (node (node (lf 7527046286980976582794) (lf 12080873500) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 797232803100295312) (lf 139654083887216) (lf 797232803100295312) (lf 797232803100295312)) (lf 69825498701911) (lf 3342667)) (node (node (lf 117110136283283) (lf 1026938374059753558) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259873) (lf 972852292208590856) (lf 4228259873) (lf 4228259873)) (lf 127558718603460) (lf 3539325)) (node (node (lf 6375612447) (lf 1008922876843917396) (lf 6375612447) (lf 6375612447)) (node (lf 1679437) (lf 855768595756695574) (lf 1679437) (lf 1679437)) (lf 1144042963649282222) (lf 13690830859))) (node (node (node (lf 2483134469) (lf 963872585039921210) (lf 2483134469) (lf 2483134469)) (node (lf 129204227498147) (lf 9371972912422530613306) (lf 129204227498147) (lf 129204227498147)) (node (lf 52232775720983) (lf 8560289153779092930622) (lf 52232775720983) (lf 52232775720983)) (lf 3326223)) (node (node (lf 1302667) (lf 8855464061865049227292) (lf 1302667) (lf 1302667)) (node (lf 6863008549520194945170) (lf 8855473100950141190230) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 122610245099679) (lf 3473755)) (node (node (lf 1252047977422446598) (lf 112161729380396) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 8338874188302428700867) (lf 7453151215494289850380) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16577781927) (lf 10470121500)) (node (node (lf 10625756950164884652048) (lf 1026943872423198816) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1695823) (lf 720660605190799386) (lf 1695823) (lf 1695823)) (lf 1007715) (lf 1035940073810214988))) (node (node (node (lf 1630343) (lf 1026937273474383956) (lf 1630343) (lf 1630343)) (node (lf 11879686315) (lf 125358553464916) (lf 11879686315) (lf 11879686315)) (lf 1777753) (lf 3227941)) (node (node (lf 3288473609) (lf 119858848399450) (lf 3288473609) (lf 3288473609)) (node (lf 11585104751532957909018) (lf 972858891627593748) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1585320401457250336) (lf 3506533)) (node (node (lf 85232590957989897410068490) (lf 8486484153190006341676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026937276495052932) (lf 6493974566855176880140) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 131957033582760) (lf 1035922481624170540)) (node (node (lf 2886000675) (lf 14631223386) (lf 2886000675) (lf 2886000675)) (node (lf 1827023) (lf 8191210137324945391642) (lf 1827023) (lf 1827023)) (lf 974935) (lf 1144034161448697946))) (node (node (node (lf 1155211) (lf 1080987066072694880) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 131956025983066) (lf 12819226795) (lf 12819226795)) (lf 52232909840411) (lf 3391803)) (node (node (lf 1204243) (lf 15302197348) (lf 1204243) (lf 1204243)) (node (lf 1417373) (lf 1044953869060997208) (lf 1417373) (lf 1417373)) (lf 15772459235) (lf 3359091)) (node (node (lf 18143888236557) (lf 1035930180957028410) (lf 18143888236557) (lf 18143888236557)) (node (lf 58829979623499) (lf 7969786150348663422988) (lf 58829979623499) (lf 58829979623499)) (lf 16175128783) (lf 112162400985164)) (node (node (lf 1324114368627269638) (lf 1144040761404145766) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1080987069898670224) (lf 7969903254934091546656) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1007723) (lf 1376408))))) (node (node (node (node (node (lf 286725) (lf 123156577845344) (lf 286725) (lf 286725)) (node (lf 127005338443943) (lf 119859250413626) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107619411) (lf 855777391849848868) (lf 6107619411) (lf 6107619411)) (lf 1720444884832141406)) (node (node (lf 42334217805837) (lf 774711505353801756) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 131956428636256) (lf 1450033) (lf 1450033)) (lf 122610245066955) (lf 3522881)) (node (node (lf 12013707411) (lf 954875282463555660) (lf 12013707411) (lf 12013707411)) (node (lf 105015911309471) (lf 6272523563778688778248) (lf 105015911309471) (lf 105015911309471)) (lf 15504007331) (lf 3449251)) (node (node (lf 1279039888305586188) (lf 14362771542) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 120410416455883) (lf 8560262104693537964044) (lf 120410416455883) (lf 120410416455883)) (lf 15772475599) (lf 131953610285168))) (node (node (node (lf 1204363) (lf 123157383151712) (lf 1204363) (lf 1204363)) (node (lf 127554691580040) (lf 8855392020763685584954) (lf 127554691580040) (lf 127554691580040)) (node (lf 1531272257522401300) (lf 8191327239711350259754) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3227913)) (node (node (lf 385035) (lf 7822257242551085383708) (lf 385035) (lf 385035)) (node (lf 1466419) (lf 9371909876321398472788) (lf 1466419) (lf 1466419)) (lf 123710025195735) (lf 3211601)) (node (node (lf 117110136316053) (lf 1144034163394855002) (lf 117110136316053) (lf 117110136316053)) (node (lf 5033730115) (lf 8560262102494514708488) (lf 5033730115) (lf 5033730115)) (lf 13208400238713586335814) (lf 3506559)) (node (node (lf 6375596055) (lf 981902378591273046) (lf 6375596055) (lf 6375596055)) (node (lf 1495239061920104516) (lf 96760244764694) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 202317723467824) (lf 15033524320))) (node (node (node (lf 13221568645) (lf 14228324436) (lf 13221568645) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 116561923440716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311441748167) (lf 8560262138778398425162) (lf 119311441748167) (lf 119311441748167)) (lf 3293463)) (node (node (lf 1695879) (lf 963864889532268588) (lf 1695879) (lf 1695879)) (node (lf 104465887019174) (lf 8486529214475047567450) (lf 104465887019174) (lf 104465887019174)) (lf 8265145767599913156766) (lf 3318163)) (node (node (lf 119307817394313) (lf 125355869110316) (lf 119307817394313) (lf 119307817394313)) (node (lf 11953940561512599404548) (lf 76968230043660) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 62129454243941) (lf 1080949681804935196)) (node (node (lf 123705863938201) (lf 1144040761269928038) (lf 123705863938201) (lf 123705863938201)) (node (lf 6375989323) (lf 7969714100451206758426) (lf 6375989323) (lf 6375989323)) (lf 13651140118577370775602) (lf 981901276328181844))) (node (node (node (lf 145136608681990) (lf 981902376712224854) (lf 145136608681990) (lf 145136608681990)) (node (lf 3288719403) (lf 119861129461846) (lf 3288719403) (lf 3288719403)) (lf 123709622509781) (lf 3260711)) (node (node (lf 9731940489) (lf 1491112) (lf 9731940489) (lf 9731940489)) (node (lf 12550824107) (lf 118755510911012) (lf 12550824107) (lf 12550824107)) (lf 123709622460577) (lf 3359083)) (node (node (lf 102815008776339) (lf 116560447832148) (lf 102815008776339) (lf 102815008776339)) (node (lf 12027736550504384708614) (lf 936825693676011532) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13355992207350703931434) (lf 102266662117434)) (node (node (lf 15235113123) (lf 16107618416) (lf 15235113123) (lf 15235113123)) (node (lf 12396716473473078771728) (lf 7969930273233320935450) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 17114783927) (lf 1144039659006836836)))) (node (node (node (node (lf 548875) (lf 139649252262014) (lf 548875) (lf 548875)) (node (lf 127005875364007) (lf 128655343566906) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295916691) (lf 1044928579017981988) (lf 14295916691) (lf 14295916691)) (lf 17114783935)) (node (node (lf 112711552868493) (lf 954855490448949276) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318524526761) (lf 131956697071716) (lf 97318524526761) (lf 97318524526761)) (lf 122060489244826) (lf 3211591)) (node (node (lf 945853788618653843) (lf 981901278274338900) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 140200551833759) (lf 972852292208476168) (lf 140200551833759) (lf 140200551833759)) (lf 1876069) (lf 3219847)) (node (node (lf 10537361557) (lf 15436513382) (lf 10537361557) (lf 10537361557)) (node (lf 129207314784459) (lf 8559982885914686996500) (lf 129207314784459) (lf 129207314784459)) (lf 17114652879) (lf 1008908580441292858))) (node (node (node (lf 1597587) (lf 139650057568382) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 8265123232001670463546) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311307415701) (lf 8191327243009885143088) (lf 119311307415701) (lf 119311307415701)) (lf 3195149)) (node (node (lf 647215) (lf 125354795368476) (lf 647215) (lf 647215)) (node (lf 12148170915) (lf 9371954912317672259668) (lf 12148170915) (lf 12148170915)) (lf 123710025162959) (lf 3424597)) (node (node (lf 7822122132367603810436) (lf 1144042959487877226) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 14161584323) (lf 666609713080860684) (lf 14161584323) (lf 14161584323)) (lf 15638257863) (lf 12215058567)) (node (node (lf 14966595743) (lf 1080981570393604182) (lf 14966595743) (lf 14966595743)) (node (lf 112713566560397) (lf 972874282441244694) (lf 112713566560397) (lf 112713566560397)) (lf 16174948529) (lf 15704612970))) (node (node (node (lf 882786900221427845) (lf 15302066276) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 8633913991695749628042) (lf 125358016593996) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 135804653068487) (lf 3326235)) (node (node (lf 7600842271574581133446) (lf 1035922483570327596) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135252682399910) (lf 9371999951612480929882) (lf 135252682399910) (lf 135252682399910)) (lf 9371950412022486253726) (lf 3440993)) (node (node (lf 118757524668552) (lf 7896161321232462676012) (lf 118757524668552) (lf 118757524668552)) (node (lf 125908377247941) (lf 5903651734897633214476) (lf 125908377247941) (lf 125908377247941)) (lf 1621357445551800420) (lf 1376395)) (node (node (lf 1008894837821505688) (lf 981886985562701882) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 14966989007) (lf 855768595756777498) (lf 14966989007) (lf 14966989007)) (lf 1859795) (lf 1035945571368353878))) (node (node (node (lf 684626317392527492) (lf 1053959970750283862) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228243499) (lf 128657222615126) (lf 4228243499) (lf 4228243499)) (lf 123159866687700) (lf 3195179)) (node (node (lf 10805715081) (lf 963872586113663034) (lf 10805715081) (lf 10805715081)) (node (lf 102816351084699) (lf 1044942873944719428) (lf 102816351084699) (lf 102816351084699)) (lf 1013431976446263456) (lf 3285391)) (node (node (lf 6862900449933387776138) (lf 126456052482150) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 963883583311200390) (lf 7969741114352389636108) (lf 963883583311200390) (lf 963883583311200390)) (lf 129207851638955) (lf 119858848161882)) (node (node (lf 10773348923200854310916) (lf 1035945574254035030) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 132506252353741) (lf 765699900402073632) (lf 132506252353741) (lf 132506252353741)) (lf 1144050110474928310) (lf 1144042957541720170)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963864888458526764) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 8265060181606887161914) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569923) (lf 972888576092618788) (lf 14698569923) (lf 14698569923)) (lf 3227907)) (node (node (lf 6346382602072256233604) (lf 7822194192156302082076) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132503030833321) (lf 139653412798566) (lf 132503030833321) (lf 132503030833321)) (lf 1826911) (lf 3342663)) (node (node (lf 99516071190675) (lf 1144030864859971668) (lf 99516071190675) (lf 99516071190675)) (node (lf 1144019321196232862) (lf 765686706262540296) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 128108474425541) (lf 3441021)) (node (node (lf 1302559) (lf 1144026467618766924) (lf 1302559) (lf 1302559)) (node (lf 8634058124478226456714) (lf 8191327227616722354196) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1080992568866095278) (lf 1080966174479351866))) (node (node (node (lf 872488965) (lf 131953610391664) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 8855446063959214129210) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 118761551593620) (lf 7969903271426765963326) (lf 118761551593620) (lf 118761551593620)) (lf 3244303)) (node (node (lf 1302673) (lf 8486457122796149047324) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 9371927891819419615318) (lf 12282388627) (lf 12282388627)) (lf 140202833862815) (lf 3359067)) (node (node (lf 1252017190627065862) (lf 7527109346167288709164) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 15235342531) (lf 7010429357724455305228) (lf 15235342531) (lf 15235342531)) (lf 15504007335) (lf 98966516621340)) (node (node (lf 999903581619609754) (lf 1035947773143072858) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 114362968260748) (lf 972888576092618774) (lf 114362968260748) (lf 114362968260748)) (lf 974947) (lf 963882479772155980))) (node (node (node (lf 581639) (lf 17046896766) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 117661971955796) (lf 24741897609229) (lf 24741897609229)) (lf 1108004270019068102) (lf 3244321)) (node (node (lf 3288473613) (lf 1474728) (lf 3288473613) (lf 3288473613)) (node (lf 34638576050203) (lf 720652914447876108) (lf 34638576050203) (lf 34638576050203)) (lf 53332287299617) (lf 3391845)) (node (node (lf 50031738724379) (lf 8855401020266358947884) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026937276964839618) (lf 7969687071156861091852) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 132506789388457) (lf 954857688331354156)) (node (node (lf 1335331) (lf 13691699276) (lf 1335331) (lf 1335331)) (node (lf 1695947) (lf 7010555466210603302938) (lf 1695947) (lf 1695947)) (lf 2023543) (lf 1035947770123173978))) (node (node (node (lf 221195) (lf 1080983767537811546) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 125358956118106) (lf 12819243183) (lf 12819243183)) (lf 123159866687640) (lf 3178801)) (node (node (lf 14027071633) (lf 14228455508) (lf 14027071633) (lf 14027071633)) (node (lf 1532061) (lf 972891876976427088) (lf 1532061) (lf 1532061)) (lf 7181475939) (lf 3457393)) (node (node (lf 8043618172539877081226) (lf 954865387664212026) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8486466157489704943750) (lf 7969759128750899150860) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175161551) (lf 102266796335162)) (node (node (lf 1324083581831888902) (lf 1144034164334379098) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 1080987069898670284) (lf 7969786161343779700768) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 860249) (lf 10470227996)))) (node (node (node (node (lf 1335429) (lf 1474712) (lf 1335429) (lf 1335429)) (node (lf 128104984289417) (lf 8265096210403906191418) (lf 128104984289417) (lf 128104984289417)) (node (lf 48933972369477) (lf 7969786166841337839658) (lf 48933972369477) (lf 48933972369477)) (lf 3482023)) (node (node (lf 7527046286980775231620) (lf 1026919681556774940) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1080961229026328744) (lf 8855401037858544992332) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 69825364451415) (lf 3391821)) (node (node (lf 86321931657349) (lf 1035945573314510934) (lf 86321931657349) (lf 86321931657349)) (node (lf 401441) (lf 999873890375467016) (lf 401441) (lf 401441)) (lf 15369781444) (lf 3359103)) (node (node (lf 2080595991) (lf 1026937275353432148) (lf 2080595991) (lf 2080595991)) (node (lf 44535388921925) (lf 972862187813158934) (lf 44535388921925) (lf 44535388921925)) (lf 1974385) (lf 13691347020))) (node (node (node (lf 2483200005) (lf 981886983549435962) (lf 2483200005) (lf 2483200005)) (node (lf 129205167038635) (lf 8634112156672061128762) (lf 129205167038635) (lf 129205167038635)) (node (lf 48934106488855) (lf 8560181070686570725444) (lf 48934106488855) (lf 48934106488855)) (lf 3162391)) (node (node (lf 1433739) (lf 9371981903129110954012) (lf 1433739) (lf 1433739)) (node (lf 12148170901) (lf 9371981935014948159574) (lf 12148170901) (lf 12148170901)) (lf 140202699612367) (lf 3490139)) (node (node (lf 10256777031044682629126) (lf 116559775957036) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1613893) (lf 7674512144379207122956) (lf 1613893) (lf 1613893)) (lf 15503777959) (lf 954848892238331932)) (node (node (lf 88521357631641) (lf 1080987067951743072) (lf 88521357631641) (lf 88521357631641)) (node (lf 5436465227) (lf 6125039693076896153626) (lf 5436465227) (lf 5436465227)) (lf 1007699) (lf 1080976069815566412))) (node (node (node (lf 1188959098322862084) (lf 1035944472729141332) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11611234445) (lf 126458065109076) (lf 11611234445) (lf 11611234445)) (lf 53332287348821) (lf 3309861)) (node (node (lf 5435957257) (lf 123157383282784) (lf 5435957257) (lf 5435957257)) (node (lf 11585104751532957843482) (lf 118755510910998) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1585320401054597152) (lf 3359079)) (node (node (lf 87421711769747) (lf 8855473077860397006892) (lf 87421711769747) (lf 87421711769747)) (node (lf 1026937276964839556) (lf 7969714092754625363980) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 131957033566376) (lf 1080958477629521964)) (node (node (lf 11476983971) (lf 15033876576) (lf 11476983971) (lf 11476983971)) (node (lf 1712209) (lf 8560145018799807512602) (lf 1712209) (lf 1712209)) (lf 8523800679) (lf 1026943869671735392))) (node (node (node (lf 1269899) (lf 1144037460855996512) (lf 1269899) (lf 1269899)) (node (lf 1433771) (lf 139652607492186) (lf 1433771) (lf 1433771)) (lf 12765696389844703002698) (lf 3473723)) (node (node (lf 1543675923) (lf 15436415078) (lf 1543675923) (lf 1543675923)) (node (lf 102266662387868) (lf 1044957167595880542) (lf 102266662387868) (lf 102266662387868)) (lf 15369789635) (lf 3252619)) (node (node (lf 15944730714125) (lf 1053944579466543162) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829979639883) (lf 8191147079233580695564) (lf 58829979639883) (lf 58829979639883)) (lf 16175128751) (lf 117659959124054)) (node (node (lf 96218610196643) (lf 1080992565644099690) (lf 96218610196643) (lf 96218610196643)) (node (lf 1080987069898653840) (lf 8191327234213792120864) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1007707) (lf 112161461567564))))) (node (node (node (node (node (lf 548869) (lf 125355601100900) (lf 548869) (lf 548869)) (node (lf 127005875314855) (lf 123157785346106) (lf 127005875314855) (lf 127005875314855)) (node (lf 14430150867) (lf 936842186350477348) (lf 14430150867) (lf 14430150867)) (lf 1720444884832141374)) (node (node (lf 80999653353768227677749252) (lf 837761900137103388) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583703087) (lf 139653010145376) (lf 7583703087) (lf 7583703087)) (lf 122610245066907) (lf 3547567)) (node (node (lf 14161191059) (lf 963882481718313036) (lf 14161191059) (lf 14161191059)) (node (lf 140200551866551) (lf 6493884492663606050824) (lf 140200551866551) (lf 140200551866551)) (lf 15772442819) (lf 3473785)) (node (node (lf 88521223397525) (lf 14631207002) (lf 88521223397525) (lf 88521223397525)) (node (lf 129206509478091) (lf 972858889278242836) (lf 129206509478091) (lf 129206509478091)) (lf 15772475567) (lf 12483387450))) (node (node (node (lf 1335435) (lf 125356406407268) (lf 1335435) (lf 1335435)) (node (lf 1044931881915957384) (lf 9371900854828492554298) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 119311307530437) (lf 8560262121186212380714) (lf 119311307530437) (lf 119311307530437)) (lf 3260681)) (node (node (lf 385031) (lf 112160655638556) (lf 385031) (lf 385031)) (node (lf 3959840803) (lf 8486484175180238897236) (lf 3959840803) (lf 3959840803)) (lf 123710025195727) (lf 3244369)) (node (node (lf 117108525670533) (lf 1026943871617892448) (lf 117108525670533) (lf 117108525670533)) (node (lf 5033746499) (lf 666609712141336588) (lf 5033746499) (lf 5033746499)) (lf 13208400238713586335782) (lf 1105931)) (node (node (lf 6375858207) (lf 1008923976355545174) (lf 6375858207) (lf 6375858207)) (node (lf 1495237412451287052) (lf 118753161674774) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1657386792259289136) (lf 15301959780))) (node (node (node (lf 10000375941) (lf 14362542166) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 117661435084876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 122610110881991) (lf 8560289168072744091736) (lf 122610110881991) (lf 122610110881991)) (lf 3326231)) (node (node (lf 1433759) (lf 981879288041783340) (lf 1433759) (lf 1433759)) (node (lf 1107989974220161190) (lf 8634112174264247173210) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 9371954918371161194654) (lf 3342687)) (node (node (lf 87971199090824) (lf 126455380754476) (lf 87971199090824) (lf 87971199090824)) (node (lf 117111747289283) (lf 765688905285681164) (lf 117111747289283) (lf 117111747289283)) (lf 7047274597) (lf 1144000076588236828)) (node (node (lf 123705863938193) (lf 1144042960293183594) (lf 123705863938193) (lf 123705863938193)) (node (lf 6375989319) (lf 8560009910810986151962) (lf 6375989319) (lf 6375989319)) (lf 2023651) (lf 1008922874092453972))) (node (node (node (lf 92919001325701) (lf 1008923974476496982) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288719399) (lf 123159664394326) (lf 3288719399) (lf 3288719399)) (lf 119311441764505) (lf 3309863)) (node (node (lf 10805715085) (lf 125356540756068) (lf 10805715085) (lf 10805715085)) (node (lf 12550758555) (lf 972870986255499306) (lf 12550758555) (lf 12550758555)) (lf 123709958062288) (lf 3391851)) (node (node (lf 120407194820755) (lf 119858982715482) (lf 120407194820755) (lf 120407194820755)) (node (lf 12027736550504854511622) (lf 972854491231846412) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 15772442827) (lf 1474695)) (node (node (lf 1017911383730471075) (lf 17047142526) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 123709085573325) (lf 8560226083593100328986) (lf 123709085573325) (lf 123709085573325)) (lf 16577781975) (lf 1053968765970890854)))) (node (node (node (node (lf 286739) (lf 100067102097452) (lf 286739) (lf 286739)) (node (lf 6715398561535624495238) (lf 131953878499386) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14698602707) (lf 972874282441244708) (lf 14698602707) (lf 14698602707)) (lf 17114587327)) (node (node (lf 112710479093893) (lf 963862689703706652) (lf 112710479093893) (lf 112710479093893)) (node (lf 132503030849709) (lf 139653278580836) (lf 132503030849709) (lf 132503030849709)) (lf 122060489179290) (lf 3227975)) (node (node (lf 1220629) (lf 1008922876038611028) (lf 1220629) (lf 1220629)) (node (lf 860289795624386718) (lf 693629111821877256) (lf 860289795624386718) (lf 860289795624386718)) (lf 57731139018789) (lf 3375485)) (node (node (lf 88521223348365) (lf 15704948842) (lf 88521223348365) (lf 88521223348365)) (node (lf 129207314768067) (lf 7969714097152671875092) (lf 129207314768067) (lf 129207314768067)) (lf 17114652847) (lf 1026922978950807610))) (node (node (node (lf 1597603) (lf 1491096) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 8486484160886587736122) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 118761551708356) (lf 8560262124484747264048) (lf 118761551708356) (lf 118761551708356)) (lf 3244301)) (node (node (lf 81605370723245044590002182) (lf 126454307012636) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170899) (lf 8486529211176512684116) (lf 12148170899) (lf 12148170899)) (lf 140202833862871) (lf 3490133)) (node (node (lf 7822230220957885309074) (lf 12081004588) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 15235326147) (lf 6124985642184786214924) (lf 15235326147) (lf 15235326147)) (lf 15638257831) (lf 1245323)) (node (node (lf 12819095707) (lf 1144031965176905814) (lf 12819095707) (lf 12819095707)) (node (lf 114912724033677) (lf 972881979022753814) (lf 114912724033677) (lf 114912724033677)) (lf 132506789224625) (lf 16107266160))) (node (node (node (lf 73735) (lf 15436284006) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 126457528238156) (lf 1417261) (lf 1417261)) (lf 9076798002144061571270) (lf 3490077)) (node (node (lf 1187857) (lf 1144008874627416108) (lf 1187857) (lf 1187857)) (node (lf 1107989974220161190) (lf 8486529217773582450784) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1843297) (lf 3490145)) (node (node (lf 118757994471560) (lf 8043735273822407524396) (lf 118757994471560) (lf 118757994471560)) (node (lf 117111747289221) (lf 693631310845132812) (lf 117111747289221) (lf 117111747289221)) (lf 132506789404901) (lf 131952670761072)) (node (node (lf 1008894837821505680) (lf 1008908583326974010) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1712335) (lf 972862187813240858) (lf 1712335) (lf 1712335)) (lf 1859763) (lf 1080981567373705302))) (node (node (node (lf 756683911430455428) (lf 1080981568514555990) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4228243495) (lf 131955757547606) (lf 4228243495) (lf 4228243495)) (lf 1008925627905638552) (lf 3244331)) (node (node (lf 11879456905) (lf 1008908582387449914) (lf 11879456905) (lf 11879456905)) (node (lf 855786745484361882) (lf 972886379418288198) (lf 855786745484361882) (lf 855786745484361882)) (lf 123709555343520) (lf 3375473)) (node (node (lf 8043492070650799079562) (lf 128655075737706) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1035941177349128326) (lf 6494019602851450667020) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 129207784521898) (lf 123157383045216)) (node (node (lf 1315106069256880132) (lf 1080981570527821910) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 123709085556881) (lf 7969741125347505913888) (lf 123709085556881) (lf 123709085556881)) (lf 7986815065) (lf 92369446961180)))) (node (node (node (node (lf 1106053) (lf 1008900884732313644) (lf 1106053) (lf 1106053)) (node (lf 97318121824393) (lf 8855355991966666555450) (lf 97318121824393) (lf 97318121824393)) (node (lf 14698569875) (lf 999917870841004068) (lf 14698569875) (lf 14698569875)) (lf 3252619)) (node (node (lf 7526974222789667537028) (lf 100067639001116) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 132503030833297) (lf 131957099724906) (lf 132503030833297) (lf 132503030833297)) (lf 53332690034775) (lf 3162443)) (node (node (lf 117108257235091) (lf 981902377785966678) (lf 117108257235091) (lf 117108257235091)) (node (lf 516145) (lf 792708304429416456) (lf 516145) (lf 516145)) (lf 127558718603460) (lf 3473789)) (node (node (lf 2214846491) (lf 963886880570130516) (lf 2214846491) (lf 2214846491)) (node (lf 8634058123378647646346) (lf 8560262109091584475156) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1144046262452601006) (lf 1144016569262653498))) (node (node (node (lf 2483101701) (lf 12483493946) (lf 2483101701) (lf 2483101701)) (node (lf 96218878664867) (lf 8486529196882861523002) (lf 96218878664867) (lf 96218878664867)) (node (lf 1761367) (lf 8191327250706466537534) (lf 1761367) (lf 1761367)) (lf 3260687)) (node (node (lf 1433745) (lf 8855401011470265925660) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 8412724221582542372950) (lf 12550824099) (lf 12550824099)) (lf 122610245099727) (lf 3391835)) (node (node (lf 10256777031044682629126) (lf 7822257251347178405932) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 14161633475) (lf 7231790286609372577804) (lf 14161633475) (lf 14161633475)) (lf 127008828350631) (lf 100066028249116)) (node (node (lf 1318945) (lf 1053962171652587610) (lf 1318945) (lf 1318945)) (node (lf 112713499443340) (lf 999917870841004054) (lf 112713499443340) (lf 112713499443340)) (lf 974931) (lf 981896878281670732))) (node (node (node (lf 1122439) (lf 1080976070956417100) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 119860995244116) (lf 26941055082509) (lf 26941055082509)) (lf 1108007568621101254) (lf 3178789)) (node (node (lf 5435957261) (lf 116560313516116) (lf 5435957261) (lf 5435957261)) (node (lf 32439015923739) (lf 972854493581082636) (lf 32439015923739) (lf 32439015923739)) (lf 1585320401457315920) (lf 3424613)) (node (node (lf 85231410240267290920763402) (lf 9371909854331165917228) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 954875284410613892) (lf 8559982881516640485388) (lf 954875284410613892) (lf 954875284410613892)) (lf 131957033582820) (lf 981879286095626284)) (node (node (lf 2617548835) (lf 14228570196) (lf 2617548835) (lf 2617548835)) (node (lf 14966972615) (lf 7969786158045244817434) (lf 14966972615) (lf 14966972615)) (lf 1040503) (lf 1053962168901124186))) (node (node (node (lf 352267) (lf 1144034162321113178) (lf 352267) (lf 352267)) (node (lf 1450159) (lf 126458467762266) (lf 1450159) (lf 1450159)) (lf 123159866671256) (lf 3309873)) (node (node (lf 14027202705) (lf 14362673238) (lf 14027202705) (lf 14027202705)) (node (lf 1482925) (lf 1044949471014486096) (lf 1482925) (lf 1482925)) (lf 7181492323) (lf 3482023)) (node (node (lf 1286173) (lf 981886985428484154) (lf 1286173) (lf 1286173)) (node (lf 1663051) (lf 8560054939110678544396) (lf 1663051) (lf 1663051)) (lf 16175161519) (lf 1491079)) (node (node (lf 10847144907794593103878) (lf 1144039661892517988) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1008921229322190992) (lf 7969849211738563002400) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 206716105719896) (lf 94569275523116)))) (node (node (node (node (lf 1597573) (lf 112162266873932) (lf 1597573) (lf 1597573)) (node (lf 96768366002312) (lf 8412670162993851039802) (lf 96768366002312) (lf 96768366002312)) (node (lf 1531272257522516036) (lf 8560081977201117233194) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3514795)) (node (node (lf 253969) (lf 1144013271868620828) (lf 253969) (lf 253969)) (node (lf 1080961229026328720) (lf 8855473095452583051340) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 105784551419033653416149022) (lf 3457357)) (node (node (lf 117108525703317) (lf 1053959971824025686) (lf 117108525703317) (lf 117108525703317)) (node (lf 175926021586976) (lf 6494019600652427411464) (lf 175926021586976) (lf 175926021586976)) (lf 15571132612) (lf 3383707)) (node (node (lf 4228112411) (lf 1035944474608189524) (lf 4228112411) (lf 4228112411)) (node (lf 44535388921869) (lf 999883785980035094) (lf 44535388921869) (lf 44535388921869)) (lf 62129454063665) (lf 14228217940))) (node (node (node (lf 4630814725) (lf 1035930179077980218) (lf 4630814725) (lf 4630814725)) (node (lf 129204361715875) (lf 8855473085556978401338) (lf 129204361715875) (lf 129204361715875)) (node (lf 52232641372183) (lf 8560199085085080240196) (lf 52232641372183) (lf 52232641372183)) (lf 3211543)) (node (node (lf 1695883) (lf 837764099965665324) (lf 1695883) (lf 1695883)) (node (lf 12148162708) (lf 8855491115348650704982) (lf 12148162708) (lf 12148162708)) (lf 140202699612319) (lf 3162463)) (node (node (lf 88520954912905) (lf 117659287601196) (lf 88520954912905) (lf 88520954912905)) (node (lf 55531042021443) (lf 7969660049559096819724) (lf 55531042021443) (lf 55531042021443)) (lf 135805189808295) (lf 963856091493089308)) (node (node (lf 123705863954589) (lf 1144037462735044704) (lf 123705863954589) (lf 123705863954589)) (node (lf 5436465223) (lf 6493974574551758274586) (lf 5436465223) (lf 5436465223)) (lf 811091) (lf 1080976070084001868))) (node (node (node (lf 1188959098322862084) (lf 1053958871238656084) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879686285) (lf 128657088397396) (lf 11879686285) (lf 11879686285)) (lf 5973401685) (lf 3162407)) (node (node (lf 3288604689) (lf 125356406538340) (lf 3288604689) (lf 3288604689)) (node (lf 11585104749883086422042) (lf 127551604064278) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 123710025179345) (lf 3408231)) (node (node (lf 120407194837147) (lf 102266796671034) (lf 120407194837147) (lf 120407194837147)) (node (lf 1630279) (lf 765688905285795852) (lf 1630279) (lf 1630279)) (lf 1925227) (lf 1080958477897957420)) (node (node (lf 12013854883) (lf 15302312036) (lf 12013854883) (lf 12013854883)) (node (lf 62128917192781) (lf 8560172040397571784730) (lf 62128917192781) (lf 62128917192781)) (lf 8523800663) (lf 1035951068926492768))) (node (node (node (lf 1400971) (lf 1035953268822163556) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 125359358771296) (lf 12819226791) (lf 12819226791)) (lf 12765696389844703002650) (lf 3522875)) (node (node (lf 1812111379) (lf 15704850538) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 5460866824533992112136) (lf 1564735) (lf 1564735)) (lf 15369789603) (lf 3375481)) (node (node (lf 18143888187405) (lf 1144016572014116922) (lf 18143888187405) (lf 18143888187405)) (node (lf 99740291179273090748661770) (lf 8560081960708442816524) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 17114734799) (lf 119858982379610)) (node (node (lf 100616656707747) (lf 112162668904506) (lf 100616656707747) (lf 100616656707747)) (node (lf 1728595) (lf 8560262115688654241824) (lf 1728595) (lf 1728595)) (lf 1007675) (lf 116559508078676))))))
set_option maxRecDepth 524288 in
private def p26522 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1abe36886ae8d431b44350464f8da2193a371c6f70dd51b8637b86e08d3f1bdc34f46d98dee1b6236ec71f0dc91b1e38f86dc8d031a0436346a98d021aa2362c6c50dc51976362865c8d871bb436146898e1a1a2232cc70d0cb1180638d86008e2f1c6430047118e221802387c70f0c011c5638b86008c371c5430040158c36005230ac615002933160298cc499bf04040288cde9a1701646854d0f8bfa343a304c5f90c11328603f8ca0994701fc6514c6780b6319a1c8c0810721027603d809c813301ec04c4c5380b2314a107c059041d0e4e0408392872f02041cb421580b20852108c0590421084e02c8212849b01fc126424580fe0912123c07f048d092603f824898bb01fc62e424b80fe092a1b7c05b06dd01c602b8070812f01ec04b409580f6025204dc07b013505be03e816e82db01f40b6417380fa05ca1b8c05b06e10dce02d837286db016c1b64c91866232426a3c0451901313602c8c4c81cb01040728cdc9a8b141c01846738dee19ca6a1c0e7039534460cf80531a210dd602d83749a8313242658c61881e124234dc0db0ccd194e340869a8c67037c03c8c6109aa194c3194c6b80fa06c469d406f80ae01ba62fc07f18bd18de0228c6a80db015c03640af8c6e02ba630c3bd18c101b6234806c82af014c0ab4d3f81ee34f61e580cc9a7703dc69cc3cd019934de10e806e9987013c6614d35917e0c044674d3389c21152698c077027934be34586209a5b19243464cc584d63312695c0f71a511a6638686989a5301fc13880cc872b02041ca468f852e033231ac0af0c6618d438586fd0c421a3c02f800706c10e6604083989a4f016413980cc9a4b067c03a8d2287cb133c1f24d23820204f2690c04f06c518ee31d80ae9a3f013c09b4d1d8c6602ba31cc63903ed346e2d782a080bb013c01b805c9a33036413386669a2f013c01c805e99b3134c1f24667809e33cc362866703ea003c0028cd899e7013c314864519e5055e080819d00ee0b540ab8d1119d6192a68ac2770b351a5634086949a2716ac1504d11820204d2117c2d5045d343e202849708fd343613a83148cf71c84338c7130cf518c633886c50c61342e139820e9a13180438087130e21187e30f86ae8d6f1c4c35b4d0799d619ba381c7050e051ace35986d10e491aae38986aa9a0b080c1634d03840e0b1a304c5df09361822671c0e719c51c7638f871d196934061e780cc99ff0f6c264461381ca184a660c0b501763302335c70b0cd533f626f84548cc71bf43314ce98caa189637e8624827b01440578ce90279318607180ae8cf31c7c33c46fb81ea13940e8462d8e1a18b233ac675051517162e2860118c21bea67dccd30c1133d665a8cd38c02318438e466d8b8a334c369465f8e1a19b230cc05319e9184e03d80410129018632f86670c261864310869300c1339631a80ae80c333940304cf98dfa1a3a67bc6670d8a1a4a67ac1db03ed3266193843f06d119060218c988c2f014406d80af0c6618d430986170c421904679c05d000604d2678c08119df0f240664ced99d202ba673cce7015d33ae37e864099d3190437e863499cf18dc64a81348cef186433b4ce5800e0d8a671c07b031e330231ec70b0c793386028803701b2330e02e80af1986188266accd50cbd337e0ce813499bb015c0364cdb8e16197a035c05700d5192638686488d171c2c34546538c26194c0dd417180fa05c2321c6430dda199266cc13500ba335e31e8cd58e161882669c71f0df5331e03f8cc699a305ec3994c8f8102323a667c1d9007a07a2666c6190ccd332e13f82ca99931c84373c7130dcd18e633380af0c3218e2663c27b049133160ed81f48ceb02bc33a8cc38e1618ca660c04701291bd62d1861d8c3a1bd265fc5d70c0e314662885f698e301146384cbd87ba0ec20bac07d02e90c4e1eb84e686230c4c06383109977077c0f085d28c3f187c3844cb981160ee265bc155030132d62eb8caa996706cc18a80cb099532c626b86ab0e261b2a657c40708ce32b608f8430995717e430446ad8e0a1ab2654c1090ba51ad638f86b4994f03cc14d4ca5805600b42854ca384f60912650c279048d327e1c683b08ddf17e430285a10d9b1c7438f86ee87fb1c0c38286cc87eb0fd405c83fc993b006c016835698ef0cc463b4c9b81020f4419883989933015c076813f00d9325e3488c958dda190a062c0bf018a00c2649c6010dae1c1438a44518bce114402d83d106dd324602d83d106d9323e1e98398991b16c413b8c8b87b60332644c1070831321e2e385cd08a532160d684c49907126426d4c8181da015c0a2806c98ff050423b46bf8e161afa0e9c0b30182073a0e6c1d3016a073263ec3cd07f531ee079829e8d471a2c38586a298f317842ab4c7781020f441c8445788ae17242284c7588a611442f38c7298d302041958c6898e70f2c263c05b06520dba261c4c70192130a638c05701e201ba637c1ad09c60f342644c6d80ae0f2c1b74c6b80ae03c40364c6987560f241c84c6787960db2632c5fd06f6318e23e86010d6a318638f870e98bf09f41244c5d83ba091262dc7010dab1c4c36a4c598ba2172462bc207059531562fe837b0905314e29e8c4c98a31bfc627c71f0e391036205840d0061169e14485a6989b077413c8214989717f424b840508f931264ec846113b9) (q (ReplayFast.packedGroup 6 0x39ce2f5844e86bb13d41ae84809ce312640fa42cd859a1b92737c4f7090139b61f7808b076939ae2358de89cd3012404e4d69810201fc6b446f38dae1bca733c5f90bf61e5c2b987928fc713cc2e247db810201f424747d38fc61f4c24d87da8fc7125c24e87e29ccb381426c4e63880e12bc730c5e308a5397e357841e9cbb12543854e5b990e15ba72cc15505b5395e2328dda9cab020403d83ed0769394e040807d0952123a5e9c15517a5394620184209c9f020403e8e4e8ac713d4116837b0ac5393e204849097a708b41bd8bd29c9b101c23384309c9700d402f4e49892a1842723c3dd1c8b1c5430e85a085bf08b416f85610cfb1b8c33e46f58dea1c52721c7150db21442720c6e30ac136761e18d9c9c7f13e42e94daf89ee08b46d785609c7b334c30345a58e2a18742d24e3b88d238ba71cc5ff1abd38de1fd83b48f8b1f1423187d29c6b187c2104e33810201ec1da4e319b9a107a717c4af09d138b62fb87010daa1b442dd85129c5705f45ae4e2984f207741084e27880e10bc229845507ae131a6afc22d1abd38960f181e50ba5388e35b86cb09b1026604c82fb012d388627084ca9603035406f8b0089a313442514e1f835e0bac0b64e1d8bba181a70dc0f31c3306ac0664e1781e638560d680cc9c270f641b94e118a962a4a707c5490a8e2a3238ec71d0dfd38361cf839d166d34be69783609c17016c22b4e0981ea039c59e4533866a14cc1b74b5386f62d4a703c53d0429381636787169c0701fc13d80cc9c0303f40808b289bff140c6fec5e90ba537ee05c80b70c1e165a6fcc26503b209441184df7819602e4108801d00dd37d622383d706e51ba61e886e899db0664676813a9be706bc175827b061d0a8e1758ca2853b0a8c05b829c9be313cc2894def89361824392c4d90d9e1c92391c6ad0e4537b6207848c8267040c0b6412f8266006c0974deb881210ba374c33106dd0d7628886d70dd10d561aa801f06b9026607580989bd310242184de78d561b5428885bf083d379620484329bc717ac22c4de1855637426efc7150dc6158a6eec5cd0a31376e20384309bb30aac15f4dd7871a12426eac34d0a39374e1f684ee9ba317ac1644dcf8842373635787169b970e342454dc98c9e1c5a6e3c6cb09ad37162f5846708a5370e27f80309b8309ec18a4dbf8d121a92093c127086536f627f84fd006136ee204848a8d1f0a3c3474db98b0215fc06681c707e613aa6dbc5810199071e0e381bf019936d614185949b670cf41d84db18b9206bc3084daf8dc61c526d6c5551b5713ec28c4da99a1217da6d3c7030dd136961e683f30199368e1ea85949b43100c2414bdb80a61a4c67c8ccd19ca002c0fb4bb180f6039c0664b9f8092025a0d3c39507320cac1dc419f833e06745d8419f833e2e6c0d28bda833f068c0cf81a7173d35be07a8d6e976306840cf8bb09b3f037406880db16f136761938d9b9a5e0d8a6ccc1ad01ea34e26cbc0391b2b036c02f4d2f9a5e017a6c9c2770b5a0f3c2ca44b7896e3646207848a9b1f0a6c14f85ab044935de07780451aed363620784a50915061e08181a9030e05b26c5c16d02e2042c2454d89887604da6a2c5091a8914e629985390ba5361e13a829e9b0b12bc2734d8381e6072a6c0c3350666174a11ac65f046935fe01b80629afb33841ab4d7b87960dba6bcc407085d35de10e806e99ab33540444d7587b20dba68dc0f71a3535566aa82da9a7f09ac69f4d738bc612bc3084d71803201ba6b7c4e3039d35b613a81b31a75322e0d98c8a9ad716642cb8d698a0215ba6b3c0ef19b9359619183609ac715d406646978d2e18840324d6199c20d6a6afcd5505b1352e1ed8d4a9abb0ca41b64c8b8506322a6adc4fb0add356666f8d578c8607ea674cce90375352e3078d4a9aab19e43874d538652111c1b64d51805e0d626a7c05f000e0d826a6c43f026d352e14185989a7f076c69f4d4985ae171269fccdb011134de30784cc9a4b0f642634d2185060c3a342c6850c01347e1418d1d87b2033268cc191012933ee662864319bd33de194835899eb189402f4ce1865e0cb42e94cd980be19be66b8cde807b00f40ec823103d2196c3374cbf99a61812166c6a10e2d0b1616285cb059932660fd8cf706c518e602986388e3f17e467d471b80863372030c05500c11c660cc8ce088a31144229422f80ee08ba389c3c119b11c461378d248e1b0f1464c470b8bf233d2382c05b1a6d1bf602d8d3e8def066468f46ed83323462375c3bf1a4115962fc8cbe80c7013c031405f809e017a032c04f00c9158e2fd85648ac317ec2b144818bf6158223ec5fd090107d62fe847c8113014c0fa407380e60222118c0770461056603a815882b701d40ad436580aa0d921b1c05506c5021e039808686ff01e41bf436180aa0d821b4c05506d10d9e02a836683f3014c0fc41f780a607da0fdc05303f504de02881368273014409c413b80a204ea09ac05102691b961ef83a4846b01dc11a438180f20e02302c5f90c090b662ff82d8890717f4241447f8bfa11fa16fc5ff05bd0b762ff82dc85b717fc16d46078bf2181a119c07704651b5e38286d68da31c4c388469d8e261a7230ac6fd0c29196e37e865a8d2f1c2c68e46878e161a5a342c6870d0919fe343867e8ca31a1c32846cf8da21b3a35ec6d10d79) (ReplayFast.packedGroup 6 0x17943084a6d88be29b27a7cdcd08493d361a08a9e9e970ac46ff4f4986620f441c94f4787aa166a23ec15308f93d162fd84f50a27324c28948b78bf613d445b4f438bc6174a792c0b701723c927a0c3c909cd3cfe2ab82209b4f39bc6d38f229e7b152c4c84f3b8bbe127438f4f3987320f241dc4f37822e04321fec4d907fa17da093c34f024d3cd60c384e89e6706bc18a4dc78d6e371a798c41100613cbe0de80cc9e5b0ce41cc4f2b88463ca635786da9e4f0f5413e8f2483cb079428c4f25849a00bc1cc4a8388c62a0a791c5491d093c862318a849e3f15242b24f1d8a96168a3c2c78507313c6e6e481849e3313cc2a28e428dcf1b9c37885a09bbf13dc6ef4f178bba181278ac0f705413c4e18282c89e23118452a4e71880639c2787cc890ba53c3601882b91e17104c2e94f098826378a783c6b50d913c1623184248d0b1a1418f4f039cea17dc2ed89ae9e031abc3848e749dff0d4428e4efd86a20ee277dc35b077133b60288cec9bbf17ec6ef4ef98372381277bc5f91deb1b443808e749de716cc3684ef18a9622c2777c7010bed06060dc81809ddb077413c824c9dd702dc05a824d005605b2774c54f0b353b9e2fd84f51bbd3b9613e859692fb17fc2fd897c938f17e42fd89c699d30364674495581ba2552268c3c109a1389e2338e268d37099c34d471b81e21c6a749c03b1d252576139895c8f7b06843de4d89834a3622708c5471c21386e13a8e1a9c4306b4710422f84da08ba389c0e10e251c3602a870c9d63051475845938362164a580c0db16013b8e2a28df09c0f0a04703409981d602626b7c1ad1add1c160778704890f06c42434e678bfe399a62ec27918b93b861ac842e82c7058c2474edf84fa03326a9c3d71aa53b760b18eba9db70ac41634ed98d421be276bc635000200346974d1981ce346276ac5cf0a813b4e06d80609da30c8c01c80630c421a2c66d8363015a07ea767c5d10595026e075809a95670f5413e856b0b29018655980609d9b0f6c0d9860f0991113e2f1840f0972113a715c4b91bd905e60bc8e2b17893b2e2a488fc9d9315244274ec78bd60b2a762c34111e53b0e7078a88890f042c2434ec1815a02ac0448ebf8c8604ea75ec1d704de022275dc40909193ae60d881329d6f174c6708eb58a0a00c2628c5d718a21812759c52d1ae932860ee8ca09d6303b40384eaf81b2017a1a2c03f0a1e0d122c9c3d3091213222c8c5910196164a756c6590cc13aae024809493d703bc4f54ea98c5e196c0f64ea78806107a702ce0509b93a960cc80df02793a8e64b83689d4310642e9417982fe05e45aa4e9f88d6072a6a6c1a51a993a761d58c691bd20d5a74dc5eb059d062e060802103160b8c0b64e998a2e3a5e2e684329d2b030c059825b053d33a6674805e9d27095c0394e91893e1a043234e8f83ae022230fc61f0bed3a360ed86388c3309ac30c4e278bd6389a745cce900b9398e27c85189b3717342e384549abf15742ad8d5589f214726a7c4f30a21348e137866699eb06645934cb18bae181263bc26f19d92afe1808cb4957706746914ab3802600146cd4a9f8802107a54ec05b080e11524fec1f70c8604da4fcccb1083d27ce27c854093df075c346865903dd27ae10e807092bb085c035801d041d255631386911a9d21d666b813a80c301840fb4247849a0bcc12346a799ea1a9a42bc0c506dd1f6605c80b70c1e166a3e7c3ad02b30cac1c840ff81fe05f40ac4487890e05d23dec47b02b504060ce8101026d1e1620887838672174a3aec48918ed1cc60258358896f068c09b42df870a12da0c6c18d0265024e0498a0f05be17646b984af060e0a0c3c283090f0627e42c680cd0e6227ac1f784eb039220d2398c9550b6616d43e7870f0dba27ca049c5d91526024c2c18a9681270b4416f8d73050612bc049830f035613a4234883481270b7c6b9830d0b7216cc17f8d5f13de12bc2ec873101720f3c2c683d509d6139c4ae8ac908d21f3c0e58a9f01260ed2398c7af0baa0b7c6b984af050627bc2af830d13fa16e42d982ff1abe1cc43de875d09cd1ef616f8d7305061ef406684af01ea1d7427447bd8f7a1f3c3ec475d85be11a443a87cf10ad1cc63ae83ef019a382c23487308ebb13ac2738469076a2ec4073875d05f6072a4fec3991936104422c49ef85be35cc17f84af0b7216cc6f681531aa925564fc858313f91f461ea856706720e4a259c4651cc50b7e2ec85db0baa27bc55d82df156612a430882ff060e160c51584b3157d19f62dc85b5091a122c0a9837705b619f424044b38b7216cc2da86010e1e19fc36e82db0902054c1bb848e85bf17642ed8abb13de16e42d985b509660c2c186830705be28aa3e7c5b30b6a255216fc7d10f9e16342c180cd157e0b7c54e895586f622de38a86e3090112ce2ed85b50b6e17542dc85d915761f443e78611092a12d4259858f0b06033445b8a2b05e226b235dc6e30d7522de55f8c65153a0b7e1f78abf08f222dc16f8955011a39b60d383b4916f0fbc23c8155116e022c0d38e6c93e727e44f985831b1a27f41bb84809d130164108802701993a1e38086d50a213a162ec85f69d07101c740c5eb0ba539fe27a85109cfb17ac73dc40f09161ba422c4e798356380a73bc4811992181273ac5d70bed1a7e1c683b68753021438a869f0751))) (q (q (ReplayFast.packedGroup 6 0x8427d8cfb110893ea67d489889873309c61c82d517d530ee1408214837b057408981bd032530c62f58413056a174a600cc3118760c6c6004119881a00c408c8430a0233e0c22b841106dd1ae624c86b8a01f0c044bc500d8ba20b1a5facde308d9272e23189ca93f70714276487393f617da433c31706322fd2432c86510e61274433487790ee125c4384ed780aa3b5a33dc30105b219ec65a500b820a041c2e94f2f817203240e841c383863cba804c1ab0629401e0ba81929c3b0c0470e500581820c541624f9f882e123255ec5d9157921b67cf8a4890bf10541c9438390be117c43641a7876a069c1c18c8e902b204c22f8814a00724f422f893e94db29b452f500194ae117c5324fff88063f127fec32906e13fee27a84809ff3152c4804ff78bae3fba7fac5db1b513fce23481c51c5d3f167e2870e9fe302e42664fef8e42181a62ac34114910f9e1f783e701991aee35d8c54956f2adc2308aa09f4717ec7d14fed8bce174c75ac5031d693fae1a384328b87170c23f4fe9892a39927f3c4111bfd3f7e368870f1e8a1bc436e85a304a23f7a7f2c34114a53f8e05786c3093d3f8662c8f828e4b1c946554cc99fbe332465a48658932126c4324fdf89ea1582649c5fb1925390638a84f51c810e1625e8385091d3f761ea878307313f6e35d84809fb3016c68e4fd7805e106235cc6b91f6d3f566c083749fa712546434fd188a611541eb84c89f9f02e42654fcd87b6131265ec37719793f2e20885d29f930ddc6d94fc785121bd27e2c6b508fd1ae635c86ad1d4d1be636786f89f870dec73745dd8bba29aa7e0c2890b453efe2318e649f7b0f4c1c94fbb881e3e6a7dcc5fb0da1146e27c851a9f6f100c23f4fb5803a00bc1ab4fb38b6e38c26fec4f91bf92b362fd8acc9f63118c4254efd89fe1472047c08f1df93ebe4c4846313053c461e984ca9c6f01ec04080b1017e38da52cca5908c63c427d6cfa714b3296422f8a6693f7175c2ec89fa9f5711844c249b78bfa17ec4db4f7b885e3dec2194fa9934a26e424b89ae934b126c24c89a49f4f11844234fa580d2051a15cc2b7057200c279ccf39076d3e8e38786b518a93e8619583929b8f0adc27f85d29897125c6e38c4a9f3f0f7c53d46ef8bae15243774d038bd2340a7cec4ff09f2215a7cdc5411f330f641b64f97893611846284f95890216d43034acd8bf217f45664edb8bfa3b6a75bc5e11d6d3e4e54b854b15153e4602380949f1f06e426c4395872a263a7c6c20906060b12649cc931cfd3e2e24d8ab89ef7047c23a4f758bd23dbe28285d29ec7011c0748094872b0e541bb8f631edd316e62d85f69ee7047c74c4f7188b636a2398c4090e613b766e481809d3f155428f49a189fe14621cacf710bf63dcc1ca834d081210cc0878edd091a054c17989a10e2e193c4c48181113526861f684eb19c60ee22a7c4f90a9e145a4b7c5e70ba51cc62178de906561cc24b5c2071ee90e5e2758e9f09cd0e561cb839513411dc67378cc91c3911f615882ee872b1dc41ca83971ef61dc41cb89991336268c24c847d06ee3d544b5899e88fb0e5c4cd87711332268c24c85d70bf60ddc4ce871f1dce259438b82ff04560ac435e847d05dd25ae7378cc91e2d0e5e1cb8f5112de1dc41ca896a9cbf397c36d496b92d61dc47b1496b872e3d442bc896a93530d047184395872a0bcc4d4439587920e524d4c4eb07aa0e644d481a69db7100c7184e718682379a4e1c2071db526ee2318a72872b0fb41ca4397872e263a4d9cee91e8d26a600f8d18872f0e5c413c377116d0e5e2fd877106ee0e5c38786b51ec626cc4e184031ce207d44dd849d07da26a42738469104d3d8e7b183d507310e5e1cb8f6313153e1e21f8b4092bb03bc4ae4f798d8a1a4a685c01d1a15181624d8604861305a4184848d12db172430847718ee225b47a8896e92db15e47a883770bf61c54371848109ee25b27b3c2990b6125ae2fd86d10e0225a44b5896d08c63d726e1c51f0a320d446e147718ee2260a774c2770b6138fe2aa85b09a2b34542d847719f0e3de43b881771c7e0fb41c284eb1dd2139c7c58f6713253e2e6f6846902d2072a774c0b701e63ba42d84f6788b60fb40408473039207047b385b11a4e09dc2cd80cd0ec63dd61588f5b8bd20b2a71fc771138e264c4c4898f06ee1c547ba8e3e9ce7103c7394e3f8c361c0c23181b91cea39942a1849b1c7e3d544b64e3f85623e2c7ad840f1ce617ac71f86e89eb732444d588d909f217a47ad4f8b88da103c73e85eb1c7d3e2606381ca8ee31dc47c3c2f511351dc63b88f789f0b103c7c1c5eb08a53dfe1f684ea8ee3263c1bb87711efd3e061f684e69eff22dc4b54f7d85320a440664771938e0ac41c28377116e0ddc4e187150dc639bc4e085e90ee202047be83ed09ce13ac22d8ef70a8616c446f8e1b1a053df64e189bb08c606e438a8e650dc6126c73788df135227041038ec69ef73d444b24f799ee6263a3c1c3370f053dde38a8f758dc639ba55bc45f08c62ada7b9cf711ec63db27b8c3771edf22dc4c54f6d87aa0e4a7b5c3dd0b613da61ea80cc9db717a476d4f678a863bda7b2c0850e2e1a841d34f6386723d86195851c9ebf0d5c28e4f5d8a8e3a127adc2070a813d6607580969eaf0f742734f5589f2153c28c4f53882e05ac2464f51860e) (ReplayFast.packedGroup 6 0x148c4f783628c732f6c1b1800d002618e283dc4f920f514a62a385289e8312a424644a7894e3d0424550878a82405c7635085877a0f8a841c10f057d1506281836b0a8138b6200845f1e021082289c54b1c5a16d42d98512a103268428f8519057e0cbc025811500610ce62e6848d09220ce47de507f87a60e4240bc5d10b96114a409c81708c6204a379c5a10de6144283ec6f31e3941ee2a88518a0f30e3c24550778da21b7a373c6e70901364625c8d909da7099c7694cef835201f407a8cee8e9301fc03d82610e9141d629884c6868b0e741a2506b834a10ec8224d3981e2015c0d98d38a08301fc13c80cca05b0f0c1938360a02b03c426f90149dcb15ac7724e4985fe392280cc0d1006a3362687c1551a1d3f462af85949f3f04c40a64f9d8186030402c82ab05e20b1416585e5062938d671a85f69ee710fc4aa4f278a7a404a749c56b1e4d035606a8e92946717e45194a438bf2290a63bc05318ed3d1e0288ce69b1f09dc6c74e8b81b23a2a697c05f000a07da4aac955192a1bdc00880031a5d36de03a8aba9a8317fc7a74c8d895e13aa614c04b193a04b260ec04b06ad2dee03480cc8f9f03d468047638392079238ec46b0861153e2ff86d083cb15fc6db41c78a9236a20dec2771c2d064625484ea82af1c7473a411985f20bec08c90410aaa055c17a81bd0ec60d340c841bd87da3ba42a78517076213ec7a34191a082155408c815707da39542d88299038e0fdc4d08349006206f40c88472837b15542d882991dd20bd40e284eb191a0f6c0de84ab0f9e07947aa859a838f139c27781bf191906461f685b105323ba472a81c7095a0f5427581910769071e0e39019019920ae03d8081076d1f6e03e808109211f4e79982c88efb337411446b988aa40e422941618bd2315a0aed0172041055e40e8119208215540ab834d1ee5055e17a8763208204641fb85551342055c28b85cd0b9e13f40ae8161006203140c4c07d010202ec6a087da82bb41042aa81570a2e13f42e785cd1342416c08c83f71e7201ec0188113021a044c82085550a2e13f479c815d03121ae4236814a8d7313f42e385cd0a9e3f441d883e91af613245bd4157a08204641fb855513420d2441585cd0b9e055c0b08c0f18390586089816082af20ac27c85c70b9e04641a482f5208215544d0905b07ee05dc35c8025017602f405f8f9d062a13245bd846d14b20b2405d80bf099202f403e824b042a055c3e9877c8d7320ac2e785cd02320d2419e82f5208215546e181131f3e04342e385cf1852054c4b8896512d21ae44b34fd19936323c22c4f9f8226171c2e785cd08b629647e8815d021930a616582c904063cca415d0411053155428c481f9f0617446e847718b92172c08643f786a23a7a08cd0410aaa2684614906d1e5e0fdc17a87630ee2393c01881191f3e12ac26f85b1053232323b8d04107ee15544d08c2920da3cbc17a876320d62064416902d0ee213e44d2477185ea15546d5881b060220ac41488230ee2207a835d04b08d601ec08c502d87ee0bd48208555134230a48368f2f0ec632bc232872b02310fde820855518523cbc83689a120b60bd43b183f71c9e40b21fbcf5507ed26962f482071f351d8e802876287ef41042aa905b05ea26941fb829120d6166a797c4fd0696145a4d2cc29103232bc17a896912e22694837416182c20432614cf551e5d219e4338c29063a2fda839c20305893cbe82085551e5e417682e851ea0df41bc385505b9b5a4102797d0411d3e3cbc17a905b105a17e440d9071860241563688ff69e5f41042aa89a11d3e0114114822504e6085428c84fb0b9e012c024801b1bba0bd482a814d1e5d41be1808972a0ab11dc82a846ca0db0d4c74f506ba0820a442aa80c9062a41a628c90678b9e171c164506583fe079a831c2030629418629d85d2a0bf1254274505d86ae13f428c505b838a01140258146a0b3080c2cd505783660c5282acdd12012051a797c59b0fa241542458f2ea00f17a42a04f2f81923cbc803502da05a00c282ac3db0b35411e27f9046a0a70ac47634fcb8bd63f2a55ec5db1579412e08f81c508d613a40c9848708613d862528dec8ee30dec3b84a438bfe17ec5214a338bfa17fc5194f5f8696102c2194f0b8bce3c2a60ec49100fa00c2604c51d00963022607c081209530267b08f5e96f717342e3845896cf2d9c60e8b7b04aa303a5b3cb6704a2095c5ba4b6796ce094c604505186020b6a827d01718353eee2e48fba9f3f05847cf4e8184e2092260dc40f1d010fde80d83f68537408c13a829a82af30dc5db8c1b17d2055c612504d835e05d2825c32b0061412650384631401411e00e802f1ebd411607e8136a0870cdc1c84ff1816a3fc2820c2f911a940fe7638dd1207b09fc1084f119e22124281dc2830b3540e61eb836ea06f10fc55d503588b6115c52c503385563a02818c389076140b620b8161205a40be7de8490a05b122c246839302c203120afc15f091940ae4eb846313b90fde1fb85b0a05317a480b85d2a04f0c044e450258652215a7d3cfa71095408e05b80b5062940862f58f0a83cb13ec2b781e5203f15bc2bb82449287250c231893ca03b0ab41578030a02f0acc80b500580b2030c802501b816e02e42cd5019896213aa1fbc3cf07ed405e15a8030a02b0f341fb50138502)) (q (ReplayFast.packedGroup 6 0x111622584450ba51e4611482128e8b0c044e587448a5313cc294478f845e341c080478d8f1a09541288b488f1b2d141298ba48f130f046db4781a02e37423bdc77b0a7a384a3bfc5fd0bfe28c21d0c77f17260e8459e477f87460e7459d46a781ba1a9c3ab477b8a7a0a041ec90ab0b3615bc2e781e11ba208523bacc67003e2f6a3b0c199087a04ea3afc01f06dd1d6e02381308eb3012c0984757873a42123a8c04500dd1d3e195835a8e9b00441b04747838213a23a2c301139d1d0640281b90fdd1326264818901991cf6084816c8e7317e4391c5ff142117762ef85dc8d071c8c75344db837232da18fc4db0e721a0c864831f0bfa150c3d6870f0dba1cf47aa87a50f5613dc3a0879f21ae1e741bd84808e8317f420184631c621cfe19e851e8e7b0c7c26d85fd0e1e1b7434190c90f5a39543ce837b0af239bc3d547398d06136c08c90c9063e17f439780bf0032150c3b4851f1eaa146419e87b10b9e345415f83dd021e049482e86d10e2e395436586af0f4a320c78281b90e791cde203896e8e6700647cf46838e9a1da47ed877902c30aac0b044db89b61f922cbc5f51db5136e2a187af0a92398c3d5431fa1b21da417b876905e21d147338597017602c417c84db050a1cdc3aa893b0ea21ccc3ab86d1039e1d64341846303723be418f8b4d073e2f0a39bc7690b2e1d1417c84db050a1ce41788e670e8e1cdc04287408e6f020403e873d0e6e37640878c6113f21cfa3a3c08100fa1ecc3bd8dd9021e31844fc87b48e830bc473386d10e421d6c38a8673010201f412c87411ca61e5c247849519611d0638a867304b21c5c327861b0d5a0bc4040807d0e8237640878c61092206143e183ff037210843e347418f0208b43ba47398ed2165c17887451cce0be426d82850f6e1d0404286d10e2a1c84339875b0fae096226dc76905e2020403e84db0eae1d3c3a087391ca61d7c3a34757810201f43ab87511ca61d843afc48f060239723a7c74509b6165c3b482f11cce02f405d808100fa150c36887210eb61d3c7298315091e12543bf80850ebe32c43cb475f80f601fc5b88b6f06361d7a3bfc789217a1f023afc07b00fe2d646b785b08e9f1d143b482f11cce1c5c32785970f6e02143a78185021e37643bf475ba1921e3a3a7c76905e21d1403d807f0e9e1f5c18e8b6e89b71cec3a285970ed20bc405d80b1039e01ec03f875309b61ee43ee878d010a08b45b7831d16b1136e3b4874505e2150c0dc8e671ed61b44365808100fa136c70284950f8643343e2474fa1921f823a2c5970ed21f9405880bd05ee0a7c86482f10e5e01ec03f854305f21d6c3df87450f2a1d7c0428b6f0bea0c745ba874f16b20514114475b85f201ec03f85430a921f9c3ad82890f2208b43dd8b6f010a1cea3ddce630f751e461788e630f211d6e17b8e630eb51f9e8648e630fcd27e6200845f1b9d165e4fc87a31c6e01f4040807f092217342b7859693f327e43d14597817e02f472985969fb73f6c3d350d99c9e1e8a3e5c0bb0162073a3c9c5ff0bf61e4a3e1c7c308be118c3e547c38f8611843e349f980fa020424784950922103c1ff8e4f1caa29643cf89f90f492e2e1ef84dc96e734b42e687da8fd3100422f84208fcb1e9c2a587ae8f1f15cc2b887e50bae1e3c30347df845a1f7a3f0c2f11cce15cc2b887e50bae38f43c7c7e10a8e0c043c747e186021e423efc08100f601fc03e808516e62d441bd81550f2505e60bc8b8a8fbb1f8486485710fba151c3ef47e58fd2151c3f250d7869a20aa3c5c5fd0bfe1e2a7edc5470f552fce1bd8fdb03e9062605f818893f3020403d83b510560f7419e89f89787020403f807d17e60b545e14b4d80f601fc03e8b4d05aa2d623f6c207044d1e5e3cb822d0fd91f5e3c5822d0fad433e05f807f00fa11f4868903a9607433c86b8b0304a22c1a86bc25304aa2c5a76ac5cb1da94356596850f166d434e0588d70a1a301fc03e830708f934b6040807f0add1fae203846508a906ee0bd81ba8e1b1c3469687bc8f2b1d7c3f5822d0f29433e5828b1504ae2c7a866c40f09253a5e1a68e971ba93dbe2f08f6ea19700b420a908f8922423c2454c5b98b639fa864c07f0102356a863c5490de943161a08e7ea18706ac6e850c183ae07e2336c66d0a212e7e1d78b9ea17f085410f4e4389e6390a68bc0dd1a2d42f6180870aa177070425884e8a17308740a6487787e621da43dc46310f521f61488203044d21de0e484ee90cb219443b887ca16f0c1c4e150b5881210c4859c49121633ae42454de79bce3bba6a8c01d1aa142be023809ca15b0d34217415d82ba00c20dec3db037942ae2f184c10c2142a62079042a14f013c06d8265015d3cde20482b102d63cda852c407214717ac22a4dc5880e3712850ce5708ca012c217509587b6425284fc5ab156542761f683b0a13701fc13e87ce83f709bc0fd500d8b92403264cc52304de326284cc5910b2a0f6c3084f9584fa0932669c5fb0e2a1b8c6698f94a12f081c1104ea989ce03d42744b8f8a96324a5c5cb3f171605ec5c740d58076095c75480d4a12b0a0c2cb50939c4a0912848c1af05d6362a7d0c5db13b10f261e48fa0a11f06c40b6508d81e201c2107c1dd04f2083a0bfc17f0fe1074607681d0a1172b3c2318aaea1130f44198837497b703dc10b806e93df) (ReplayFast.packedGroup 6 0x27a4037827f035603b402b821b165a2d0c18f86fb019a2ce41e78b3d068a17d44e749e984fe06ac02b8019008a2cb459b89e904362d0c37d8b39068a1f3c59e49e9803a09fc10889e90a5e2d0a4f4c27f003a0844022854321aa146c47d46fb80ae03b40d5831f04fe3472038cd57027501ae02b81451a8e27ac5a1851b063e01c459a81ab1c361bec59e806b07b22ce2038cd47028a27ac5a190d5166e03bc17f8c8516722f0c6408071086e007c10b8c9118ce0b141d983a113d132160a289eb1686351c59b83c7064601ac59e8c99211a085c5974bc3965a03bc5e180710c8a085c6668ebd165d320e3748b3a9787068c09d4b9387b203b402b807f1cf209f459a80cd04de06b40d48b2716822ca47008b930c8a33345d2ce8f16592e4e0808d89086e2cfc640801f1f312dd610e8b71862e2cca107c0ed165a075c02b81ab1cf22cc413580890cca32544fe8b3905060334237807d041e2ca24fec05701da06ac1418eb307b200a40664719863e148c68f8b388017002400589fc83ef2c9c290843703b607dc1418b3483ef098c0d18ebf03ed19d603b853d167201542978b43019e02e405a80b701621c6457f80f101da2d3459e8b2b16660efc2cf826504a233d433a471983b214f459c852f1686148406780b9006e017c6ce86210c4618a459d866b0e32196433b8b3304ca09446fc81ed0516157c86a859f06562cf41d583928e3303dc59e8719077e14f459c471981e62cac07b8b3d0c7a1a2c29080770a7a2ce437580110e3202a409a8b268e331c6459343e581de2bfc01b80f3165603dc59e80cf03320f941de83bf16762ce4844843710ea017a1f2c0cf01de2bfc0798b2b16e22cbc0cc803700ee02e405b83e516722dd410a805f0e321884136863d166a04ec16082c3086e3f521f2c0f3165603bc57f8199009e03dc59e80cf017202d44aa843f00ba10dc5a0862b0c4a1aa44fc8b351a96183c2ce83e509952dd601780b906dd2dc60cc826b0ccd1f6613f802b02121f642e990210bce08523ecc0fb005a00ac03e843704fe016429a82150272191c34a8d7516723c2464587d90ace40b459d46538c7a04ec593420f82022c9a0bac2eb090e016c0d983d71c06033c0ba8b3301de2bfc10786338cce2cba107cc5d0526083c71485e9058214dc2e9417585d6121c1eb81b31c0618cc59d8c9109123c9422681750ada32a2319cb7105d6121c1eb81b31c06033c13d805100f20ef431d86530c662cfc6a98447166e38341b6832506fe00bc2af824c8c670144175807f0c6605dc70f8eeb1be6006c016850120512dc602886e9207237d459d802d167e387c0bb863296df14c46fb836e969b015c07780cc9693337c5934a31860e287e18c8b3494230bcc7ca49f980ee09b467249ef84ce09ac5998d2b166125761e7860f09be132a402c31916551f8602e8b2c83a3051427081ad03a11f063dd83dd06ee35dc1d98e0d043a23ca2a6c6030945038e13380e307b60f545a08b3b0f7201e41df80550a9a33e43eb8ce48ec32ccc071803700be1d5e310868b07b60f545a08b3b0a1e40b23a6c0371b391b16037866981da03bc190c7bb1655084e6458f86813f19a4597809f0426098c056826504d22cc459a81dd205a0d9c59d85210ad60f5410a903b060e3bb204fc0590d221a5464a862b02021d8409c813b16522cac001809f0346069403e805f166a2d0457f80ed1915084e3348b2f04262bfc06d805d0c4218f409c813b002202ac1b0421386420efc0718361001a33b459582130d1b17d45a14321967a0c841e38b4105021f843e0432188b6359459b8045205a0d8459d83211d3919a613381d71d1e3b043328669192a1a543a681388d13084c59780ed0ea22cdc1338b2d03ae3a3c76086690d2a3592109c28501da015c1af82810a5e086c714821104263ac4598802705662cb41308b3f04a22c9c21e88c508ae322c6e8454da05a11be2a68b27086e10f421f8b3f168205146a384e1190a3794237454d87b62d04287c43f164d0d1619183bf063e01ac2878b3301c6167c4ae8523165e0a042a683610d120f5459d87571b7e0d12344c0ed00ae033459381ad1f0d1536287803f06461a34344834516761a5431586930d8a274c57f806b07aa2ccc2cf88050a99274e06e805e900b148c597828100b21a543158cf9063e0efc02a80e31b2e201457f80ed019a06540d58ce5139709a459a495d93960d8a035c5f5167e351c59b8323028a150c07683bf165a435401f89ef165e085c4ae806b1bb20074809851b11bd274621e8b26939f2cfc6a38b36900b01e459d80771662148c597856b1009272e7bc854c92df085c685806e900b32841798eec8fcf01dc74643c987560f223f2c1b3079a015c0788e030506183c6458081063e2d0c2d48d6a8fc30f0c1df8b3b167a020469c47dd96821f5e0d28b268d371a6c59347c585061f0618b8b34846b0e6c11a87bf966a1a960d18b26846b0f4c04f80a9032a183c6a5903b062a16742af856b05a20f8c59882350d491eee18e8b328f730c7459547b785c20bec65147b59a6611623d9cc711abd1ec614c85b101e208a23bfc5fb0efd1dee3bd853d05020f64374836f005e0cd410a856f061a166a3d5c5d70c0d1e961168e408ef714f4374877a8f3f245418088ea8f2f0c0450f479586022742225c30113a5)))) (q (q (ReplayFast.packedGroup 6 0x2d0a0cac21d0b5e1eca0bac2771a01038613b8b4c80db00cc595806d01c22ccc3f2831a81c3015c5a1831f00662cac6b68a1e80db03c41e68057000e1a24599821d21a609dc066400f801e0cc459d8329166e00a41eb80331656015c003806d167a0ecc1d080dd077a210c0708df519ea14840ba80ef1a4e2d346948b2f04c61f9c598417580ae2ccc18b88f3166a01a464540e1967a00cc5958b3f09aa13bc525406d801e0ca4198806d01e2007c66e8033029501b61db9014801f40e4007853d165d003e81c800f0a5a2d0a007c06d001e2cf41eb80331656001c18f80e104c6099c5a68b3281c340e429083d706da10dc593819900a62cd406e87e71b6e2cc40ba8b2880db00cc59583d706da2c9c0cc843720721484056807080a73afc0fd400f80662cac1eb836d164e066421b90390a42015c00380f11d662d0c18f80cd027609f43228b31199a1862003c053167a001c1e08364800f014c59e80dd00da003c59a8b27035e2ca40038b2f19be191466690c11659003e007880481bf19bc032400f80a62cf406e8007165e065400781ab15fe2c9c6918b3481bb03740708aba813f00cc595406d8a42027c57f8033165601b459c8053167a001c59780c906de0dcc3748329066610dc59d83b300f238345938c77166a06bc0d98b2909262d0423d8a48813f14840368b39032a032404f836f0dd20ca459d8b3700f200e4661409f800e2cbc1378b350182084a036cb2700a62cf41df8007165e06540368b2b01c2027c21f8b41036606c459a8b291c0209bc03a8f46813f027c59a8053167a01b459583bf01c2255457f8007165e1984596409f80a62cf40368b2b077e03844aa809e80db014c59e83bf000e2cbc00781a9035a06ac57f8b2916822cd406e843f0e21014e036820f15fe00cc0e880531686001c59780b502962cb40eb81f901be007c66e406d83a227f459980531686083c57f8007165e032405a8b2d03ae07e4237852101be2ce400f83730b5a01b41fd41d1841e2bfc0198b2b0cca32545938cdf165206bc50f409f813e2bfa06fc5210a4631b459c40af850a0882029c20f15fe00cc5958007165e02bc599826701be014a057c0c70689014e5b78b4103a2014c0048b27015e2dd25b7cb2703622ca40d98b35000e2cbc68880af8c8602ba0e8c3c716de2ce2057c007174a2cba029c007165e014c0ca80af192a2c9c5968007165e014c0ca8b751c0206bc0e88b3496eb065409a4b6f878a2dbc59d4b718c4e1f825b7c3311d652b4e06480b507f5036e06f80db15772cac0198afe93fb0c7418b8b2b03562cd24e7c0db00b9221e6bf8b2c800f001c57f820f965a00dc03186210c7a084c59a863d100a06a41074213835e083e4e78b2683bf00cc1904007800e00cc1078b2a818332543138064800f001c05a801d00de03041098b268183001c59581ab166a06a459480c9018e030405d8ad303be077459882ef05aa1fe40e18f1b110d084e57f80d9000e2cb401b805f0c4218f450f8195035e084c70081368a37191c34a89ea800f031c108852f1e4e2ce45938007087e0d965a081b3035a287c5954007818e2c9c1088521032a04ec3238c950d2a189c28d8aff00c6001c1b2451b8066146c19049eb887e0d9a4f4c0371659273e66f8b2886370c6c59a495d9aba2cda109c1dd16622cb4013802312ba14f433a8213167125760ee8b31165a10dc017802700460dc459c843f087a2d0459f83db1916183c0d983e51c42257407c475784ca2ccc33a83e48e9b1d3459646fb863e03dc1e78d268a3703bc10b8273042201bc5a180450a36011486a821711f50e0601b875713a501ae1ee821b043214bc57f8b33165a00dc37d8b39077e274c310866b0d1618f4343876116660a042ca855f1bf22cc45598b3b064e40b41c08479164e10dc599805900d610fc66f8b3f16822ca40d89041098a138407c46fb806e14bc1ee83d9098e1b1459b855f13a6188433586871bf22cc45598b3b07420ef4192837e8d8b0a041ec85948d23086c5b7468d8d122ccc10b9013003a1b12344c0330f7119860198b2b01c2015c33085210a462d0c3e08b3b0d1203bc3dd468987aa02041418c8b019a2d040d7843f165201d467d8abb1662099c84f8b328cc3075c0198b2b0332015c0fc8665192a04ec09a831d087e38045998b4100fa03bc64541ed813e2cd40198b2b033207b4597846f0cca325409d843f0fca2d02237c1d71d1e07e413182670a462ccc5a18345843a346a0f6c033165607b4107c2170f7507b613f80f100662cac0cc90d318e201bc69c8b37003a2d041918211087e1484751813a83a3075c13780890cca198c64a8ce5001204d204fc033100901ae21e809e8067003c2378345166a085c5b8400f841e2d0c5978689167e351c0e88b41001e2ce45c98c811662007c0198b2d21aa076c6ba85210c322c9c330865903da09440358b32801f2c9c597820f1686148c3448b3f1a8e2cdc19181d116820f1c1b18693199a1a4464a81f9001e3532344c20f0d1911be1078b431d6217d459f420f81da1a2459c820f166a11bc599821d04ee344a344c0ed0d122cbc10d8b6f003e01ba344c9fd166a2dd44fe81f3058a2392237cb7508de1a22107c345165e1bec10e8b33041e0f3c0718b3c8df711bc07686fb16661a263448b268df70a0c689434581da) (q (ReplayFast.packedGroup 6 0x33409e81a3166a183c3ec82791fe100060068b41026e2c9c00880fb00022bfc0198b2b033205d61268f468003002c59c8b27087a2cfc21b8175001a2d0409b801101f600047a3830f8332068c5958215166909e60b58314842b0f6c3078e20800300345a0815b165200b4003807900022cec02f83d309120e4431584c507361aa426783e082eb00345a0813702b62ca40058b39164e00440108025000e2cf46cc83cd165603340cc80f115fe05d421b843d167e137c2628489167601e44f48cc282eb002c59c80111dad04de0108025000e033c06e80cd079a2cf2006c30f165e05d413f8b27034a002c59c843f02b62ca40858109002203ec0158d4d0c8e1a5409b813d00ee01e40068b3116760da417585211dda08542b682c30ba505d60108025000e05d459a800b167203ec5938d4d19d60c3c59781a5087e0144008813d13f22cc413c824c861f0c3c5998b27034a002c59c843f002203ec13b8137027a09360ad8b29005a00ac03b80791662093459d430f964e06940058b39087e004407d80db061e2bfc0198b2b027a00ac03b807916622cec1b6856b1f290db60ad8b2905d60c6a187c0db061d09361ea856b049a05ac1cc430f964e00440d2866683db0f1c81b415b82b60c3c5978b27033a0044012800704ee04dc0f68b4d06cf199c57f41ed964e067403a800b1672014400883bb07aa0f6c31d8b3b16821a54193843f06c1056e599815b01b60c3c597836700162ce45938021004a001c1dd83bf019a2cf40788e0915fe1bb4595415b81b60c3c59781530ee22c9c0ce800b1672004407d802d000e032c141827d166a2cc416a81ed06ce056c1e383c3077e11e45a08b3b167a0e642c584cd19fe104c67e430f80420094003830f02eb033c06e80db167a05d4599430f80ea2c9c0ce801100a20c3c0058b390042009400383c7077e2d0459e82810f9e34ec1904367964e067403a836580a20044187c0fb19cd09c62ce8d4a840b00e406e86a707c62cec1cd875c8017002c1eb8b41164e0eec0d283cb167a037407d801107a22cec03c8f4680172c9c008802d0036001c1b6836f086e14840058b3d04e22bfc01983a101e22cac0378199040a01c4597427184e20d94599427180162cf40108025000e003e07b8174801700b41b7852106da004406e800b1682003c57f8365061e2ccc3228c9504e233343138d2f165d0d96016836d061e325431382d080170374016836f0a420db42098437164e004407d81a5078204f403a800b16522cbc084809e85a3036c0324271804a00ac003827104e6349c37e82d116790c8e6ca800501110c3e59380fb086e04e2138cb2701f600b4187827304ea09c45978b3516620db41b784370a4212dc3218618861f2c9c00880fb0042009400380cd169a033c0798aff1656066409a8f47192a0004313805e85a30ef459d853d061e0b42136c375086e04020f6c64b0cc6076c04441378042009400380cf01ba03341e78b3c814b382407b8320813f14dc29f85d280232c9c13180a50056027c00882150b0a160c1368b39015203ec0f680071a9a04dc5a08437087a132c59f84e106c907b61318007014a00ac04f8011042a161429785830a4209b459c80ad005a006c323869506c627ac1b3832706462d0421b8b3b166e133424284891bae398c1ac40c180ca2bfa008c26d1672029404f80ad01f6001c15a80110a4214d42c18585048e408420b8b27099a2d0428d8d4c80230ad41368b39014a157c04f80ad0152028413180fb005a006c0108025005608440088b3304ca09a45988b350ad215ac16185d316762c9c206810b064e2ca40608aff04362cb46d58b490c7e1a640f6835b06fe383459e40c1818204d2008c007042e08645968aff1686004437d8b3c861f00b40158e070a7a159c15a846e84db027c18782b504da2cd4593802d0a7a0dc420987d9021909b615a80a5013e00b41368b310a7a15a4237d02106e10e86010802501e234f2187c09f0056381a177c2ef026d029607d80a507b20f6c1ea8b3916822cec593843f1a9a0bbe64b902c814b027c1318021004a00ac00380cd014a0934598826516660b4433a8b2c85a3165414c8210814b00941318021000e033404f802d003600ac15c80a5048e08542ca82110b360a6418389cb1665091e29a9060814b00b4012802100360ae4168809f04c603ec0158007082e042c2098b2707322ca459d80a50a4214f459c80a70e1a34dc5a040a785e6328417740a5842a166c183824708f9027e597826f04d62cd459882e1165e099c5998007004a098c04f8b4d15fe09bc59a80211c362cac1998b3d04d62cc405680a1005a00ac1268569061e370415a90210c1e160c5a08371164e3dcc59c409f965e09bc59a8263000e027c18a826b166209bc1708b34813f0f5459d83d916720c9c1ed8b4100420ccc59e826b166209bc59a80ad0152029c052826301f600ac3018589049a0b441758b2d1652075c23d87bd0c96193430a8681006e128457f84d3013d0cce00383cf13dd084e30685690ba50046140803701ba001c10c8b43063e0ccc02f8d270c4203cc14c82930d1618f45958b2706ca004410983e50b322cc462e8a3118990d96595819902690d1618c80f316550cce1ec83811671084e290853d0dd62ce2107c3d9000e09dc5a68019063e1c145a141d1863e) (ReplayFast.packedGroup 6 0x1e467287e70c4a14846cb805080f3018459c805b0796001c008831f019a0a0c3df406180c201ae055806c80c3000c597806b167a01e4007826700662bfc06d806080f3148c008406d801e000c597803300d901ae1af800f00062cbc133803315fe036c0038079077e01ac598807f04fa033459380e10e4e0222070c1a301c62cd2035c003001e0d7c03c806b166a038459380e38506001c0ce819916522cac03e818b019903860018b2f00ee0efc0198aff001e099c06d8089809e1a5a035c003165e076c03b83bf00662bfc007826701b6013c3528ce50cc60222001c00304fe2cd402ac317001d000e0018b3d00b20044003831f1a01000e02c803315fe001c02a8b43063e03341ec8b3907b60f545a08b3b0fae2c9c21f82ef205a000c07040558a5e038c59c800f000e01ac10880551d1101ae0718b39001e2cb40198aff006e274c314867701b601ac2ce813701f62cc209bc26502b503ee02c800f050a00cc57f80070ec24102071c531000e0f64051400f801e2cca032c03713a5003e007803315fe01945978b2d006e00446c78b3d13a6188469f825b166102b632e86288147016c066802906dd01960078b43043209cc689400f80662bfc003831f014614840718b2f00b203ec59680651672003c056406584e600cc0328afe81c7028c18f80070a462ce413b8fd88147028c3d480a300b601642a18ed51eb61ddc05140e18d2a18ac4e940dd99760842056c3811679028e18f803315fe001c0078277167a033406e83d907aa2ce43a68b3a8067001c02b80ad16860c7c01986690d122ccc13b81370af60332019c175167202b45a1803316561a3459785230146033c07780f116662cf413383bf19ea18e2051c175167202b45a1868d165e148c18f80331656015c00380e301c22ccc007827701462cf40668b3b077e0f6c1938b4106c61a8c38940e182ea02b45a1831f00ae001c07080cd079e01e459e40e18066038459540e3815a2d0c18f80331656015c003859d026e2ccc2cf80e3167904de09b8277054105d610781de82b70944145413d80de37dc3af41378d122ccc00380ad16860c7c02b813701ba003c59e41378d122ccc5968217165e075c07780ad16860c7c02b8007026e2d341dd813d04de2cd410780a30e322ce459d832706c61a4c66681f8827b02b45a1831f000e1a245998137169a0eec10b8b2f00662cac10783db16722d04291819b0c7104de344827881c70f3c06680e185060c6a056c033165602b410e87ba815b077c86980ad167a00cc595800701461f0459d40ad8a860042051c3d501c101e659c8b2f165a0a14071876115fd01561ea8b3b07b62d04193807900aa03741dd81dd166209943eb8ce519f2143c1b0406587b2019400380a28073001c1eb803904e60194051c0fb015a074201ccdf5167e0f5c599803906ea10dc59382d10c4218ac31e86a904da2ca409d80ab03462cd42fa82711686081483a8b3680730ca459b803906622cec1eb80dd00be0a0405140fb800e349c032cb27019e2cb403286210c7a03cc59583e519be2cc459483191c52077459a82930545036659b803904e21a9c64140a38c421a1c1de84c7166e383401c86a7064a0dfc2ce8fd080a331cc59b401389f61472008c01316860f740088e090641004659985a9079e001c05187c500a2033403f8b3101b22cbc29780110b29036606d8cc519b6188418e8b2b00660302051c5a9079e0fec59984e50f7101b634d8afe80272d0c2d483cf01ee004c29081950a5e14b457f8b2f16720fe47688b3707562cec1e1832706c61a5431588868027001c5a183cf01ee09dc0568b2f0b52004c1fd84df09ca2d04595819b01462bfc0368b26815b086474440a3969a08746b8406d800e036433389ef04d63a5459840139686004c028c057029a1cb46ec8728802716a46c98007001e00468648556801b1edc70f400b95fe028c05580ad001a0044003800b04ee34ea008c001004e00640148081063e2cec5a183c3167214b442b400d80b218ca005cb2b16660c6c5958aff001a2cbc1dd80070016183c00884cb1d9a004c2c98b3b07862ce42238b3f029237a47d84013800e0eec30784cb086e028c70086f7192a2dc2008c3bb000e137c1f38da5167e05246a5853d0a762ce41e1843d108e2cec8548454801b028c05580ad0ccd002e14086ed165d00060038025004200b4593800b1672056c5948109021600041dd83c707860efc5a08b3b167a12241cc83910ace174c3058c6f0b262cac1f3828104ee2cbc599806d0dda2bfa000c15b16522c9c00880fb00420094003800d168205d4187824d07b603340008b3d1c1231ac5958ea516650006187800d1682093409b8175164e004407d80011656066409e4001801a2d040008b2f002200840128033037a2bfc59980130d261a54666862b0645004e0058b3900022cbc0128021001a2d040de8b3300662bfc7698521164e00440288175061e04dc126863507b6056c594802d205a0d8459d8013091208d41c8430f861e05d4593801101f60a0c13e8b351662068c698430f81b609e20bac00d168205d406d813704f309dc599417580162ce4593843d167e10dc0068b41061e2c9c00880fb02ea09e403b827d166109e61b28b2680030a040068b4102b62ca40858b27002203ec0108025000e04dc000824d07b6))) (q (q (ReplayFast.packedGroup 6 0x18367b084a51e69181677888ba821304240b94197822e048c01840d3832e034a237c0f508dd177e2ef86048b870e2486545298bb214a203bc077214d14ee2e6853a81c3133c07045a38a7a1b12004c0f70011168630790948b3f119c852459d84ea40222a0c5e70a81164e1ea8ee484d30164820418f831e09a22b6c407214103ae0758b9e8ad30ad4165453f8bf63f7a29dc4151f7514de2eb8abc861312fc184453585663dd2291ca6514fa126c539451b9d2241120ddc56f07b23b7a069c0d3037509ce1398e168a1f172476743e589e6151c22f83e489db17fc34244e58682118c6f344d5824a3932265c5471521131e7d9820e898b155447041f589ae32f40fa41c78bb2071a143c2870b4512de2a38da887cb0f9454f44a19b5217dc2dd8e86890b082c0f3448188d632b223ec1551f890e8623583a088f337ac1e48dba88df0f3c006445d801a35ca1d0c407074210ba223c1c10ec510f6234845687cb3ca428843e39d520fe427343e186b601241da413d879603c402b8273042e2f6c3ba813d12de00642f38e1b1b32030422943c78bca0b2a1e1ca1104c10efe1c690b3082e04b402580470d3d0ef62b7827d0b310eee422845f108d06f60de85b084af095c3c68b46874331d427340af83e602ba1c0c24303cd037616482cb04fe03721bfc37b0d7612021bac4b91f090dc625c8e7c86db12e42078dca86d311746f7436780ba17346eb436588ba3d321b1cd450add0d867f28a60868b32d439086710d6e170c16d41b182da05cc0d8848a84af020c3c68ba304ae2ea2199c01d005604b2193c0b71f110c960cc8ce8864700ac0178fb51b860d6a190c98b13020d044c1431b91f63b1447a430f80923582177c5e10c210bae690861085a3186c2dd85108547041c7984297895a13b41e584568517049421882798ba20afa138d01708ce4294203809f1d8d09be8588c6084db372465b416f820605ba135c0471eb109a60738047012d09362f3820705960b1482985d10b9e114c22a902307ae06cc1b580cd205209d4033821e84931264711847e847b12ac0af4235805e085613e8244841f118c6d4420587be16820fcc407081626920fbc2b11e25077e2bb8d6283b70d0428841d7869e10ca0e8c2ab02420afa0cac4071bb642942178123022e0dac80b8eb68317043c6ec41758b6e16cc6e7415b8556374423482f121760c5209bc2f1062903ee1558ec681c303842eb89b90bae176456589f50baa038c49240f385e2408a071c2ab18ad038607180f30af2038407d81370512256417b89b0826f16cc37a413584c20bcc74983b481f7276c2c7858d01f612bc6b9830d0f421e8c066884908d23aa207dc5db14c903ce2ec8a7681c7038c2ed85d90b72150c18f80f301c215e42c0857f13e22b043ea8ab1158e12bc6b98f5105fe0c3451780cd07e638e44ad82970b6103ce2ec8a770a9629d483d88f881c717642d985830ae62b2436886f101c617c42d140e38bb20a244ad82f7136903860498ac281bf00b400f812a81b7020402c82811ed1036604083d31c29002e0058b7f16d609445bb40c18b92174416440b38a0213ec2ab40ab95aa3c6a054c54509e61bca052c57f10ee0332044c0f718f901e62aa908080db101c856406b88be3d32030c23d0add01761c6856e80ab00c42068fea80a30ec41db803981d60252019c5fd1ffd003e2e785c7058d00361418e188017002c60f82551821002e12b82531819002613b85ad053d001e7088ec2800716442cc83d50add00060038b2f164e00cc57f80090006033c000800d166609941348b3100162cd2006c007165e00245938003001a2cc43ab8b2c801b003c59a8007165e2c9c0198aff0006033c000800b83ba003459489e919b1001e593803315fe002c59580090152000c06780b701660004003833304de09ac59e8b35166233cc666803916520bac70f8177165a3a2c17d90c109a609242908b41062a15cc6a54039964e000c0198aff019e037a005c009000603cc5998269166a02a4593800b167201743108653086e274421f8b3f042a2d02005c00904d22cd41328b3104ce2cbc0548003019e02e40198aff0a7a314c16082c31faa10dc3f086530c410026004800b165e02ac5938003019e00cc1b3400b8006002c0528b3c8017002c59c803315fe0f045a0853d0071002e593800300660efc1e38b3d1c12002c5a0400980a2017431486770c4219ac59381a516820674594800900c22cbc036805516660004596807900d62cc203cc003019e37e409b855f0b3a37ea028c00900c22cbc0368051000501b6000807700ea2cc4594806b83ba0032030cb2d03ae335402ec003019e00cc0604055964e000c0798b2b03320146067803301122bfa004cb27166a068c00180cf00662bfc0288009165a04d466b805c80a32c9c0d1803315fe003c30b8b328023134c251400f868a000e0308b3900da000c1eb87dc8007018459c8003165e01b459381a3166a001c02d8e031662003c69f8620801f00440078b3d00c22ce40198aff1a2e2572008c003165e001c0308b3900b6015459a8e03166200440368b27033a2ca403e81f70199004602a8b3500da003c59e8061167200cc57f8b27034a2d0426380d8801f01ac0308b3900b6003c0018b2f04ce00cc57f80db009e001c1e58011063e033413e8b3100ee) (ReplayFast.packedGroup 6 0xbcc4b3803312be055444b4033888a11a4179802305f601c40b88d2117b200cc5aa825f0bcd00ce222846905e601c4690802305f605c45ec8bcf05ee013c5f2896709ce1254277843701ae00ec01989651cae04fc5898b9d00be068c43a404f85e6008c17d844500e205c417b8053009e01dc23480ff01a234846b98bd912e20c044af40ff88d238ec5e28d0d0c3103466b78e0b08ae205c643881f07963b1c6188e1b027a1cca03bc04f05e6008c17d844500e205c423484cf086e2f5c03b8b9d062e0c745ec8bc5039235bc7058be908ae205c0d28ec7020a04ec13f8be10c8e0c541e286810a9901de222846900e2013c179802305f605c45eb83171a422f62038c4692175013e0cc8077088a11a403887471c163aa40a98053099e008c21b82fb05ee093c22b819f0796041407f825b04be0674131828d051e03440278c71076e0f8a068c49f1869013e0a9819f0c9a18cc0ec81a102022edc5a58b0d01a2013a0d0c63f0c8e197c340822f057630da0cec46908ae0f2c70584cf086e033400c8025063e04c40d090b9033906862d682a0833b311c5cb8bb9188a11ec1e2851a833301dc222846900e21d1c70584e91d52133c011843705e6348422b8c871f060f2c0828e790ade03fc13a8d930b5a316478a40ff985a30ac2908bac80ef111423480710e8e382c2748ea9099e008c179844d102e115c6438077020a34847e586150796117418f8eb3188901de7058023086e0bdc40b8457079639e4326819d176e068423d83c505761b04361864900ee2c3409f8b87033203fc7638b4b04fe2ec20cec4371c16115c1e58e790c9a099464383770ade008c17d82f7049e0674080863f0c8e325432f86590d020aec329823300ee2c8c09f8b95199e18ca119c37d046611bc0aa87428ca71db4237464d984a2eac290c1a10a4118ce60b8ba70a4311ec1e28e910201127e6118c15176a07643c7444d888a11a403887471c163aa42678023086e0c5c61b81a1175e115c08081050c8e30d434082bb88f60f1424f4199976e11ec4b3410599e20cc464d85871af5013e03a847b078a3f8c6db804f161901c627184ad095e12c4029844508d201c2069cc9d0eb101c617d82f70296053c02b804301e204c4012802d020a033404f82f306220bdc03888d0813f17ac665878080e30a344334053888a008c17d82f705e611a46bc83a109c6395c75c84b1022e12cc2038437029e31c40698b9d178a0664319844d18e6148404f8bd100a62f6415d80708c67167c188861986322f62069c4691af2395c1d084b309c6053c63880eb0962045c20380d316ba2d2c30c859f06220c645c04619886e11346398521013e2db40298d5905762e02069c4691af231c472b805718d20e8427184b1022e12cc20384cf086e18cc2268c730a42027c0698619058a09340fdc0bd0629034e080864519d6333432a80d317de07ec6ac8bf70577098c18a409f9976027c10382ba8c6711a41d084e30966133c21b859f0c3204043238ceb0d2a19540698bfb205a2fe230cc311175e0c645d0461781a2392a30ac2830629179e18b8bd68b4b12bc41644c99d52072c274444b9b0a11bc717444585ee2072011c2fb05e6008c7b084a5081e0bdc2228469103223542f58de31cf6132410385a4888b0bcc01182fb1ec212946c6840f08a6183427384e91c16115c2f38cef06620c9c636814c84df11943068e568047112c20d82f305f608dc22285eb0b8e103c17b897112d220642fc84671c9a10bc137812306560ddc01182f712c60cf446882cd132220a41ac444b888a17ac2f385d50b8e0bcc17d823705ee25c42fc861712ca1b44390860705ee0bcc4b885f90da21c043a2844b041e3d742a185190c29185e17b84450bd625a2222c2f305f6103c17b8445091a125430b8619046e26fc44f897f134606e42ff8fbe8c33185c17982fb046e0bdc41682f305ee0bec2228c61081e123430b823708ce1d9c4b88de9081e10bc025832b0fb6405c82784bb046e045c75a86328c2f103c222848d092a0bcc17b906e888b0bcc17d823705ee054c22284951d7219342fc86d10d961c8430c861711323e3c22d84631bd225d2326c2fb05e608dc17b897f05e60bec11b85ff0da21b2c2228eb9092a0bdc4df889f1f1e116c2318de91345186618085f90e1e1c7c33c85b920a114e66e08260888b103c22282fb05e639ec22c85390991169630c82c48a731cf40d7853d05891116207848b05f60bcc22c8453046e0bdc29c80b502ce19347a48e7b0a02111415d801d1c4a025c2b88261050a25c44b18969132217e41ef85a48c9b39ec2078dcb05ee263c245837705e60bec11b82f712e2234483d88b70c2a334a029c1a300a5008e17b89651032008c4684539881e0bcc17d873d08b214e473d4237897238ac2f186110c4a08da325c1b91cc9190e28e8013067118ee2e786328c730fb42d84625881e12e4312848b07aa14cc6f14635894a3e02315c1b907f9132604f82ca88a3370477682c4846f06bc175402385be0bec17985c3081e1f6c17b84671c9a18ac217860d00460eb422884b90976132413081dd046e2dec10f463385960b2483180dc89930a3414984c88c57103c3ed8e4d0ece065a228c40f08a118a625383e28c4b103c25c8e2b0bc618447a18619835e1cf230bc979157e26fa30ac79513ed)) (q (ReplayFast.packedGroup 6 0x417b82fb01fa092424a80c30346073c0d0899281870bcc17d8023033a042408782f7028e04e4061830d132504e62f58bc1058a184418b88e3042e2efa061c2f713260674087814700ae052c2a1813b0002030c1858069019a07942c683d9000e37745fa4111880606742f5813b05ee000401182fb05e607340888824809f06742f5813b05ee000401182fb05e6013c0e688251042100c088c249105a03f424a8611061a05c423b8bc481fb3edc7838f8e809f067409d800100460bdc17d8105086e0bcc08480fd11aa068c0e781ad0356068440f82c5028a013c08881390602264a09ccb1117362f7409c8219192a2f345ea8627139d068e17b813b01ea039c4c1813b05ee04142ff84031b9a3a9c19e83b9064226047d18013131d06860d590aa81fb043c21b8bc71732051c07e81390c8a333446a821d04362efc5de8bbb04ce3a3a0cfc105021e000401182fb05ee01f403f807b063e1f2c395876d02aa1d2c0a38bc7043a0982084c10902e206bc6e840c385ee2352027c9a30602030c027419d85ee25820ccc579131904f680b80310a123a0a09dc10f05ee393440e410585ee0bcc4b940eb8932013a061c99b0932266204bc2950a3e26846d58e3f00b303ac1e1400185ee00044b040418bc612bc3088e2f006706ac175400185e600040208579200a00cc22d8001008201641f983eb012e030c06881051f06138c0a54105820a04ea068c4b11f05030e000804100b20fcc1f5803308b60bec0688105027612c406184e8827715f4066410585ee1caa068c00100b2025c019845b00820fcc179807118b2034400c806f029903462e8809e812f034400080410af201641f983ed07d617ac17d82f7025e09ac03880970ba2104c09880190332033410682ce812f016417b82fb01a204bc038803308b60bcc04b8f8281a30004020805907da17ac019845b0ada35e43f58f5519ed030e09e81ca80b300cc22d804105e6139c6c284b10c2a0b1429e8058812f35bc068405f8c2a0b12020c03308b60bcc0208457096212bc02cc5eb08aa030406b8314808300cc22d85eb00b212bc25882f30c2a0b14140803308b617ac0008059095e12c402982f3062a017c02084ee80bf0fcc051405989ce114c2088d7a80a70f2c18940418066116c02982f71ae603046e890671f060a9424a84b1095a028c374901b039215bc115867b0b490006019845b027600046bc83a10b3e0ca4256836f027600041d084ad0b3e00cc22d8d790652395c08b85eb153a12cc2b684070a6a00c4607807f017a35aa000c13b00e217ac019845b000212bc3088d851c5e0c2c7548e0b1f06115c643909b19e215bc2d1850e8003010417b82fb0046014c000849511360c04027898680830bcc09d803308b601c47c180ff062a207a000c2f3027600cc22d807100b2000408782f705f617ac0a580c3029a1dcc04f85d10b9e205c22a84ad1ade025a000c2f3027600cc22d8071000212bc02c82fb05ee017c0688041000212bc17b877302760724179803308b601c42578059095a041404f405f800212b4257813b00e206740e4805e833b04ec0388001095e0bdc17d82f30066116c02c80d080830bcc09d803308b601c400084af00b20bec17b804101a106661798d0d0a7103460688025056a027a020c05306020bcc09d803308b601c400084af00b212b40e4805f029a01040cc814d0bd60bcc2e88455020a00a405e8315058a1a445c841058bd6174422a85cf029a0bec6b782f300b2025e04b80cc808304ec0e482f30066116c03884af00b212b42a1831f019a027c06b85cf00820ca41b58517000d0006179802305f604ec03881710066116c17b84e71d5213a47058f8308ae205c64383cb020a00040ccc09f017a0c546e84001882617ac308830b08ba380c5d88019063e15bc0988595000214b462c806f171a2c2480c8b88827700cc22d82fb05ee04ec2d281988277014c17b82fb004600cc22d813b092a066627484c9027b06ac40f413b86021fc40278822825700b400f813081af17ac09d40538066116c17d82f705e61d9440d807100a6035c00b802100ae3e7a06bc03308b60bcc17b881b01860bec3b2807100a617ac04f85d10b9e0ad440b8455095e12b406680d11ade017c0a680978082007c1988329012d03460a5814f008604c2061c1c909de03c40a7409f9ba23b1c13f844b0629014e2f584070ada395c2598d79153a045c0298eb50c75014e6188e830256014c80b405ba072366a029c3290b3d013e0aa834480670bcc222846900e2013c6c2803300a601662f5805900b6030c22a83150ba23a6a029c053088a01c4234804f09ce13bc6c284ad039200cc179802305f605c404f805f0bd6053406880d70277115407fc0c104fe143a06bc0bd05e60bec020801f06620ca419a809783760ec40378451012e0a34130404185e601dc0209039041a0b142ce853881a317ac0e48469062a033406082c500fe00a418f87b50d2230e204fc5eb039211a42b68d79153a167c1948077062a0334162807f063e41d461c4077817a405c04f405f85e6401417d82f700be167418a8dc104fe3b1c15a875b04c1017e17d82f720ce0b14618826902621d6c00c827304c1014e222803305e611a40278d8509de072427384ad00e20bdc30a876511a640141628203019900ce01182fb05ee) (ReplayFast.packedGroup 6 0x22a417c898285a7100c1a08c3317be0e7c0438a0f15260b4c2ec84f30cd90e7e0438f19115e0dbe17c898c84d309a45054331800e021c52d8a8d15121764133820f14d235cc53f430985ee2602176c2f7131509ee53a8a5714f629dc62a8f1883c70b9413d81e285cb000417b8583042509066218c3f08f62f7a109c983131a0c844c583e51309078e12281e3042505f67348012810f021c2fc8545132502761c6805d2122123a043c4150ae6021c22d833109f6027429683e10a36296420785e30972113c2c186e91ab643340308240810f15cc2c1844d0a5a0bb41b783090662432427d83e10c160bcc009808700ba0d4412182e50689021e226852d097a12fc864858b019a033c1f082f105ea183c574809d07ea2bd464e87591cd22b6c56b839f09122acc5708ae715ca05f4043439f87c20bd46ad8af305ce0e7c570817d114d0bb61b7833109f614b41f083a3081e113c7a186e909260bb46ad43a38612384c1f0809d1ea214821b7c309013a14b423685e3097214f2184c44d0662432427d809d0a5a0f8425485450ae60bd418485831ea609c41d1858b0b12033428c81c91f4a156a198c433013a14b42d1845b14b2103c25c844f09160cc41e8858306dd168e29685a5097215cc04e843308da160c2d145a58ae610cc04e852d0b06168c271846c8b47001c2ab8afa8a7b14f4308431d889a0c7483c80308a3712a42b085c91b9618a221fc4a90b9a159c24544338a5a12a42c185450ae6001c2ab853d15fa35cc7098adf15e210fc4c243a38952146c264409d813a0e8a119c2f1103902761f082f10466262c1f0852d05e21054204809d08660cf46f4845b0b4a263428085a28b4b16ec7ae85471d0d168e1f0852d05e210242f085d30562258223cc2630ba508ce119852d013a10546f4845b0b6617dc1d3c5431b5508ce22683e10a5a393c04e84151ebe1024219835309f60ae42e985e505e21c744b4844d0e021a742968e4f08120274219835307c23d7c15c8415074e090c1198030874f11341f0852d1c9e027420a8f5f081210cc1a984fb0572174c2f282f105ea0d3419e8d5b0ae60ddc17989630dca0e9c4a58085116110561f085fb05e2263a04ec09d0747151440e4263889a3512120c24108290276296809d03a71024254846b1d52129c2178dbb09ce11e41d5857307f10276226852d1c9e04942ca81d308120f8404e849105ce15ba04ec44d07c214b41798e4f024a16540e9811f024610241bb838d071e02740cb82b91ede174c2b985e507ea0e8c4d085431dfa0cf44c8896912c6098c37243a38bca049463c8d51000e2b645768af70746258a2cac5fb131d158622684a91ca609ca2a6c1c90321151617883e08a7b0f84183853985e22582296c5fd07c20bc44c3452194b211b457c8aef15ba10fc4ec451b88e6138e2f18e7a89bb15e4505449f8bc612e42c18e7a88df12a427443e18bfe20dc2ff897307c2280422ec1251bb227221f0c5ff0e720f842f289c887c311342ff89730bf628342fe8a050e721e1c1f08a070952160c2b982731416283c22d85491e460bdc38389330c3a3f021f0c4630bfe25cc47489c905f20bdc499845d141e0f8483d8a0b1bb21524087845087c317fc5078a090a960f8222ec5ff0bf628342b9873888370bdc49943e18bfe228c0dc841b0bf628342fe8a05141e11741c685c308de0f741f08c9e88df137437c85a688bb17fc50484cf083627fc1eb83f506aa0d0457542ef85de0bfc16c85c10ac111562fe8c62845f0d1c2174087807609540ec80870c6208ba228c5b30b7a38d20c9c4a51cf5026604c8192889b1d9c7ce8776889706e41b4444588be2a7a20bc4f30a8a144220ac5d305da424a13ec56f04fa424a1ebc9ff07be283a1e5c34d1d310f166e38f0c87870c3485542e185c23bb21d2cff911f504de05d813683db17ac22a8d9b0ba205767e5815c80eb01d40f643a18bd20df615582c8868b174c18ec417082a00c2189c45f08c62462174c1ab039d0aee27781ad09cd0a8627d858707790a3e2158c8884eb13dc5f942738c2213a423784e684e31d6428e42698bfa390a133c45f038d03e603481c901f1098e76c820484b722c40dc8a84849f317466382c68493117c430423382d6105c086422b835e0ba439e420d8932125c53841d38a0e14240cb41bb8a8e176462d405b80b6321a0d1c167097637b2089c113032506862078452833f0fb42d883b501d206761da8eab0761060611d850920c904ee2f284a90c2104e624a8f570749044611d81e6821342b42e68dd4820b0ad408640c3847614240f34057997a3912027c55b1b55008614a8dad0041008e2fe85ff12ed008617d85551d3e38fc4d08058802f101c72684670b3e065c194842e80030414000802305ee013c17980171036208c41285ff0041005e082800100460bdc17d804f05e6005c061878b0ede1d943b68021837209b200bc0170042015c0e98147029e119c09840c385ee0bcc4b982f712c2030c01182f7130e000417b8faf020a013c0aa81091ca2260a084c2f70d6219440c08988820b0bdc17d889a8187101c72681230b3e371423383d7085e0ca4138836e809f000417d82f702763ebc44d800105ee013c0dc8988809f008c17b8105009e05544c3404f80460bdc4c3813b05ee260c00082f713120444201804f033e))))) (q (q (q (ReplayFast.packedGroup 6 0x692073c3ed1f0213bc0d380e71a320674153c01f191d0a1e17c8087054e055414342a7810e1b443808f5d054b15e4457403f87da29d44568155054a116c22f803e854b021c143c4030e1e38c435a833d09060ddc84e4275802a015c17b82ed04ea113472a83ed08b60aec2778d850ec60eea13ac08704b31b4438081c79eba06620c1c0571412060c04dd0490135060e504801500ae0fb404d845b08be3614501409b810e186c3818f5d09b9020e504854b141d015e02b8a61010e296c2a5826880af005404d818300ae29d453d8a790a96021c38a8c93130e19cc30e833d05ee2504144822d0b4e096477383dd01060ddc1d940578306026c0e380571f26021c300867f000e17841d2854b13ca081c79e82ab05ee0b1c4a582ff045a0b740aa82f90c09015e04d8183038e015c54b80871c82099e116826680af060c00a809b038e09d402b427b85fe0b1213ac0870e2a1b8c7e38e4507ba09d44c78c931f923fea13ac0871c8a0f742f282ab1fba09d46d98c9284eb0bdc4a4405780ae278a0e3c087151a1c5430086e30cfe071c1d2800713be262c0f1c2070bc22a2c15582f7128a0b1c11685a105dd071e0438fc705da25120c1c09b002a28245078a0d0a96015e5c7833d010e1c5437180571ff5026e04d8183038e29ec0f1858314ed078e04381e30bb2152c78c841d1b51078e04385d909e6152c38a8f190fc61b643708343054e3b8c0f1852684cf252c17b8990838f071c2c1800683d3152c4f241c78136071c0f44241a106373a0f4c0870b062a4c7e3894705ee26320e3c183038e021c38a86d91a9e0d0c6f884f30da21c047ae8403010e17642e282a7054a113422d85d9010e1c5437085e50a4e07cc163860f03c61ebc1398f2083c71c5430e82871f8e3a3c75681e8838f071c2c189e0838f021c2ec820f1b52277422d845f008227620c1ca0f0a96060c2c18a0a830711343c380870bb227242f28da908b6412422f82d51405026e04d85831511026e5468e0f0bb2021c1078da91c8a29fc22d845f07ba00fe6c28a68802b026c0c18a45149227fc2bc8403149a1e6c3cc8087149e13cc2a385d90ae629447a28c930e2e1c3c3f181c71b5200fc19f86bd0d8e0aa4153845f002a120c29286952059060e04d818314ea295c62a857314f2324c2a381a58af229da0c1c1830136078c13a8241034a297a120c5790482021c13384ca84830d0412080871c862a4213ac5730135078e0c1809b010e296c201857315160dec7d185791512176427b8d491bbd060e04d8a09140a15cc0d28a0c8137026c0c18a5314a229342a5853f061224ea0e3c4f5010e171416b8e408307026c0c18a5714be296c0d2c37b116d060e04d8087030606940e381e314f62a5c133c4f506f6100c1a08e3119263e8c77385ef1a91078e04d8183034a071c1a081e30136060c0d281c708060d04043870f0e2a38c436e86d904ce3e4c1bd8ffa84cf116c1a08e7f150629b425789e31fc223fa0e3c08714ea2a2c2018fa30e2a1c3c63281550dc619e424a88ad05de08b417d8944834b28345048a05141e0dec1a0854b06b9060e0038183034a0d040e38a7b152e09061bd835c83c72e3c53c41c78682078c5c78a90834b001c53a8a8b151a2a24201837b1b4e13dc13a837f0dce116c231849502aa0f7453f884d13f622b20c1ca0d141228141bd834106b9026e2c1809b02a6001c0c18a49148a293c2ec80871ffe36a4107827a8307026c0c189d71306211415582f9057e04540b941838136155c003815306aa180c0e383411766060c1a08a7b152606946a741838682054c0c185c9090e042c8268610834b1b6c35786d30d6a100c6d08ea708fe108c1bc843b034a41ac32386810946134426783f51881060e04381e314ee100c7188fff08b6117c24a8e6114d5027e0158fd68137160c04d8007013e291452785d9089a1e742e48087041e36a4525845b08be09cc2578a46813f155c003809b013e090452b80870e2e193c4eb89831bb20be408782f7115224f40aa80850305090604d80070aae027c1ff8355038e0d045ef80870482390c5494241810e3c647188a7708be118c0aa8a6b109e2a047f988ae813f0d545048a01140a0d0413382410b12410a04dc09b06ee027c5248a53148a29342a582cd0bb2160c52742cd8806021c10784551b5209ee525849508b616241f1409f8b06026c043827b000e021c04f8a6104d31b44378813985a63f0449e409f8ad6155c0038355010e100c04f8a0f15262a341b085d909e62f7c61082d70cd9027e2018377010e071c1a082cd03c62a0438b8edb08aa1a8422d81388137113404d8583010e001c1348a490f3a29145268a4f080613cc2ec85c5096e083c152845b08be292c4ea8a4701a2027a134c2e50b060d54043827b010e001c2ab81c704d229847e3893c86631bc47e042678682282c2ec84e507ca281c2578a02838f113400380870f4e296c5468a890bb2099c0e3820f14d2116c53f85e305ab12bc13942d385ee260a134c341184209045ef860f18660b5413441e3810e3c6204dc1e30b06021c003809b148a293452785d9096e083c22f8a4b1ae6291a04dc1e305ca160c043827b0b06155c003835505a60cc40bb839f140224f40aa808517be2f8c5ab839d01362f9a1cfc34117be055413442d386aa001c2ab833105a6) (q (ReplayFast.packedGroup 6 0x5602b809b1f5e00520f6c44d03d90b96226834484e71134139415d889a057216ec44d0789005e2268016827b113409e4197889a065a03bc44d00ed06f622681bc85b711347be42d9889a0d8a0cac44d032901e6226807881b3113406c42d7889a0c8a151c44d05450b562268eb485a711347f6424d889a0932166c44d210d029622680a483bf11340ef42b9889a33c2006c44d0019015622680548553113481442a7889a36f2152c44d2101079622681e4838711340e14287889a303a13ac44d2039099e22683e684b7113480b4259889a0ae2128c44d1b8508f62268e1a8427113434741e3889a2ec20ddc44d1915057e2268d3a819b11340664031889a00c2035c44d0819005604d815f00ae00544c582f5010e186c36887030d963d74035849505523e3c152406b8af23d444f040578376057c00a8057013601ac1f68213010e1b44380898503c62352109c4691b09078e22f8f5d12c242dc4c6406b810e186c356898100d626142bf84af08d215e480889608377026c40e415f802a057c178898282bf015c0f1815f002a084c043861b0e063d7417881ba84273ebc81583071bc1078e0af84af002a3d444ef89e50a96021c7e382f3126106ee4b088d512d626320afc01500ae0bc44c282f102bd06be2548dca82bf176c22f80871e7a36a204dc2f10029015e00a803f85e2262a01ec4a91e82217c247401580ae296c00a803d013606bc01f4057802a00f40dd8015007a026c2b981af00ae29640af808703c6186c381823c83c7021c17b825882bf005401e809b035e29640438a6902be262a0d7c44d0952394c2bc8f811efe138c2238472813700f402b80150136296c2a78701035e00fe0f1803e835f15e452e82751eb903f62f28560813700f400a809b01fa06bc11b8212847b3d741664213810e186c356870314b23d742bc8a4f15020d9453541af850e06bc53481bb897215e427141af9316021c0afc4011b9e062c4ef40fd807a015c00a84a90ae615e427181af05ee057c07e41af802a12a401e857909c6084a0afc44d0952394c0d785e50afe1584308858108e60c3406683f30a9903f60438a8b151236bc4a2409b802a03f40dd82f90136103c2f1815e81372964190809a82bf12e46c8815f1e92378c17541bb807a00542548e53034a06ec0d7844d0bca18441868db88377113472984a9081e08f46dc41af810e186c35689d500d6276207ec5730079026e0438e3108022612049cd8b091d00f601e8a61002a021c049849509522a147908e6513220be412d4093807a005407e809b0126176c537840f06da122c4138a96812700f402b809b002a27940498543074a001c10385830a762a5c245837704ce3b9a049c03d14c2005407e80931e4204e2049c09308b6117c2b085e314dd024e22680930f5e27942f2861105060c341f381910272001c2c680cd0392214a01ec03d0136152c00a808703c606bc25c81bb1fea29520ddc4b90a96021c6d485b70bb6373c4ec810f1bb226120d7c03d002a015c04d81e30a9606ec12885b70baa16e42ed861105fe06bc043870f1b9e19e408782db1bb2054c7158984835f184417589d9035e38aa128c54b0273021c6d4403d802a026c2a58057007a094409c827588b615842f289d684a312a42ea85d90bb6184452e8a5505fe160c207867d14bd04e62fb87070c3a04e201ec015007a116c22f85610bca178c4ec403d802a015c04d80870952152c38787150a2636a433c861d0b6e17542dc8dcf0c220bfc78e82db05b209940a98251007a209c2474269895209d207ec09b01fa09a453042758ac20f8c2e484a684d3152c0ddc08704d103f604d805701fa06ec5298361150a3c840c18d41021e27946ec8f3c83770054043861b0dae152c0f18da9037616d4190851083c7116c52c8375205506ee2a580870c361b5c6d485b50b6e076c6e7818b13a903f604d8015010e03f4529861b0d5a01ac53785e30ac211a442940fd802a026c0dd80870c361b5c2a580fd0bca26042b081db08b616d46d441bb810e03f42a585e50556158422d8da90b6e090207ec0870c361ab44ea834100d62e3c4ec849f13c5026e02b898b010e1c5430e870f0dba19e4546809b074a001c2c181e313bd026e7e082f71289015e504801500ae06ec4ff89c9013611342f2857f09520fb407e8f7f0c220cf42c0830d17620ee20ddca01068227242f280fd140e41240c1854709b9060e1a084e50b6a16dc72f851081fb15842bc857308b6282c0dd8a0c810739c4777405792e6020c20d8a0f010e3f1a00ac057010e00545008a5b01fa24f42b987a514bd03f600a82d2807f021c30d87031eba15e452e401580ae060c00a80fd04ea0a9c01f89ba854f0a9c043861b0e063d742b982cd810e15e44a387a515210aa62bc8a80854f021c4a28579151215cc6d78a8a84eb015c17c80151f5e09d2143c46314fd09d60d280870c361c0c7ae82f90331069617c898a81fb00540c182f705f6261c07e800114b103f6000889b02aa262407e8497130900fe52c857f08b6100c0438463115611f424a902b0af2404200ac18300ae005413a803f05fa06944c341bf833a0a9c04a41a587da069422d84ef1b0a07141dd41a5810e11342018e5507da38c419e83b119720ddc22a849509d606fc0f2403f8ae6021c17c803f01ce116c14380e1096e) (ReplayFast.packedGroup 6 0xaac12042cd800e00fc22a831f151e262c155884d03a2378407d846905fe07fc3858fd302b906f61bd8f76800f001c01f8455059a150c2a381bd14d60dbc52e845f0802021c4d4898d109e293c17b81d10c720fb40cf836905320e2c04a8efa837b0b342a3836f059a151c0438a5d000e00fc457898d05ee251c22081bd149e0d047b283771b1a165c53b444188d2213a1b4c3ed1366067a01fc015007d06966528c30807f117453f845d151e121c01f845d034a17d422083690bb21174534849b14121224456444188820b34713444188ba29fc220845d151d1106225845d08822adc22e81a508ba11ec24d82f1113a3e3c3648c4f0bbd11ee22e8a68889711742208ab7151e11741b484410bb2112c3cb899d15420be424d847b1165112e22e81a508951226180847a889711742448301115a112c534448988ba2822243c45d10991106220803f88ba00fa241c87908c6216a220c45d14fe117422a82cd151e2824180898b05f2378407d88ad040603ac799831520ae29d486686e908810da622e82cd06d228dc17889c086d311741668ad10bae2b3c180887f06d217d44e082f9117206e439284d51f150da622e82cd15a22b3c18085d7155e422c4e082f9117206e4075872506d22b1424a8e7d157111fe18c84d888f706e4392445d859a151c54a845d059a151c178898c88bb0b342a38a0b0602153c7fb43d39d760f4c2264455859a015e02b88fa889b1024859444780d6174a220c40f0976378a21dc0b51f9d10ce20485d2883b242c230890e86070c0c18280cc8767174422c439f82520e7a166c3b3000e0b342bc89030bae17e415585e905920bfc71e441b881a1056218842f068e065a206c40b00d6065c1a7843487cf14142e68503032e10c2187c3b1061e0ed21f0ca6908be296a1e2c8f708be23d21d9c2cd11a904760e1811d028d0d8e2b683c4837b0c7c2a181bc859b0d8c16683b2837b0fb47c081bd1ba50f161ac8d78859b081c2f4831f0a860b34033822486c70d8c1d9c16110390dd62f4837886c7001c2bc83e706c626141ba845b08be0f144c143758a86001c2bc83631326261410383b307ce261c2be857b07c2150c1038571063e14ec20684ab06ea06ea206c48b091a0e5479943c5840e17a42b4831f0a860f12201c87108be218a1f3c2070bd20f9c1bc881c87cf0f841b182ff132626144c4849b0e15015608f805487c3081c162437585b601a43f64363840e17a42b4831f0a860dd2003c007074a0f841b1854b040e03ec4c843e1800e0e941f083630a96214a1f0c363040e17a42b4831f0a863cf41bac2ab03a20dd20b9c10302e50ece20285e9059612742e783b287a3127455f43c581361c74217812305aa269419490068767175c803835f08821acc658400d83920032139c4af04e50e8e2528e72873f046c018439d88be216a1bfc58f0b1a03321bac2d5200e36044d24363874a001c2f4820706f2262a169c41105a50d86081812c86bb14e4145c01513ce038c043905484db11946bc42338a46126424e8a66838f116c82f41a1824a20ba0ccc4a50341049e2c285870199038e81389e6814f029c16740ab810a02aa00ac127010e00540718961060e0ac47a88dd11312125417a83230c960d72071c2f1024d005609380e3002a0664235815305e225840bbd0d102ed0666119812682ef16040524153896a1d1a093c17702a6049c00a80e3038e09b417e8caf130a0c8c2ed8087096e0662136c153024e0054259809904d9071e0bb812701c6021c14586d10e02000419181c68517005417d8153024e12cc136c46b0512226c1ce897282ef049c4c54153903a049e093828b02a6005426a80e3024a376404386d10e0231247ae857913c1054e1b18014824f049c1458015105e212c04381b9106e05dc6ec810f04da3b744248153046e3aec7d38fe8824f005409382f906e90a2e00a82f7051609e609282790e390a2e0718087109a20dc40885730f4a2142093c2f90fe9038e09380e312c207a62f2819585620c1c164412785e2038e00a812703d20d841ba828b06fe25843b48195002a049c0f4836105160c8c071437f88ba04946f480870e2e1af41b289dd13b6343c6ed89d886eb22841b2889a85170a241bf837509660a2c1cec08712c2261c3b489850bca05542028fc5092a09ca1bfc28b12e50dd6145889a86c300541b1885306c220721b1c84d13160d944ef4195832a389a144c4091bd23d042548f3483d30a240f4845b002a08cc23382f112c226442a5837486bb0bc444d4289807e07a600a836308ce0d7422d80e3802a0a240f485e506ea0e9400380e31e790de615582ca86eb021c6d485db130a0d960928dd883d3021c7d081e91b510a26093808714122a344568a7f13be262c0dc85e505ee25141448e651c9213b21b1c81d10a621341b0c0870a960bdc7e3881086bb116c00a846b109a0054429854b0966021c7fa8846868b075c0184343851a0a4c066433f817203240e542ed896a1842093c2f505f20bb479e898a80ab049c02a432584b60b2a176c2f9002a207465782ed010e26147fa83239f562622190c7311b750c261128d6704410bbe1128221008a359a176c01501320be440e41f9806a0c9204dc5cd03f102668258481023e11ac0e2843509de13a402483af090e026202bc54711f9005600a809b1305))) (q (q (ReplayFast.packedGroup 6 0x20a20fac49703e91376204902f1d75136627c873689a3357c28f44cf869609d2265c9311f822792263c01514c5088e6ea90d704463a5a1e0c3d90a65016e27c805a8767172c1d942738bc609ca0c1c4630305066e013819a80230f04008422b8b9608aa147c32d051d12fe01b8eae875f13f41d744bd88163faa18dc463098d0b5e1cd831a8337007416b40118336004225dc2ab207d12de41c845f10750f4e048804b1e7104ce2268393019204cc1e9422b8ba208ac7a044478bc2111a0b0d07b02c112d62e98ce1085630721acc3590869111e16a8446826f02f409b44b394e2117c531416182c20d72251ca431b5100ce254819100661842144ca4305121dfa11cca3f0a8e28e2100c201047111f62f082e4880b101424e847c847308e40f34249849221ba24fc46308be269a0b2c5f902c906e60dc8b8a892736d46b944819ca21fa455a416982d21242113c791044d0556042815516a510762ec841c863f3a9c54f8ab4854b116c15d40a7814e1204003831f0a8614642e782a5105d1206053800700d9112e2ff85fb147910762ed89ec845712a4115861087d30d2c156839e872f119c203822f032e3932074c5bd083d029e003896080db0bc4145401b8b0200fc23580a4800f029c00380e905560fa400d85e505920c341cb806d08390e5e18f8543072d10767648852882702e414f43eb84ee089a074c0070036029c03683eb01d10fde2ec8aa287d715fc2c085e5063e150c28c87b10b9e0334174c30d0591029e17480a68753356c2c48390874f402c096439d8bca426414082ce872f15fc2c082998f620332044c4130881006e04482990036001c1cb907b01d10e5e6ec839d089610b4084439580d610ba16fc4811ef50226003808905be152442783e913190b7e003801b063e150c4c8839510a5022614c80070a8617a410389f309f202241fb89a48113001c14c907b074e02247648007074e006c0448852847b21ec43041a3865207b2074c9910a922632044c00707d2150c14c80071342146427e831f20f6419c02d845b08d208f4018851f0bd6173c6be82ff067a02240748549152a297453b86830f5503a600d8990811317c400d8007053241ec2a1851900b611a42e78ec7040613c418f82df034639f4066849500d208a404480e9076a26441bb8549152a39dc548423d8a86147c18f8067009608a40a3859d047a0bd4176431380d6040a181c14109cd0a6600d80a780da029a111c4fd09fe0e7a0b2c5fb1259029e7658900812f0c4c20e406d800e150c731401b800e029c010800700da025c00d85431e5e0c7c4d0806b0ff6040e0cb871c814f025c003811900da150c05385b102060a640b2849305ba112c11142dd81920f6c1cb42238a860c7c2d88299093d059600d831f0a8626840358f2f0751040e0368543014e3ba42d88097194e13bc23587fa8037006c16e40a7800e025c036811907da0fcc1f582230896150c4d08f2f063e41b4018825b00d614646d585c705fa0c0c0538303021a0b3c0b282030199029e08180a687530c7c27c82a8844701b41f6800702320f742a189030bf21cfc44488f30752230204bc0070232150c174809704450a46839859a8447001c036811905d23d5424985430a3e36ac82e8045052216c411183eb20b10a4600385430a3201b408c8f55092636ac6ee8285052234543e883db20d20bfc275848b036e2b3434242918a86001c17482910532147c03681191eaa124c82e80450896034c18f83eb019a126440e449f85fa0c0c83440599342147c6d58058893307040a344938a8636ac1b44489a0ae3742243c4fb186111ee432845d97062c8c5db901917d10dbe2ba8158860b0c14162406d800e01b41b7844b8a86268418f82ab0a3e146415f84fd073e3072220c5eb0d710fde194851687d30c7c2a1839585560a921b7c9930bae001c2a1851909f6419c4c782ff1f723fba177cfbd07290ba6003836f0a860b8628c85cf05d10b7618f85430a3e14641a982a680db001c08c806d0a860b741f481cd07ee0b847d3851f0a320bbc2e690670406110417b82f101e6415c7998095091a21945f48b8317fa05ec3fa444180da20721f4c06d0ff50ba62e3844085c30b741b7800705d20b821d7c3490a2d0ba61fb854313420c7c02d81ed1a4a145a170c0070bd60c7c2a1805b0a2e0d241a8825b0881094618f85430a3e0d2412842dd80da001c2a18477069a147a036c00707d20d441a4831f0a86112c4d0803104b60a9403682dd08da046428c85c720ce15a417482170a8636ac16e85b114b211b41d782e104c211565b3892e85d308a40a7829905d1112e00383e906920d441b7831f04b6150c28c85cd0b8e0372220c2cb0592268481e44018b8e0f2e2e785cd01b90b7618f85431e5e0d341e5851709fe065a036c00705ba119c03642dd800e0dbc18f854305ba016c28b834906a226846ba81ec80b713f402d42dd800e0dbc2f5831f0a860fa41a4835104b610044d08ec70062080c6e884131aea2fd482b83db207613ec16e4401863e001c1f4834906a2096c1b78543134240fa1f4c007073b150c28f437b87e20fa4066436f9eaa001a176c0b90192073a01fc5e5061a0bb2003c015090e1174003803f04f2262a04cc2f501310b361ce88688483217422f886a800f001c52d82cd14d2117c20080871316) (ReplayFast.packedGroup 6 0x1764441417582c20bc4070806d02ea001c0c587011d0a17dc2d985b71bb2043c6e7885c884313cc293417580da1894225806d01c205d41b9c47301f908e62fb8da90e0e16ec2ff84510dc2149c51040e185e203820dcc3db077903860b081b9047228cc03680070c023bdc6d4867f09b616e429b85d901c2378452088bd05fe396211cc1b900da14f429b8083800e17dc3808ef70da208e42ff8a3b144e0dcc0418a18837305842b881b909b601b40038e850bee16cc2db85db0c361ab46ec810f08422a8c3e484ec8ae306e4036818b0e01136e03680070556062c3808e850bee16cc2db861b0c021ab43289083035f108445a8aa71442136c555418b8d561b442ff818b035d06e603681d1037210fe21f853a837306e4225c06d000e08e43808e850bee112c2db85db0c361ab46ec810f0c4a10845514239800e1b442ff85fb1446062c22841b980da18940bac00703723a142fb85db1546062c0ba41b9800e1c0438386d10c3a17fc2d981b906e628e47e0893883731c0436881b90b6617fc11c8a3883731c0436885ff0e121b3c00382ab0372420c22841b9943a22940dc8a128a7b378407d820320ae3ccc6f6453b827600fc254830b1b46024a21fc5e5055600fc2548e53087e024c1728ab320c911be27284f6845708ac2378561057e17240c38f4086e717dc1c682d1067a327c34f8039003a011c1b9821489cb17f42ff89cc87bf20cc40783df106106be2fe85bd0842286a04ec4a9087e06bc04e896c8473285c51a8a2504721392284c45b08ae0eea26ec2630865133e27d81e70a4512963668fc083b70d0479581da889310b41a6441387da0ee43a7819c879307240ef406380c601b46d6835c872b155482e43738b9e0afa1a6c2330a410c9e22d8d791f4d0af602286371ece3372157c2bb039613ba156c509082509be094839480c709bc031835c850331ec10f426f85e216b414580130b21014e0298372844f35841408354834f0d4c26740b38c82012c1e4832b09de13ac1ab8143034e1294239406385ee0bc411384fb00c60afc2e885cb055a0abc2f04063844e13ec2d6806305ee0bc40598d5b077a151c1f58c5d079e0f6c10f864109d502ce02582bd044e13ec05985ad00c60bdc17c82f106560d5c1d5826f0c8213bc275814308e611241d3426f89f609bc2c9800303fa079a137c4fb187617142a54227816616b417b82f10aae0d5419382bf0a8a1482059c5ad00c60bdc17882270166155c696834d06a60d2c13a82bf085607c41cf85d30b8217b41378532844f16b403182f7064e0afc0f88226864f0bdc17885cf055a152c05b84dc86233d8c1dc41f1824a10b432081f08573031c193857085030d6c2e3823480c7018c2d241a187720edc56980f10571018e17b8063057e0bc42e585d10b9e0ab415785e681c7184c38d83b880c70d7414085ad034238dc178831105ee0be4036850d1b56004c1a8834901c614f408a803103aa14ec8158c1300c62c84320821d10cd018e01b80628a77021c2d6806d1b56150c22d853a8a7b13ec18881cd08ee3ec4199854b04ee219a140c5ad0342049411181290236155c1848c4d0b2214f4140800281ef3d8c14f80f70771068617881a10b4e16420d0c1a1057e0abc15685cf0b96174417882f70bcf0a2c2f0cdab0aa2004c61d856b0a9601142e2c277043d06860d085a58b5a16420d0c2f105ee16b40d0828b09f6004c02583571f6a0cac2d245c1819602e4001829f03ba087a2d6c2f10b4f41ec14544dd87d630ec11041f18e3613ba0f5c5d109b900160f5800503e115162838235846a15122d2c3bd0196152a2a3c0b701721662209c59104c602f42a343eb84ee0a7a113c22705020faa113c5990826089a0a8c06902a1168e03485a18392053a2cec5f9197d165e5568aa518962aa210ac2150add15ae009828704f902d606380b50ad515f62e68d2d00d515ee2b78587048915c626684ea8a9300b42a4456d818e02d414f456b853e42fa2a6c38f089906262e181890061152e12280028a930e3c84745478a0e03142cc4545871615ba29fcf1109190d8e2ff8a3a84db11941368ce106c50ca6232826d06520d8a29ece3704c514ee6848872879b0f341fc4539879e124a169cf0b05a600c2299c159077914b62ad85188a4b215478b884e8a47004c1438d5a874f012c1d3452180960d6a28dc7ad0f3a1e1c3a9873b0fbe1e8a19dce13067513de20e8da8846700b400f812c80c7018c056c0ad03dd08361198523041a2a1a26ec5cf067506662f5846903310e66153825b1d050cfe84e8399191e0cfc7bf43d59ba60fb426e82bb1a850e4e27b8f170872149201ec03f0a3612a404983d5072600f4016816c8a370c1c09d4517807e16342c782670a9a033226ec3ed034e3e02248c40909ba0cac24842a99bfe0b5415444cb802a264a1aec9e30bf6258417b86d10de20d7405384ca86bb20bc1ae896111ca1de403c451399c602541f784ee8a07435c74b8dd5022e048c15344f58bb611846d443df87be169a168c7010e061b5416841bf88d2374c1f686351f0207240df81a6893f11a424f44ed88d209ca271c95308be255a23ec4f908f912ae4c2845f1305127e0e28dd287af285450b893507ae169a24bc49f132e11844cd419f8aaa0ebc0cf863907aa0b6c1cc81c109563dfa03cc0790b9e)) (q (ReplayFast.packedGroup 6 0x39e0218083001201b40de845b14b20fb46e980e703e207140e481d1012a104a073c2f901fa039a0f2c03f03c9020e004806d0556020c00a822d0bd6101c26a826d0596116c218872f08b6120c6a8832684db17ac13642cb9486001c137cef704c736a411ac5d9152908b60de806d0106116c11a8009002a21345218007045a1724217833d1c86324c548422d80da020c0de845b046a0aac11682ca846b0744092843108160d62116c45b00da07fc1558dd90e5e120a0f8c45b102a12dc1c18403059a139c180822d092a33220dec06d001200540d2c5370469020e00a806d1bb20aac17c8009000e020c2f581a506f207fc10181b501ee116c7d8848903b506d62f582ab03a2378409b905702ba0a8c018833508b1020e004801500da0be40038537037a06d404141bd8a6e290c0f883e109664004536870f0e2a313c36386d904de0e4c0de8a4683e314dc25141b580da002417c8015148614dc0da800703e2098c1f084b314da1c3c38a8c4f0dba1b641378f171cde12541bb8747012509be52790c514b9098e0368015001208d600384a283e301b400a8009000e116c25141b5800e08e20d7c4af08d240420b7c77f02af1c5c6d4864f0d5e16dc2ec81ae827b05bc1564051826e003a004c04300da0aac6ec82f902ae07c40da85eb046a04a408d8051027a01ec04080b1076a3374004423585560be46ec8331066617ac11a80810ace05741d38047077106d60f8815700da0aac17c82f11bb2005402181b50252046c1378227094a098c0ff81e706123a4c2d585a9043e184c1da42ad898611ea11ac3b50762011c6b041f182ae01b46ec82ab05e2005400381f10bd608d4094811b080e3a0c26d85071466062c22d8ee0846b01b40f885eb02ae0aac17c82f11bb20054021833306f20ab411a43318e360022156c5cd04060ccc1c78dd10c2a415c3bd8de2846b40cc80f85752151089e6ec811b0252098c15582f905e210242a482ad073d07c60368dd9036a04a400a82ab05e2010c0038577046a00bc0ff82cb0b9207c41138ee0846b01b46ec81b5023604a400a826f04c6010c17c82f1000e15f4018901f0a9a0cac217822788b628cc106c5371b5106d60ab806d002a001c29b83bb0271020e1dd808282af01b46ec810f05560be417880150086001c0e88125022a0cc42468537036a137413184a5046a07fc0f3835b07ba00e41f6822714b20b141db85f705fe0ddc38086ab09c608340ab44e38902165a1adce9306b60ec226ec02906b620aa252c263046a00c2246c1d10556378407d813703fe098c0ae41b5802a0bc4021806d0556376417c81d1024a04541988a330a6e06d401381ff094a001c152848c836b0054178804300da0aac6ec82f903a2049408a826f036900262d48009045106d61c78537066228cc003803105b21e0c0da82a5091a12962d48009044112361818238854b3fc40dd82c4847329646d441b58aea14dc8578a3302e6001c0f982c3047216a400487b1001608a40ef813f036a12546d4859d09c508e629b8a33021e08e418184cd054a36a2181c30309d508e629b8a5904710e3e62e8ca305890cc65b982630b261724859838f00620ab60ff81e7047e07c616280e19e66415c246404382c201b402180e108b60cc400a82ad03e10cbe014850b1d050ab62038431023604a41558e83085e0ab419784f30a1509be09b90671a5907c6198806d0086376409484f30e5e01b4070845b00860be41988dd905e204a408d84a5002a09bc2ab8fa709ba07c410182290ada0a7c7f884c8894b10246f5908f09e60a1a241c11b025200c4670826e866301b41b2804382c2010a124c5c30a16306a0edc4c9218613a2021c043002a16420baca6108be29ba07fc56d1d02343400781e681c717941858d0480870bc4036800701c20cc42d3824108b6376417c8333046605d451981db047a04b407f85cd01a2132424a82490096010c2ab80e304060892124c6d10e4209244418abf107d092630d86d70da21c8478b888110b2218c1a08d4e81ff40cc07f854a847b041c22041db946608f47e3881282eb01b46ec810f05560be400380e10662169c120845b02ea306c30684f1047a204c24181db1f8d090620184b7102a092412084a51c39169e03681d10662376408a82ad0b4e152c0ff8557044a088403483ea8b4f080c13b8f3e83b717e42ff85bd1432076c513459385ca10fe0ff82ca866310fc070845b00da0be42c983bb066200fc25784c88663001c11e88130662153c36885fd1079164e2f2845b0ac218947d6443f81c201b421f81d10bca116c1558dd9022a169c6f080fb03fe31742c980810c1e396a2d3c5e50b4e098c2c985d3005e32222d3c00700fe02043c5856f09e20b2c0f985a50bb241dc29345a58f92117c3e6459384c600c43c1856f0a7b162c122443f83a20be421f862514b103860b082f100da038400a80071bb2049429e80f79486062a071c0e301ee08a22b8c0510a1600c42e9842b105514f603680e11bb2049408d8129002a001c15582ad1d0614dc2fb87010da23bdc2ff884089e707fc26ec557061101461a3878300a1112e2258da889b7393c26e40e185f20382225c5d90bb621aa070c16101c105d615583bf057d0386178817501c201b4003844b1466062e77b818b1b51112e0ba80e100da001c0418ef70317) (ReplayFast.packedGroup 6 0x3a7c28e8efd105613f401d81d1022a00c201dc065077600e6043844a806b3ce40238039012a0ec405c8f2c804b0014008800905e20aac2f2824f005e088c6ec810f05f2001c19e804b1a4a009401a855510521ec403c85cd012a02047338e55076a1f2c1ee80372146116422d8495007617dc74285b71b9e1f2201dc7010e121aac367842509ae1f1a01bc07d0f8611b45f58c19184e2e145ff825519a100d600480051bb2001c008802f05e20aac2f2824f004a04541a4804b067a038c111810f05f200d401b8515054e01ec0588793053e002c3aa90031e9d00de2f285d3083214ec71b9065006100d66ec811501f607fc01880c5092638da012c3491bb2012c15580e30bca088c17c83a7025a1454012830905920c3401a806d0afe0a6201ac2230736143423983bb1832309c0ec8035042e039461780d5170900d660c850d04522c946c1808317fd00be0088009000a0be41788dd9005e147477e85cd09fa00d40e8811500621f6c28d4035801200141788011005e3bf428e80351bb20aac17c80370075010e07082c88077290c003803b01ee116c7d881db0e1e1254627852480770eec106403789fa04cc01b402f8022002400282f1006a3764155802f024a012c52180071afa0e542ea85eb047236a425981751c8e116c27384950b3900be0028dd905f230a400480051bb2012c00882f1006a0aac17c834b023610b4099802f1486001c4148e8300763e9c0c5403b80863fc41e682ae806b004400480051bb20aac17c82f10bca038c01a8e9f0a3a4264186818d0c8600ec0e88115005d00ee0088009000a0bc401a8dd90bca0aac0718e9f21320c340c686430efe3bf428e82f90076018c032c5cd00ca016a036c5cd0bca1104032c477078214e43da8c8c80c7001c020c3bb089500ee27e80378a360e7a01ac005055600242f28ce11bb2012c00882f105f20d5c670804b023610ac09985d3005f146c1534011801200146ec82ab05f20bc400390c9002613ec6d68d2500960044111802f0b9217542f285eb006a045425281ff03ce08fc01b8143058a370407081b30e8e28cc81a8da8806f08fc2e08598806b012c23983bb06660efc10a854b07560eb41c380b7018e0ae466e813c805f012c805843f094900466ec801300960bc40088125022a3ed41c7852280230aac6ec801309f612d42f2804b1b5a432417c8c29044e0d2c1cf8533017233742e0400585e20be4004835d2192004c017834906a209d4111839b09f634946d68dab0abe018c286806d057e045425281d5013a0db47a1858902e60044020800500d2086c22b84cf098208fc066400586ba0db41a890c9094a07541cd8d251b56157c2868037189a07f410c8d5b07560eb421b8457029e3b3406c80cf00ea001401d803516362c0c4a1403b96c60c5c5b04005800a195c32d86590cd618bc3118df900ca095401d807280cb2de40328b0680eb01d46018317180901d600286570cb218f4311807501aa185c58f407596a204045a340379b5a133c11f80ac8023178c21b860308d231fc0a1844305d615b45698cc1043e313405a8011006e00d45858b1716322c3c58e8b0104ca01d201acd9f006a185c31086230c7a18b4039825704a604045e5403796c22d945a78b69168a2c0413287888023001432b865b0cd600443178255007601cc0508230800b07bc00280371605004633586bf1bf22de45be801116b502d605a8bed1792301c5af8b151746302c269817b03f102d605a80d517e2020c58f40b596b2020c582409d86ba0024009802f06a24324036834904ea0afc08a810f0446018c04e841d06ba0d4486484a51b56150c19e84fb016a0eac1d6838d1d2600cc0f3860b0432139c52c85f716ce1c0435586b7084a253449b8895129e343c4a840b58b12162c6d690c91ab6313405a8069015902d60ce80cd02a60fea056c281029d02761ae8009005e088c6d5854300c6116c236809d08dd020e25f8037015901b6004835d2192004c017834906a209d41118dab0a8613ec03182bf074e0efc2f183bb09ca178c27b402f85e200ba019cce11d4100be004835d09f6004c864806305f200bc2f1803300da0fa42158f4280db012c27d90c91f6a3274151856a8067178c15f85d1046e09f42c48158805f00241ae8dad09f6004c8648063005e069c15f8125085610b42e980330c16010e1f180c9099100ce1ae8dad083a36ac2a18fa70bee1c1c30e83df106900be004835d0026018c7da8c9d005e0afc025853d0a4500be1ae800900263ed461d8c9d02fa36b427d90c900c617442e5827d0ad60cac0258045016a087c0b682eb04ee31ec0af814720fe00cc7d6847502f21fca004c16105e2002403682ab0106039c021802f004e0cba017cdd9023604a417c85eb055606f401780fc837b17ac155843f0061010e021806d0012020c07381bd05f20aac0df81f11bb21124119833304920cfa0dec2f901ce020c004806d037a11dc0f8c2ab1bb208cc199834d049208f479c80470259072e00c84dc837b039c03680fb03fe080c0de8dd9022a06d20dec06d0556002404180e701f607fc12481d10bd6010c2bf83c30f0a358426e820306f60ec2073c0430106002403680e705f206f422d822d07da07c46e982bb04f2406c0e5422d86ca3e9a0f8c2f9055617941e381ff1bb203f6094811b0ae1)))) (q (q (q (ReplayFast.packedGroup 6 0x9c002891508be248201bc07d004e00dc28e807909fe13f40028dd903a2045406a80e500a100de1788041013a01f40138095014e027c03a8dd903a202d422d8037069200ec7fe8a5907da037415d810100bd00ee0e880051bc201dc81190090ea2053a01bc0a700fa025404e8027000a027c03a8dd9016a043c08a81d102ca0aac7da8e69183a35f401b84bb065a00ec0d890010e1e1c5c62786af019e23a41e8808280eb029c04a807d013a010403a80b308b60eec7d8863507a902ce01380050166027a03acc291bb101061788095000a156c0cd809d00fa009c053824b00ea14b41a485cd01ee376425d80d50fb6010207bc095013e001429685cd00fa029c05a845b08820eea05ac005004e02ce0b28ef480eb0a740b28e6900161c3c46788bf00ea233204ec0051b56156c692809f05e236ac19e809500fa029c04e83510b5202cc6ec8577016a0376013845b01ba29646f0905708ad03761818dd30a26072406c83b4816b043c01380051cea1c0435584250f3e1592059c07d0bae17e404a80a71b520eec2f581071bb1027e01380051205027603e84fb012a3ed480f8c091bb1025603e836500f300143fd406d804e001440640659e021112027c7ff0fd22002017c5e501ed00ae27d806c804f0be417880790af200bc027806500f215fc07d84d50b020aac03985e5000a12ec74480dd004e376420782f70ae61e14276809d00560fc4187402b800a013c017807900ca135407d857f0976160415580731d12179406e8dd9005605b401382f71c5215cc207878509da0274087809f014e1dfc059870f0dba025423180b511dd025646180951221027e3bf80a702ad0276207810f0056411c12883f11cda048422d816e80cb01e404e82f7002a01e4027802f0b020aac03980051bb2049403280ff1c520844013857f08da296408d8613169a027a08dc0051c5200bc0278dd9024a296423680790b0200140a78ce3194e027e5b388c080cb00bc0278dd9024a01e42c0800501fe084404f8065208d01e600a804f023601e427c80fb0a5e146203cc02f0236013c6ec81250556074408a82f7002a179427c806d0a3a160c6be8079049e38dc242847c8243184c671814e8237046c00a409f9bb204942f282ab000a0df406e809f2079046e027802f01fe00146ec81d1022a03942964101817a082406a40e78bb60fda072c1e1054e02f41084035854e0b92017c02f006a013c07280150bca0aac27c84d9024100d601a80ff000a03941999012806b03fc017804f05563a0c20381e101cd00be178802f0b0203940028035066603fc108809d9eaa005201ac02f0af2039402785e5005e160400280ff042232ec2158efd002900be17b804f0bca0394017810102360aac096810f006a3eb400280a7013a36a42db85db1b9e242a01ac02f009e0dcc072804f02360aac2f2802f020204b409482331912174c1a68034825b08cc28083bf1e1d046e17b811b005e0394002829d215e317409684711f5a2d9c3fb412d809e0aac2f28101023631742c180e5215e00bc1198005007a32242e9852b053a029c00587f6825313e4090c3a70a39046e02783750201041e27d83a70025040602780e5005e0ccc2f282ab000a03fc81e82c881ff013c2f28378805f0bdc00a80e5009e0aac07f8109005e37f42158d54805f0394094811b009e1794155810109b600ba080c0e5009e0aac2f281010ba60a3c28e4101809e001420040ff809e0aac2f280e50852174c002829d0252046c07f85011ede37f42238c5f074a157403d800b0e9103fe0728005009e10a42f282ab01b903f626f82670616184207bc30d059d039e0028247202503966ec804f85e2013a06ac115024200c2067c8c50fd2230a062c58b0b12033205bc7f710161ff42b18802816b2424491892917a62322059c893112222340c1888a815b17f4050404f86ba160c02740a18682390a04ac913012a241204ec0a70bfe17ec2288a22809f0a2c1ae8573000a013a04ac8eb0ac62432041c917111e247c483815511d901f600288e480f3394c28b8583007901d66278e1c80e71794174406d80661472032c115024208ac2548e5302820a9c275851d075642cc0498db1091d018e1538828808f152c0658532808707fc101854a807717242e3851d21663ed4143403786563db2017c1330f061132012c3a90656356a00ec18f04d613ba008c47304d1002600f801d0b16162412283910add001617b8161001200141558dd905e20be4008802f004a00dc28e85cd0b8e13f401a83790406010a01bc025001200bc1118011000a0aac17c82f11bb2001c02583490076045403180470aaa1ec403c8369012a01fc3e58036808f0d2402580070082011c2e687db054d018e08a80fb00ee07fc0da40478096001c02081a514b212cc0ba80470b92164c03e80811c66169424783dd092a1bba023c04b0fb642cc01883ad016607fc07f821e808314dc52184a3200212cc0ba8fc70b3a127449f403b801200bc1a480051bb2012c012822300220be41788361025a041c01d855510521ec415e8d7506d2419c04a887d1f6211dc0708d9b055900ee00480051bb2012c01282f10076145483390231b0e1df201dc025001200146ec802f0446012c17c812d020e0bc40088a43000e40cc0204025801200bc1118011000a376400385e5004a) (ReplayFast.packedGroup 6 0x237427d8041086500d601b801901d204bc00e8323014e029406980e9003204bc00e80a5006e029c72780350b8e20a447088d911ba17ec23080ec814b03a4158801d006e00640978039014e43240098dad06a60d2c46c88dd08c217dc37f8c4f014a041c121857d032e00c4173810c814b23748648035008317942ef88e2803b03a400c812f006e029c2358041003a0a24090813b0b0200fc3a580a4827703b438a870f0dc2313c09d412180420bf2076c0391b51007600e82fc8083006423580e9056201040398176808300dc0748019025e04840208353069603b44db8039014e36a438a870f0dc2313c09d85551342433c189413b8072238446c88e3072623f2020c0ed1c9e074c02040ed81da36aa01ac2b1006901661588307073900be01083530696109c2c085e504b6174c27f8515042200bc2bf821300b216c201ac4091e6e10cc6e3803509fa0d4c0a44063a192004c243814080830d4c1a5813d06260bbc1538063008204ea090ce9f024105266f58de5032e11d209ec16b092104ee158846b08121244253816905ce079c10485a11d1104be233813c81bf389c06f411183fe044201ec1ff07010076009834b06a64324189846b047600f4083801d1cd5041e27d836f0add03b6864846b0b5202cc2774019806e029c00c80ed019f12ac080408381061c042fb85b31f65006601b80ed095600dc076803900320bcc05381070bee033c3804107806e03b401c8013067a029c2fb870101071aac04140ed8002006201ecdab0b560982015c4b9081e34946f140198032007e01b881c8033007c015803701d2029c00c803d1f5e03b41b88101807203fe2ca8da881db26dc073cda90bb2263201ec03d01ce01964db803900c9039e24984af07b210f200cc01f005600dc05380e70032296423680391b5217ec2628afa803303a42f28037014e0f0c2bf801911ba235c47083cb0bf6147419e831a81cf00ac00f80e9006e029c01f803d0afe06bc00c814901a700e404ac9b71b5100661ca85550202006416d40398bb617644d5401f806e029c00f8faf1dee08d409c401f812a0bfc015803701d2029c00f80e70bd6064c56680390be61c54387861d189e181c4978fc1153500e65668da90bae17644e2401f812a00ac01b80a701da14dc255801f0a3a03fc19c82e305f9007e01b80d3005602540768537014e00e41ca8555003e01140808ddd029a12640a38d0d09c20bbc24580ff959a36a201cc33d007103b602d851d1a4a10f4256903a812b00ac01b80e9014e025407380c11f5e039c77b8dd10562290c13140e7895614dc09c40c180b6147204ac02b006e03a4053833d01a63ed464e81591ba2030415880ff1486116c6d4861b1dee16dc356841f14c501962558da8807312ac032402b8056039c04a801301d2029c6928fb108ee03b41838009089e00e2076c0370056039c23b8fb10026349404a812f039a05f407480a701da112c5718ad702fe2b6a076c44f00120ac46e84095806e039c0158013067a029c7d880ed0e021aac04a85bd04dd039e074803701ce041c18382fc820f039c0158013067a13ec6d580e9006e029c6928fb5027636b40aa81070ba2352c6f141078bd63b1c60d8219043614cc17681068277432480981531d8e17441588de3204606ea073c02b027603a42f2857300260cf40be84fb1b5600dc69280d31f6a32740ae8a5908da039c0af85d10ad601140a6415f867a03a42f2855b01ce3ed401b80e3058e091410c845481cf03a405382b10ba60ffc0438da91c62039a0aecdd105620ecc25c8008827700ac27d80131b5603a4053815d067a156c09d82b11ba2055652c815482bb36b48239013058a03a20a9ca5900c9052646b845f11b100ae009833d006e03a4053802b05fa0c1c0a4815f006e00ac17e814902a636b407483070562004c27d8d25067a029c2f58c1b0ba614cc1ff84ad0a1203b438086ab0129054e01b88d4829300ac009803701a60cf46d580e9014e0c1c0a4815920a611a407b414981d20ac40098fb5006e034c6d5855b029212ac0748dab002600dc0698fb50562156c0a4802b060e054a0a4c4fb219205742348045016605220afc3bb02a900ae01b802b05f904ee02182c4805703a41588013193a00dc19e80a71ba205642f2813b0055056625581558a6e17dc38086ab012a16f46d4415380260cf401b80a700cb235c46c806511c505061a9834b073104ce85a8de91bd60cac099413d880e37142cf9039069610ba096c55b05c104a62a89096824b0b4c01885d106d61162090c4010a39046e1e5851c81bf395c203846501be1102083c147043e0b0425a410184524174022851e81ff053485180452049016e234805a81ef086c0a640ed9cea3a144e240e9806e258206ec7070c3a1c0435583d701ba287454f8a2881cb289454f8a2a81bb1c1c30e8204819f153c4ba40b5930e3f0c4c6405184b20142049c3f50bfa17fc57a886d145901861c68061077a0f6c0648092816707041e4409f8ea203b40a5409d871a0ef42a383cf0339025620f8ef714c5020e07486d08013004c27d8fb5193a162c00482450a4501462e984330afa14cc12180cb000500de17b82f9004e01f415580370bd213e40288dd90a3a338403a80d500ef04dc1d0407584163d6a028c07d012a00dc2f481291bb1010680d87508077)) (q (ReplayFast.packedGroup 6 0x744c5402983fe3b1a00ec029003a001447940299302007600e8095000e00a40318005004e0d94036809701063bdc48a406d86ca07441788027000a000c6f080fb204609fc8048007003e01bc22d814e80c7007404a80070006018c191805280c700a400e80950006001c01d859f1b8a0d7c24a88d5099601662fc870b0da20bfc18086df1ba20b1415881f3040e14a44bd40539dee132a01dcfaf003d00a600e8095039a20740028dd90fde0bdc08790af0e8202ac3fb401d812a007401d8029000600541b289928077007404a80070052014c46a802700a2245401d808280a7007400180050995013e4d189b9015a271201ec03f018900a600e806d1039007601e8095003a0d946ec810f05ee0bc400285f9000e180432887f70fde1fe40428301030a06dc031401d812a00f46ec810f000a17e400380031dee186c387845b0d5a1b7400e804f00a200a416b8c92809f02546ec810f05ee0bc400287f9009e183405b401d807a025417b82f11bb20aac02c81d1022a00742808d69055201d401883370af5007604a803d00b2014400382f1000a000c2fc86d10e423bdc22d83550ab2014c00e82d7187a2afc7218439123901466f0805104fe03ea02cc5f90c361ab404a803d1bb2043c155800500b217a428085d307fe1ffc1a0842280b30254003880901421ffa01ec8d5012a001c77b845b00b200f400180a3103a02944e180cb05fe1c2c24a8321130a3cec4c340a5800e037c2fc86d10e421b7c77b85d7131e26341c98984814717e404a80071dee116c02c803d000604cc40e80cb01a5016604a803d000e17e430d86d700b2029c0518ef70562029405c82b1000e3bdc6e882ff0e16125422d8f83082210f46bd84e6814f235c86288e081470254003803d0bf2186c36b80591dee116c30180a3040e02942e880a70955028e04a8007007a17e430d86d700b2001c77b845b0c0612ac05a85a30ba2205c06890a3092a12b406080a280b32084862898e807b235404a805901ba207407180071dee116c15885f9131a1da4721833d085e10d42e6840b007a065a071c5f901c6270a02cc8d5012a001c77b800301ba0ac405285f9000e0ac430180591ba2038e17f905481bb17e4838897281a725cc4c3889b080a2612065c3290b3d0306385820304f502d67638dd1016a09fc0ff812b047a415c8048457029e019c42b40b989563bda05acec71ba2052c13f9008814f034412681fb058902961038ec709550256472800512c1024e06381de81070d04041401f9dee007c04184c681133bdc781897f0a9e1c0202cc98b09563bdc02c407381e20fe2031c70b038e3bda02cc9af132a27144d1801f07c90146013815a803f143400f402f8a0a00ba016c02d0111011e65782de808b001425d4043881608ba020c0b905b900be15b82008057032c1504029923e38b4489401f8682131a001c037000641ec46a401d9402117c5014019800603a401b88d500133d542a88129040e089407783ea8007007c0048003006e029c657811f007200640098de5086a26dc7b840198012000c6578037003202641914019806e00240018caf0072029c00c82f50039006600c80370012000c65780e9014e0bd4014811f1ebe0d4c864825b09f61794071802f0ba500a601c8040803300640048003195e00dc053855b1b5623842fd809901a5006601b8009000632bc01c80a70132046417a8323002315cc00e4009806e20740088009006e12ac0608fae802300240098003006e029c17a897d01cd002600182fb006e002419e800301d2029c00882f51f5e25f46d485d90106267a008c019095620740e28010803b25f46d4401985ea25f419e8047038a03b4008cfb508d2053c0a58045183a00a40d14009802200dc001905b008613ec6d5833d01d2029c7d7801d008e00640158008803b3ebc01c85f70e021aac6d485ff01ba0392008c003008643246d580e9193a3ed482d855b003a00fc00480110952162c2c480c5063a01a408e401d81d2000c82d8037008613ec6d5833d014e006400e804781062082021c2f5000500be21380730b1203140e181508023179400481930021007622d84fb048234947da83a3008d00662ad8fb5193a010c2a580cb04ee0ef410f8067050d000e01b881d003203a401b80a7005e000c00e812f007207a44be8025864636a200ec037014e04bc01c83230069000e00e802f006e006407480a72192004c27d806306a60d2c01c832304b617dc38080030bca10cc2e98025084e01ac12180930da1000e00e802f006e03a400c80630072029c191801306960d4c6d5855b09f6432400180419b523bdc391400384b6014401e85c9032e00c479b810d0a66032c1738002805f006401b846b005e010409982890e2a1b8c4c780b513010106017801d01d2016400e802f006e03a400c80df014e01042fc85fb1531010601c870f189e26444c986f5062e181a01ac9c71b5100be00c90c900260d2c1a9831301d2096c6d5801d0ab600dc27d8111007a0bf200ec01901d200dc053812f00720074191803500820294017809481a7236427a88dc805f1794727813302420bf4017811a814b0c8c52180ec808300dc00c80e9025e00741918039014e43240098dad06a60d2c46c825b0bee1bfc62780410ae60c8c46e85f70dfe313c46c88e31f52182418c83fc8083) (ReplayFast.packedGroup 6 0x1b8402140418082007a021c0070a1a155c01c80a28083047c25e85e90086081c1a78324803f007c17c801c803f0104003850d0956007c4c040418082026400e404186ca2354003801d023e0bd40208043067a0c8c286804d0b6a144436c8707002a3c0a026c007003a047c17a804100860cf419184a0808731640234041864600e42fb870100a2379419e84a0805f009c002805e801b0bdc006400f808617a4007400d801a207200dc09f0299003e1f38f9b0416106a006c8d5009a081c006800f0a820b14829828300da02ec0418314801f0bec00d804d040e001c286801d011a003c0e5807f0122010404b400f803a081c006846b0106010c01789a5017602f41798315001d006e041801a809b000446a82fb00d6003402682950c720072026c2fb11aa0074026807b010220ac1da833d07ba2644054898c809b007401c800d000e013425580831e061c1c370861d014726444c68421015e3c72050c03f0bca03f2046c3ef011a0a4c07c404d809a0034035846b00860c4c0ff8221050a028419e8991131a41f420b40a18a1e10ba035c00100d501b6763806d044901ae17d806b05e600e400380a11cce028c24b8da8814701ac01c8007064617dc38086b7014d02860358e37003901ae003803900d6237446c84610bee1c042a782f311a501ae0358039001a125c00385f70e021b442368afa80d70bec00680070646028c14a80831e061c0436a806b131e39fc19e822901560222035c083003a028c03584091bae0e346e582f30362059c21d81de80d7001c041801d01460a5400684c3009a08a411082f303fe028403582c3082a05147d48c0081470c8c01c800d000e17dc38086d5003a028c15981ff01860884112898f051a39fc19e825f0341028e0038083003a0bcc1918039009a028c2e18149067a316c4c780610b8e0282051c00701060c8c049c0850125028605180a1040615a2026c0670099003617b800c80bf175c2ed8920801b2354000800c8093081c2f58469058a414c62c845301a212bc0fd824c801b0bec00640419ad2049a006c005103a0014003850d001a01041038049003a072c03f809100be025e2558f030e023bcc01a405f8b0e161402f4091800e12ac7818701018e0c14162850f01c2022604286d080ff081c04b858d0b1e017e13380cd0686023407c40498082081c2f485690aa60014006846d003a38dc024805f00fe0a34149821d0112073c0a3812b02620bcc04840939a123c0a048cd0d02da403429f83d281130c141629009029d01fe0068005095601042368553003a38dc02482070bd215a410f8067026201fc103821f00d2073c179861510cd017e00680410aa6001400e8e37009211b410385870b0a017c10f8343060a01fc162812b0111017e10385e90ad200140348067024e04c403f40498082081c04b85e90ad242dc0b68005001a00742c18049043e0a4c1a181cf070a051c09583d302610126034837e8083001400684ab000e14342ab8039003a072c020809100be086c04980490aea02cc7bf8495099a1264628810f098e187c2404093800a00e480d80a501b6427419e84ab18b6263a02fc093014a0bcc02f40a5818e03242cd4093809202cc1528f7e81230014006850d0aae007402080390956001c049821b006a001400384ab008211b417980910b92053c0a68187021e375c042815681230bcc101846d000a010404882b5029e40241644091800a0bcc0ff8203008214340e580a506f602b41c6818901220ed2056c20306f607fc14a8005015a00c40488134815b04ac0a3857503c604d2052c4ab08da14340a7814d035a06a409585210eb6117434f8fa881270bcc04985c9000a0034255850d0aae007402080a50072001c2fb86ff189e0b1417f8cb31b963ea465584ca812715a404940a58072001c01a4093800a00e4003800d095614342ab801d0082072c01a846d052a001410f806900ce04c40ef807f829606ac1624041800e15cc067400d800a00342a9801d0106006c017807f010202f405f8d6a805f11ac02185e907ce01041418089056200bc20685d2811340241038f5b029e01b6033825a8083081c681900d0566040a00dc00706460bcc04440118812170c29a8197068900362868557003a004472a83ed08d6006c2778041001a01b41484011803a14342ab80050072001c19185f70e021adc00880a70126086c10181ff014a00d2053c2f3014d024e0038005052a087c0348067012600d2055cdeb02863792008c007000a0bcc00840a79c9e1dac39a876f0eca343c3b640a5809a0bcc052404d8122048c1a7804c814b01ac20a80a30b8e02940188197020a051c1768e210352372c0b840a5868e0e2c19d40a380d6028415a81170fa60412050c06b006211e41a3838b1c2607aa049c2f301260acc061409380d610540a184bd058a00c40498f330209025e18682c4812b17e4863831720a902162fc85fd1371020e286801480db3954031c0b31ba5012672a83ed071a327c1da8049011a09741b382d902ce077a028c0230da10076036800700c6009c0028051003a000c6ec8807123624ac087836500df38b4488406d80de018a028c063000a0074001806f00a20d94403405180de001c0138005003a000c40382f1122224ac028806d0bae083c493406f800a000c00e88e680db17e41b140638006))) (q (q (ReplayFast.packedGroup 5 0x3e27d838d00ba003c0dc802b02c6004412240238ac202840c8401589f60272004c8d51312001c01180090b0200942bf83c30af20b6c06680151c7e021c40e898d01ea03c42ec8f71029d009601180090af20092004c053001226342ec8991010e001c3688da90de2116c7d78109040a2602012c039000e021c012402380a6010402a8f551b5a001c40e898d004617647d7803480ab014c020800702320c8c7aa89851326226c29b849b0c5501064c98053001201044c84053801a262a028c007020100be367802e808714dc02185f6809f154427c83af1349011e1a4835104b500ee1598180805f126c23f8608803f04fc03984ee802307fc287400f9b960e340dc400d801a1cbc006850d001e1d2c17c836503960072007c00d000a1da2006c00d00f22074006c00f0022009c6f080fb04fe0bc418a8071001a004400780050a1a0be407d8de104fe009c00382f11bb20744079905705363ccc62e81151f2237b400f800b0ab217ac16a820b0249004646a802f001a003c01d80110092011c026c46900c606fa023c50d1322132c020c095131900ee007802f0a1a004423480490b46071424f84ed052e155c80884b1019a080c16290531a1a0882008c00f00463ebc008402f91aa0074007803b005d00a61598028807711a42d180490332008c00381c509da0a5c80884950962033406b835f00b2013c4ca402f801e008c003850d00762602011c0231c4e0e5c159820b1d8d008e657801c801f003c0028023078a003c002802f004e001c6d48ef70bfe0bc4478402386ca003a00fc8cf1192221446388bf1a6a03aa007c00f09560046003850d00a5003e46a80230082007c006800f08d60fb420d8dd31f0207240ce80d91f1a0bf2007c00f0072001c19185f70e02003402082d1067a004404485e505fa3d440fb8fcc8023008c020801f001a0044204820303fe052481885c3071205a41bd40119bd637940a18225043e16bc188400f8046010400f80070bd2081c2a985790ad2003c008845b0125010e044870080472354006801f0a1a008c235841b03fe010c2ab8221044a01a46c382c4808711ac20d81ff05663d6a011c0230646001c01c85f70e0e1874370850d0aae028a011c041003e17a4103856900220c8c00380231b52176c4c24023810a42dc0114011881200440218f4b0a6a065a021c4090022075c15882a88083007c003804101320c8c46c85db0bee1c2436787010d6e026446e811f09420cf40238de507fe07d446d4041803e0104003804301320c8c01c81388087047c25e85e9040e154c04d89a50ad2141402a404191aa02641918007008200e42fb87070c3a) (ReplayFast.packedGroup 4 0xc0078a59000e176c2fb87010d560044236800900a6207407f803b09f6004c6d58eff067a0d240188a9f14c6179480580f70ad100460078a5900a641ec00880070bba17dc38486ff189e00bc4de40118c06014c83d859100a636ac2a18013067a41ec2ee800f14b200442fb87010d562a7c52e40118012014c6d58543001e29641798f1f1f2e403a007c81d00a6140c0014009801a002440e800f08d2004446f805b000600a4084802d025a09cc28e81190035004640e800f001211a400685a30022079400a811913150056026801c80230024007881d08d2004400f801d00230024007881d009211a4016805300b6005a007c8d50012003c40e8053006604640158018801f014c00c8009103a014c0088099038a001c027800f00460094032400f801220740298011013212ac0278007007200540078034802b001c0214011803a014c40e80070012013c01c803f0956004401a8da9002a021201fc46b021100a67aa84d11cc60d440238ec7041614c40f6401b8eb2006a00fc1c5029e052c14b801e802f00a400b8469007e05340a781c504e100fe033803106921472019c03f0afe160406682db07e638fa015cdad033d00960e2802305ea179401e84fb0a8a022c1f7808f1972096c01985d30216044a011c5e5004500462f2819505f9)) (q (ReplayFast.packedGroup 3 0x35415f400b800200dc0018001000a003417c80451bc203ec0ee82f11bb20bdc465802701e60a6c7c8855900ae002a007c2ab00e9002600284d0800f00340008005100d000e0008037000600040138005001a003c08780070011003e6ec80008013246c037892a800700041b28005001a201a000c8d50012000400480030042014a001c00f103a014c0018503095641ec028400f903a002402980030a06003c255808d20f600e400384fb002600f419e85f705f61c0438380610d561b8400b8011002a26b200bc31f134500562558039000e00444d58f1f05fe0b140f985270b7e107c4cb4011953e260a007c98500a6) (ReplayFast.packedGroup 2 0x600044b0400380fa000600080030ed20002001c003004e01da001c005000202fc05e80bb01623a241628027026d0006005800300020aac7f380071eaa13e46188dd90012012c0078030800f000c00082ab00163f9c00380fb0416))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26522 : (runProg 6 (evenMask 217) (s26522,get4 s26522 0) p26522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h54 h60 h64 h75 h82 h94 h96 h100 h119 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u27 := (R u60 (R u32 (R u28 Z1401 28) 32) 60)
  have u26 := (R u60 (R u32 (R u28 Z1407 28) 32) 60)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u30 := (R u94 Z1500 94)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have good : Claims4 f s26522 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4759 u12 12) u20 20),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z947,(R (R Z5522 u36 36) u100 100),Z947,Z947⟩,⟨(R u57 Z2086 57),Z7486,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4893 u12 12),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R Z5688 u36 36) u100 100),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,(R Z2319 u46 46),Z3613⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5135 u20 20) u36 36) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1557 32),Z6716,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u121 Z2544 121),Z3859⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5352 u26 26) u36 36) u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1897,Z7005,Z1897,Z1897⟩,(R u119 Z2860 119),(R Z4356 u27 27)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4789 u12 12) u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1018 u82 82) u92 92),Z5546,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7665,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3351⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4954 u27 27) u36 36) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1233 u96 96),Z5755,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2425,Z3677⟩,⟨⟨Z480,(R Z5164 u20 20),Z480,Z480⟩,⟨Z1659,Z6852,Z1659,Z1659⟩,Z2613,Z3882⟩,⟨⟨(R u7 Z720 7),(R Z5378 u26 26),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1931,(R Z7198 u75 75),Z1931,Z1931⟩,(R (R (R Z2899 u54 54) u55 55) u64 64),(R (R Z4482 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4825 u12 12),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1064,Z5580,Z1064,Z1064⟩,⟨Z2210,Z7810,Z2210,Z2210⟩,Z3425⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5061 u20 20) u36 36) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1378,Z5818,Z1378,Z1378⟩,Z2446,Z3752⟩,⟨⟨Z585,(R (R Z5250 u36 36) u100 100),Z585,Z585⟩,⟨Z1729,Z6898,Z1729,Z1729⟩,Z2663,Z4092⟩,⟨⟨Z791,(R Z5403 u26 26),Z791,Z791⟩,⟨(R u7 Z1986 7),Z7298,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2946 57),Z4552⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4865 u12 12),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1125 u82 82) u118 118),(R (R Z5669 u36 36) u100 100),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,(R u60 Z2248 60),Z3500⟩,⟨⟨(R u7 Z343 7),(R (R Z5084 u20 20) u26 26),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u94 Z1475 94),Z6279,(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2487,Z3789⟩,⟨⟨Z632,(R (R (R (R Z5315 u26 26) u27 27) u36 36) u100 100),Z632,Z632⟩,⟨(R Z1787 u36 36),(R Z6948 u82 82),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2740 u54 54) u55 55),Z4252⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5449 u27 27) u36 36) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2052 u36 36),Z7384,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u121 Z3055 121),Z4660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4763 u12 12) u20 20),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z954,(R (R Z5526 u36 36) u100 100),Z954,Z954⟩,⟨(R u121 Z2115 121),(R Z7508 u82 82),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z3234 u64 64)⟩,⟨⟨Z270,(R (R (R Z4909 u20 20) u36 36) u100 100),Z270,Z270⟩,⟨(R u32 Z1197 32),(R (R Z5693 u36 36) u100 100),(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2336,Z3633⟩,⟨⟨(R u65 Z430 65),(R Z5141 u20 20),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1595,Z6746,Z1595,Z1595⟩,(R u121 Z2551 121),Z3863⟩,⟨⟨Z680,(R (R (R Z5356 u26 26) u36 36) u100 100),Z680,Z680⟩,⟨Z1902,(R Z7051 u75 75),Z1902,Z1902⟩,(R u119 Z2865 119),Z4380⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4794 u12 12) u26 26),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1022 u82 82) u92 92),Z5552,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨Z2166,Z7701,Z2166,Z2166⟩,Z3357⟩,⟨⟨(R u7 Z314 7),(R (R Z4992 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1254 57),Z5767,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2430,Z3696⟩,⟨⟨Z486,(R Z5174 u20 20),Z486,Z486⟩,⟨(R u65 Z1689 65),Z6885,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2637,(R (R Z3986 u12 12) u26 26)⟩,⟨⟨(R u71 Z733 71),(R Z5384 u26 26),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7227 u75 75),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u119 Z2910 119),(R (R Z4494 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4841 u12 12) u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1073,(R (R Z5655 u36 36) u100 100),Z1073,Z1073⟩,Z2221,Z3443⟩,⟨⟨(R u71 Z331 71),(R Z5066 u20 20),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1390 u75 75) u92 92),Z5829,(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,Z2451,Z3758⟩,⟨⟨(R Z594 u75 75),(R (R Z5254 u36 36) u100 100),(R Z594 u75 75),(R Z594 u75 75)⟩,⟨Z1744,(R Z6906 u75 75),Z1744,Z1744⟩,(R u60 Z2671 60),(R Z4124 u20 20)⟩,⟨⟨Z802,(R (R (R Z5419 u27 27) u36 36) u100 100),Z802,Z802⟩,⟨(R u71 Z2007 71),(R Z7308 u82 82),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2956 121),Z4572⟩⟩,⟨⟨⟨Z184,(R Z4870 u12 12),Z184,Z184⟩,⟨(R u7 Z1137 7),(R (R Z5674 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2275,Z3506⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5103 u20 20) u36 36) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1485,Z6587,Z1485,Z1485⟩,(R (R Z2503 u110 110) u128 128),Z3805⟩,⟨⟨Z641,(R (R Z5320 u26 26) u27 27),Z641,Z641⟩,⟨Z1791,(R Z6956 u82 82),Z1791,Z1791⟩,(R u119 Z2758 119),(R (R (R Z4268 u26 26) u36 36) u100 100)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z5458 u27 27),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2059,Z7392,Z2059,Z2059⟩,(R u121 Z3059 121),Z4708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4772 u12 12) u36 36) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z966,(R (R Z5531 u36 36) u100 100),Z966,Z966⟩,⟨(R u121 Z2123 121),(R Z7520 u82 82),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z292,(R Z4914 u20 20),Z292,Z292⟩,⟨Z1215,(R (R Z5698 u36 36) u100 100),Z1215,Z1215⟩,(R (R Z2346 u110 110) u125 125),Z3647⟩,⟨⟨Z447,(R Z5151 u20 20),Z447,Z447⟩,⟨(R Z1601 u96 96),Z6770,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R (R Z2581 u54 54) u58 58),Z3874⟩,⟨⟨(R u94 Z692 94),(R (R (R Z5360 u26 26) u36 36) u100 100),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1919,Z7143,Z1919,Z1919⟩,(R u119 Z2872 119),Z4404⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4802 u12 12) u27 27),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,Z5562,Z1046,Z1046⟩,⟨(R (R Z2185 u110 110) u122 122),Z7730,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3378⟩,⟨⟨(R u71 Z318 71),(R (R Z4999 u36 36) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1274 121),Z5791,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2434,Z3715⟩,⟨⟨Z491,(R (R (R Z5210 u27 27) u36 36) u100 100),Z491,Z491⟩,⟨(R u65 Z1698 65),Z6889,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2649,(R Z4038 u12 12)⟩,⟨⟨(R u71 Z746 71),(R Z5390 u26 26),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7262 u75 75),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R Z2930 u118 118) u128 128),(R (R Z4512 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4845 u12 12) u36 36) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R (R Z5659 u36 36) u100 100),Z1077,Z1077⟩,(R Z2237 u75 75),Z3458⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5073 u20 20) u26 26) u27 27),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1447,Z5856,Z1447,Z1447⟩,Z2459,Z3763⟩,⟨⟨(R Z598 u92 92),Z5270,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1757,Z6920,Z1757,Z1757⟩,Z2696,Z4200⟩,⟨⟨(R Z809 u96 96),(R Z5425 u27 27),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u71 Z2016 71),Z7328,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2963 121),Z4612⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z4875 u12 12),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u71 Z1158 71),(R (R Z5679 u36 36) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2291 u124 124),Z3524⟩,⟨⟨(R u71 Z367 71),(R Z5114 u20 20),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6647,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,Z2507,Z3827⟩,⟨⟨Z649,(R (R Z5326 u26 26) u27 27),Z649,Z649⟩,⟨(R Z1815 u100 100),Z6973,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u119 Z2852 119),(R Z4290 u26 26)⟩,⟨⟨(R (R Z890 u20 20) u26 26),(R Z5483 u27 27),(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨Z2072,Z7423,Z2072,Z2072⟩,(R u60 (R u28 Z3080 28) 60),(R (R Z4735 u12 12) u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4784 u12 12) u26 26) u27 27),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1003,Z5541,Z1003,Z1003⟩,⟨Z2131,(R Z7562 u82 82),Z2131,Z2131⟩,Z3326⟩,⟨⟨Z296,(R Z4938 u26 26),Z296,Z296⟩,⟨Z1227,(R (R Z5704 u36 36) u100 100),Z1227,Z1227⟩,Z2404,Z3663⟩,⟨⟨Z473,(R Z5158 u20 20),Z473,Z473⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z6799 u82 82),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R (R (R Z2608 u82 82) u118 118) u122 122),Z3878⟩,⟨⟨(R u7 Z710 7),(R Z5374 u26 26),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1923,(R Z7173 u75 75),Z1923,Z1923⟩,(R u119 Z2876 119),(R (R Z4469 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4816 u12 12),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1054,Z5574,Z1054,Z1054⟩,⟨Z2194,Z7792,Z2194,Z2194⟩,Z3388⟩,⟨⟨(R u71 Z322 71),Z5042,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),Z5802,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2439,Z3737⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z5229,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u65 Z1704 65),Z6894,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u119 Z2656 119),Z4068⟩,⟨⟨(R u32 Z774 32),(R Z5396 u26 26),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7288 u75 75),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u57 Z2941 57),Z4528⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4858 u12 12),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5665 u36 36) u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R Z2241 u75 75),Z3489⟩,⟨⟨(R u7 Z339 7),(R (R Z5079 u20 20) u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1469 u30 30),Z6095,(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R (R Z2477 u46 46) u64 64),Z3780⟩,⟨⟨Z621,Z5285,Z621,Z621⟩,⟨(R Z1761 u100 100),Z6934,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2716 u100 100) u124 124),Z4228⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5445 u27 27) u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z7366,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,(R u60 (R u57 Z3020 57) 60),Z4638⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4883 u12 12),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5683 u36 36) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2295,Z3589⟩,⟨⟨Z386,(R (R (R Z5130 u20 20) u36 36) u100 100),Z386,Z386⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6691,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R u121 Z2535 121),Z3831⟩,⟨⟨Z653,(R Z5333 u26 26),Z653,Z653⟩,⟨Z1873,Z6987,Z1873,Z1873⟩,(R u119 Z2856 119),(R (R (R Z4324 u27 27) u36 36) u100 100)⟩,⟨⟨(R (R Z941 u20 20) u27 27),(R Z5500 u27 27),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R Z2079 u100 100),Z7470,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4754 u12 12) u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4760 u12 12) u20 20),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z948,(R (R Z5523 u36 36) u100 100),Z948,Z948⟩,⟨(R u57 Z2089 57),(R Z7501 u82 82),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3211⟩,⟨⟨Z247,(R Z4897 u12 12),Z247,Z247⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R Z5689 u36 36) u100 100),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,(R Z2320 u46 46),Z3615⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5137 u20 20) u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1590,(R Z6717 u82 82),Z1590,Z1590⟩,(R u121 Z2547 121),Z3860⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5353 u26 26) u36 36) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1898,Z7031,Z1898,Z1898⟩,(R u119 Z2862 119),(R Z4358 u27 27)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4791 u12 12) u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1019 u82 82),Z5547,(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7674,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3352⟩,⟨⟨(R u7 Z306 7),(R (R Z4967 u36 36) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1234 u96 96),Z5756,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2426,Z3689⟩,⟨⟨Z481,(R Z5165 u20 20),Z481,Z481⟩,⟨(R u1 Z1663 1),Z6878,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2623,Z3883⟩,⟨⟨(R u7 Z722 7),(R Z5381 u26 26),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1937,(R (R Z7203 u75 75) u82 82),Z1937,Z1937⟩,(R (R (R Z2900 u54 54) u55 55) u64 64),(R (R Z4484 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4838 u12 12) u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1067,Z5583,Z1067,Z1067⟩,⟨Z2216,Z7815,Z2216,Z2216⟩,Z3427⟩,⟨⟨(R u71 Z328 71),(R Z5063 u20 20),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1385,Z5820,Z1385,Z1385⟩,Z2448,Z3754⟩,⟨⟨Z587,(R (R Z5251 u36 36) u100 100),Z587,Z587⟩,⟨Z1732,Z6899,Z1732,Z1732⟩,Z2666,Z4108⟩,⟨⟨Z795,(R Z5407 u26 26),Z795,Z795⟩,⟨(R u7 Z1990 7),Z7301,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2947 57),Z4556⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z4867 u12 12),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1129,(R (R Z5671 u36 36) u100 100),Z1129,Z1129⟩,(R u60 Z2254 60),Z3501⟩,⟨⟨(R u7 Z344 7),(R (R Z5087 u20 20) u26 26),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 Z1476 94),Z6335,(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2489,Z3799⟩,⟨⟨Z635,(R (R Z5316 u26 26) u27 27),Z635,Z635⟩,⟨(R Z1788 u36 36),(R Z6950 u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2741 u54 54) u55 55),(R (R Z4254 u26 26) u27 27)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5450 u27 27) u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2053 u36 36),Z7386,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u121 Z3056 121),Z4672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4764 u12 12) u20 20),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z958,(R (R Z5527 u36 36) u100 100),Z958,Z958⟩,⟨(R u121 Z2117 121),(R Z7509 u82 82),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u119 Z3254 119)⟩,⟨⟨Z288,(R Z4910 u20 20),Z288,Z288⟩,⟨(R Z1205 u20 20),(R (R Z5694 u36 36) u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R Z2342 u110 110) u125 125),Z3642⟩,⟨⟨(R u65 Z431 65),(R Z5148 u20 20),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1597,(R (R Z6750 u75 75) u82 82),Z1597,Z1597⟩,Z2556,Z3866⟩,⟨⟨(R u94 Z681 94),(R (R (R Z5357 u26 26) u36 36) u100 100),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1903,Z7064,Z1903,Z1903⟩,(R u119 Z2866 119),Z4392⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4795 u12 12) u26 26),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,Z5556,Z1023,Z1023⟩,⟨Z2171,Z7719,Z2171,Z2171⟩,Z3359⟩,⟨⟨(R u7 Z315 7),(R (R Z4995 u36 36) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1265 121),Z5769,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2431,Z3708⟩,⟨⟨Z487,(R Z5182 u20 20),Z487,Z487⟩,⟨(R u65 Z1692 65),Z6886,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2643,(R (R Z3988 u12 12) u26 26)⟩,⟨⟨(R u71 Z739 71),(R Z5385 u26 26),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1951,(R Z7234 u75 75),Z1951,Z1951⟩,(R u119 Z2911 119),(R (R Z4496 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4842 u12 12) u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1074,(R (R Z5656 u36 36) u100 100),Z1074,Z1074⟩,Z2223,Z3445⟩,⟨⟨(R u71 Z332 71),(R Z5067 u20 20),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1391 u75 75) u92 92),Z5831,(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,Z2452,Z3759⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R (R Z5255 u36 36) u100 100),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨Z1746,(R Z6913 u75 75),Z1746,Z1746⟩,(R u60 Z2677 60),(R (R Z4128 u20 20) u26 26)⟩,⟨⟨(R Z805 u96 96),(R Z5421 u27 27),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u71 Z2010 71),(R Z7309 u82 82),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2957 121),Z4596⟩⟩,⟨⟨⟨Z188,(R Z4871 u12 12),Z188,Z188⟩,⟨(R u7 Z1141 7),(R (R Z5675 u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2281,Z3517⟩,⟨⟨(R u71 Z364 71),(R Z5105 u20 20),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1487,Z6611,Z1487,Z1487⟩,(R (R Z2504 u110 110) u128 128),Z3806⟩,⟨⟨Z644,(R (R Z5321 u26 26) u27 27),Z644,Z644⟩,⟨Z1805,(R Z6957 u82 82),Z1805,Z1805⟩,(R u119 Z2761 119),(R Z4280 u26 26)⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R Z5461 u27 27),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2064,Z7393,Z2064,Z2064⟩,(R u121 Z3060 121),Z4712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4774 u12 12),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z968,Z5532,Z968,Z968⟩,⟨(R u121 Z2125 121),(R Z7535 u82 82),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3318⟩,⟨⟨Z293,(R Z4915 u20 20),Z293,Z293⟩,⟨Z1220,(R (R Z5699 u36 36) u100 100),Z1220,Z1220⟩,(R Z2347 u125 125),Z3649⟩,⟨⟨Z467,(R Z5153 u20 20),Z467,Z467⟩,⟨(R Z1602 u96 96),Z6775,(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R (R Z2582 u54 54) u58 58),Z3875⟩,⟨⟨(R Z700 u110 110),(R (R (R Z5362 u26 26) u36 36) u100 100),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1920,Z7158,Z1920,Z1920⟩,(R u119 Z2873 119),Z4408⟩⟩,⟨⟨⟨Z35,(R (R Z4806 u12 12) u27 27),Z35,Z35⟩,⟨Z1047,Z5565,Z1047,Z1047⟩,⟨(R (R Z2187 u110 110) u122 122),Z7774,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3382⟩,⟨⟨(R u71 Z319 71),Z5015,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),Z5793,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2435,Z3722⟩,⟨⟨Z492,(R (R Z5223 u36 36) u100 100),Z492,Z492⟩,⟨(R u65 Z1700 65),Z6890,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u119 Z2651 119),Z4056⟩,⟨⟨(R u71 Z751 71),(R Z5391 u26 26),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1973 u118 118),(R Z7270 u75 75),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z2938 57),Z4516⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4846 u12 12) u36 36) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R (R Z5660 u36 36) u100 100),Z1079,Z1079⟩,(R Z2238 u75 75),Z3469⟩,⟨⟨(R u7 Z336 7),(R (R Z5074 u20 20) u26 26),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1459,Z6031,Z1459,Z1459⟩,Z2463,Z3775⟩,⟨⟨Z599,Z5276,Z599,Z599⟩,⟨Z1758,Z6926,Z1758,Z1758⟩,Z2699,(R (R Z4208 u36 36) u100 100)⟩,⟨⟨(R Z810 u96 96),(R Z5426 u27 27),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u71 Z2018 71),Z7337,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4624⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4876 u12 12),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5680 u36 36) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2292 u100 100) u124 124),Z3531⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5127 u20 20) u36 36) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6659,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,(R u57 Z2509 57),Z3828⟩,⟨⟨Z650,(R (R (R Z5328 u26 26) u36 36) u100 100),Z650,Z650⟩,⟨(R Z1816 u100 100),Z6976,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u119 Z2853 119),(R Z4312 u26 26)⟩,⟨⟨Z917,(R Z5485 u27 27),Z917,Z917⟩,⟨Z2076,Z7428,Z2076,Z2076⟩,(R u60 (R u28 Z3081 28) 60),(R (R Z4736 u12 12) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4785 u12 12) u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1006,Z5543,Z1006,Z1006⟩,⟨Z2136,Z7627,Z2136,Z2136⟩,Z3327⟩,⟨⟨Z297,(R (R (R Z4940 u26 26) u36 36) u100 100),Z297,Z297⟩,⟨(R Z1229 u96 96),(R (R Z5706 u36 36) u100 100),(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2407,Z3670⟩,⟨⟨Z476,(R Z5159 u20 20),Z476,Z476⟩,⟨(R u32 Z1614 32),(R Z6802 u82 82),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R (R Z2610 u82 82) u122 122),Z3879⟩,⟨⟨(R u7 Z714 7),(R Z5375 u26 26),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1924,(R Z7179 u75 75),Z1924,Z1924⟩,(R u119 Z2877 119),(R (R Z4471 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4817 u12 12),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1056,Z5576,Z1056,Z1056⟩,⟨Z2196,Z7794,Z2196,Z2196⟩,Z3390⟩,⟨⟨(R u71 Z324 71),Z5044,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1282,Z5808,Z1282,Z1282⟩,Z2440,Z3738⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z5247 u36 36) u100 100),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1706,Z6895,Z1706,Z1706⟩,(R u119 Z2657 119),(R (R Z4076 u36 36) u100 100)⟩,⟨⟨(R Z780 u12 12),(R Z5397 u26 26),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1977,(R Z7293 u82 82),Z1977,Z1977⟩,(R u57 Z2942 57),Z4536⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4862 u12 12),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u94 Z1104 94),(R (R Z5666 u36 36) u100 100),(R u94 Z1104 94),(R u94 Z1104 94)⟩,Z2242,Z3491⟩,⟨⟨(R u7 Z340 7),(R (R Z5080 u20 20) u26 26),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1470 u30 30),Z6155,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R Z2478 u46 46) u64 64),Z3782⟩,⟨⟨Z625,Z5287,Z625,Z625⟩,⟨(R Z1762 u100 100),Z6935,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2717 u100 100) u124 124),Z4236⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5446 u27 27) u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z7367,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,(R u60 (R u57 Z3021 57) 60),Z4648⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4886 u12 12),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5684 u36 36) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2310,Z3591⟩,⟨⟨Z387,(R (R (R Z5132 u20 20) u36 36) u100 100),Z387,Z387⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6695,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,(R u121 Z2538 121),Z3833⟩,⟨⟨Z654,(R Z5335 u26 26),Z654,Z654⟩,⟨Z1879,Z6988,Z1879,Z1879⟩,(R u119 Z2857 119),(R Z4328 u27 27)⟩,⟨⟨(R (R Z942 u20 20) u27 27),(R Z5502 u27 27),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R Z2081 u100 100),Z7475,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u62 (R u57 Z3129 57) 62),(R (R (R (R Z4756 u12 12) u20 20) u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4761 u12 12) u20 20),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z950,(R (R Z5524 u36 36) u100 100),Z950,Z950⟩,⟨(R u57 Z2095 57),(R Z7503 u82 82),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3232 u55 55) u64 64)⟩,⟨⟨Z267,(R Z4904 u20 20),Z267,Z267⟩,⟨Z1182,(R (R Z5690 u36 36) u100 100),Z1182,Z1182⟩,Z2332,Z3619⟩,⟨⟨(R u65 Z421 65),(R Z5138 u20 20),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1591,Z6719,Z1591,Z1591⟩,(R u121 Z2548 121),Z3861⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5354 u26 26) u36 36) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1899,Z7032,Z1899,Z1899⟩,(R u119 Z2863 119),(R Z4360 u27 27)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4792 u12 12) u26 26),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1020 u82 82) u92 92),Z5548,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7682,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3353⟩,⟨⟨(R u7 Z309 7),Z4969,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1235,Z5760,Z1235,Z1235⟩,Z2428,Z3690⟩,⟨⟨Z482,(R Z5171 u20 20),Z482,Z482⟩,⟨(R u1 Z1666 1),Z6879,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2634 u55 55),Z3885⟩,⟨⟨(R u7 Z723 7),(R Z5382 u26 26),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z7204 u75 75) u82 82),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R Z4488 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4839 u12 12) u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1070,(R (R Z5653 u36 36) u100 100),Z1070,Z1070⟩,⟨Z2217,Z7838,Z2217,Z2217⟩,Z3428⟩,⟨⟨(R u71 Z329 71),(R Z5064 u20 20),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1388 u75 75) u92 92),Z5823,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,Z2449,Z3756⟩,⟨⟨Z590,(R (R Z5252 u36 36) u100 100),Z590,Z590⟩,⟨(R Z1735 u36 36),(R (R Z6903 u75 75) u82 82),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2667,Z4112⟩,⟨⟨Z797,(R Z5411 u26 26),Z797,Z797⟩,⟨(R u7 Z1992 7),Z7303,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u57 Z2948 57) u58 58),Z4560⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z4868 u12 12),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u7 Z1132 7),(R (R Z5672 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2269,Z3503⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z5090 u20 20) u27 27) u36 36) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u94 Z1478 94),(R Z6387 u82 82),(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2498,Z3801⟩,⟨⟨Z637,(R (R Z5317 u26 26) u27 27),Z637,Z637⟩,⟨(R Z1789 u36 36),(R Z6954 u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2744 u54 54),(R Z4260 u26 26)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5451 u27 27) u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2055 u36 36),Z7388,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u121 Z3057 121),Z4692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4767 u12 12) u20 20),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z961,(R (R Z5528 u36 36) u100 100),Z961,Z961⟩,⟨(R u121 Z2119 121),(R Z7510 u82 82),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u119 Z3255 119)⟩,⟨⟨Z289,(R Z4911 u20 20),Z289,Z289⟩,⟨Z1209,(R (R Z5695 u36 36) u100 100),Z1209,Z1209⟩,(R (R Z2344 u110 110) u125 125),Z3644⟩,⟨⟨(R Z436 u75 75),(R Z5149 u20 20),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1598,(R Z6760 u75 75),Z1598,Z1598⟩,Z2560,Z3868⟩,⟨⟨(R u94 Z684 94),(R (R (R Z5358 u26 26) u36 36) u100 100),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1905,Z7066,Z1905,Z1905⟩,(R u119 Z2868 119),Z4396⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4798 u12 12) u26 26),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,Z5559,Z1032,Z1032⟩,⟨Z2177,Z7727,Z2177,Z2177⟩,Z3373⟩,⟨⟨(R u7 Z316 7),(R (R Z4996 u36 36) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1270 121),Z5773,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2432,Z3710⟩,⟨⟨Z488,(R Z5189 u20 20),Z488,Z488⟩,⟨(R u65 Z1694 65),(R Z6887 u82 82),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u119 Z2645 119),(R (R Z3990 u12 12) u27 27)⟩,⟨⟨(R u71 Z740 71),(R Z5387 u26 26),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1957,(R Z7244 u75 75),Z1957,Z1957⟩,(R u119 Z2914 119),(R (R Z4500 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R (R Z4843 u12 12) u36 36) u100 100),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1075,(R (R Z5657 u36 36) u100 100),Z1075,Z1075⟩,Z2232,Z3449⟩,⟨⟨(R u71 Z333 71),(R Z5068 u20 20),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1392 u75 75) u92 92),Z5834,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,Z2453,Z3760⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z5268,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨Z1755,Z6917,Z1755,Z1755⟩,(R (R Z2689 u20 20) u36 36),(R (R (R Z4144 u20 20) u36 36) u100 100)⟩,⟨⟨(R Z807 u96 96),(R Z5423 u27 27),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u71 Z2012 71),(R Z7311 u82 82),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2961 121),Z4604⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4872 u12 12),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1143 7),(R (R Z5676 u36 36) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2289 u100 100) u124 124),Z3519⟩,⟨⟨(R u71 Z365 71),(R Z5106 u20 20),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1490,Z6623,Z1490,Z1490⟩,(R Z2505 u128 128),Z3823⟩,⟨⟨Z646,(R (R Z5322 u26 26) u27 27),Z646,Z646⟩,⟨(R Z1813 u100 100),Z6967,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2764,(R Z4284 u26 26)⟩,⟨⟨(R Z887 u20 20),(R Z5476 u27 27),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2070,(R Z7399 u82 82),Z2070,Z2070⟩,(R Z3069 u124 124),Z4720⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4775 u12 12),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,Z5535,Z969,Z969⟩,⟨(R u121 Z2126 121),(R Z7553 u82 82),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3321⟩,⟨⟨Z294,Z4927,Z294,Z294⟩,⟨Z1221,(R (R Z5701 u36 36) u100 100),Z1221,Z1221⟩,Z2401,Z3651⟩,⟨⟨Z469,(R Z5156 u20 20),Z469,Z469⟩,⟨(R Z1603 u96 96),(R Z6794 u82 82),(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2589,Z3876⟩,⟨⟨Z705,(R Z5372 u26 26),Z705,Z705⟩,⟨Z1921,Z7167,Z1921,Z1921⟩,(R u119 Z2874 119),Z4412⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4810 u12 12) u27 27),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,Z5569,Z1049,Z1049⟩,⟨(R (R Z2188 u110 110) u122 122),Z7783,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3385⟩,⟨⟨(R u71 Z320 71),Z5016,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),Z5795,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2437,Z3733⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z5224,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u65 Z1701 65),Z6892,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u119 Z2652 119),(R Z4060 u26 26)⟩,⟨⟨(R Z754 u75 75),(R Z5392 u26 26),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7279 u75 75),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u57 Z2939 57),Z4520⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4848 u12 12) u36 36) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R (R Z5663 u36 36) u100 100),Z1082,Z1082⟩,(R Z2239 u75 75),Z3471⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z5076 u20 20) u26 26) u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1461,Z6043,Z1461,Z1461⟩,Z2472,Z3776⟩,⟨⟨Z609,Z5282,Z609,Z609⟩,⟨(R Z1759 u100 100),Z6928,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2705,Z4216⟩,⟨⟨Z811,(R (R (R Z5443 u27 27) u36 36) u100 100),Z811,Z811⟩,⟨(R u119 (R u71 Z2019 71) 119),Z7344,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,Z3018,Z4630⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4880 u12 12),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5681 u36 36) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2293 u100 100) u124 124),Z3545⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5128 u20 20) u36 36) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6675,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R u57 Z2512 57),Z3829⟩,⟨⟨Z651,(R Z5330 u26 26),Z651,Z651⟩,⟨Z1817,Z6978,Z1817,Z1817⟩,(R u119 Z2854 119),(R Z4316 u27 27)⟩,⟨⟨(R (R Z938 u20 20) u27 27),(R Z5487 u27 27),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R Z2077 u100 100),Z7440,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u60 (R u28 Z3091 28) 60),(R (R (R Z4739 u12 12) u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4787 u12 12) u26 26) u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1015,Z5544,Z1015,Z1015⟩,⟨Z2138,Z7639,Z2138,Z2138⟩,Z3335⟩,⟨⟨Z298,(R Z4946 u26 26),Z298,Z298⟩,⟨(R Z1230 u96 96),Z5722,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2413,Z3672⟩,⟨⟨Z477,(R Z5160 u20 20),Z477,Z477⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z6803 u82 82),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R (R (R Z2611 u82 82) u118 118) u122 122),Z3880⟩,⟨⟨(R u7 Z716 7),(R Z5376 u26 26),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1925,(R Z7184 u75 75),Z1925,Z1925⟩,Z2878,(R (R Z4472 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4818 u12 12),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1058,Z5577,Z1058,Z1058⟩,⟨Z2198,Z7801,Z2198,Z2198⟩,Z3422⟩,⟨⟨(R u71 Z325 71),Z5050,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u94 Z1320 94),Z5810,(R u94 Z1320 94),(R u94 Z1320 94)⟩,Z2441,Z3739⟩,⟨⟨(R Z519 u27 27),(R (R Z5248 u36 36) u100 100),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1712,Z6896,Z1712,Z1712⟩,(R u119 Z2658 119),Z4084⟩,⟨⟨Z785,(R Z5400 u26 26),Z785,Z785⟩,⟨(R u7 Z1981 7),Z7294,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2943 57),Z4542⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4863 u12 12),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u94 Z1110 94),(R (R Z5667 u36 36) u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,Z2243,Z3495⟩,⟨⟨(R u7 Z341 7),(R (R Z5081 u20 20) u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1471 u30 30),(R Z6219 u75 75),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R (R Z2480 u46 46) u64 64),Z3784⟩,⟨⟨Z626,Z5304,Z626,Z626⟩,⟨(R Z1764 u100 100),Z6942,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R Z2718 u100 100) u124 124),Z4242⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5447 u27 27) u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2030,Z7368,Z2030,Z2030⟩,(R u57 Z3029 57),Z4652⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4888 u12 12),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R Z5686 u36 36) u100 100),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,(R Z2316 u46 46),Z3594⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5133 u20 20) u36 36) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u94 Z1547 94) u96 96),Z6703,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,(R u121 Z2541 121),Z3854⟩,⟨⟨Z657,(R Z5336 u26 26),Z657,Z657⟩,⟨Z1885,Z6989,Z1885,Z1885⟩,(R u119 Z2858 119),(R Z4336 u27 27)⟩,⟨⟨Z944,(R Z5503 u27 27),Z944,Z944⟩,⟨(R Z2082 u100 100),Z7483,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4757 u12 12) u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4762 u12 12) u20 20),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z952,(R (R Z5525 u36 36) u100 100),Z952,Z952⟩,⟨(R u121 Z2112 121),(R Z7507 u82 82),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z3233 u55 55) u64 64)⟩,⟨⟨Z268,(R Z4907 u20 20),Z268,Z268⟩,⟨(R u32 Z1191 32),(R (R Z5692 u36 36) u100 100),(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2334,Z3620⟩,⟨⟨(R u65 Z422 65),(R Z5139 u20 20),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1592,Z6720,Z1592,Z1592⟩,(R u121 Z2550 121),Z3862⟩,⟨⟨Z679,(R (R (R Z5355 u26 26) u36 36) u100 100),Z679,Z679⟩,⟨Z1900,(R Z7049 u75 75),Z1900,Z1900⟩,(R u119 Z2864 119),(R (R Z4376 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4793 u12 12) u26 26),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1021 u92 92),Z5550,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2164,Z7683,Z2164,Z2164⟩,Z3355⟩,⟨⟨(R u7 Z312 7),(R (R Z4991 u36 36) u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u57 Z1253 57),Z5763,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2429,Z3691⟩,⟨⟨Z484,(R Z5172 u20 20),Z484,Z484⟩,⟨(R u1 Z1672 1),(R Z6884 u75 75),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2635 u55 55),(R (R Z3927 u36 36) u100 100)⟩,⟨⟨(R u7 Z725 7),(R Z5383 u26 26),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z7211 u75 75) u82 82),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R Z2904 u54 54) u64 64),(R (R Z4492 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4840 u12 12) u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1072,(R (R Z5654 u36 36) u100 100),Z1072,Z1072⟩,⟨Z2220,Z7849,Z2220,Z2220⟩,Z3430⟩,⟨⟨(R u71 Z330 71),(R Z5065 u20 20),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1389 u92 92),Z5828,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2450,Z3757⟩,⟨⟨(R (R Z593 u75 75) u92 92),(R (R Z5253 u36 36) u100 100),(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨Z1743,(R Z6905 u75 75),Z1743,Z1743⟩,(R u60 Z2668 60),Z4120⟩,⟨⟨Z799,(R Z5414 u26 26),Z799,Z799⟩,⟨(R u7 Z1995 7),Z7305,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2955 121),Z4564⟩⟩,⟨⟨⟨Z181,(R Z4869 u12 12),Z181,Z181⟩,⟨(R u7 Z1135 7),(R (R Z5673 u36 36) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2272,Z3505⟩,⟨⟨(R u71 Z362 71),(R (R Z5096 u20 20) u27 27),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 Z1481 94),Z6479,(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R (R Z2501 u110 110) u128 128),Z3803⟩,⟨⟨Z638,(R (R Z5319 u26 26) u27 27),Z638,Z638⟩,⟨(R Z1790 u36 36),(R Z6955 u82 82),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u119 Z2757 119),(R (R (R Z4266 u26 26) u36 36) u100 100)⟩,⟨⟨(R Z859 u82 82),(R (R (R Z5453 u27 27) u36 36) u100 100),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z2058,Z7390,Z2058,Z2058⟩,(R u121 Z3058 121),Z4696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4769 u12 12) u27 27),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z964,(R (R Z5529 u36 36) u100 100),Z964,Z964⟩,⟨(R u121 Z2121 121),(R Z7518 u82 82),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u119 Z3257 119)⟩,⟨⟨Z291,(R Z4912 u20 20),Z291,Z291⟩,⟨Z1212,(R (R Z5697 u36 36) u100 100),Z1212,Z1212⟩,(R (R Z2345 u110 110) u125 125),Z3645⟩,⟨⟨Z440,(R Z5150 u20 20),Z440,Z440⟩,⟨(R Z1600 u96 96),(R Z6765 u82 82),(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2576,Z3873⟩,⟨⟨Z689,(R (R (R Z5359 u26 26) u36 36) u100 100),Z689,Z689⟩,⟨Z1914,Z7078,Z1914,Z1914⟩,(R u119 Z2869 119),Z4400⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z4801 u12 12) u27 27) u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,Z5561,Z1044,Z1044⟩,⟨(R (R Z2183 u110 110) u122 122),Z7728,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3375⟩,⟨⟨(R u7 Z317 7),(R (R Z4997 u36 36) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1271 121),Z5774,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2433,Z3713⟩,⟨⟨Z489,(R (R (R Z5196 u26 26) u36 36) u100 100),Z489,Z489⟩,⟨(R u65 Z1695 65),Z6888,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u119 Z2646 119),(R (R (R Z4004 u12 12) u36 36) u100 100)⟩,⟨⟨(R u71 Z745 71),(R Z5389 u26 26),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1963,(R Z7261 u75 75),Z1963,Z1963⟩,Z2923,(R (R Z4504 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4844 u12 12) u36 36) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R (R Z5658 u36 36) u100 100),Z1076,Z1076⟩,Z2236,Z3456⟩,⟨⟨Z334,(R Z5072 u20 20),Z334,Z334⟩,⟨(R Z1393 u75 75),Z5838,(R Z1393 u75 75),(R Z1393 u75 75)⟩,Z2454,Z3762⟩,⟨⟨(R (R Z597 u75 75) u92 92),Z5269,(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨Z1756,(R Z6918 u82 82),Z1756,Z1756⟩,Z2693,(R Z4180 u20 20)⟩,⟨⟨(R Z808 u96 96),(R Z5424 u27 27),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z7316 u82 82),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,(R u121 Z2962 121),Z4610⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4873 u12 12),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u7 Z1146 7),(R (R Z5677 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2290 u100 100),Z3521⟩,⟨⟨(R u71 Z366 71),(R Z5108 u20 20),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1499 u125 125),Z6639,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2506 u110 110) u128 128),Z3826⟩,⟨⟨Z647,(R (R Z5323 u26 26) u27 27),Z647,Z647⟩,⟨(R Z1814 u100 100),Z6971,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z2770 u118 118) u125 125),(R Z4288 u26 26)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5478 u27 27),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2071,Z7419,Z2071,Z2071⟩,(R u60 Z3079 60),(R (R Z4733 u12 12) u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4777 u12 12),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1002,Z5539,Z1002,Z1002⟩,⟨(R u121 Z2128 121),(R Z7561 u82 82),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3322⟩,⟨⟨Z295,(R (R Z4937 u26 26) u27 27),Z295,Z295⟩,⟨Z1224,(R (R Z5702 u36 36) u100 100),Z1224,Z1224⟩,Z2402,Z3661⟩,⟨⟨Z470,(R Z5157 u20 20),Z470,Z470⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z6795 u82 82),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R (R Z2607 u118 118) u122 122),Z3877⟩,⟨⟨(R u7 Z707 7),(R Z5373 u26 26),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1922,Z7168,Z1922,Z1922⟩,(R u119 Z2875 119),Z4420⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4814 u12 12) u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1050,Z5572,Z1050,Z1050⟩,⟨Z2189,Z7791,Z2189,Z2189⟩,Z3386⟩,⟨⟨(R u71 Z321 71),Z5026,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),Z5796,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2438,Z3735⟩,⟨⟨(R Z515 u12 12),Z5225,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1703 65),Z6893,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2655,(R Z4064 u27 27)⟩,⟨⟨Z758,(R Z5393 u26 26),Z758,Z758⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7287 u75 75),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u57 Z2940 57),Z4524⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4856 u12 12),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R (R Z5664 u36 36) u100 100),Z1088,Z1088⟩,(R Z2240 u75 75),Z3488⟩,⟨⟨(R u7 Z338 7),(R (R Z5078 u20 20) u26 26),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1464,Z6087,Z1464,Z1464⟩,(R (R Z2475 u46 46) u64 64),Z3778⟩,⟨⟨Z620,Z5284,Z620,Z620⟩,⟨(R Z1760 u100 100),Z6930,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2713 u100 100) u124 124),Z4224⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5444 u27 27) u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2021 71),Z7349,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u60 (R u57 Z3019 57) 60),Z4636⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4882 u12 12),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R Z5682 u36 36) u100 100),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,(R (R Z2294 u100 100) u124 124),Z3550⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5129 u20 20) u36 36) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6683,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,(R u57 Z2518 57),Z3830⟩,⟨⟨Z652,(R Z5332 u26 26),Z652,Z652⟩,⟨Z1871,Z6980,Z1871,Z1871⟩,(R u119 Z2855 119),(R (R (R Z4322 u27 27) u36 36) u100 100)⟩,⟨⟨(R Z940 u20 20),(R Z5498 u27 27),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2078 u100 100),Z7457,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R (R u60 (R Z3092 u58 58) 60) u64 64),(R (R Z4751 u12 12) u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4788 u12 12) u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1017 u82 82) u92 92),Z5545,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7641,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3337⟩,⟨⟨(R u7 Z304 7),(R Z4951 u26 26),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1232 u96 96),Z5744,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2423,Z3675⟩,⟨⟨Z479,(R Z5161 u20 20),Z479,Z479⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6818,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R (R (R Z2612 u82 82) u118 118) u122 122),Z3881⟩,⟨⟨(R u7 Z719 7),(R Z5377 u26 26),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1928,(R Z7185 u75 75),Z1928,Z1928⟩,Z2897,(R (R Z4476 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4821 u12 12),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1062,Z5578,Z1062,Z1062⟩,⟨Z2207,Z7806,Z2207,Z2207⟩,Z3424⟩,⟨⟨(R u71 Z326 71),(R Z5059 u20 20),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),Z5811,(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,Z2443,Z3750⟩,⟨⟨Z583,(R (R Z5249 u36 36) u100 100),Z583,Z583⟩,⟨Z1720,Z6897,Z1720,Z1720⟩,Z2659,Z4088⟩,⟨⟨Z788,(R Z5402 u26 26),Z788,Z788⟩,⟨(R u7 Z1984 7),Z7296,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2945 57),Z4544⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4864 u12 12),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u94 Z1116 94),(R (R Z5668 u36 36) u100 100),(R u94 Z1116 94),(R u94 Z1116 94)⟩,(R u60 Z2245 60),Z3498⟩,⟨⟨(R u7 Z342 7),(R (R Z5082 u20 20) u26 26),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1472 u30 30),(R Z6227 u75 75),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2485,Z3786⟩,⟨⟨Z629,(R (R Z5313 u26 26) u27 27),Z629,Z629⟩,⟨Z1765,(R Z6947 u82 82),Z1765,Z1765⟩,Z2719,Z4244⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5448 u27 27) u36 36) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2044,Z7375,Z2044,Z2044⟩,(R u57 Z3030 57),Z4656⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4889 u12 12),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5687 u36 36) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2318 u46 46),Z3596⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5134 u20 20) u36 36) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,Z6713,Z1553,Z1553⟩,(R u121 Z2542 121),Z3858⟩,⟨⟨Z663,(R Z5339 u26 26),Z663,Z663⟩,⟨Z1894,Z6990,Z1894,Z1894⟩,(R u119 Z2859 119),(R Z4340 u27 27)⟩,⟨⟨Z945,(R (R Z5521 u36 36) u100 100),Z945,Z945⟩,⟨Z2083,Z7484,Z2083,Z2083⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4758 u12 12) u20 20)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26522 ok26522)
