import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s37129 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457325) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 6641584557038233780252) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1080963973643976758) (lf 1613893) (lf 1613893)) (node (lf 53332690051153) (lf 1130525563669954602) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 614411) (lf 3539301) (lf 614411) (lf 614411)) (node (lf 58827831877675) (lf 810740297943646248) (lf 58827831877675) (lf 58827831877675)) (node (lf 113813212455107) (lf 8265105231896812109908) (lf 113813212455107) (lf 113813212455107)) (node (lf 16711983273) (lf 855760899175251980) (lf 16711983273) (lf 16711983273))) (node (node (lf 1543675923) (lf 1035920280117379083) (lf 1543675923) (lf 1543675923)) (node (lf 7583703081) (lf 8264979109117012951084) (lf 7583703081) (lf 7583703081)) (node (lf 15101206733) (lf 9150666050922397696102) (lf 15101206733) (lf 15101206733)) (lf 958547)) (node (node (lf 85231410240267290920763402) (lf 1106010) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120606745) (lf 8634040095779488186420) (lf 8120606745) (lf 8120606745)) (node (lf 66526426865689) (lf 1130491477466808342) (lf 66526426865689) (lf 66526426865689)) (lf 1941725))) (node (node (node (lf 1597575) (lf 3440961) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 7896017197248293535772) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369543813) (lf 9150666024534118629430) (lf 15369543813) (lf 15369543813)) (node (lf 9445746397716005191840) (lf 1071961172771455038) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 112710479093893) (lf 3391859) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 837761895707918376) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 9150666041026793046100) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234498250) (lf 999903577189629972) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 47832447000599) (lf 954862086377865268) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 11543461932) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 138003608412254) (lf 14430150867) (lf 14430150867)) (lf 2056419)) (node (node (lf 85837127663780156267462668) (lf 16644137080) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 102816351084699) (lf 123157382692916) (lf 102816351084699) (lf 102816351084699)) (node (lf 136903762026649) (lf 1130500273828397082) (lf 136903762026649) (lf 136903762026649)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3391821) (lf 2483200005) (lf 2483200005)) (node (lf 127005875298467) (lf 837755298638151708) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503909063) (lf 9150611983537613340730) (lf 15503909063) (lf 15503909063)) (node (lf 1876069) (lf 1130534361910591562) (lf 1876069) (lf 1876069))) (node (node (lf 1187979) (lf 3473789) (lf 1187979) (lf 1187979)) (node (lf 792728653582860428) (lf 8412724196293774934056) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 136353804124246) (lf 5436465227) (lf 5436465227)) (node (lf 1957999) (lf 8781505947684724785178) (lf 1957999) (lf 1957999))) (node (node (lf 13745439023113) (lf 954863185889493046) (lf 13745439023113) (lf 13745439023113)) (node (lf 93091568025196665124454420) (lf 819754094268170292) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 1130525561388253192) (lf 1761367) (lf 1761367)) (lf 8121147479)) (node (node (lf 6375858207) (lf 98966247473176) (lf 6375858207) (lf 6375858207)) (node (lf 11732412989545260630046) (lf 8412553067204515938358) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1810525) (lf 1130517866417356832) (lf 1810525) (lf 1810525)) (lf 3260687))) (node (node (node (lf 1630343) (lf 3440987) (lf 1630343) (lf 1630343)) (node (lf 3288670217) (lf 9150611967044938924060) (lf 3288670217) (lf 3288670217)) (node (lf 1613961) (lf 117661435084876) (lf 1613961) (lf 1613961)) (node (lf 16040911015) (lf 7010438362724686807048) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288473609) (lf 810733704162213916) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 7822230229749414133804) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 9150612004428334268512) (lf 16040714443) (lf 16040714443)) (node (lf 62129856716849) (lf 7969903260431649685546) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88520954929289) (lf 1053944576446644282) (lf 88520954929289) (lf 88520954929289)) (node (lf 1107986125593821334) (lf 8633995059783214399540) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122609976533143) (lf 1130525561656688652) (lf 122609976533143) (lf 122609976533143)) (lf 1153058410315284696)) (node (node (lf 2885984291) (lf 8486466127796380549144) (lf 2885984291) (lf 2885984291)) (node (lf 4765294659) (lf 8412670160794827784246) (lf 4765294659) (lf 4765294659)) (node (lf 14832738461) (lf 1130500274633703462) (lf 14832738461) (lf 14832738461)) (lf 3490077)))) (node (node (node (node (lf 286731) (lf 3244337) (lf 286731) (lf 286731)) (node (lf 55528894308389) (lf 8633832917002489233436) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940561512599404548) (lf 8486511180285328752694) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 53332555800657) (lf 1130512369932877872) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1663115) (lf 3391851) (lf 1663115) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 98967321215016) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1053955576194228418) (lf 1026937269984641108) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1974441) (lf 7010483400919983849484) (lf 1974441) (lf 1974441))) (node (node (lf 12013723795) (lf 11275395112) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 102266124582956) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085556881) (lf 131957099724906) (lf 123709085556881) (lf 123709085556881)) (lf 1007715)) (node (node (lf 85232590957989897410068490) (lf 1117015862219309152) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120508441) (lf 1008905279020679220) (lf 8120508441) (lf 8120508441)) (node (lf 136903762043093) (lf 1130500273559961622) (lf 136903762043093) (lf 136903762043093)) (lf 17248952545))) (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855906) (lf 8486313007608072929308) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377182341) (lf 8633995063081749282874) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859683) (lf 1130517868833275972) (lf 1859683) (lf 1859683))) (node (node (lf 7526974222789667537028) (lf 3375481) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 33538124898341) (lf 102265856147496) (lf 33538124898341) (lf 33538124898341)) (node (lf 112713566560397) (lf 1080981565830021206) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444022773874507946) (lf 7969741119849947774998) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 84023517546404981246148614) (lf 1008905281906409524) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12282405043) (lf 125355869110316) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 1130488177992351752) (lf 14430134419) (lf 14430134419)) (lf 1859763)) (node (node (lf 120957017759898) (lf 9150341748868272947224) (lf 120957017759898) (lf 120957017759898)) (node (lf 1126002723126591642) (lf 8855473082258443518004) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16711884953) (lf 1130514567479771162) (lf 16711884953) (lf 16711884953)) (lf 3178761))) (node (node (node (lf 13221568645) (lf 3211601) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707362447494) (lf 8265060165114212745244) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1630405) (lf 126456320278586) (lf 1630405) (lf 1630405)) (node (lf 1603345245796859940) (lf 1130525566756962392) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 1433739) (lf 102263909990407) (lf 1433739) (lf 1433739)) (node (lf 1062946280693858444) (lf 9150611973642008690728) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302214727) (lf 15033172058) (lf 5302214727) (lf 5302214727)) (node (lf 61030076833871) (lf 7969786163542802956324) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 48930482233367) (lf 1008906381418037302) (lf 48930482233367) (lf 48930482233367)) (node (lf 1499191) (lf 8633895980591412068404) (lf 1499191) (lf 1499191)) (node (lf 52232641470535) (lf 1130488178260787212) (lf 52232641470535) (lf 52232641470535)) (lf 7986667575)) (node (node (lf 6509830169) (lf 8633895965198249279512) (lf 6509830169) (lf 6509830169)) (node (lf 12819316910) (lf 102266795671606) (lf 12819316910) (lf 12819316910)) (node (lf 6241869853) (lf 1130494776941264932) (lf 6241869853) (lf 6241869853)) (lf 3195157))) (node (node (node (lf 9739988966106397196292) (lf 3277151) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318121824393) (lf 9150638988642703196188) (lf 97318121824393) (lf 97318121824393)) (node (lf 1777801) (lf 1117004865827717196) (lf 1777801) (lf 1777801)) (node (lf 16175128805) (lf 5903651732698609958920) (lf 16175128805) (lf 16175128805))) (node (node (lf 5436219409) (lf 810740300963545128) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 8633886968994110799916) (lf 11745452199) (lf 11745452199)) (node (lf 8781650092566125297862) (lf 9150639026026098540640) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 202317723467824) (lf 7674728344649111994430) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 972865490711134344) (lf 12483387450) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 3691421737) (lf 954862083089530932) (lf 3691421737) (lf 3691421737)) (node (lf 9076770979996205891734) (lf 137999446966292) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1007675)) (node (node (lf 3422904355) (lf 1080947480969560088) (lf 3422904355) (lf 3422904355)) (node (lf 5570617411) (lf 9150539923744552026166) (lf 5570617411) (lf 5570617411)) (node (lf 53332690001951) (lf 1130514568285077542) (lf 53332690001951) (lf 53332690001951)) (lf 3162407)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227961) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119098552483) (lf 6715389547731715719196) (lf 95119098552483) (lf 95119098552483)) (node (lf 117111747289283) (lf 123157516910646) (lf 117111747289283) (lf 117111747289283)) (node (lf 12986944728738600452128) (lf 1130525564072607792) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 80999653353768227677749252) (lf 3244399) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167038635) (lf 7896026211044618059816) (lf 129205167038635) (lf 129205167038635)) (node (lf 1053955576127045770) (lf 9150593983432754987092) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 61030076801067) (lf 8191210129628363997196) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 945853788618670227) (lf 1053936880133685292) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 132503030833297) (lf 8265096202707324796972) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728595) (lf 137998776573974) (lf 1728595) (lf 1728595)) (lf 111830139851395718072385586)) (node (node (lf 837755303000948874) (lf 1117019160754192486) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 33539064422427) (lf 1080962874132348980) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709622509721) (lf 1130517865746268182) (lf 123709622509721) (lf 123709622509721)) (lf 3195139))) (node (node (node (lf 1089541) (lf 3227975) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855876) (lf 6863008536317934354460) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12027664488512300269574) (lf 117660227125306) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772459235) (lf 1130514570432561222) (lf 15772459235) (lf 15772459235))) (node (node (lf 139275) (lf 3473785) (lf 139275) (lf 139275)) (node (lf 11068316686594672508964) (lf 116559507521576) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 130305886822541) (lf 123159664394326) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726061) (lf 8191291199919214952470) (lf 15906726061) (lf 15906726061))) (node (node (lf 118209782161559) (lf 1116991671687872523) (lf 118209782161559) (lf 118209782161559)) (node (lf 12550856883) (lf 128654404042796) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400632900) (lf 1130496974085505032) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 958565)) (node (node (lf 2214846491) (lf 94568200896536) (lf 2214846491) (lf 2214846491)) (node (lf 499765) (lf 128654940913716) (lf 499765) (lf 499765)) (node (lf 51133398212635) (lf 1130534358689366042) (lf 51133398212635) (lf 51133398212635)) (lf 3178765))) (node (node (node (lf 882795696314450053) (lf 3424597) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 2751782949) (lf 8265096193911231774748) (lf 2751782949) (lf 2751782949)) (node (lf 14027382921) (lf 9150666026733141884986) (lf 14027382921) (lf 14027382921)) (node (lf 1892455) (lf 5682227753418909384712) (lf 1892455) (lf 1892455))) (node (node (lf 1695919) (lf 810731504870522904) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 126455112319016) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 1080990361923141722) (lf 7449731143) (lf 7449731143)) (node (lf 131407411994831) (lf 8191147093527231856678) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 18143619751945) (lf 12214919222) (lf 18143619751945) (lf 18143619751945)) (node (lf 7986405415) (lf 7822257255745224917044) (lf 7986405415) (lf 7986405415)) (node (lf 52232641372183) (lf 1130496974353940492) (lf 52232641372183) (lf 52232641372183)) (lf 16577781975)) (node (node (lf 123705863938193) (lf 102264782405656) (lf 123705863938193) (lf 123705863938193)) (node (lf 4228358193) (lf 8265060179407863906358) (lf 4228358193) (lf 4228358193)) (node (lf 6241820749) (lf 1130507971080994852) (lf 6241820749) (lf 6241820749)) (lf 3277079))) (node (node (node (lf 11342520453) (lf 3440993) (lf 11342520453) (lf 11342520453)) (node (lf 11879653541) (lf 136349911810076) (lf 11879653541) (lf 11879653541)) (node (lf 50032947060803) (lf 123158993305676) (lf 50032947060803) (lf 50032947060803)) (node (lf 1974503) (lf 8191147077034557440008) (lf 1974503) (lf 1974503))) (node (node (lf 14026940557) (lf 954855489039663144) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 8264961094718503436332) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192721) (lf 126459138850916) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507191877809) (lf 8191246185913173721150) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118757994471560) (lf 1008923970718318603) (lf 118757994471560) (lf 118757994471560)) (node (lf 450585) (lf 8634031088580233429044) (lf 450585) (lf 450585)) (node (lf 53332287348821) (lf 138000520839188) (lf 53332287348821) (lf 53332287348821)) (lf 761917)) (node (node (lf 12013838499) (lf 123155503644696) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 8486466144289054965814) (lf 14161584323) (lf 14161584323)) (node (lf 123710025162959) (lf 1130534359494672422) (lf 123710025162959) (lf 123710025162959)) (lf 3309863)))) (node (node (node (node (lf 1597573) (lf 3277119) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 6715425576528734748700) (lf 99517413531813) (lf 99517413531813)) (node (lf 15369609413) (lf 8634112154473037873206) (lf 15369609413) (lf 15369609413)) (node (lf 123710025113761) (lf 1130514569895690302) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 95118293082253) (lf 3441009) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 8486322021404397453352) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 9150621005030519259220) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355992209000575549482) (lf 738675003700232212) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 46732801187861) (lf 819754097288069172) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080961229026328720) (lf 1008900880974168108) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107619411) (lf 138000521404464) (lf 6107619411) (lf 6107619411)) (lf 2056439)) (node (node (lf 18143888236557) (lf 1117021359509012586) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178124558541550665770) (lf 8486511179185817124916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101272277) (lf 1130491477735243802) (lf 15101272277) (lf 15101272277)) (lf 3260675))) (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952419553286) (lf 8264961085922410414108) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430036163) (lf 1080966172667232314) (lf 14430036163) (lf 14430036163)) (node (lf 15504007363) (lf 1130534361642156102) (lf 15504007363) (lf 15504007363))) (node (node (lf 253963) (lf 3375485) (lf 253963) (lf 253963)) (node (lf 97318390292645) (lf 1035920280117788712) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 9150639020528540401750) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 7010528444612839030810) (lf 15906676941) (lf 15906676941))) (node (node (lf 7896026202252887867526) (lf 12080021515) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550824083) (lf 6863008549512073887796) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269854716114) (lf 1130514566271811592) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 2007269)) (node (node (lf 4228112411) (lf 8264952076524132401176) (lf 4228112411) (lf 4228112411)) (node (lf 4094074909) (lf 7527109351664846848054) (lf 4094074909) (lf 4094074909)) (node (lf 50033349713947) (lf 1130500274231050272) (lf 50033349713947) (lf 50033349713947)) (lf 3326221))) (node (node (node (lf 581639) (lf 3424599) (lf 581639) (lf 581639)) (node (lf 2751782921) (lf 1116978477548650524) (lf 2751782921) (lf 2751782921)) (node (lf 1712325) (lf 8265096220299510841420) (lf 1712325) (lf 1712325)) (node (lf 65428391780391) (lf 720650709317615624) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 2214731789) (lf 963853892201398296) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 136350717116456) (lf 7449468971) (lf 7449468971)) (node (lf 14966989007) (lf 15704342618) (lf 14966989007) (lf 14966989007)) (node (lf 1080995317913600174) (lf 8191327237512327004198) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 5972893717) (lf 102263641817146) (lf 5972893717) (lf 5972893717)) (node (lf 105015642742935) (lf 7822338320538517733428) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881943) (lf 1130512367516958732) (lf 122610110881943) (lf 122610110881943)) (lf 1693419988264583256)) (node (node (lf 123156108116112) (lf 8265096191712208519192) (lf 123156108116112) (lf 123156108116112)) (node (lf 499761) (lf 112162400469046) (lf 499761) (lf 499761)) (node (lf 15101305037) (lf 1103500666968145956) (lf 15101305037) (lf 15101305037)) (lf 3277083))) (node (node (node (lf 6198790635083801870468) (lf 3391845) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1400875) (lf 94569274638376) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 9150639015030982262860) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1892521) (lf 8191291192222633558024) (lf 1892521) (lf 1892521))) (node (node (lf 11879587985) (lf 1008898684568207400) (lf 11879587985) (lf 11879587985)) (node (lf 7583703087) (lf 100067101294636) (lf 7583703087) (lf 7583703087)) (node (lf 12396716473473078771728) (lf 131956697071716) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16174948529) (lf 8781587032269226901566) (lf 16174948529) (lf 16174948529))) (node (node (lf 50029725442067) (lf 128649974726663) (lf 50029725442067) (lf 50029725442067)) (node (lf 434217) (lf 963869282344288308) (lf 434217) (lf 434217)) (node (lf 53332287348761) (lf 138002668584980) (lf 53332287348761) (lf 53332287348761)) (lf 2056413)) (node (node (lf 15235080355) (lf 128653061865496) (lf 15235080355) (lf 15235080355)) (node (lf 15235342531) (lf 1008906378532306998) (lf 15235342531) (lf 15235342531)) (node (lf 123160269340878) (lf 1130512369530224682) (lf 123160269340878) (lf 123160269340878)) (lf 3260715))))) (node (node (node (node (node (lf 286725) (lf 3522861) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 6862945485923151052828) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042021443) (lf 1116992771199811638) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690018385) (lf 1130534359763107882) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1155211) (lf 3359079) (lf 1155211) (lf 1155211)) (node (lf 90067113590792198824411146) (lf 8264952085320225423400) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206509478091) (lf 9150548947436481200212) (lf 129206509478091) (lf 129206509478091)) (node (lf 1876137) (lf 6051225687487578062860) (lf 1876137) (lf 1876137))) (node (node (lf 1812111379) (lf 1080956278606266408) (lf 1812111379) (lf 1812111379)) (node (lf 7583703057) (lf 8412553061706957799468) (lf 7583703057) (lf 7583703057)) (node (lf 16174948557) (lf 131956831289446) (lf 16174948557) (lf 16174948557)) (lf 1007735)) (node (node (lf 85232590831888008332066826) (lf 1138778) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 335897) (lf 8855401024664405458996) (lf 335897) (lf 335897)) (node (lf 66526963769369) (lf 1130493676490096662) (lf 66526963769369) (lf 66526963769369)) (lf 1153058959936815324))) (node (node (node (lf 1204363) (lf 3506497) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 810733700873879580) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 131953610063926) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445746397716005126304) (lf 1130534361105285182) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 112711552835717) (lf 3424627) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131685) (lf 8486340035802906968104) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301387) (lf 131955623329876) (lf 121510062301387) (lf 121510062301387)) (node (lf 9224444023324234498218) (lf 1071961172301299732) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 47830836371475) (lf 963869285632622644) (lf 47830836371475) (lf 47830836371475)) (node (lf 3959857203) (lf 8412724198492798189612) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 1130480481410842632) (lf 14295916739) (lf 14295916739)) (lf 2056403)) (node (node (lf 85837127663781805736230924) (lf 6641530511643681980440) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1126004372998078634) (lf 8634103146174271488052) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16711950553) (lf 1130507970409906202) (lf 16711950553) (lf 16711950553)) (lf 3449251))) (node (node (node (lf 4630814725) (lf 3457357) (lf 4630814725) (lf 4630814725)) (node (lf 6715398561535624495238) (lf 8633913981795782049820) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466157489704943750) (lf 125356808634426) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1603345245797105732) (lf 1130522267685158992) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 1187975) (lf 3506557) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907620) (lf 8855446054063609479208) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465223) (lf 1035951066443415642) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929895) (lf 7969903251635556663322) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1677910037) (lf 963870384875814966) (lf 1677910037) (lf 1677910037)) (node (lf 134152566751396) (lf 8264961099116549947444) (lf 134152566751396) (lf 134152566751396)) (node (lf 52232775721043) (lf 1130534357481406472) (lf 52232775721043) (lf 52232775721043)) (lf 8121147447)) (node (node (lf 1318945) (lf 7822239225953552613400) (lf 1318945) (lf 1318945)) (node (lf 105015911309487) (lf 8486340043499488362550) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510321755) (lf 1130522264463933472) (lf 6510321755) (lf 6510321755)) (lf 3293455))) (node (node (node (lf 1122313) (lf 3473755) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 125354795368476) (lf 97318121824421) (lf 97318121824421)) (node (lf 1777873) (lf 1008918473160212556) (lf 1777873) (lf 1777873)) (node (lf 15503777959) (lf 7305586267904576503816) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435957257) (lf 1116978478823964700) (lf 5435957257) (lf 5435957257)) (node (lf 11879702695) (lf 7896017206044386557996) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 125359358771296) (lf 14966972615) (lf 14966972615)) (node (lf 202317723713616) (lf 7969849220534656024624) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 119307817394327) (lf 1053944576715079738) (lf 119307817394327) (lf 119307817394327)) (node (lf 1107989974220062870) (lf 9150503893848021368884) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002144061571270) (lf 1130534357749841932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056315)) (node (node (lf 2886000675) (lf 9150548914451132366872) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 8486457137089800208438) (lf 5033730115) (lf 5033730115)) (node (lf 1826911) (lf 1130507971215212582) (lf 1826911) (lf 1826911)) (lf 3522845)))) (node (node (node (node (lf 286739) (lf 3309873) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 9150341751067296202780) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758931139) (lf 8634085132875273601078) (lf 13758931139) (lf 13758931139)) (node (lf 53332287299617) (lf 1130514568956166192) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1155085) (lf 3441003) (lf 1155085) (lf 1155085)) (node (lf 102816082665643) (lf 6863008542915004121128) (lf 102816082665643) (lf 102816082665643)) (node (lf 927853687049044106) (lf 1117009263874228308) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2039977) (lf 7969732107153134878732) (lf 2039977) (lf 2039977))) (node (node (lf 14161207443) (lf 11274616843) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849705) (lf 8265060173910305767468) (lf 132503030849705) (lf 132503030849705)) (node (lf 132505178579089) (lf 136355146301546) (lf 132505178579089) (lf 132505178579089)) (lf 1007699)) (node (node (lf 102814874558611) (lf 15033491552) (lf 102814874558611) (lf 102814874558611)) (node (lf 11511308763640348606488) (lf 1026919677798596660) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 119311441764505) (lf 1130507970141470742) (lf 119311441764505) (lf 119311441764505)) (lf 141303889133792))) (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 8633886960198017777692) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172895966150788) (lf 112162668904506) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913040483) (lf 1130522266879852612) (lf 6913040483) (lf 6913040483))) (node (node (lf 7527046280383705464964) (lf 3408249) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 9150503887250951602216) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849485) (lf 1117010363385856086) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177963) (lf 8191102048734865047574) (lf 16175177963) (lf 16175177963))) (node (node (lf 84023517546408279848181766) (lf 1035926879670681652) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550840499) (lf 9150620983040286703660) (lf 12550840499) (lf 12550840499)) (node (lf 963886882651390098) (lf 1130491476527284232) (lf 963886882651390098) (lf 963886882651390098)) (lf 1728691)) (node (node (lf 990879889489084556) (lf 92369177608216) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 499771) (lf 9150620987438333214772) (lf 499771) (lf 499771)) (node (lf 9150593986187843240088) (lf 1130517866014703642) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3211529))) (node (node (node (lf 11074117765) (lf 3342673) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 8486421093999130017820) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13356277897) (lf 8855491099955487916090) (lf 13356277897) (lf 13356277897)) (node (lf 15906676901) (lf 1130534362850115672) (lf 15906676901) (lf 15906676901))) (node (node (lf 1695883) (lf 702645114081869848) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 125355600674856) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 1117018059967332442) (lf 6375989323) (lf 6375989323)) (node (lf 110620845065368920025317422) (lf 8191147092427720228900) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1677910025) (lf 1053942377691824182) (lf 1677910025) (lf 1677910025)) (node (lf 4228309031) (lf 8855256909476329340980) (lf 4228309031) (lf 4228309031)) (node (lf 52232641470487) (lf 1130491476795719692) (lf 52232641470487) (lf 52232641470487)) (lf 16712130791)) (node (node (lf 87046200935750735069642768) (lf 9150404799263056248856) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12819284142) (lf 7822338321638029361206) (lf 12819284142) (lf 12819284142)) (node (lf 6510321749) (lf 1130496975964553252) (lf 6510321749) (lf 6510321749)) (lf 3162391))) (node (node (node (lf 9740061023700435124228) (lf 3318163) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879653543) (lf 128653330300956) (lf 11879653543) (lf 11879653543)) (node (lf 972891882010476680) (lf 13690945612) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16711999717) (lf 7010483398720960593928) (lf 16711999717) (lf 16711999717))) (node (node (lf 9731940489) (lf 810740301231980584) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 9150395803058917769260) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 128657893703776) (lf 1712209) (lf 1712209)) (node (lf 16175194321) (lf 7969876249829001691198) (lf 16175194321) (lf 16175194321))) (node (node (lf 118757994471574) (lf 112159514902604) (lf 118757994471574) (lf 118757994471574)) (node (lf 3691421721) (lf 8265096207105371308084) (lf 3691421721) (lf 3691421721)) (node (lf 9076798002144061472918) (lf 134701180551188) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056427)) (node (node (lf 6644129827) (lf 1116976278525394968) (lf 6644129827) (lf 6644129827)) (node (lf 6644359235) (lf 116560447045686) (lf 6644359235) (lf 6644359235)) (node (lf 105784551419033653416149022) (lf 1130517866820010022) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211559)))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1138821) (lf 1138821)) (node (lf 99517145063587) (lf 6862963500321660567580) (lf 99517145063587) (lf 99517145063587)) (node (lf 125907840311491) (lf 8486529194683838267446) (lf 125907840311491) (lf 125907840311491)) (node (lf 12986944727638820388896) (lf 1130534360165761072) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 81000833945388945089052676) (lf 3285391) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816082649251) (lf 819747497198403624) (lf 102816082649251) (lf 102816082649251)) (node (lf 1679437) (lf 123159530176596) (lf 1679437) (lf 1679437)) (node (lf 61030076604459) (lf 720658405899026452) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 29139004497941) (lf 1116987274916986924) (lf 29139004497941) (lf 29139004497941)) (node (lf 797232803100295312) (lf 8634031084182186917932) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5839167571) (lf 137999045009434) (lf 5839167571) (lf 5839167571)) (lf 2023669)) (node (node (lf 102264984453258) (lf 15436144742) (lf 102264984453258) (lf 102264984453258)) (node (lf 34638576115739) (lf 1116991671688183860) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885015) (lf 1130522263792844822) (lf 16711885015) (lf 16711885015)) (lf 3219847))) (node (node (node (lf 872488965) (lf 3260743) (lf 872488965) (lf 872488965)) (node (lf 56628540153895) (lf 7527091322972686172188) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736546106338197510) (lf 1008908577555562554) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789635) (lf 1130517868967493702) (lf 15369789635) (lf 15369789635))) (node (node (lf 139271) (lf 3506553) (lf 139271) (lf 139271)) (node (lf 11068316686594672508940) (lf 9150548923247225389096) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8707854109071898132676) (lf 9150611998930776129622) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177957) (lf 8191327228716233981974) (lf 16175177957) (lf 16175177957))) (node (node (lf 118209782145171) (lf 1116991672963498036) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282388643) (lf 9150666019036560490540) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400632852) (lf 1130500272620437512) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 958549)) (node (node (lf 2214846487) (lf 7527082313574408159256) (lf 2214846487) (lf 2214846487)) (node (lf 499757) (lf 9150666023434607001652) (lf 499757) (lf 499757)) (node (lf 52232909905995) (lf 1130493677161185312) (lf 52232909905995) (lf 52232909905995)) (lf 3195149))) (node (node (node (lf 73735) (lf 3473749) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 8486457122796149047324) (lf 22542605918217) (lf 22542605918217)) (node (lf 1777863) (lf 131953878499386) (lf 1777863) (lf 1777863)) (node (lf 61029808365639) (lf 5903588682303826657288) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 927837190414745734) (lf 810731505138958360) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 7449485359) (lf 9150638995239772962856) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 15435874394) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994799) (lf 7969849215037097885734) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2214797333) (lf 12214255627) (lf 2214797333) (lf 2214797333)) (node (lf 34638307680295) (lf 837768492777685044) (lf 34638307680295) (lf 34638307680295)) (node (lf 65427317907479) (lf 1130500272888872972) (lf 65427317907479) (lf 65427317907479)) (lf 16577781943)) (node (node (lf 88521156264080) (lf 8855355973274968883224) (lf 88521156264080) (lf 88521156264080)) (node (lf 516145) (lf 8412634131997808754742) (lf 516145) (lf 516145)) (node (lf 6241820701) (lf 1130512369127571492) (lf 6241820701) (lf 6241820701)) (lf 3293463))) (node (node (node (lf 92919001391241) (lf 3490145) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342749833) (lf 774711500924616744) (lf 11342749833) (lf 11342749833)) (node (lf 58829979623499) (lf 125358016593996) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175128745) (lf 7969849198544423469064) (lf 16175128745) (lf 16175128745))) (node (node (lf 10805715081) (lf 954855489308098600) (lf 10805715081) (lf 10805715081)) (node (lf 16040583343) (lf 8412535047308448284716) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502292496) (lf 9150639028225121796196) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16175177937) (lf 7969903271426765963326) (lf 16175177937) (lf 16175177937))) (node (node (lf 1269787) (lf 1035945568885194763) (lf 1269787) (lf 1269787)) (node (lf 991287) (lf 8855392017465150701620) (lf 991287) (lf 991287)) (node (lf 66526426882133) (lf 138001460477972) (lf 66526426882133) (lf 66526426882133)) (lf 1711434936395464764)) (node (node (lf 15235063971) (lf 125354526933016) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 8634040096878999814198) (lf 15235326147) (lf 15235326147)) (node (lf 123160269340878) (lf 1130500274902138922) (lf 123160269340878) (lf 123160269340878)) (lf 3162411)))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (node (lf 95119098552453) (lf 6862999529118679597084) (lf 95119098552453) (lf 95119098552453)) (node (lf 13758931077) (lf 126456051843126) (lf 13758931077) (lf 13758931077)) (node (lf 123709622460577) (lf 1130517868430622782) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 112710479126669) (lf 3457393) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633913991695816810634) (lf 8855256902879259574312) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12249052440094493458500) (lf 126458065109076) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 13355992209000575352874) (lf 855768595756695572) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 83417800140907063963435012) (lf 819754097556504628) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1080961229026295952) (lf 1035922479141044268) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 5839151171) (lf 138001460928574) (lf 5839151171) (lf 5839151171)) (lf 2023651)) (node (node (lf 15944730714125) (lf 1117021359777448042) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550665754) (lf 8634085131775761973300) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709622493337) (lf 1130493676758532122) (lf 123709622493337) (lf 123709622493337)) (lf 3285391))) (node (node (node (lf 1409392645) (lf 3244363) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 8412535038512355262492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503777987) (lf 1116994970223067194) (lf 15503777987) (lf 15503777987)) (node (lf 15772442819) (lf 1130517869235929162) (lf 15772442819) (lf 15772442819))) (node (node (lf 385055) (lf 3391869) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 1053934678895706152) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 128657222615126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 7453340374375221149722) (lf 15906676909) (lf 15906676909))) (node (node (lf 963870386017198214) (lf 837769590141796359) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1482805) (lf 7527091336166825705524) (lf 1482805) (lf 1482805)) (node (lf 1098997070630109380) (lf 1130517864806744072) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2007253)) (node (node (lf 6375596059) (lf 8633886957998994522136) (lf 6375596059) (lf 6375596059)) (node (lf 4094009373) (lf 7896044233139708969014) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357961290) (lf 1130507970812559392) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162383))) (node (node (node (lf 1122439) (lf 3490135) (lf 1122439) (lf 1122439)) (node (lf 3288670245) (lf 10469720092) (lf 3288670245) (lf 3288670245)) (node (lf 14027366537) (lf 9150539935839179931724) (lf 14027366537) (lf 14027366537)) (node (lf 61029808136231) (lf 855758700151996424) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288473613) (lf 1116976279800709144) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 6715425585324827770924) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 1117024657037197402) (lf 16040730831) (lf 16040730831)) (node (lf 1080995317645164718) (lf 7969786166841337839658) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 2214797321) (lf 102263910252602) (lf 2214797321) (lf 2214797321)) (node (lf 855784546461073558) (lf 7896125296833490157620) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 119311441649815) (lf 1130514566540247052) (lf 119311441649815) (lf 119311441649815)) (lf 17249018103)) (node (node (lf 123156108083344) (lf 9150539907251877609496) (lf 123156108083344) (lf 123156108083344)) (node (lf 401441) (lf 7896161326730020814902) (lf 401441) (lf 401441)) (node (lf 15101304989) (lf 1130525563267301412) (lf 15101304989) (lf 15101304989)) (lf 3375389))) (node (node (node (lf 106507) (lf 3424613) (lf 106507) (lf 106507)) (node (lf 32438747504683) (lf 6715425583125804515368) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291179273090748661770) (lf 128656551526476) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974501) (lf 8191327221019652587528) (lf 1974501) (lf 1974501))) (node (node (lf 14027071633) (lf 1008898684836642856) (lf 14027071633) (lf 14027071633)) (node (lf 3288703017) (lf 7527109346167288709164) (lf 3288703017) (lf 3288703017)) (node (lf 123709085573325) (lf 136354743648356) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419117745) (lf 8781623061066245931070) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 50031738724379) (lf 128652189450330) (lf 50031738724379) (lf 50031738724379)) (node (lf 434201) (lf 8265105214304626065460) (lf 434201) (lf 434201)) (node (lf 66526426882073) (lf 138003608223764) (lf 66526426882073) (lf 66526426882073)) (lf 2105589)) (node (node (lf 12013887651) (lf 9150666008041444212760) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 1026920777310224438) (lf 14161633475) (lf 14161633475)) (node (lf 14967029966) (lf 1130514568553513002) (lf 14967029966) (lf 14967029966)) (lf 3326251))))) (node (node (node (node (node (lf 548869) (lf 3178801) (lf 548869) (lf 548869)) (node (lf 29140078370853) (lf 756690505345335324) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042086981) (lf 12214550582) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018337) (lf 1130507971886301232) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1269899) (lf 3424615) (lf 1269899) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 8633886966795087544360) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206375243971) (lf 117661971955796) (lf 129206375243971) (lf 129206375243971)) (node (lf 2040049) (lf 7010456379322219577356) (lf 2040049) (lf 2040049))) (node (node (lf 1812127763) (lf 1116985075893731368) (lf 1812127763) (lf 1812127763)) (node (lf 91882494582086001678942224) (lf 8633913990591875072044) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027432081) (lf 136354877866086) (lf 14027432081) (lf 14027432081)) (lf 974947)) (node (node (lf 85232590957989897477251082) (lf 1053965467436007520) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 991273) (lf 9150548929844295155764) (lf 991273) (lf 991273)) (node (lf 123709622509781) (lf 1130494776001740822) (lf 123709622509781) (lf 123709622509781)) (lf 17249018097))) (node (node (node (lf 1335435) (lf 3522881) (lf 1335435) (lf 1335435)) (node (lf 125906229436549) (lf 8264952078723155656732) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289221) (lf 136351656640566) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746397715736690848) (lf 1130512371275055172) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 112711552966797) (lf 3473779) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538393350187) (lf 8633913988392851816488) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912724082829) (lf 136353669906516) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023324234301610) (lf 7010483406417541988374) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 84022336846697872777953286) (lf 98965375369268) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 123156845821996) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 137997836255240) (lf 14295916691) (lf 14295916691)) (lf 2056371)) (node (node (lf 88521223397517) (lf 6715317487938654404632) (lf 88521223397517) (lf 88521223397517)) (node (lf 1126004372998078618) (lf 9150611980239078457396) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272217) (lf 1130511268944838682) (lf 15101272217) (lf 15101272217)) (lf 3482023))) (node (node (node (lf 9463472261) (lf 3490125) (lf 9463472261) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 102265050841116) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027382981) (lf 8634112156672061128762) (lf 14027382981) (lf 14027382981)) (node (lf 1603345245797105700) (lf 1130525566220091472) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 1433745) (lf 3539325) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907596) (lf 9150593959243499175976) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6376005711) (lf 1053965465221333082) (lf 6376005711) (lf 6376005711)) (node (lf 62129856929871) (lf 7969759141945038684196) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 18143619768329) (lf 100064886997046) (lf 18143619768329) (lf 18143619768329)) (node (lf 16376045746) (lf 8412535051706494795828) (lf 16376045746) (lf 16376045746)) (node (lf 52232775721031) (lf 137998104690700) (lf 52232775721031) (lf 52232775721031)) (lf 7986798679)) (node (node (lf 53328528777241) (lf 7896026202248525037592) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015844192430) (lf 8633913996089433210934) (lf 105015844192430) (lf 105015844192430)) (node (lf 6241869909) (lf 1130525562998865952) (lf 6241869909) (lf 6241869909)) (lf 3326223))) (node (node (node (lf 22541666230281) (lf 3490139) (lf 22541666230281) (lf 22541666230281)) (node (lf 92919941079177) (lf 8634112140179386712092) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564335753) (lf 1026932871938129996) (lf 14564335753) (lf 14564335753)) (node (lf 131407143297191) (lf 7969669054559328321544) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288604689) (lf 10470121500) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 810742496966901804) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 9150621011627589025888) (lf 16040714439) (lf 16040714439)) (node (lf 202317723713584) (lf 8191210149419573297200) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 119307280507017) (lf 1116994971498381370) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653868811560468630) (lf 112162266251316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 137998775795732) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1007723)) (node (node (lf 3422871587) (lf 117657945423896) (lf 3422871587) (lf 3422871587)) (node (lf 5570601027) (lf 8634031089679745056822) (lf 5570601027) (lf 5570601027)) (node (lf 53332690034775) (lf 1130511269750145062) (lf 53332690034775) (lf 53332690034775)) (lf 3178785)))) (node (node (node (node (lf 548883) (lf 3277107) (lf 548883) (lf 548883)) (node (lf 55528357404677) (lf 92369446043676) (lf 55528357404677) (lf 55528357404677)) (node (lf 14295802051) (lf 8855446061760190873654) (lf 14295802051) (lf 14295802051)) (node (lf 12986944728738600517712) (lf 1130517867491098672) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 24740152582149) (lf 3457387) (lf 24740152582149) (lf 24740152582149)) (node (lf 102815948431523) (lf 7527091329569755938856) (lf 102815948431523) (lf 102815948431523)) (node (lf 1053955576194228362) (lf 14227816532) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1117024664420122792) (lf 7969759128750899150860) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 12013756563) (lf 810742500255236140) (lf 12013756563) (lf 12013756563)) (node (lf 97318390276241) (lf 9150503889449974857772) (lf 97318390276241) (lf 97318390276241)) (node (lf 16175079633) (lf 136355548954736) (lf 16175079633) (lf 16175079633)) (lf 811091)) (node (node (lf 85772310036618) (lf 1117018061242564708) (lf 85772310036618) (lf 85772310036618)) (node (lf 1531963) (lf 1035926877187555380) (lf 1531963) (lf 1531963)) (node (lf 15101272279) (lf 1130512368188047382) (lf 15101272279) (lf 15101272279)) (lf 3162371))) (node (node (node (lf 1597603) (lf 3162439) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 9150395794262824747036) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 8634031091878768312378) (lf 1630279) (lf 1630279)) (node (lf 7181475939) (lf 1130525565414785092) (lf 7181475939) (lf 7181475939))) (node (node (lf 7527046286980976582794) (lf 3424633) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 33538393350181) (lf 112161460944936) (lf 33538393350181) (lf 33538393350181)) (node (lf 130305886871693) (lf 14362034262) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726117) (lf 7969849206241004863510) (lf 15906726117) (lf 15906726117))) (node (node (lf 84023517546408279781031942) (lf 1116991671687872519) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170915) (lf 126455380754476) (lf 12148170915) (lf 12148170915)) (node (lf 48933972369477) (lf 1130493675550572552) (lf 48933972369477) (lf 48933972369477)) (lf 9224480056518695862450)) (node (node (lf 120956816408716) (lf 6641602569237720039448) (lf 120956816408716) (lf 120956816408716)) (node (lf 4094124085) (lf 126455917625396) (lf 4094124085) (lf 4094124085)) (node (lf 52233044189259) (lf 1130522264061280282) (lf 52233044189259) (lf 52233044189259)) (lf 3227913))) (node (node (node (lf 13221601413) (lf 3375445) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 9150503880653881835548) (lf 1384489) (lf 1384489)) (node (lf 14564335815) (lf 9150639005135377612858) (lf 14564335815) (lf 14564335815)) (node (lf 15369543845) (lf 1130534363252768862) (lf 15369543845) (lf 15369543845))) (node (node (lf 1433735) (lf 756688309341978648) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 8634112146776456478760) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 15301640282) (lf 7449731147) (lf 7449731147)) (node (lf 13503521126143666798638) (lf 7969849213937586257956) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 48929945346057) (lf 1116992772206690358) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228309015) (lf 9150404814656219037748) (lf 4228309015) (lf 4228309015)) (node (lf 47834326425623) (lf 1130493675819008012) (lf 47834326425623) (lf 47834326425623)) (lf 16712130775)) (node (node (lf 88521223381137) (lf 100065759117336) (lf 88521223381137) (lf 88521223381137)) (node (lf 105015844192430) (lf 7896125297933001785398) (lf 105015844192430) (lf 105015844192430)) (node (lf 6510321741) (lf 792723702625468452) (lf 6510321741) (lf 6510321741)) (lf 3211543))) (node (node (node (lf 9740061028098481635332) (lf 3375457) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11342766217) (lf 9150666010240467468316) (lf 11342766217) (lf 11342766217)) (node (lf 1663051) (lf 8634085144969901506636) (lf 1663051) (lf 1663051)) (node (lf 1892581) (lf 7969741112153366380552) (lf 1892581) (lf 1892581))) (node (node (lf 10805715085) (lf 819747500486737960) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 98967589650476) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192783) (lf 131956428636256) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194289) (lf 8781532989073698357310) (lf 16175194289) (lf 16175194289))) (node (node (lf 118757524684936) (lf 1117004867103031372) (lf 118757524684936) (lf 118757524684936)) (node (lf 8120623157) (lf 8412670159695316156468) (lf 8120623157) (lf 8120623157)) (node (lf 9076798001593970114710) (lf 137999849668628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056379)) (node (node (lf 11208532131) (lf 10201284632) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 963870381855916086) (lf 13356277955) (lf 13356277955)) (node (lf 12913153249393756454942) (lf 1130522264866586662) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3227943)))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 9150359765465805717532) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377182403) (lf 9150611981338590085174) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025179345) (lf 1130511271360757822) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 81000834017446539126980612) (lf 3309935) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167022243) (lf 8264961092519480180776) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921925) (lf 9150611997831264501844) (lf 44535388921925) (lf 44535388921925)) (node (lf 58830516477995) (lf 855766396733407252) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 46731190542357) (lf 11543830572) (lf 46731190542357) (lf 46731190542357)) (node (lf 1080961229026328744) (lf 116559775957036) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 6107603027) (lf 137999850315814) (lf 6107603027) (lf 6107603027)) (lf 2056437)) (node (node (lf 1286173) (lf 15435874315) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 12080332852) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384921) (lf 1130525562327777302) (lf 14564384921) (lf 14564384921)) (lf 3227907))) (node (node (node (lf 1409359877) (lf 3293511) (lf 1409359877) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 7822239228152575868956) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736550504854511622) (lf 1035930175722438714) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15369789603) (lf 1130522267014070342) (lf 15369789603) (lf 15369789603))) (node (node (lf 253969) (lf 3187075) (lf 253969) (lf 253969)) (node (lf 11068316684945203691532) (lf 117659019165736) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8117504253868195217548) (lf 125358687682646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177933) (lf 6051252716781923729434) (lf 16175177933) (lf 16175177933))) (node (node (lf 819738705199775878) (lf 12080021511) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12282388627) (lf 131952938975276) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726246480931749908) (lf 1130507969201946632) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 958517)) (node (node (lf 4228128799) (lf 7822230218754297856024) (lf 4228128799) (lf 4228128799)) (node (lf 499741) (lf 131953475846196) (lf 499741) (lf 499741)) (node (lf 52232909905947) (lf 1130494776672829472) (lf 52232909905947) (lf 52232909905947)) (lf 3244301))) (node (node (node (lf 188423) (lf 3490133) (lf 188423) (lf 188423)) (node (lf 3288670247) (lf 9150539909450900865052) (lf 3288670247) (lf 3288670247)) (node (lf 14564253833) (lf 136351925076026) (lf 14564253833) (lf 14564253833)) (node (lf 61029808365607) (lf 675614712372822024) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1187857) (lf 819738704125280280) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 128654135607336) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 1080992560946430042) (lf 14027448523) (lf 14027448523)) (node (lf 1080995317913796814) (lf 8191210143922015158310) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1677893641) (lf 12214951990) (lf 1677893641) (lf 1677893641)) (node (lf 34638307581975) (lf 8633913994989921583156) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 855760903269236748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577650871)) (node (node (lf 1008894837687255184) (lf 9150503878454858579992) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 516129) (lf 8486421108292781178934) (lf 516129) (lf 516129)) (node (lf 6241755165) (lf 1130514568150859812) (lf 6241755165) (lf 6241755165)) (lf 3195163))) (node (node (node (lf 10268844169) (lf 3514795) (lf 10268844169) (lf 10268844169)) (node (lf 11879653513) (lf 8264916056523206393896) (lf 11879653513) (lf 11879653513)) (node (lf 58829979639883) (lf 9150621000632472748108) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040039) (lf 8191210127429340741640) (lf 2040039) (lf 2040039))) (node (node (lf 11879456905) (lf 963862688294420520) (lf 11879456905) (lf 11879456905)) (node (lf 8781505959783715651750) (lf 8633895976193365557292) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396716465226540220432) (lf 128658162139236) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507057660081) (lf 7969930293024530235454) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 32437673631771) (lf 1117010364661170262) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120623145) (lf 9150539922645040398388) (lf 8120623145) (lf 8120623145)) (node (lf 48934106603545) (lf 138001997414420) (lf 48934106603545) (lf 48934106603545)) (lf 2105595)) (node (node (lf 11476983971) (lf 8855473066865280729112) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 9150548930943806783542) (lf 13624729795) (lf 13624729795)) (node (lf 15034212566) (lf 1130507971483648042) (lf 15034212566) (lf 15034212566)) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1204359) (lf 1204359)) (node (lf 99517145063557) (lf 7527082315773431414812) (lf 99517145063557) (lf 99517145063557)) (node (lf 15369674949) (lf 9150639002936354357302) (lf 15369674949) (lf 15369674949)) (node (lf 9445746397716005191888) (lf 1130522266477199422) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 112711552868493) (lf 3482023) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913990596238000266) (lf 9150404808059149271080) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12249052438445024641036) (lf 9150639019429028773972) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13355992207350703931434) (lf 738678302235164692) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 83418980732527781374738436) (lf 837768496066019380) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080961228892078224) (lf 1053936877918961708) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5839151123) (lf 138001997799494) (lf 5839151123) (lf 5839151123)) (lf 2023635)) (node (node (lf 18143888187405) (lf 15704612970) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178115550791936065562) (lf 8855446060660679245876) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711885013) (lf 1130494776270176282) (lf 16711885013) (lf 16711885013)) (lf 3293443))) (node (node (node (lf 2483134469) (lf 3260747) (lf 2483134469) (lf 2483134469)) (node (lf 100616656707747) (lf 100066027552796) (lf 100616656707747) (lf 100616656707747)) (node (lf 14430101703) (lf 12482986042) (lf 14430101703) (lf 14430101703)) (node (lf 15772442787) (lf 1130522267282505802) (lf 15772442787) (lf 15772442787))) (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (node (lf 95119232770189) (lf 1080956277062582312) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 9150666042126304673878) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 7969849208440028119066) (lf 15906480301) (lf 15906480301))) (node (node (lf 963870385950048390) (lf 837769595577647158) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3557187621) (lf 7822239241346715402292) (lf 3557187621) (lf 3557187621)) (node (lf 1098999269653364932) (lf 972852294557827080) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2007221)) (node (node (lf 4228112407) (lf 8855247886883911794712) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 837769592289312822) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961242) (lf 1130512368859136032) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211535))) (node (node (node (lf 1237127) (lf 3359067) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 8486511165991677591580) (lf 26940786647049) (lf 26940786647049)) (node (lf 1777861) (lf 116561923440716) (lf 1777861) (lf 1777861)) (node (lf 13208400242012121219110) (lf 972852292208459784) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5435957261) (lf 10201653272) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 6862999537914772619308) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 16107044954) (lf 13893198023) (lf 13893198023)) (node (lf 1076488969238724782) (lf 7969849217236121141290) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 48930482233353) (lf 1035930177937129530) (lf 48930482233353) (lf 48930482233353)) (node (lf 1107989974220161190) (lf 918833286070501428) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122609976631495) (lf 1130517865075179532) (lf 122609976631495) (lf 122609976631495)) (lf 16712130777)) (node (node (lf 1335331) (lf 116558433779736) (lf 1335331) (lf 1335331)) (node (lf 1441185969645944864) (lf 954863182601158710) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 14832804045) (lf 1130534359360454692) (lf 14832804045) (lf 14832804045)) (lf 3391773))) (node (node (node (lf 221195) (lf 3457381) (lf 221195) (lf 221195)) (node (lf 32438613270563) (lf 7527082322370501181480) (lf 32438613270563) (lf 32438613270563)) (node (lf 99740291233317385855918090) (lf 9150666036628746534988) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175112361) (lf 8781623031379431981064) (lf 16175112361) (lf 16175112361))) (node (node (lf 14027202705) (lf 1026913083077722152) (lf 14027202705) (lf 14027202705)) (node (lf 62125695672361) (lf 7822257251347178405932) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178595533) (lf 8855491124144743727206) (lf 132505178595533) (lf 132505178595533)) (node (lf 9445818464107209818288) (lf 8781650082664010203198) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 50031738740763) (lf 131950724382810) (lf 50031738740763) (lf 50031738740763)) (node (lf 991285) (lf 8412679166894570913844) (lf 991285) (lf 991285)) (node (lf 66526963769429) (lf 138004682096660) (lf 66526963769429) (lf 66526963769429)) (lf 2105581)) (node (node (lf 15235113123) (lf 131951596797976) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 1035927976699183158) (lf 15235375299) (lf 15235375299)) (node (lf 1843297) (lf 1130517867088445482) (lf 1843297) (lf 1843297)) (lf 3375405))))) (node (node (node (node (node (lf 548871) (lf 3211569) (lf 548871) (lf 548871)) (node (lf 55528357437477) (lf 8264898035527627112476) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953868503918561476612) (lf 8412724203990356328502) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 53332689952801) (lf 1130511270421233712) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1400971) (lf 3359083) (lf 1400971) (lf 1400971)) (node (lf 90068884532267570048622602) (lf 9150395800859894513704) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129206509461699) (lf 1008922871206723668) (lf 129206509461699) (lf 129206509461699)) (node (lf 16712081577) (lf 6051252709085342334988) (lf 16712081577) (lf 16712081577))) (node (node (lf 10403111059) (lf 11274616839) (lf 10403111059) (lf 10403111059)) (node (lf 97318524526761) (lf 8855274919476792344620) (lf 97318524526761) (lf 97318524526761)) (node (lf 132506252353741) (lf 9150666053121420951658) (lf 132506252353741) (lf 132506252353741)) (lf 974931)) (node (node (lf 85232590957988797898440714) (lf 1117015861950873696) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 991257) (lf 117659824472116) (lf 991257) (lf 991257)) (node (lf 14564384981) (lf 1130496975025029142) (lf 14564384981) (lf 14564384981)) (lf 17249018081))) (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 6641602578041397330052) (lf 8412526031313100505116) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840311429) (lf 918836584605384762) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746396616225063072) (lf 1130514570298343492) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 6346382602072256233604) (lf 3252619) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 8855274917277769089064) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849541) (lf 1053959967663145046) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224435015574619766954) (lf 7010510428015306260502) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 84023517438318590189256710) (lf 1008905281637974068) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 92484965266054652776169490) (lf 9150611975841031946284) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14430134467) (lf 1130485978969063432) (lf 14430134467) (lf 14430134467)) (lf 1859795)) (node (node (lf 87971467575436) (lf 6641584554839210524696) (lf 87971467575436) (lf 87971467575436)) (node (lf 1126004372998013082) (lf 125356405981236) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 136904298930329) (lf 1130512368456482842) (lf 136904298930329) (lf 136904298930329)) (lf 3383707))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (node (lf 8486322021408760414342) (lf 7822338307344378200092) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564253893) (lf 8855473085556978401338) (lf 14564253893) (lf 14564253893)) (node (lf 13134604253569890156580) (lf 1130534362313244752) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (node (lf 1062944631225090188) (lf 123156577386536) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449747535) (lf 1117015860944044122) (lf 7449747535) (lf 7449747535)) (node (lf 62129856897071) (lf 7674638258362913259556) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2214797335) (lf 1008906381149601846) (lf 2214797335) (lf 2214797335)) (node (lf 16376045732) (lf 8486322028001467220020) (lf 16376045732) (lf 16376045732)) (node (lf 48934106488855) (lf 1130485979237498892) (lf 48934106488855) (lf 48934106488855)) (lf 7986798647)) (node (node (lf 6509830173) (lf 8264961083723387158552) (lf 6509830173) (lf 6509830173)) (node (lf 12819316918) (lf 9150422830154240180278) (lf 12819316918) (lf 12819316918)) (node (lf 6241869901) (lf 1130534359092019232) (lf 6241869901) (lf 6241869901)) (lf 3178773))) (node (node (node (lf 79790579942186610048679940) (lf 3211615) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11342766245) (lf 126454307012636) (lf 11342766245) (lf 11342766245)) (node (lf 1712265) (lf 1053954470105006156) (lf 1712265) (lf 1712265)) (node (lf 9076870067985174806694) (lf 8191029983444245594120) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436088337) (lf 774711504212951080) (lf 5436088337) (lf 5436088337)) (node (lf 16040468655) (lf 8264952087519248678956) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 126458870415456) (lf 16040845519) (lf 16040845519)) (node (lf 1657386792661942320) (lf 8781623053369664536624) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 119307817394313) (lf 12483354682) (lf 119307817394313) (lf 119307817394313)) (node (lf 450613) (lf 7896161325630509187124) (lf 450613) (lf 450613)) (node (lf 9076798002144061571222) (lf 137999044263956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1007707)) (node (node (lf 6644097059) (lf 1053925882802683928) (lf 6644097059) (lf 6644097059)) (node (lf 5033746499) (lf 8855392018564662329398) (lf 5033746499) (lf 5033746499)) (node (lf 53332690001999) (lf 1130512369261789222) (lf 53332690001999) (lf 53332690001999)) (lf 3178789)))) (node (node (node (node (lf 548899) (lf 3424565) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 6641602571436743295004) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369543875) (lf 9150593966940080570422) (lf 15369543875) (lf 15369543875)) (node (lf 12986944728738600517664) (lf 1130522265537675312) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 42334217805837) (lf 3506539) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204227498147) (lf 7822239234749645635624) (lf 129204227498147) (lf 129204227498147)) (node (lf 1053954476615417994) (lf 8486511196778003169364) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 61030076801099) (lf 7969786150348663422988) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 14161240211) (lf 837764098019508268) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833321) (lf 112161729380396) (lf 132503030833321) (lf 132503030833321)) (node (lf 8855446076609906966672) (lf 137998105485324) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 811059)) (node (node (lf 102265051635850) (lf 1053968763756265479) (lf 102265051635850) (lf 102265051635850)) (node (lf 34638710399003) (lf 1053941275965472820) (lf 34638710399003) (lf 34638710399003)) (node (lf 136904298930391) (lf 1130514567211335702) (lf 136904298930391) (lf 136904298930391)) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 98966515908636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687883331) (lf 116560715481146) (lf 56630687883331) (lf 56630687883331)) (node (lf 7181492323) (lf 1130534361507938372) (lf 7181492323) (lf 7181492323))) (node (node (lf 7527046286980775231620) (lf 3449251) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055082509) (lf 8634031081983163662376) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 9150593984532266614870) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726093) (lf 8781505945485701529622) (lf 15906726093) (lf 15906726093))) (node (node (lf 100615582834835) (lf 1116991672695062580) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170899) (lf 9150638997438796218412) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 1130494775062216712) (lf 48933972254741) (lf 48933972254741)) (lf 991349)) (node (node (lf 120957017759884) (lf 8264916047727113371672) (lf 120957017759884) (lf 120957017759884)) (node (lf 4094124077) (lf 9150639001836842729524) (lf 4094124077) (lf 4094124077)) (node (lf 52233044189211) (lf 1130525562596212762) (lf 52233044189211) (lf 52233044189211)) (lf 3293449))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663461) (lf 112160655638556) (lf 26940786663461) (lf 26940786663461)) (node (lf 1712327) (lf 128655343566906) (lf 1712327) (lf 1712327)) (node (lf 9003074083391570215076) (lf 630578715964833800) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1695879) (lf 756688309610414104) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 8855473075661373751336) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 1053968763756265562) (lf 6375989319) (lf 6375989319)) (node (lf 13503521126143398363182) (lf 7969786164642314584102) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5972893719) (lf 1116992772475125814) (lf 5972893719) (lf 5972893719)) (node (lf 3691307031) (lf 100067638165556) (lf 3691307031) (lf 3691307031)) (node (lf 65427317907527) (lf 1130494775330652172) (lf 65427317907527) (lf 65427317907527)) (lf 16712130743)) (node (node (lf 123705863938201) (lf 837753099614896152) (lf 123705863938201) (lf 123705863938201)) (node (lf 516157) (lf 918834385582129206) (lf 516157) (lf 516157)) (node (lf 6510321693) (lf 1130500274499485732) (lf 6510321693) (lf 6510321693)) (lf 3227927))) (node (node (node (lf 9740061028098951421958) (lf 3408225) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 97318121808009) (lf 131951865233436) (lf 97318121808009) (lf 97318121808009)) (node (lf 50033081294923) (lf 9150593979034708475980) (lf 50033081294923) (lf 50033081294923)) (node (lf 15504023721) (lf 8191102041038283653128) (lf 15504023721) (lf 15504023721))) (node (node (lf 11879456909) (lf 918826692020633640) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 6863008545114027376684) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192781) (lf 136354475212896) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363537) (lf 7969885257028256448574) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 972865490711134344) (lf 1117009265149542484) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 450601) (lf 8486457135990288580660) (lf 450601) (lf 450601)) (node (lf 1777753) (lf 138000118136852) (lf 1777753) (lf 1777753)) (lf 1007709)) (node (node (lf 11476967587) (lf 9150593950447406153752) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 8412679167994082541622) (lf 13624713411) (lf 13624713411)) (node (lf 12913148743045081579550) (lf 1130525563401519142) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3260711)))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 94568469331996) (lf 125906229436579) (lf 125906229436579)) (node (lf 14295867589) (lf 125356540198966) (lf 14295867589) (lf 14295867589)) (node (lf 123710025179297) (lf 1130512370872401982) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 81000834017453136398098442) (lf 3408241) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 6862972516324592599178) (lf 8412535045109425029160) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 125358553464916) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355992209000575549514) (lf 972859988789870612) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 46732801155093) (lf 11543863340) (lf 46732801155093) (lf 46732801155093)) (node (lf 8855234388183685070992) (lf 117659287601196) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5704933395) (lf 138000118751274) (lf 5704933395) (lf 5704933395)) (lf 2007219)) (node (node (lf 18143888236565) (lf 1080992560946429959) (lf 18143888236565) (lf 18143888236565)) (node (lf 32439015923739) (lf 8412724202890844700724) (lf 32439015923739) (lf 32439015923739)) (node (lf 136903762043033) (lf 1130534358420930582) (lf 136903762043033) (lf 136903762043033)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 3342663) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 819740900128636956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 1053944574500356154) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772475619) (lf 1130525565549002822) (lf 15772475619) (lf 15772475619))) (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 11068316686594672459788) (lf 1008898681950912552) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8707800064226900869260) (lf 126458199326806) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177901) (lf 7010483408616565243930) (lf 16175177901) (lf 16175177901))) (node (node (lf 963853893275631750) (lf 12080701492) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12550824099) (lf 136350985551916) (lf 12550824099) (lf 12550824099)) (node (lf 9003002018649834406084) (lf 1130512367248523272) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2040053)) (node (node (lf 2080595991) (lf 7896017195049270280216) (lf 2080595991) (lf 2080595991)) (node (lf 4094074925) (lf 136351522422836) (lf 4094074925) (lf 4094074925)) (node (lf 52232909840411) (lf 1130496975696117792) (lf 52232909840411) (lf 52232909840411)) (lf 3293453))) (node (node (node (lf 319495) (lf 3359063) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 116558702215196) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630345) (lf 954875277229064268) (lf 1630345) (lf 1630345)) (node (lf 65428391780423) (lf 693629111150739464) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1140957193) (lf 837753102903230488) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 131952670539816) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 1117021358502264922) (lf 14027448519) (lf 14027448519)) (node (lf 1080995317913796782) (lf 8191246172719034187814) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 48929945329673) (lf 918836587893719098) (lf 48929945329673) (lf 48929945329673)) (node (lf 65425170161703) (lf 102266661453876) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610110881991) (lf 1130507969470382092) (lf 122610110881991) (lf 122610110881991)) (lf 2039929)) (node (node (lf 123156108116120) (lf 7896161310237346398232) (lf 123156108116120) (lf 123156108116120)) (node (lf 4228259873) (lf 9150503894947532996662) (lf 4228259873) (lf 4228259873)) (node (lf 15101305045) (lf 1130517866685792292) (lf 15101305045) (lf 15101305045)) (lf 3244315))) (node (node (node (lf 11342651529) (lf 3375461) (lf 11342651529) (lf 11342651529)) (node (lf 792726454291169416) (lf 8633850937998068514856) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 58829979607107) (lf 126457528238156) (lf 58829979607107) (lf 58829979607107)) (node (lf 16711999657) (lf 8191246156226359771144) (lf 16711999657) (lf 16711999657))) (node (node (lf 14026940553) (lf 963862688562855976) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 9150404810258172526636) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298487312) (lf 9150666049822886068324) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17248952529) (lf 8191291221909447508030) (lf 17248952529) (lf 17248952529))) (node (node (lf 50029859676187) (lf 14362402902) (lf 50029859676187) (lf 50029859676187)) (node (lf 8120623129) (lf 116560312827956) (lf 8120623129) (lf 8120623129)) (node (lf 66526963769431) (lf 138002265882644) (lf 66526963769431) (lf 66526963769431)) (lf 2056429)) (node (node (lf 12013854883) (lf 126454038577176) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 117659958689846) (lf 14161600707) (lf 14161600707)) (node (lf 15034212558) (lf 1130511270018580522) (lf 15034212558) (lf 15034212558)) (lf 3244331)))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 7822230220953321111580) (lf 125906229469349) (lf 125906229469349)) (node (lf 14295801989) (lf 128655075131446) (lf 14295801989) (lf 14295801989)) (node (lf 8302034753247350751392) (lf 1130525565012131902) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 95118293049477) (lf 3359091) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633913991695749628042) (lf 100066832859176) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12249052440094493409292) (lf 128657088397396) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 131407546245291) (lf 855771894291628052) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1237015) (lf 918833289358835764) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 1116987273641672748) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 138002266234954) (lf 6107586579) (lf 6107586579)) (lf 2023603)) (node (node (lf 85837127663781805736280076) (lf 16644104312) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 105015911276715) (lf 9150593965840568942644) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368537) (lf 1130496975293464602) (lf 14564368537) (lf 14564368537)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 3293515) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360931) (lf 7527109337371195686940) (lf 100617059360931) (lf 100617059360931)) (node (lf 15503843527) (lf 123157785346106) (lf 15503843527) (lf 15503843527)) (node (lf 8634112179769926238370) (lf 1130525565817438282) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 81605370723245044590002182) (lf 3441021) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 11275026472) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 131955757547606) (lf 1695823) (lf 1695823)) (node (lf 8855504637150434525356) (lf 8191210137324945391642) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1253401) (lf 918834388870463542) (lf 1253401) (lf 1253401)) (node (lf 3557072917) (lf 7896026217641687826484) (lf 3557072917) (lf 3557072917)) (node (lf 1098999269854716100) (lf 1130522262853320712) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 8121147495)) (node (node (lf 6375596055) (lf 9150395792063801491480) (lf 6375596055) (lf 6375596055)) (node (lf 4228341815) (lf 8264979114614571089974) (lf 4228341815) (lf 4228341815)) (node (lf 104576584816600607743361050) (lf 1130514567882424352) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244303))) (node (node (node (lf 1368199) (lf 3391835) (lf 1368199) (lf 1368199)) (node (lf 2751766537) (lf 9150593952646429409308) (lf 2751766537) (lf 2751766537)) (node (lf 14564237449) (lf 963882476483821644) (lf 14564237449) (lf 14564237449)) (node (lf 16040911047) (lf 5903633718300100444168) (lf 16040911047) (lf 16040911047))) (node (node (lf 2214731785) (lf 10201686040) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 7527082324569524437036) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 16643981402) (lf 14966972619) (lf 14966972619)) (node (lf 1974385) (lf 8781505956480817807402) (lf 1974385) (lf 1974385))) (node (node (lf 5972893705) (lf 1053944574500093959) (lf 5972893705) (lf 5972893705)) (node (lf 1107989974220161174) (lf 8265060178308352278580) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 118211661586583) (lf 972854493581082636) (lf 118211661586583) (lf 118211661586583)) (lf 17249018073)) (node (node (lf 2617548835) (lf 8265105198911463276568) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 8265096208204882935862) (lf 1597507) (lf 1597507)) (node (lf 14832803997) (lf 1130496976098770982) (lf 14832803997) (lf 14832803997)) (lf 3440925))) (node (node (node (lf 352267) (lf 3506533) (lf 352267) (lf 352267)) (node (lf 58826892337187) (lf 7896017203845363302440) (lf 58826892337187) (lf 58826892337187)) (node (lf 99740291233317385788735498) (lf 136353133035596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040037) (lf 738667307118788620) (lf 2040037) (lf 2040037))) (node (node (lf 1204243) (lf 1035920282332479528) (lf 1204243) (lf 1204243)) (node (lf 7583703085) (lf 837764094731173932) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353743) (lf 128658296356966) (lf 132506252353743) (lf 132506252353743)) (node (lf 958563) (lf 8191327255104513048646) (lf 958563) (lf 958563))) (node (node (lf 50031738707987) (lf 136348770959450) (lf 50031738707987) (lf 50031738707987)) (node (lf 8120606761) (lf 8486466143189543338036) (lf 8120606761) (lf 8120606761)) (node (lf 53332287332377) (lf 1130488178931875862) (lf 53332287332377) (lf 53332287332377)) (lf 2105565)) (node (node (lf 8338730055520019054755) (lf 136349643374616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 1053942375477100598) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690051161) (lf 1130522265135022122) (lf 53332690051161) (lf 53332690051161)) (lf 3440941))))))
set_option maxRecDepth 524288 in
private def p37129 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f0e7df80be9e873d0c05f4fc187b636f27dfc7cf1f7b229c3df4f438f823d0c092480b8f3e202a7ddc1b7037636527dcc00508653ede3498d8e9f6701f403f8d9e9f6303a40708d3a9f5f36840db8d889f5b08245764f9f80ce3e1e05f883d9f0e1ea2003c83d000e1ddc3b68fb505863e5e17583c89f270b3c02b876d017e1efc3cb83c70fda0d2411a4f8d9f1e3cae1a483c6939f1db47bf483d9ede0d244e78007057e384c41e8d4300a60af470182cd0eda0f241778df104ae3e3c3f4878f1e553de60d28f709e57098407080530f5235f401a815500cd20f63b683c7139e012c7958dc71ef2016c41e87250e320d840b0827300f13de64e7804b00b61c9438a82ef03da099412283450cda08b2795c9cf000e0afc7c94f2780b601e24e7c0071f6a24563bb876d0ed60b14164808705d6056241ec76d1ef11f36164815983de0a7a003c2311c0624547d68fb51c260a9c6b180ed0462380c7d68fb51c2624541538d6301060a8c6ee804b014e35f40d28db102b20654003415982b2055472584691a85001e48a82311c063eb47da8e13054e358c04182a31bba012c6be80ab059a01fc0818fb3000e365c02a81b71f6204943e687cf0f261e5c3ea87bf030602fc3ec8f831c8239342608f9e800f3ecc3928715122a08c47018fad1f6a384c1538d6301060a8c6ee804b014e0d140558493059a285c03f87790eee001c3ec8e410b6e39347918e47096620f42a089cf0ac238e24e7c4c107ce0164218882d0f1e1ea442384f505fa01bc2308d42907b1db47cb85fa8fb3124c3b58f470952129471c8e2f1c8e016426183e1030e393426f85f70bf617f42a08f2a8f3722d44164187898601640dd80bf0f761efc3c78797108e20c427985e50861001e70982a71ac635f408182cd01060a8c6ee804b00fe1dac0038e411e8e12a42528e391c8e016426181871c9a06ec0c180bf0faa17ce45b87bc830f1dac7a384df092217dc01681cf0c2e3c9c11740079c260a9c6b18d7d0206124c166808300fe1ddc3ba876b1f5e391c37e84c1000e3e3472685f3107a1e6c3ec818705020bfc66a45f380fe1db423e847905020f9c4e78e39039e17ca003c1830faa1f643c9879b0f7a20f405f800708f13ebe2498f23095e39347178f8303763eba7d9cfb31f6b1db417283c89f67384c07480e11c8e119c6a14fb18eda0d241a783cd05de37c27d7c3e3030611e43ec889310793e767ce87c29f5b371c1ed8fab05ca384a7d5c76d07913dfe17783c89ee31db4042818e942f1c9438c805d00be0d847bf4917824a019c3e588b50f51245659087750eda1c6438a83c70792031406882e51c263ea41ed8dc7122a2c5c09889b103b60e1c7b88b36922b1db458489171f1636c40bd8a17122a1dac2a085fb1c9a17942db8b251c82073c248802b026d3ea63b683c905de3e9e7b983c69f4b231c44f42318eda1dac04382309f47039c7234fa1894a12327cfcf231c8d3cee0448f3a9f3b08d47cdc79f0fe13e660c9802b09223e5e06883c8911322f44444f958fe202fc3cf87c29f270f6c7094f8b8eda3e2a118c2eb053508a6114801704613e460428f8a9f1f078c11a4f8d8eda06fc0dd8d971b623e2e08381929f1302fc4028f87916a1eea7c2c1971af93e0e3b584cf09963e0671c8f471c813dfe3b680cd07993df60f682429ef7017c17781ed0489226e37287a58f4a226a7bcc0c507913c9e34185011e4e11ac07980789eef1db47bac08503253dce392871906c13dc62c787609edf1db41e34f6d8eda3dae17983c89ed31cec20b85dd0a6d07e639d85890ec107de0fb81f90e593d9e2ce87609ec304c41b048718e7a3d823d1c8710f4622b43ac4f658b9614ca7b1c68706253d861948344917f1d3c7ab48b991721dca428c8510f46207645f87728f4f1e9c40e4f5f8e6e14842c485389eb31cdc7ac41cd839a06a27aec73b0a42162c2ef85389eb71cec7acc32b06893d5e39b87609147228c38847df8fbe3d5645788509ea7219443a88149107213442ec8c710b9215e4638856901f22bc407451f8e9215e4090855487cb1dcc45c88bf0f4e1e8c42e888310f616ec32186450e0e0f94021865d03be147a7a8c2e905313d3e2ee86b9084612ca28fc5150a3e1e362038011105222d43c64f4d8eb2183445688af10e13d2e1d283a9010e07bc17582988abb15842ae81109e93016c07a826f00f13d1e04484dd07ea12427a2c3050fd222d440243a98eda0ea22f9c4e30ac217ca7a1c8930fa13d0619583429e7f032c067802e9e7b1cc432481f38ee621ec45788be83e307c40f9872c9e77137c2484f3981e605840e94f378bb212e279ac4d90be53cce26084f69e633c8c7924f2f8bb212f2796c76b0eda313a795c43109e63ca6416856b916a211a2b2c56b0e3a1592793c7750ef2189a792cd390b6e3502250c08907de1282791c61909b217da250c4a109aa122a10bc225042e00ba790c5e10f053c7e2e3876708e63c762dd8f1b8ee6217478cc8c711711a7e34f82ed05353c5e4558879917a21e278ac7670b8e0ac4789c773100222744604f118bb21e0a787c7670b8e11cc2df4f0d8b8616f2087c10f03193c2e2918525005d3c2617f86e89e0f1da419283bf07560e62782c5c30ece179428c85ba9e07173424d4a9b86e60e1454d4f0185fe0ac23acc72f0eb1) (ReplayFast.packedGroup 6 0xb4c6ad8da91bd2375471f80571c56012c26981bb0fd61fb43c987970faa1efc44880bf0d9603a41408ff71c753ff62718fd09fef020c3b58f471fa636a407884d7014e3f440ca8e3f037606040818d769e8b37a469c8e2b01c23d127f5c1b1033202fc0498f318f7622d43d84e43809a02aa668c76d0ed6021c175829b19a224524fac083008a029a405c76d189108c63bc8045035902ce4e78fcf0e321c84333800701620b4c12687770eea02cc48a8231101635446ef8df901b613445968d3108ce1bf46fe86e113e92cb60198f7300d608dc3d4800f0f1e20b4219480b9fa602cc48a89cf0e321c84333800701620b4c126880b1c863cc47f582a716593fae7e78d4f1ab2348c71584d11ee53cc61268fea9c87093407280e101b6352c6918f231c85202e40580e901b63572059c9cf0e321c843338fd30162093400380b319a23ecc7fb8f311f62202a798cf311f4313547d04f3185a61dac7ff8ffd01ca03846958d291a723cc43498cce9fff13342688e309ffb3f3c3b6876b0f3e379c6d38e311c561a4c3f68c45199e1e5c0be8ff88f3f3ff471587f11ee61e7c69c88351fe13ff63b6876b1b3a37a434983e7188a333c219817d0f4320dc05f87a10f893dce3f487f10f1e1e7c3d488351ee53fde4e78cd101063f3c38c87210cce3f4c00380b105a609346ef8df91a6213440708ff701e23ff40688fa11bf60f9c219882d106a1e3c3cf87a90fe201ac00182369ffb3f4c6cf8fb300ba1db41e680d30692136411c8e010fda06ec7fdc7971ff31efc05f4ff78eee1dd437e8c4699a3020c3b6876b05d60a6c15e8276988f3ec4169876d1f66367c6fc8dfd1a6213443708cd1188e05f47dcc0bf0f761efc3c787970f5220c47b9cfb900d502ce04189cf0e321c843338fd3000e02c412687770eea03ac03b80b31fd6119c37e8f7313e93fd605f8ff388661efc45388309a030af414d49f580ee27d4392871504e61a2c1a18d0107022ea27b9cfcf00ba0b4c3b6876b0e461c643708e331bfa134417584691ee60a7c2b18029026d3fae233880a99fb1fc44358834901701fc7e787190e42199c16987770eea1bf42ae880b1c561fa43f6878f0f2e20143df8cfd0dc238cc6d58e4509a206ec05f4cfd8eda1dac67e8c4705020c12405c07f05a61db43b58deb1b3a37bc26386e1037633f462380bf05021f0c40583049f9f015c02c8de68abb01fc169876d0ed6157426386e119fa33446238281060a20143c787bb0fd202fc715817d1b3915766f58e331c5613447f540b381d6020c4e7800701620b4c12680b3016e0394074855d1f9e119c6f58e331c563fae3f8879f106a10cc21a83e70a8238ec26f85fa9f9f01747b984d91e46034c1758db69ee701743b68dfd1bd638cc17583cd01a60d2426f82391c761fc41f3879f106a10ca2aec0e90166020c169824d0eda1dac7218f730aba119c6fe8deb05d608dc7c5c1dd053d390e0748e431ee7119c7224e4381d202cc169855d1c56119c6f54e2b83c608da2aec0e9016e02cc3f8879f106a15742338e328abb10cc21a83e10a8a157422d84651c551576714845f1c8502c612689cf000e378402b82dd1fb63dcc0418f8b1f523fac6f981e30162119c70680e71b7205842ae8e111f9e08dc3f8879f106a115c7048433086a0f842a28e0708be383a7e7c65b08ae38222aecfd300ba0b7402b87251f9e20d43cf87f11fc208dc1a4865b026a04ec2ae8e089f9f3f6c02b8fcf09c6137c7048e0b0cb63fc61f384329fdf13647ed80571f42382c2fd8fd10a823f9e704865b1fab0f9c21b40b19bc23fac6f981e31fa6368406a80b105ba015c1268d3301be038c6dc8e0d1e4609dc708804b1faa1e4c3f582370cb63f8e2278e089fab020c7ed87f510723f547d08e0b0d2616dc142847d0542124c0554fa181061dac7d04fa78eda3e9a7eec3e70aa210da7c5cf730106273c6f080071fce3fac6f98fab01a23e2c7ee8fe29f17078c16e8057049a1dac7e98da11f1608dc32d8e091e8e382c3498fd11c223fb62db8cd89f173f4c6d08fdb05ba015c3f687f10f2e1e7c3df8835017e3e2c0dd8db91c223c8c7e78e0c9fd7020c7ed8de105ba015c126876d0ed60bac14d82bd079a0a7c1a481dd04ee08d43f8879f08c2115c41a8e071c120f847f4c65b08653f9e3b6876b00fa01fc6d08df31eee0bac7f2c029053d3f8e6c48fdb05ba015c12680bf0f7e1e5c3f6834f1fc3015c3b6876b046a3e3c0ee8df31fbf0bac14f4fdd81063e2c7d78fd79ef236e27b9c76d1ee60f1a7c5c1b1036636847c58d889fa315842fd4f73939e001c7e88e0d1bc224541188df303c60b741268057069208d43f687970f7e354c03d8fdb0e4a1c647b980bf01b236e47eb83609fb71dac26684d11fb3382c7a38e089faf354c03d8f231c22134c05f80d71a663f4c3bc81ad1e713f5626984d509ae382c704869307ce16dc23f4f739ee63f4c6d081bb036238447918db89fa3378448a82311be6078c16e824d00ae0d2411a87ed0f2e1efc6a9807b01ba131c05f8f731fa636840dd8fd11c213f4e0428f8a9fa301ec26387f10f3e20d43f5879310723f3c26f84e31c163824349849707ce11ea7e7c4c700ae17ec2a085611c12196c21a4fcd9e8e38da7e5c7cf02493f266d38f471b513f1e033800102493f163d988b7100d)) (q (ReplayFast.packedGroup 6 0x1dac3b6883e84c73f4c1a490411b1601546f1904d1ba209941318d351c0a41140a580e100ce1eac45b8d730f9204041b39046a09b3ddc1a49041010a0a843b5876d00520a746fa82a304d63812820c76d20820f327b7c47b1b460d247b7447b877e11ea41fc29d095f00a47bb447ba09a0ef4150876b0eda26748258fd31b3e11ec0ee829c88f70a843ba87770ed61db46cf8087053a0a6c00b802d03de07d406280d105960b8417684911b3636746d08db11b520abc02b8235010213346a487f1015621ac249883f08f60f8c6d284af1b561bf4829c6e11a11413682683bf20a5415e01c806aa0a70ef43b58c1f20a6366c1518da10e4a1c6482ac26b06b9414e1de87250e320d74131905187a63682827c34b1b3941361df8fd3077a412e39287190ed60d7c60f504985560a9c6e8826f1c09411e042876d1ae6046c0ca818ea08b00d46b950439f56410617982e5007d35160a281411ad23de46a2503f89b640f637586d8a0731f2445b87aaa05340a481c8a78a077367c3498da8a0730bdc7b689cf000e1dd43bb825504c234bc23386fd1bd61b8459a503781e6058403c4f259e4a34a281ac2551bdd40ce3b58b3116422c5c587855108e638c2818c76b0dba19cc36c502f859a0b3c6ef502d800601aa815c4e70bed40a617b8f6d007d409e1f38010a04b09746e45023a04640946a281971a9140960ce81991acd408e6b48d990336352a810c6dd0ce21b6280fcdbf0366363a3c9c7931afe06c46c0500b9b6e06c40d98d9f1fa6361a2f9c0bf0be61fd213ed00b04fa354280ec0eb00f1406e3b58dfb1e8e37e27c9c1e31f25406604382eb0eda1dac14f81dd1f25405e3b5848d131e124c0198092a02b078c32d823aa027015c7c782390cb637e2808cd871ade34c4807c1410249403607080db1a45402e15782a71b95402645387ac8167015c12b80b2a00f1a4c6f450058ed613342688de91e8e379a7e2c055017e3efc0964fb18a8215442fd8dee9f5303a405f4f8d918e204a30dc61b03b53e261a78c18931f1dac0448f47091a35642528e328fd7077c11b4793836606dc6cc46cb832a060a13ec2a31a9900fe01f8fa8816700d4033403f8eda3e5c01f40b19bd2196c718403f81663f4c00380b105a609344e787770eea1dac7d986cb0fd633443c98de901123d1c7e78de709a2263c13e86c3163a1bf47d084d50942353c2468de5054e00fc24983051e333f1404a4b1d8eda3374629828102fa1e5e7c4830484fb273c058898f000e1e5c13e498f81d2036c3c7cdeb1f42353a13ec007139e1dac7a38de709a23f3c05882d3049a1ddc3ba827d060a20143c78f19163a335448a8fa10df909f63b58f471f9e09343bb87750eda0a8c1538dc91a9e09cc7d08d2f0dfa3354625827d200e1a2c3c78d070f520e1c03747978ed61b846f58fa1122a353c1538b308f27001c4e78fd301661fac66886cb1f6602c4126898f000e196c0f1805701620b4c126876d1c621e5c3c980070cb602c4126876d0d921b0c7d88fa1122a35645908b0901b63e327d8c0b1049a1ddc3ba876d0dfa38cc66e8c5301d23e360be8f928f2f001c32d80b105a609343bb87750eda0a8c1538dd31ab209cc7d086fd1c663ec426386e10f2e0a04629479780ae1db43b58cd5189605f405f87bf0f2e1fb47c64f2b86923e3a668c76b1b3a36a432d8f471b4d1fae3658fd3016602c44e780070eee1dd43b586930fd6367432d8da719a2113c37e8d0899a31b842278daa8fd7001c36580b30162273c3f5869319a237bc7fe8de70cae194c68a86930eee1db43b590050b7216c480482a507222c14161821907622d5278cc7bb0fe60a1414381e102fa372405f827301c234ba3f5c0070d961a4c7e98fb3016602c432c86550cb63cac3f582a5200a16e42d88f1920131d8c44f83971e593c6668e8ffd1a41227e38887731e32227a803c7bb0fe602fc0be8288a00b1dac66c50039c663ff47224ff79ab23ff46b047eb83c6015c34982d3049a1db43c9c2850fea1e4c3f58f8c9fdb19147d2c7111f4a21da795c0070d961a4c668c76b1fd91b2e7e98fb30166001c05882d3049a273c3b6876b1bbe367c02b865b1bf23d1c7fe8cd11bf6380426681bb0b6e02fc3de87bf0f261e5c3ea88390fda1b2c7fb8f2b046940063618cd89fef0a843b5865b1bf23d1c6fd84cd0eee1dd4005800f03be060c23f84791b960654361808f19ba260c6a886fd1f7b03c44cbc04b014d1b2e02b84cd05a602fc3de879310721eec3c788051f260c1400786c308fd02ce7e9800701620b4c12689cf0ed602cc7a38ffd0d96265c6ef8e011b3e37ec269808119a2015c7fe8e010eda06ec05f87bf0f2e0f1c3f683490471334607480e11bfa1144698499788ae3342365c0b31ffa3f4c00380b105a609344e786cb131e1a4c7de8d9d132e37ba7dec07f00ae078c71582850fd622dc3fa4997800e273c12680b101661b2c4c7869304f21ddc3b585b7199e2c7433b82c30432335c1be8b8e931f01fc7fe876b1e8e3f4c6d48de91c7e06ec0f184d31f2603a40708e3b08a234e2365c2ff0d9522467de87ec8d973ff47e982d3049a3fdc26686930d9622443cb87ed131e37bc02b8e2a931f09343b589970ce6263c8008cce932f1dac4cb8cd5200338ac2db8d9c9fef0a9c15182a100fe3ff43b58f471fa6) (q (ReplayFast.packedGroup 6 0x362c7118e1b1aae15447d09131194d44ae3918719085a15b489551599ac23e8472250a38eda428a8abcd631f42391a877ce1f1c36355c2db90eea2ab38046a88dfd0b6e3e846fd51539be61bc46fe5151a18a38628a7c3950311453671c8dbd1ffe131c0cc898ea297362c6c790fb2215434e3e0889310d237e46db8e010bda181c30290d2a2931db48a3c395187945161ca91438ed61db487f51419b2a16dc6c7513f9c9a16dc7c0513d9b2e13346c7513ba0ee37e43329136a27344e416b82d91c2e19947115139a0ee37d46fc8665214d1e564538794a26f406c2668e02a25f429c8974f818ed63e0289ac76b1c2e387c7a385b71c3144ce80d85b71c0144c63498e18a25f37d416c8e22a25b124488283ef1c2944ae6c38e012253154465651278eda30f41ca8d871c0215442f7512586920f02891c26b06254486249848ca23f36dc0cb8d6ea23b0504034511b892613ca88cc141024d445e0298145024d44563038c3ea22719c418d51118a9e227a881c053002e00c4881510f8e46178c38c842d0ada1db461e8c310b6e15446c7510d84c640ec6d8510b8d2611fa884c38f113d441e2db8a5aa14f0b5c85351058f7e229c41887bb116a1ea41ef802d00a600e40358433213b093484e510380d609341225101892237ea87fc693189d43f61dd889e8ccb1dac33250fb85ae0e54006800f031211dc14450f987aa36e27dcc105069a04922a9c0531f71152e08285b70d1e06240c185ed0bde0e4c2e785530a96227a87bcf471c7d43d62a88fc49f97229c7e54fff9ffe38e42648e409013014c01b825d00ce1eb44538809060a0f5c879c2a31be943c63dd80bea1df3e8470c50eda15a0b446fa50eb8f2e0f5c6fa82a31ba143a67d98d9f03c63e527e4c76b0996133c7e450e787ae382a872c65f1c11438e1ca8c32a1c31dac26584cf1c32437e7a38e16a1bb437416e82df1bc543766f882db1c453f367e68e3ea1b70f5c6db50d98b6e42e286bc0bf21ab1eec45a87a900d5434e6ff844d1bf943466fd85b719a5433e03e8de51a9e00e40cc8092a19b0d5c865c353113d43263498c36a18f110c22985669f2b3e5411b50c58d263362861c76b210142663b584cd09a24262860c6931be9228645e88a10e2142fe0a5906e8f6f02443db87f0a17b078c1ca82a1050542ee37c831aa1731db460283bf187942de0298253006e019a7c3cf8700dd42d62a085fd0be942ce0a280df04ae0b3c48b50b18ca21b72857ce0320ea37724b8c7790e321dd43b5872300fe01ec0408db71aa237ec80d8f471f4215442b686231bfa181c4b850ad85ae0b3470250ab87aa3712332c6650db942a601a8d6ca14f0b7c70150a5869a3862851c551186142861a68df4a13f0f546c0509d8ca2091284dc60709f13f1e36f831a9f07198436e491780a61ebc43587f1046a002c00189168f5f014c3d787d31f8d134e2698f829123224411c50999b7e3d1c6de509785420c4a84ac4cb017d424e70283551b1142463b682e507991bb637686d682b31dac3b68dcf1be6021c0ac508da11a36c283ac1ef20e9423e4188430a11b0e54701508b85c2377a844c81b106d421e376831aa10b020c3b5876d05760a6a841c2e721031bb436c507f9e6202fa83dc0bf20f613ca83ec0bf09f241ee2b587baa07340e408d50799be60e547025077810e351283ac76b0eda021c15c829c9a7f052469f507380a6035c048806920e340243da506f820a0492836c395050541ae2e185190bca16f2834c157029a3592833c2e3062541963bb876b0eda0b24163904d85c20a7a6a2c76b0eda41320c7c0850eda063c3bc81af01163f4c6a28d6502a23602831c83108654186392871906b9417e42587b990361ee23dbc86b0f6d416607782bf0625098e131837920b1265e04180ef057e265a82ecfb51b4141663928715068a416282dc5a50b2a17d282cc76b1761415602d8779035a08c480e504d83ea0ba414f504b85c6090a823c773115622f445d50438e321c8c2b681630ac5410605f883d907a01a27c5c015008a370e0d78190829305246c0815d1a4d05260a681491a5534fe6c98dc3028a34fa7bec8311edf0f9c2184f658de21b62626c2e31ef9302e331824890bf22f442f4af584c61dac1b78c1e915b22bc456484f9b463f4c6c542638ed6098c56a4807917a213a131c2630736410c6058c4d100e24466dd83db1c09201e4888c4d1fa6362c02a8e050ed61db40c9818f1ef200a401581951aae35cc03d80db007602443d988b70f7a201c57a829f01a20b2c1768491060a388c70c86e1099a386c05f8f23037e387a57ac7150e4a1c643bb876b058a0d7c1a28af506ce2ba2626cfd30e4a1c641af881390263cb2488c7770ed6021c04182c51221302e1cd8da120860f4c6d1484d80ae1dac3b68f8f046a3e2c6cf439ba0863cb439287190736368c82a8813877e1dac60f47a78f4e204a1cdcfd30e4a1c641af8f2d0ed60e6c1df8c1e87371c9438c835f1e5a362c62682710ed62ffc68d83ab0e2a1c9438c87630eea0d0c6e88b49067e0cf41be837b073630744e488130ec216842d388c70ade2f94605884d0a2a3d92626c34f04d6378a41fc37d1899098e1318f2c88f741446d14263a086098c23d8da31fa6412a131c47b1ede098c1a490411fa60d3c6c547c99c3213347114265810a) (ReplayFast.packedGroup 6 0x14c41888a70f7e02fc1668fb51c2145d60a284e51c6e0f9c06380cb0982038c00d807d00a61dac0dc90d51c020b5c05f87bb0f7a1efc45a88b7114e211c3fa88310866194436b86df09ea124c2398495092e0a1c7168d611c870a8472150d580a61dac3b68d45053e37bc0f782db21aa376a875c65102ff1bac36a414582fe13ac0a282ed05e20b9c16580d1019216dc0dd801b00fa1dac8ba8f47091a3e8424883df22f245ec28180530ed61b54328917d1bce382412b90eaa2fb014c2678ffb20c545ee07080d71aa5418e0299062a2f316dc0dd807d00a645546f9901b1bbe035c01984cf04ae435a8bac2ed05e20b9c16580d100a637ec7058de904ae1bac875c1e30ed61db436a8651046e1fb44538c530fee0bfc141417f828a0bcc16580d1019216dc3b5817f226a386470d8f9d891a124424983df22c905fe0a282f105ce0b2c06880c90b5e16d42db81bb003601f4029876b02fe3e747a3848d0922124c1ef83ef21d6194436a86df22d237ac7068e331c52095c07084cf0072435a8b4c1bb00fa014c07184c5017e1eec45a910f908e13d2875c1bb00fa43ac6f58e0d1c66095c07084cf0aa543ae0dd807d00a6038c26291651bce38240f1903d84ae3e527cec0530ec61dac68f8e3b1c1637a407184c503c6095c05f8f950f761ef43df8651116a22dc45386d5100a1fd43f686df060a0a2411a82a50c5e43320a2c5b70ed61db40a28f9d09b61b648b18feb8ed63faa7cec76b2042006c0a2903d0b6e06ec03e84e509c238c47ce910ea07f3ed4705503d8b6e1db48b7916b20630f246fa41458ed640fc0a24feb81121244010850a9013136c3b5903c830f1dac3b68087053e007c8b44145a1d60ef43bc87770ed605fc13c82d7030e02247a384e1091a124436c86dd092600b4010801907be0fbc36f80d3097a0354076809d01de40c43308669045645d46e98d8d1b7a38240a28808830f05fc16b90eb0b6e06ec00d807d00a61dac8a08e3b020a038c26280bf0f761ef43df88b5116e229c3d488470faa1fd441887ed0302061c36c86dd0dbe19448b98e310cca37a41aa81e30475061e71d84c501c6032c06780c709ca38c48138feb050505fe2db81bb00fa1dac0bf8187011213840108490a1d716dc00d87770ed61db402e90eb09b61b6437891690a1637ec705917701a6020c6ad82c5054e243a8bbce0b01f645b61eb8dbe8a171dac044850b091945a63bb876b0eda021c14d829f01a607bc8b650eb80ba0ef40dd801b00fa014c3bc87770ed6061c13c82d722d202247a384e1091a124406986d90dba124c016801907be0fbc06a86df097a03b404e80ef20621984334822b22ea38cc6f38dbd1c12131412b90eaa2eb06ec03e8053099e45946eb8deb1b82383412990eaa2d316dc0dd807d00a61dac71d80e3098a02fc3dd87bf116a229c423883122d21b6436e86df0ca245cc32f8e30a2e71314071805309f2179421a516980fa16dc71d80e30376014c26280bf0f7e229c41887bd116e1fd43ea87bb116a1ea402e80cb018e1394718902705063fac0c080ff001a00048b0c43100d242762a0813f026d409e02981dd001e000c0f1843300d642746f44feb832a1de43bb82a11fd6029c056804d09653fae3bc87770eda12e46ad808f1855061e2db81bb00fa05fc8b5901b22c23faa0bfce3b098a457a00dc17d02fe061c00d80cd05e6409c70f401b8eda006c880c3c91c3d006e3b5876d072a409c700801f00360a7a0c3c17b02fa01f40299101030e13ac8b482cb05ce0bcc17690ef1bea438470280d700660a9c83f8090a2e30084069516f8eda458e1e48e18830f440403e87790eee1dac8b1808909c21234248849307be0fbc25e808b22d20b2c17990ef030e44d28b4c76b22c613848105163a20216dc3b68f6b1c3144062db876b0eda0e548b1801f0036008406680cf053e4402813c07d0eee1dac3b683951c02021c6a282ed053645ac14f8def1c7e07740f782db1bb6094c01b90271c8a136c8b7502780a61dac07184c11f2a02fc32887bd0dba22dc2728791204e38da7cece3b098a014c3b68e191c760bcc07183cd06920d646f482d503c609647ce80be8a17142c06951638b6e05f403e87770ed61db41ca91632266021c6a282ed05360a7c0ee81ef22d638c48b484d722df1b6406986f122db03c4164516b8eda021c3b582ed053e00b42708490a2d3014c3b58e311c7637a46ea84e501c6131416d82530dba19447ca5163872a16dc0bd817d00fa014c3b584cf1fd6458427580fb09b6459c6fd91550112123406b803301a6124c04982cb20fd458626785b700fa1de43bb876b22be0224270848d0922124c01683df07de12f48b180ed22ca034c1768dfca2bf014c3b5876d1bf638ec0438d4505da038c8af4feb899e16dc03e80530ed6458427584db22ce37ec6db91550112123406f803309263fac16582d122a61b628b3c4db0ed60bb481e5161899e16dc03e87790eee1dac3b69161011213842468491092600b41ef83ef097a022c8b1916522aa0bb414f516580fa061e0718186a2c71dac3b682cb05a2034c14f80ef1be54586029876b0eda36fc6fd80df010e3514176915f853e37a40f782db22bb375486ac0bf04a600dc86a515b8ed61b643328e090de238ca898ce4d0aa2365a653c7230e3210b42b6876b1c3e)))) (q (q (ReplayFast.packedGroup 6 0x6c8998e0322ca1f6406b9154859b0264044801b09a606ec03e80530ed645dc166805f20ee44cc85380bf1f3a128426a8df7220a12427ced077214e02242d785b50b6e1dac6fe8711018e3e72388d0771bfa134c03e81bb00a6429c05f87bb116a211c70187750eee1db438888a50dfa40246f948a58ce619c48c04711a0ee37f4269807d0376014c85380bf0f7e229c41887bb116a211c7018d170ec61dd43bb876b07260e3c1f586510ca6195c38888a5113a22348c086fd1be61b8434e8d08a303017c044876b04d60914016848f09260c6c36f84f4a2ef02243b5876d01aa038406b80e322aa0a7c00f80d309aa38348428d5c859b006c1de90dd0e321dac04c8f470e42199c04484d3037601f402987750eee1db405f87bb116a1ec416687d905360a7c150802d03de124424784d5092645dc0bd8c4f18921b0c62986fd210a44548bfc033012945de24982a100a602fc3dd88b50f621c6439086670eea1ddc3b58097222a421405286fd22bb29bc53586c314cd44566a78d591a9a444632d82530aa51f6600d84d300fa06ec1de90dd00a602fc3df88a710621c643b580991e8e1c8433385af0b6a1d8c3b691331a2e377c32d8c4907260e3c1f5c05302ee10d41f59110859b022403e876b0eda380c14d829f054200b40f7848f1bba124c3ec8037012a358a04cc5b70036134c0dd807d059a02646fd91151c320bbc172903f22b944562db82cd222a0b8c8ba51158b6e02646fd83951bd20d2c1de87250e321db41ae8bc881330b3416580c9003616dc26981bb00fa014c1758d4505c238646f48e0b01c202fc3e0889310320264605c34b0781026600d84d300fa06ec16682cb00a616dc1708e0b01c203246a28de904ae39041758e190132347c2d785b50ec60e4c1c78691089e02c2348c0bf0f7e229c3f68f950472079c1ab889e859b026400d85b71c8216bc2da84d3037601f402982cd1bf60b6460591151c3240fc05f87bd0f7e1f0445b88a711261fd43f68819139e1a4281fc0e1207d44566fd876d072a25a44b380d301fa45da605c01b0b6e39041668dfb05b2026426981bb00fa014c3b680c709ae302c05f80e101ae382c6ad8fb51c320e5488086f904d60c5c55482bf04be3752605c01b0b6e39041668dfb05b202643b687bf114e1fb488a8e19079a0d2460589cf1bd144561ca911522eb0f4c705511589ae440406386f90ce5440672087210e321db488a42cd803616dc72084d3037601f450180e101ae382c8428d5a8133006c2db85af0b6a134c0dd807d00a638ec0718099059602fc3e08893103244046fd82cd1c320bbc172915d9bd2382c85fc2571f250b362db8e3b1c821dd43bb876d072a0b3417190be859b16dc1668e40a22b199c0588c48a203134c03e81bb1c76038c02982cb017e1f0c43588950192390468f87630eea1ddc3b682eb1a8a0b8470c8de90dfa382c3708c530d9e0e4c1c790cd8cb2195444f40998b6e38ec071801b1c8216bc2da84d3037601f40298099140637ec16c80bf0f7a1efc3e088b7114e224c3fa87ed10321a4402f90cd139e3862866ce3b1c821dd43bb876d072a25a40698e2d01f242fe37e8e0b20131b846294e2d9c761de43ba876d0c4644546df469185b21db46f486911c320f341a48c0a8d2337a40f182d91a3e06ec03e8763072a0a0c14483c107661a448664a0380a61dac3b680871a8a0a7c6f481ef05ba457204cc5b71c76038c00d8e4109a606ec03e80530eda033c06384e9085a02646fd82d9017e1efc3e088a711261f3c3f68819140644d41e68349181637a41ac90bf2281302e02982591f1d280e2db8e4105b238ec0dd87750eee0e541e08349059a280c37e826b1815280e3b68c530dc2382c339c26b06350b361ca81bb05b20f042db8145869637a204cc0cf0196006c2db8e4109a606ec03e80530ed61db46a2829f1bd200a40ee81ef05ba375405f8253006e1eec3df88b5114e1ea43f68067046a04fc1a48135079a45041aa8e18803701f4029876b0036051404c80891e8e1384246916b092238dc2498e0107be0fbc7168039059a39147d08d6101ae142c16582e705e238446f782a703c6095c141806b20121fda285c08909c21dac24880210a161b62166c07d00a6038c26182cd05960b9c17882f31c2237bc70f82570372435a166c4c301c61dac36c86dd0dbe194427a8f2902ed02660a2801b00fa014c71f8099059a0b2c17382f105e60bb47088def1c3e380407081e304ae06e43398e37140611d47964a0380a602fc3dd88b5088a1ea482b8e2c8ce7136c3b584c921d63e52166c8090133051471f85b10b72348400d807d00a61d8c3b58e4501c6130404c80d105960b9c17882f305da38446f78e1f1c02095c0f181b91f2a02fc32887bd0f7e1b5445b88a70dbe1fd43f6879705123e3c1528695219902660a28e3f1c8a13043b691750132380416681b922010b363b586dd0ca2051471f8a031c3e0b343398ff18982014c7f84a038ed61b7432884c101c601f402982d7017e1ef43df88b7114e1f543fa883121f605dc339c65f1c6d05de029843281331dac36c86df0dba051472280e3003601f402987770eda021c6a2829b053e37bc150801f03de034c6ed831104a6384416482cf0f2e19cc04c8177140545d60a28e3f1c8a1db48ba9100859b38fc26080e300fa) (ReplayFast.packedGroup 6 0x211c17187d906162c74605cfb51c352c763b58f470eda313c8b285b58112014c3b585af0d862c722d7c08900a61dac605430b85c61f6403e81bb05b216bc2da876d072e0e4425082e30ed63d1c7118053017e1eec45a88470f7e229c41882e301121dac18586570ca619cc58ec4f909ea1794249843107be123a339c7150e321d8c3ba876b0d86227c39787331a163d9c64f44a18792386a1e0c1bb00fa0e5425082e322ba02243b584a101a212441ef802d05c60b5c13c8f4709a6014c3bb876d017e2c743dd87bf0f821f0c45a88a7112621ac42388311032225468d83c11bca3e841628b090ce61b3c0bb82ff1c1119ce3b683490ed6313c02f86510d86091c629868706e63152250c05f0112128406a80e101c6034c26a8e0d0ce6038c044805f01aa034c26a80e11c1a1db4328826b048a2aa40f6825f1bad19ce06a876d189219c433944a185ae017c13c876b0112134c02980bf0f761efc45a88a7108e20c42508b1d1a36379426a848d0a0b14140694de587a6383268dc76b0eda313c7a3808909a6014c3ba877709d61bf462986c30dc23824605c177086a0f7c2f2911b091d2c761e98e1292cf0a9c26a878fa24245fa250c4d300a602fc3e1886b112a1f04449881900be12841e083490f1e194413582488f1f017c3bb86cf0dbe19cc13580ef189a0b1c18a44a18fb2134c02980bf0f82224c40c87bb116a1ea402f876b1e8e38e472383c106920c2c328824b049207b41268ddd07d700dc035430b80a602fc3df88a710621eec45a884701121dac0bb91730aa60f7c36f824d0922031c18d4233859a026400d83eb04660c2c07080d701c643bc17291048617006c04c82cd07d608cc68780890ed6034424883ef07be0b2c7a384d3037601f402980bf0f761efc45a88a70f5220c418582e522e245f432d8de11bca00e4130806a8617006c6878053226a3fa46f1423381121dac068848d09260b2c38c8f470e42199c13c84d3037601f4029876d077a0e5417a8233017e035c071898f22ae312432d878e84670b2c38c87210cce06ec3b5876d0f82224c40c84a10782312462786c318a645a41858aa904661be46f544a18f82224c40c8c0b1be10fae04c896707d6038406b80e321de3ed488243eb859a006c4b38d0f05b21c643b580991e8e1c84333808909a606ec03e8053017e1eec3df88b5114e1ec43f68d1b22e20fac7f58fa1094213542468491092600841ef80d320c603ec32d90cf1b690fae269807d0376343c16c8053017e1efc45387ed106216bc2da87630eda2c7432d8e2b1892095c1cb83911a320faa58ec7750eee13ac37e8d0f05b201f4029876b1bc21b846848261163945c670b8de7217e382268dc01b09a60b344b38d0f0e321dac04c8f470e42199c3b68d1b189245548b2cfb51c2d455632d8fb51bc5346e03e81bb05b2014c05f85af0b6a0e5c1c891151a36388a88ac76d20130f246f14d1b8f7e229c3f6883105b2014c3b1876d03c6196c1f5823b1a363fee1a483cc8fb302243b587d89fd70b64029876d1bd6386c0f1865b079a0d2411d4e238eda0f2470b496780361c643b580991e8e1c8433382cd037601f43b6839505ae3fec6248c4f0d86314c7f5896701c6388a4b3c76d0ed6313c38c8f470e42199c62486c318a61dd43bb8feb0dfa134c02980bf0f761f0445a8893108e20644b383c09fd713547f549678eda1dac62787191e8e1c843338c490d86314c4b380890ef21ddc804848d0922034c7f5901387de03bc25e50098eda1dac38c8f470e42199c62484d3018e1354809865b201237aa809c34b1bcd40263b5876d189e1b0c32d84f9213617f42f28db503b6410c6184ffb9ff6035c07191569ff737c416b84d300a602fc3e088931032302a3ecc4d501fa45c424842cd8eda0b343ec90771efe37d23ecc01b059a343c26981bb00fa1f647fd82cb05d60b8489a8de31c0a196c07082570aa53fee3ec801b059a343c04c876d22ee3fec1e490dc9ff71dac044876d053e00b42478493092213540f7829b05421c647a387210cce134c0dd807d00a602fc3dd88b50f6245fc88a84a9210a4022711cdeb0cb638ca687c0071c451f66166876b01323d1c00d84d3037601f40298e031bbe37d416e8d0f22ee3fec3ec4d0f8036380c6ef82dd059a37d4899809901121dac06882e5091a124424983df22ca45e23ecc7ed05ba1db41e6834904b2404a166c0990112006c26981bb00fa014c3bb876b059a0344165848d0922124c016801907be0fbc3ec907705c644cc6fb8df322ca00e40709155017e022c3dd82c5116a1ec43d48829012a01ac204827d049a190411547d9813202243b582cd01a2124401682cb019a1db43ec82e1053a343c8aec0e101c644168bd8fa11c19343e150801b0e321dac04c8f470e42199c044849107de00ac24685af0b6a134c0dd807d02e6014c3bc876d0e4602fc3dd87c1116a224c3d488191f3a40242758fa11a1e313c1e08c4906921b0c6298507187e1794618856d0ac604d40b181ab20462912687c07d00a602fc3dd88b50f621dac044848d09261d8c0bd8393071e025c80b8d4f1a1e354c32d82570d2140263bc87750eee1dac3b684bd0dfa0294804817b189e31243618c52a0131dac8ae4f9d80a637c47098e2f04ae415a3ecc09901121dac16680d109220f7c24684930596)) (q (ReplayFast.packedGroup 6 0x37b20f2c08705be014c05f87bf114e1fb43e787bb116a20141de87250e321d8c3b5876d219a033406885fb0a8243bc7fe855706ca04ac12b83eb053a0a8418283d110261b0c7ca823903ca0d54688869087d71efc45387ed0f7622d43d4805303ba07bc11a835507d6360a095c0532126383c6c4814d025543be04387bf114e1fb43dd88b5100a1ea416f80530ed61db47048257219e0a8414e802903ba07bc11a8dd306920d5485b8d8d027e04d2867c2df060a0f5c3708dbd1e4638ca866c0870ef21dd43bb876b0eda0a6c14f82a1003e07740f782c9219a138c2fd85f701a6061c2ab80ed0c4d43363df88a70fda1eec45a87e705be014c3b18d1d1c12374c12b8037041e08dc11a83210762433218bc08705be01f40dc8053017e1efc45387ed10621eec45a87a90ed61db421682cd1bd202c47058257046e08e40ee800f00060d241aa829f086e019c6c780cd0a820c5a166c07d00a602fc3df88a710620f9c1668de104ba432e068903d8bf61504218425d810e1eec45a87a900a61dac3b6829f03de372401b825d00d50b361f3808700a602fc3df88a710621dac3b6865b1fe210dc2a085fb01a2136414f8e0d03ba40f2119c08700fa014c05f801b0ed61db4170907507820a6c14f82a1003e07741199085059a38c2842c7790eea138c2fd85f701a6155c07e8d4d81f2189a166c7bd116e1e443dd88b50f6201f40298dd31ab200dc166423380fa014c05f87bd116e1e443dd88b50f62353401b90631bd2353c1f38232a0c7014c32d82531f2935363de88b70f221eec45a87b100fa014c6ea8d4d07ce00cc119c233012140d616f807d0372014c05f87bf114e20c46fd8ddf206a37e47fe84e31bba361a81ac05307ce196c21b8ff10a8237f426c85fa9fd3006c58e83bd0e4a1c647018e41010e35147f48fff08ea3fae7fe836510253fa670180871a8a37c41de90dd037201f402980bf0f761efc45a88a70f5220c46f28e1304ae340471c8ffd09c6365c6eec5fb020a0d542a08fc49a030f9c04380530ed61db4218806b0a8200cc01b85fb1ac637740688d009bcb1efc45387ed0f7622d43d48e03010e35146f883bd21ba014c3b5876d215e0b8412981df216e0a7c11a813f003e00a41a48355026a365a58ec1b900fa014c3b584e70bee17f46f2907705e2199436c8df91ede1b7c58e882d106222d445388470f7e13e405f82d122a5379627385fb037211c47118de51ede3ff42ab8d1b1bbe37fc6f98d87029a095c1aa89169edf3d9c7188df90982459c7194f678992130c6fd91671c75388e16882db1bc1379623884e7037201f4029876b017e1efc45388310fda2c746908df918a60bb48584d2189ce17ec2a081b900fa3ff468d8ddf03ce361a68dc76b05da197c36e4c5380a61dac3b68de71bf2382404382ed053e095c0ee8236963b139c2fd854100a63dbc552cdfb22ce457a238c4e706171dac84141e7820a02661aa8fc480371c8438c876b0eda006c04c8e4d03ce3d1c71b830b163a206470f847102fa3ed470889cf007e40d46f786670cb62a8a238ce4d08e20b64268807d00a6078c7da865b154a3e5240ccb1d00fa06e41ca8818963b035c07191589033393416c876b1e8e38dc268808900a602fc3dd88b50f622064708895d1c8a3e8426a878f1ac125763ba87770eda13ac37086fd18a520663b58f471c9a38dc26882d900a602fc3dd88b50f521efc45388310fda257402f87c11126206442382e30fb2391458e81770ca209ac8928248963b0b8c044876b07be124406388a492bb393416c8e3709a2014c39087190eda37bc33381e30cb608ec4ae8433086a0d241aa80050a8236540348317827e04ea185c01b013239343b581e71e8e38dc268808900fa38046a28def05ba196c58e830b1c3e06e418b4b1d813238040f380e122ee0b847084317811235146f7876b1e8e38dc18b8553154b095c708431781120b8486a41e7803602647268e3f03ce035407080d701c638446b08e451f6a387c1e08e010d260e5458e82e30ed61db413586f9154a0c5c12f82bf1bb52c760718e45089e259e6f78e4d0e421c643b5876d1c6e196633386558cb631121e0c2e12109079e00d80991c9a38fc0f38e1f0616380434983c108e3273c6f743c1803602643b58fb51c2200fc12b8ad486171db47cb41e78036026472681e720ee451470041e78036026472684cd00fa06e402982df017e1ef445b87f51bde079c7008693072a078c14441e7813237bc00d8e4d099a01f40dc805305be02fc2d885b91a420c2c708825707821b8472281e7089e38da0f3c4cd00fa06e416f80bf0f7e229c3f688310e421c643b1842d07ce196c3338f95086e08e440581e503ce1d2488443c1810e0b7c05f87bf114e1fb469087630ed61db43cb83d105420a740ee8f95046a196432a90ca8617021c3de88b70f221eec45a87b1013201f4029876b0eda0b84842829b053e358415081dd00660b368bf809108e208ce0bc80108133006c04c82cd04660f0418580d701c6273c877430b859a006c04c82330782343c16c808909a606ec03e80530ed602fc3dd87bf0f8622d4453886b0f62211c41888950616273c70291350d9a386c4b390ee8f1f0a9c3c746cd8dc216d4366430b8036134c03e81bb059a026411983c11a1e0b6402980bf0f7e229c41887bb116a) (q (ReplayFast.packedGroup 6 0x11b47a384df0bee11bc62583e51852439c3f9c76b098e40f47c043e581121dac00d84df09220fbc7a38e251a3a0f7c246849308da178c03e87631bce38a4360830b1c12095c0f1803900a601ac3d487ab116a22dc3f487f3105608dc1448283080e102431782a50b8a0f92714c76b09be3d1c23681730ef21db47c084c7131e38cc0458f23229a06ac5224c4b88de006c0f484df03ca1dac26884c3189640f46eec0890ed6137c24883ef0bee1234185850105ae014c6f58e0d1c52095c01c806b0f5222d43f490b2989702243b5801b09be17dc24685011c8d11be00d81e909be17dc2fe85fb0a8202243b5849107de0f7c24684931e8e079416b81b900fa014c05f87bb0f7e22d445387b1108e20c43e78ddd1c4a00e423783d118523824279898f054e0252614c0890ed612441f78021091a1ddc17187d901a603bc797446f83d202243b5801b09be12441f78f470bee123424983df0bf615040f282d700fa06e402980bf0f7622d442387bf114e20c46ee8e2500721ef445b87910f6217f40f1801102f213cc80b41e983ca0e540dc801b00fa014c0f484bf0bf615041f4846f1c6201847fe85571b1e38f4082814d024e1f3c45387d7030230a43328e41098e38ec7918dbf03320f5c6ad8e0b01060b8c842466585e21992614cd8f077a1c9438c876d1bd20d944b0c355179111be00d81e503d20fa425f85f7072a0b5c0dc807d0ed61db426684c108de11d4614896112c63c747f590271c8e1f4428385091126312c06987f905c60a1c17f8e129fd70bc48674f1d8ed61db425f83bd0e4a1c647f5830b1ffe3c746f88ffd06aa0d945e24feb877a1c9438c8feb21cf38cc7048f2307ae36f2867c76b0db21b74283865f1c650fa621684c909863ffc71d8f23101236fc17390e683d3079416b81b9003601f402980bf0f7e229c3e781e907d245147188ffd09c6363c2fd81050a82155c093814d1c790fa60f481e505ae01f40dc8053017e1efc45387cf003607ac2fd8541204e432c1e883e903ce43367188ffd1b1d432e3b5903ca04f07ac2fd854100a638e478e8557020a049c0a68e4a9e670b8c17b876b22b61b6436f84f887d3006c0f585f70bfa17ec2a081e505ae01f40dc8053017e1efc45387cf0f7a22dc3fa87bb116a211c1ca85e30ed60f440f1828908e6079c78e83e91f8e1b5436f8f330a1a3fa68018d909f8f014c3288f9504ae43921f4c2e707d13c7671c8ffd1b2d079e0dc807d03cd0fa60f583bd0e4a1c643b690c31c7201847fe908506ca365c1aa893c83d7138c2738e3883d3079416b807d0372014c05f87bf114e20c43de88b7072a006c2f187631f8e451468f81e90bf6150421887f50faa01f4006800f07d2060414185c907763c720f4c1e505ae01f40dc8053017e1ef445b87f51f8e45140f4805f0d821efc45388310f7622d43d483950036034426c8e3b204e0a0c15081eb12ba382a0f5c0c701a2448a0f4cfc7085a079416b807d0372014c05f87bd116e1fd43ea81e91bd202c40f182591f2907a63608719085a1c84333839505ae06e403e87630ed61db42dc85b10d260a2462282870016078c0f581e90cae060468a90fc9f8f006c3b58fe91f8e3904273903d85e23e0a7e3c1e505ae01f40dc8053017e1efc45388310f7a22dc3fa87d5003643ec8658fc69fd340f40f282d700fa06e402980bf0f7e229c3f68fe91bd2382c12b90b386963e3a81ec1e505ae01f40dc8053017e1eec45a884700361dac81e82e31f8e390427386d9101217dc36f8e3b210717f427c4fc780be079416b807d0372014c05f87bf114e20c43de88b70fea1f543dd88b5108e1ea41ca801b0ed61db487d8fc71fe234442188651092611cc24b85412206258c14385fb0542031c27380ab1ac540f600d876b1fd2390427390829fd3079416b807d0372014c05f87bf114e20c43de88b70fea1f543dd88b5108e0e5400d90fb1f8e014c688843108e6150414485fb03c6139c6f84fc780a640f478cc4d909ce391a688c053086242d427941e58372006c03e876b0eda079423680891e8e137c2468491092600b41f78d111c1e35148b5829f053a0b841508fc71f02379c7048e25098e095c01c898f1e32433a7e3c4d1098638bc8ab8f9d007241c404a4e0f81121dac26f85f7091a11b480d84c30a0237f2688c4df0bf61504044876b09220fbc1ef8021005a3d1c1de80530eda34446a2916b053e437417080bf0f761efc45a88a70f5220c47ce8ddd21de379a6eec0530861344626f85f70bfa02243b5849107be1234249846d00a6406c1f5882d106222d445388470f7e13cc05f8dfd0596142c85341e58372006c58e8fe903ca13447ff84c7099a44dc0308ffd1c76021c6a2913d1e4640141aa8dbf2166382c170908483cb3fa416f81b9003601f402980bf0f761efc45a88a7108e20c43e781e520ee37ec18b8df91ffa138c6c385fb020a15042ab8127029a37fa18bd07700a60f9c1f584d9062e37f46f986e10d2313e485a843087d7014c81e431785c60f9c83b8053018e13646fe84310a8217d413585fd1f8e13e20f2cfe905be01f40dc8053017e1efc45387cf003640d4119831707a207947188ffd09c637746c741e5803606e416f807d00a602fc3df88a70f9e0f442dc85b103c90f460298de71ffa138c6c285fb020a15042ab8127029a) (ReplayFast.packedGroup 6 0x3e1a1c8c01b046617ec2a085f703ca01f40298391091212848658d0f139e1344702881b0cae0b4c0d8815d017e1eec3df88b5114e1ea44188069000a10c2250c489072210b411981e5003601f402987210e321db42508d0f0cce13441f5898f1062229c3df80bf036205f46258657007e1f147918db50cb6095c55147c58e3210b439086671bd6196c40544a184660e44244895d0f8a132400d85f703ca1dac25080c905e6386c70c899d8a021232250c76b0eda1b6437584a092bb1dac16586d90dd637ac1678e0c90970f7c1f38a171c75206e70d86151c391f162448391003608cc2fd854100fa014c3e280bf0f761efc45a88a70f5220c421883df000a0f9c50b806b1c16095c6f447c583ca006c0d885b905e6195e70d8f231b7516e63b5902089130e4400d82330bee17f42fd854103ca01f402984c3091241dc2dc8d0f139e37d470282d90dc213e4425881b0f8a02fc0be895c8b730bc432b448989860e4400d82330bee17f42fd854103ca01f402986f11a1e263c4ce817d017e16e4244499d8e3210b43908667188d1bc626180530cae0b2c17982ed1bea378c70281e304ae0e5c21883df07ce285c70c43978ed620b441a88b510d6211c3f884f9046e1b7c32886d4872310b400d82330bee17ec0f2807d00a61c643b68723072230a4171839718161bc46878fff1a9a0b643c980bf1c5238644ce8e3a8f2705cc3b681b10f2636ec794c359079938a61f3854100a61efc453908e9a9b41dc2fb85fb0e321db43918dfd1bea267630a83cd06b215a2378c2e30ef21dd43b586d90de219ce2c68626872f0e4400d82330bee30a40f2839703ca014c119801b0bf615042fb85fd07220b8c32b8d0f098613ac03e87790eea1dac3b683e7086220b441888b5114e211c3df84f3092e11cc33980bf02fa258c78e858d1a9919ce83b876b05b235444ce80ef1e39195e261876b0db21b7436f86510cad0e4611981e5003601f4029830b1a1e13441c8867307d620c445387bf017e06c46058fb51b75302e7918c0a87d7134421685fb0a82014c1f583df07ce285c0588434942f1dac3cfc089092119ce16582d905ba43746ef8deb010e03f4329ca1701a50fae26883ea87230794119830b1a1e45540298233003617ec2a085f70bfa0794216830b1a1e194c24484d10e321c84333807d0722202a32bc4351e5213e2244c4d1085a1dac3dd87bf116a229c423883109e610c421a849307be1224058465383ca08cc1858d0f09a2006c2fb85fd0bf6150403e805307ce10c44168831116a229c42387bf09e611cc796839182fa02fc16582dd222908ce0f2801b0eea1ddc26c84e309ce343c1198e171a3a0e4470486fd139e00fc3708de704ae2b5a1c8c01b09c608cc0f291648467079400d84e71a1e138c26c87210e3208cc70d83911c1a273c01f8deb0cce196c12b8ad0872308cc00d84d903ca302a119c1e50036139c68784df09b21dd43bb876b04660e4437e879f139e3864702869320a515760298e0b1bd202c412b855c8b731efc45388310f7622d4423805307ce3fc4218865b0a8237842fa86e121050e460f2801b09be0e441cbcfb51c310e461c881e50036139c687914304650e4600d84df01a207943b69163097e01f40f2801b09ce343c11982d900a605f405f87bf114e20c43dd88b5108e0e441cb85b90b620f9c7f884310ca6195c2a085f50bfa19cc27c479f83ca006c2738d0f04660b6426f84e3097e01f40b9805300c61c8438c86671c523fac6f480b104b21e7a7f5c01b09ce1c6427187210cce079468780d10ed61db43498c450cb64022714c1e50036139c687823305b2137c25f80d100fa014c3b6817d017e1efc45388310fda44540f1865b1fe208ec7fd8e18846707941199077139e37d2119c01b09ce13643ba877704661bf40f28d0f09be138c25f80d1019605cc39087190ed61db4333884905360a84166817d188f202c32d895d1bc10b364c7807d00a60b347058de904ae1b843cb498f85a60b746f0484980a6018c6f98ddf04ae196c623423381a207943b6823320ee40c2119c1e50036137c26c80d1046645bc424898f07823ed46fa498f83ca3ed46ab48498ef21ddc045849709721db4615423383ca006c25f80d100fa05f40bd884907ca08cc1e08fab1be908ce0f2801b09ce343c26f84bf1aa208cc6a7484983ca006c2738d0f09be12fc6fd8de904670b7411943e580660f9c24b80930f6a1ecc45388b71062212468841e580361c9438c876b0eda0ef40f280d501be038406b80e3189620ac1ca8e2901060f9468e8f1d131e3fac7918dbf1b7a36d47fe830b06ca36046e3901786aa1a4c5e24feb9a3a0ef42f187250e321dac3b68e3b20063fa46f5836506aa0c2c5e286931c8d347626c84e31c650f9600d81e501be035c0718e2901060384625882b072a0354031876b085a0f942fb8f1d1a3a3e842468dc10952185c2354f1d80be0b8c06943e58036137c1f24e299aba3c8c6a54d1d885a1c8438c876b0eda0c2c33381e91e4636fc6e38db50d2619520f4ce3b1c8e1a4c0f44c4b9b723c8c706482b8cb23c8c6db83c11a9519666ae83c11bf911be70183c11ac50f960f280e301ae038400d876b0eda136478c8e3b1c1a35741e08dfd072a43fa0f4c42d0e421c643b5876d0cb237aa0f2c01b0ed6079416b839503d2))))) (q (q (q (ReplayFast.packedGroup 6 0x22d445b87b110723e1c0028fa71fd743146fa4fa78ed61db41e0829b1aae0a8424b80949f0f442c23c8df5092e0f046ab4d158ed63d1c70c83e308923852217c4bf038a006c03e80530ed606e421790dd017e1ef43e088b711261f544348aa51e8e3e1c68a4f939c7e380423c83c1092e3582796c7bd116e1fd43ea81b900fa3e046f290fb1e5934560dc84bf00fa1d8c3b5876d1a2a37bc6f48df10bde30f466c85ed0a820e3c30386030a9636d46f68d8502c6232a7c3c76b003638947968cd9087e334c3618cdd0d12096455f4f2d8f7a22dc41c87d5037212fc06380cb003601f47c08de508f20e542498495092e06147178d63032a01340544e258f7622d43d48053000a330e12c806a954b0344065801b0e421c643b5876d1bce38e43338c3d19b2334c1ca86c31bf2337483a829b061e374c1298abe885f06e425f80d1019601f43b5876d09c213947188de705b602fc3dd87bd116a22dc3d887d50fea20e41ac8479000a43ec6fc83c105363564150809486b30b6c06380cb00fa124c24a84971c4a35641e0804d1bf242f40554233837201f4029800521f601ac6fc825320ea374a0e2c01b0e421c6421683590616199c0e28de311ae343a0e2c35906164374261801b00fa014c39287190ed606e405f87bf0f82229c449883110d21ee42a081c501f210bc0448491004200ac06982e10466449a217c7bf114e20c43de88b710721c6421687210cce130c00d807d085e05dc55280b10cb611e4625d10b092e311e6ef83c11a9d2a96261801b0e3210b43908667085e1ef445b883900fa3934720854508f2392c24a845d1c5d10be2178cd2838b014c261842d06161efc45388310f721ef445b88390faa1eec45a88470f5206e438c87210cce006c3b58aa5038a0224246849109260f7c27a900102ed071627587750ef2188c261842d003601f40e281770162196c23f8def1b6a1b0c84d4aa589d61dd43bc862300361db47268dc71bca181c87141c5803601f40298005001a0f9c2178069030636fc0e28cc28f7310b4218843507be0f9c50b80b11c810d66216801b0e421c641ac8e1f1bc606ec3dc8d0f1547199c46bc65b19a51ee606884c3003601f4029876b09c238641f387b905a63fc23dcc82f106222dc45388390f7e11e405f849705aa0e466ab83c11be90d66261842d09d601f402981b906b2437427480bf0f761efc45a88a70f5220c41c885410f72232c09f8069000a00d40bb8d7d0cb635b23dcc07d0372014c05f87c1112621a406880cb00361dac3b691272262435483a829f0aa2360c0ee90631b090e463df88a710621ef445b87d50f7622d442387a90372031c06584c3003601f4029876b086210d41ef8005001a123c03481890306124c09f8395032a13cc6f285fd038a196c0ea8db486b306e406880cf0196130c03e80530ed61db41c887b90a820d6405f82d705b637bc6ef85510a8a0a7c6c28ded0052058c09b48cb819e20de392871906ba04ea3dcc4e10372034406584c300fa014c3b5876d103602fc16b82db154a377c1f383c1053610c46a782a1106e125c3dc917e9037014c3de87bf116e229c3ea8831029210c21c8c4e10372130c275801b00fa014c3bc87750eee188c1ac80bf05ae0b6c5528def1bbe36d41e086070972353c24b8c6286b3138406884c30ed61ef43df88b7114e1f54418814902ee0b4e32886ec83cb033c392871903ca08ce1ae813c83cb06e406880cb00fa1dac3b6802901fe0a7c0c48183072a447a0a4c1b9003601f400683e703120e54552401b803607940a480df01c2038c32b8fb5189505263b681491efe0b4c0a49077072208cc0f2876b1c2e38147a3866521da1f2455142d382920b4c1c8801b046617dc2fd81e502e6018c3bc876d05c6302c40d83cd06b2311c30a80fd1a7e05bc78e808311ae06ac0bd88ca988f1de43ba8e330aae189a40dc2f704660e440a482d305c6456c00d85f7185207943e48f8682930b4c1c8801b0bc6052440d8c471e5a3c8c7c98ffd1f4d3f0608291169f273f047044f2d80fa1dac6f58e0d1c663fa412b8f47036e38ec2668f93203237f2623cfb510370524360839103ca1dac70b8c471e8e1f220a4c1e51a1e3db40a444899eda343a0a4c01b03ca08cc2fd85f705a60c2c1c885fd0a8201f4031876b1bc6385c70d8e051036195c7a38ffd1a363c8c8178149036238646c58df5154611d408281e3222e1f2c3e888b511261f943fc81cb02f60a22169c391003608cc2fb85fb03ca12247968d0f098e3fac4e78e0505a62a8a7f5c48905c63ed40f28233003617ec2fb839109123cb468784c71f0f44e45514f2d8e321db439182f10cca385c1e683591c5316342b4448989d60e4400d82330bee17f42fd854103ca1dd43bb876d0912343c2638c471f6a1bf44c7803f1a9a3ff471486e11e5a06dc0be8d8504ae2a9a796c6e1098e01f4029907c9c5301f40b98de11f5e3624082834f1f89353627587750eee1bf46f38e0904ae1b8456b4c47a1ba2a8e1c8801b046617ec2a081e500fa014c3e2ce171ffa155c6c58e1d020a06dc0a684a1817e3efc0934489872208cc3b5830b09120b2c36e865f21ca0b3c6f3448983ca08cc18583910ed63db470b84891e8e130470c44898722006c11985fb03ca01f40298de31c2e381412b8ffd0aae362c70e81b7029a) (ReplayFast.packedGroup 6 0x229c3d68d73006a05540344177822641dc3f3912f003601f402980bf02ee1ef445b88390e22387c68784df1c320f9c7c34711822641dc3f3912f00fa014c05f87bd116e1fd43ea87bb116a1ea40bb80c705c6006c300839503120004005806b0506093484b4601a0ee380426f83178f7e229c41887bb116a211c83b8de5062e37ea0bbc7e702260b8c02f807d00a602fc3dd88b50f5218040bb865104d609140f68dd1006e097c035417780a602fc3df88a710621eec45a87a902ee001403481551ae5180603e8053017e13ac21685e309d2031c00d876d228e1f04449886908da13ac08982e3003617bc2f685490c021c42448c1b90376387a3f3c1130ddb0b8c3b586610dd91f9627587790eea070c303862319910d6600d914882931efc45388310f7a22dc3ea8ff102ee052470c41139f6a044a0e2c891017d044e00d876b038a044c70d8359097e154c3e4861521bd0d660e281131c36006c03e805306b2387c32b84d90362154c2fd90dd0c2a150405f8e170f7e3ff44538d8b0f9e3f021acc1c50226386c07e801b0ed606ec1ac85531a1e185470b80611e8e38643dc80d305c23faa3dcc76b010e43044bd46159a1e34446f145538ed60b9c7b24359838a044c70d8de300fa014c26a84d709b6386470b90dd0397343c1f3865b1fe9044e0e2801b0e4a1c6408984bf03960c2c1ac844d07a312fc2fb876b1ffe083c7194359897e17dc3b5842d09a23ffc723820f811226720e5c4bf0ed6072c2698e4d09a2133487b9008839712fc18541138372071403e80530226083c18590dd017e1efc45388310f9e0d641f583d10226071410781b900fa014c00d830b21ba02fc3df88a710621f3c1ac83eb0f7622d43f287a90bee17f42fd85410bc61c9438c81e71fd23c8c30a81cb089b3ff41b290b8839736f471a815d039642dc0ca81991ba6265c6ac43598bf6150402987b9204d083e00d87210e32136427184e71e3234745518dea8227071400d876d0226083c6f580fd187a26044c180d3072a422a107c1b900fa014c0e281130616437405f87c1112621a43de88b710721eec45a87a900361db4107842d06b2451c3b58f47085a01840dc807d0aa6113480d82e11405154e7228e0101fa154a226c0610372006c2f789830bda1f9c06982e11bfa17f42a0801b00fa1f1423c8493089a143c6ff86850aee337a3f3c1730ef203f407780f90cb237040d58199220d1f16030805307be0014221806900d619d41c48cde86b306e403e8053017e1ef445b88390fea1f5400d876d1c8e37947c080fd072a078c87d847912b606141418493011e065415080ad1ac5083e00d87210e32199c80488d70f89044e0dc81c5003601f4029876b0eda032c068835921ba02fc3dd88b50f621ea43f38c4b154a135c6f58c3d072a37f432c9075053e0a6c0198dd703ba0a8412990b7041e02440898d78989706e403e8053017e1f04449886900361c8438c842d0cce312c6f78deb1a2b17bc2a284631bd9312e00d88d7037201f402980bf0f8b006c3b691471bc90d6606881b9038a01f402984e109b6139471d8deb1c660f9c16d80bf0f7e229c418843304671dac16941c586b208cc6f181c5003601f40298c4b0bf60c2c2a090dd1a1e1f14688c7210e3210b45514c4b803601f427184e709be385c6878e190cb60f9c7f88f87105e22dc41c423384660d6625f84c3098e13041858f80846706e40e284eb003601f402987790eea1dac1ac85fb0bee150418590dd017e1ef43df88b7114e1f543fa883910621f3c2178233204e0f440308f471ffa155c0f3914b0c4e40d407c8553810e0b8406942338bf61504185807d0372014c05f87bf114e20c421787bd116e20e43fa87d50f7622d442387a90bee17f43b58de71c7213cc24982331c62111e044848c8467006c03e8233092e442c6ac83c11bf110be02987b886b306e40e2801b00fa014c27184e709be437405f87bb0f7a1efc45a88b7114e211c41c883106b2379c6f48df107ce312c688435980fa06e402980bf0f7a22dc41c87f50faa1eec45a87a90e32139c39084e30cce137c067801b085e38c41ac823308f110be03e81b900a602fc3df88a710621ef445b87d50f7622d43d4801b0eda10bc1ca8189186a03fc0068001020a196c2188069213a365a217c07d0372014c05f87bf114e20c46f290350cb641d42a98ff104a637520e2c01b00fa014c3b581c5085e3e4c2238e1f1bc6385c0dd80611e8e386480090dd1a1e02fc3de88b7107234547c350018ed60b9c36c86dd1f4e19446fa82d520013e4e3b584c509823f32223c1b9085e071400d807d00a61db418590dd017e1f044498869201201842238def187a260c2f683950c0e377c6da82e11c4b03e4069444780fa06e40298447017d330e1a5823a888f1ef445b87d50f7622d43d481b9003601f40298e25088e0e540c480011985111e3b58f4700c21f0444988690f7a22dc41c81b9003601f46f28f930bda180c22382e114063e9c23c84ef19b9111e80d8dff08f2111c24a8df6a0131c8438c876b0eda38e43338cd3187a33644c086c3072a33746fc82e11f4d400612c8ffb80a602fc3dd88b50f5201ac0018f949f4f1dac3b6808705360c4618880d2885f071400d807d00a61dac06580d1097e10bc70f8e1703763d1c2728e1921ba343c05f87bb0f7a)) (q (ReplayFast.packedGroup 6 0x22a627587750eee1bf46f9881b9c061c463708cdc859b05d4068876d09ce0b344488f291f750b36068876d07920b322aece110aa23622166c4e109ce05d406380d1019e032c089801b00fa014c3b582cd215a02fc3dd87bd029222d445b86510f52211c3ea86d722061b7c27c84f50926157471f8e1f092e0e546b08185032a02a22aec60306b2387470c849508ba3852166c4e109ce05d483b8113003601f40298df51c0237cc6fd82d107ce02fc3de881b116e151441c8dff08f2125422e8df682eb10b42758113003605cc39087190eea1ddc3b581750dfa199c3c982cd037206ec6878cdd0dc238146f08e110e22196c26f8ccf0d261572388c0d100a637840ac87110cb6094c7b942cd822605d43c984eb0eea1ddc37e80d1003601f4029876d017e0b343df88a70fda22a41e68007007e0d2480a8de112f71b841308abc9153044c0ba8793059a09e408987930036212445491491bc522a603e8053017e1ef445b87d50f7622d43d4801b02e6095c7fd806b0cb60004687908d031121268a48e048f2743744c78006859b1ddc089876b01a2032c3b6817309d605d4424829b053e07bc16482a1005a10b403e8053017e1eec3df88b5114e1ea442388310f2622a427482cd1be2390412b8d0091531dac2478493095213d43708f9c909310b438c87210cce1dd43bb86fd1092380a3c9cde102b24444709417581a21db42738175079222420bac76d01a20f240ba471181a21db41e68349019637840ac82531fc105d627380d10196044c00d807d0ed61db40ba8def1c22387c16d825721aa3fec7008651072a1b5c2a7c689154105d627080d10196044c03e80530ed61db43888175053e07bc23f8de31c0a37441678257006e435a23fc6c109d6044c00d807d00a61d8c3b58e2322be02fc1f387bd0292206c45b86510a9e151441c86d708fe18bc34c8887118e1a14454875919bd1c4627080c701a2032c089807d00a61dac85680bf0f76052445a8651108e1b5c36f84f506b2124c6f18e191c0a125c24a82570f2e355c7218e1482eb044c03e80531be637d46ef82d104ae02fc3dd88b50f5201ac01a8d6e8227006c17b811300be41dc1718175097e05dc4bd913b22b6134c4ce8d0f099a1c443c9499d89a6006c3b68997072a0f444ad908492f705dc25f82e3085a132426787930fb2154c7ff47939c8a38ec61485f682ef12fc26184c709823e4c7c085f70cca30a4718417582260b8c0ba817703721e4c7da8c0b112105de08982e30eda0f240bb817502260b8c83b805f05ee006c347915b1096452440c484b9c36343c07e87d91546034a40ccdfd0e2303f44ce468f87264524300ce1b09ae385a18bc3171c8e135c71c43939bfa135c6fc431789b61394719417782260b8c7d5817502260b8c83b801b00fa014c0bb8601225e02fc3de88b710721a3c18b807d00a6044c83b82e302ea05dc300912f0725180617b80530ed61b6436e855322a6194470d884b05ae3fd20bbc175022641dc03e805302ee152489780bf0c02386c26c8e1e8c031ef445b883902ea15240899077003601f4300881909b2137c78c87e71c75152627384db1c8905de0ba811305c641dc00d807d00a605dc89780bf0f7a22dc41c85490d1f37d470d8d0f0fb21f9c70c454980fa014c1c9c0bf00361db48a387c1112621a43de88b7107205d408982e320ee006c03e87630ed61db46f28dfd1a2e17bc3ec8c3d19b217b42a785491bf60e4c1c7868f07ce11e42e6889e82ef1db426d8e1b228e37f20bac11305c6017c00d807d0eda05dc38881b9036e1e4c7da80f91122362c06985fb0ac2020c044895b1c2e355c70c817507c91eb62fd8e290bed1c463d6817702260b8c02f801b00fa014c3b5897b227202fc3df88a70f9e1c448658a031a1e387c70b8f47210a2a8e3dc8e1894070b8c83b805f00361dac3b689970bf617dc8138c2914060e5461b895b0d2642147184a038a82014c6fc85610aae361c6ff8105029a049a4cbc76b0eda38dc7008e4d1e8e0e548648e3e8e2301f4029817702260b8c4bd9139017e1eec45a884720ee006c3b58a03132e1c42501c17702260b8c83b805f00361db43328f331c2e37e430383951b7a256c712497b82ee044c83b801b00fa014c4bd8a03225e02fc3de88b710720c5c6fa8d0f1c3e1f9c2fb8c291c310c5e3df88a710621ef445b88390faa044c83b801b00fa014c40c85fb0bee15046148431062e00348a74819803601f47268e0110321f9c71f4a0382260b8c861497b82ee044c171907700be006c03e80530ed625ec89780bf0f7a22dc41c89971bea343c3f38e19011244b24cbc17702260b8c02f801b132e03e44cec98301a5265e3e0889310d2044c83b801b0eda30f42f683950c0e36da4b5c49712d525ee08982e3218605de08982e30eda0f240bb47e787ce442a3d6c11305c63eaa365c76d187905de0bb86cb037222442718e168d9705dc08990770fce006c3b586cb0e2337d470b8d0f1e8e4542365c11320ee1f9c897807d00a602fc3e0889310d21ef445b87d502ee031c00d876d1e5a07548a3854b9c02138c6fc41d5a0ee017c03e87630ed61db42f78c3d19b217b42a08395071e17f430386032036345c2a58db71bfe361c0b1813703aa03fc36541778fce006c03e805302ee06e44488d0f09be38641f38f871076) (q (ReplayFast.packedGroup 6 0x4aa0a4c0010226383426d801b0eda06ec0a48e088377044c70281b9000238348b3812b859a37ca000c11300361c9438c876b0eda000425f84c3098e13047c98f810fe63db4002812b1e8e3ff470c8de903762c72095c12b098e130c2608f811f26006c3b68de71c2e38c412b916b1c1e0e542a7412b898e130c2608f811f2612fc00d87250e321dac3b686d905da406c0958f471ffa38646f481bb86ca363c0bac39506aa2ef2095c4c10986131c7c0876b097e1b64176901b0daa006c3b68de71c2e095c1ca8679154100163b58fd8800313ac089801b0eea1ddc00086fd0256001c01f897b000a044c000812b139e001c01f8d4d0f2601f40b980531bc205d405f81bb1f5e3ff4708417580a61dac3b687bd0f7e22dc45388390fda05d46f9808705d60a7c1e6815903ba0d24129823482eb1dac7a38e0b003601f488583e30892381a095c4eb02261dd43bb80010dfa006c0958711000205d483b912f00fa014c00d800509d6044c3ba87770dfa04ac37881b9017e1ef445b87f50faa1eec45a87a902e60bf20bac1d5025613ac08987750eee000437e8005003605d43e281b9036e206c44847c5800204ac27581130eea1ddc37e801b1406000409584eb02261dd43bb86fd00361c4400090dd00fa014c05f87bb116a1ea40958df104ae0e2603580030d9d075609584eb02261dd43bb80010dfa001400d838920ee44bc37881b903a91bc63b58d0f1c2e37d43708f471545075603e8053017e1f0444988690f7a22dc3fa87d50f7622d43d49077018e13ac08987750eee000437e8005003605cc37884e3132e075417ece03211a0bf2378c76d1c7237e4370839518710e2609584eb02261dd43bb80010dfa001400d817509c622443b5801b000a000427581130eea1ddc37e812b02ea3d1c86e80d1019601f4029876d0712343c6f18e190dc2095c66a87970d260a8414d8df48713006c00084eb02261dd43bb86fd01a2032c3b5876d07120a7c0ee86cf0e2237c2367c07d00a602fc3df88a70fda006c12b8235069242e21c4c07d00a602fc3de88b70fea1f543dd88b50f5213ac08987750eee000437e801b071105d63888e38825713ac08987750eee000437e8005003601f4029876b1c0a3824709899d03723d1c16f80871a8a382c05f8de10f7e229c3e786f1025638440ba86ce825717ec2b085410aae04aa367c1b900fa014c16f80bf0f8621ac44a87c1112621a43de88b710721eec45a87a9003617bc2a085ed0d9e13bc3e284788de3044c0438d451bc209e416f81b9003601f4029876b0eda034414f815903ba094c7ca817599b21b0c66e40019eda001400d876d000241dc86584e51c2e451c6fc4001800a05d43788001037206dc4488e1710373f446c54001800a05d43788113003601f4029876b0002385c6f18f471a36095c1678e191bea02fc0f187bd1f8e22dc36e86d50faa20e406480c50dbe1e5c15082a70546355c6e8804b0156029c249819508fa0a040c24001800a05d403e805305a202fc3dd87bd116a22dc3d487d50fea206c1ca80009037044c03e8053000a05d416880bf0f7e229c3f686f108fe1dac1768d1b0dba194462946f18226006c03e80530ed61db406580d109ce13944488de71c2e0b6c12b80bf0f7e229c3f686f10ca21b5c36f8797054242e414d83491f1e37e2378cde700a638ac62941758226006c3b68e0909ca052668d898e800b13ac089801b0e421c643ba8777085a001437e8149139e001c333871111ae37820a4c4eb02261dd43bb80050dfa006c0a49077133a05d40dc8a0282eb00140a49077225e006c08984eb0eea1ddc37e899d02ea01f4029876b017e1eec3de88b5116e211c41c86f11a1e37d437087e712fa13d48908e188de300140a49077225e01f402980bf0f7a22dc3fa87d50f7622d43d4801b022613ac3ba87770dfa26741c4c81b072a0bf20a4c4eb02261dd43bb80050dfa05d400d807d00a643740a480bf0372343c3888e048293437427587750eee1bf43dd87bf116a229c3d488310fda10bc2a085fb02421c44898805d0a82014c6f8913104ae01ac0378003027e08d41a4813a824310b438c87210cce378446b8e12800b05d43b5800505e64082002c11302ea432c00281b9112217ec2fb85410bfa1bc2002c175022601f4029876b029242b405f87bb0f7a1efc45a88b7114e1ea43ea87f510621fb41668001072a378c12b8ffb1f1e01ac03786510692001409f86dd086203342a081210276362a000c01b00fa014c3b6818905fa000403580690d0a0e2461d42cd80fa014c08990ad017e1efc45388310f7a22dc3ea87bb116a1ea413c801b0eda41e44ac818901fe00340008105086201a484e8d888293044c16681491c460b3c6f14149859a05d403e80530ed602fc23f916b05da42c40a4447f80fa014c05f87bf114e1fb43de88b70faa1eec45a87a90036377c6fa825700d600040018189077e08d2166c1131c0a37cc8b582ed163a11fc708417589d6044c00d87750eee1dac0ba9077059a273c37e899d115206e44488d0f1bea137c3708aa39c321a4c66a48a98036044c0ba9077059a273c27587750eee1bf44ce912f00fa014c05f87bb0f7a22d445b87a90faa1fd445482fd072a280e3888d0e85fb006c03e80530eda062461c8001001601ac17e8282933b1db44c7d0791879) (ReplayFast.packedGroup 6 0x1de40c280d520ee37f46cf8177010a3dc41ac8f1d07a303bc07c81ae86b300046cf8fd31b0e02146b78141006a098c02984e109ce139405b8e010226097623b80698aa201a4107c43103831e6c3d441bb89b6154a056c0010ed61db46d18df5010a02b206ac30b030a0b9c00080cb09c2139c27280d5022602dc03282db02b1061606b80e30cb1056604084bf05ce000402980bf0f7e229c418801b1b5615241198fd31fba3642089c0010ed61db46d380ad1bf10356000876b0eda36740568dde816f00043b5876d1b5237ec056cfe50325006e000826308e6006a032c1bd038236547e98dae80370204029876b001a02fc32887bb0dae22d436f910e801b014c04087a11fe100063b5801b0002035407080e3001a01948bd8e0d01063e8481f80ad000e273c01f81591bc206ec70440ad85e6136c32940659f6a003600080e10036044c42481130036000407080d701c60034056876b030a0b8c3ec820f1a1e3864349806504d62aea032c07d0036000405b8113001a083c68780e3030a0b8c02f884b0c02038406b80ad0fb238643f3883b114e20c406f8657194e0f9c3498e1f1b76014c3b5806513ce10c40b185451c39083e1ac8112830b044c00d800101c2035c071800d015a0fac6ab8d0f1f42386434981210036000407080d701c6113c05641219bc6343c39087190ed6199c70b865b199d044e00080e102260034071801b01ae02b48bd80831be635140908fe28227006c00080e101ae038c05680df10560e441f5805f20ee0b8c6db881909ae1a3c895811313da01941358abe822738048218163195a15146ff40ad8eda383470d91470cb1003600684db0aa60004070801b1c0a42e400684db0aa6000407180e1015a38141ca876d003603548bd808312b2034c1789060801b000407180d701c2383470d83590cb1000600d8113001a00040c28007139e00fc0a4900504ae2afa0c2cf6d000104ae70584cb1c21000600d876d0256451c006818509a600043b587c91a1e387c7a384d107a106161f1818505e220220c2c3e3030a003405e84bf0002014c031820f07d643846f18e1f1c2e095c2fd86571e4615842ab85411b1634fc08291170f9622d43d48067007209721f5c01b07d3418485c420f87c60614095800d097e1dac26484cf07d2387c70c820f0bed0fa600684cf09920004089801b072a0fac6ee83e887d709e43bb876d1c7e3e841628d61054e2bfa1f1c12b001a12fc000801b0e4a1c643b5876d1c36432c1ca8deb07c638cc7a38e3b09963fa4801835506ca2ef21f1c00d097e432c00084c9099e38ec6ee8e44830b003425f8001022638340c282f122b6142c2648e0a830b044c702812b001a006c3928719030a382400284cb089a38420c2c00d0002044c26484cf1c163774708412b801a0004089876b0256134c0a4818505fa134426683891e460f4484c8f4707ae38621c4c76b1f990bf66878e4d050b3c8c0c3c3d71b8d061600684d300021dac7238e4509a213341e88f471c7505267ed8e12825700340958df50292406c23684cb163a38020a4c4cf1ece383c700412b897e45ac68d8f6e815b38346f982ed030d0036089801b02560034056803f04c22afa056cf6d001b04ac0008113003601f4029876b030a052483b90ed017e1ef445b87d50fea20e417e838907c6452470d8d0f1c2e3d1c70c87b90d26442c23e800d001e124c0c18285032a0a841538d5701e202b21f1c38905fa00040c2807d00a604ac089814920ee43b405f87bd116e20e43dd88b50f62006c3b583e31c36343c3f38e1901123e8426a878f1aad0f8e1ac83898256052483b83d31be90bf6000818500fa014c0958113029241dc87680bf0f7a22dc3ea876b05e20e241f182fd1c350f8e1788001003601f41ca8189020620246bc438985e241dc3b58dfd05fb136c7c1425d888a38520d8d0071be1052612e8001030a01f4029814921ba02fc3dd88b50f5204ac17e81b11c350bf612e800105fa379c2278dea85fb00040c2814921ba04ac12b807d00a602fc3dd88b50f520e2212ec001030a01f4029814921ba02fc3df88a70fda04ac12e82fd072a378c68782570cb638aa17ec01b0d950b3614e82a10f2d097600d800102920b340c2807d00a6437405f87c1112621a43df88a7106204ac17e8df11bbe09741f58d151bdd0976068825c85fb00040a4818521ba1c64390842d0cce006c46b801b02260004166807d00a602fc3dd88b50f5211647ce42cd8e321c8421686671bd6235c72341b19c2e378c12b844520ae38520a4c001029206160dc81b10cae22420a4c149059a044c856812b003601f4029876d017e1ef445b87d50fea0bf46f1839512b606240c2800b032a0a0c15082a70546353c7de8dc885fb1efc45387ed09b6014c3b5825721d638aa166c00100361c9438c8e1b03ab0d7485c414982560004089814909b6459c4ae8df5037211fa0a4c12b00021dac3b68deb1bfa386c16d808705da0a7c0dc81dd0d9d04ae000811300361dac706812b0292384c4e7803f1bc2056470480050377135c0dd8df30d26096455d41bb85d6061a0acc9cf1bc200fc70987210e321ddc3b5876d085a196c3338ccf186a2ae4129815904f21a4c1408e0b16363e8416241599be60bac0ac41499eda04ae00081131c1a3f8c0898e050372052400d812120ee)))) (q (q (ReplayFast.packedGroup 6 0x36ac6d88d9d022603f432d808705c2264c069400d803610b47ff800100ca437404b826300a61c9438c876d01c600340428fd3032605641b280ff05c20b7c04c807f017e1efc45388310f9e10bc2a985511f6d0036071842d1ffe00046d88d9d1b52196c00641598ef21db41e841138002443204bc11302b20344067801b20ee0c5c7e9876d0196064c01487250e32025a18bc00104c636ac6d887d92075056600081130a9e019406880cb0036098c3b5876d21ba056418b85b51fa6064c01480ff053e0e4c34986011e8e1f6471946018b5e035426b8e308b6b36ac26b8da68a9f0344065800104c61dac3b684d91e32137c6d58e3b03261a4c014829f1bf9056638c801b0e4210b4333811301a2000439181590fb2391c6d58deb1c8a196c7e98d910ada10fe2a88cb682b30004032801b21ba034406582630e4a1c643b5876d02b23f4c0c98365005203fc14f85af01be035c16f844d0d2636fc7bc8d5a85bf1c64390842d0cce0d6416f4159897e0344065800104c61dac3b68db11b3a36a481d808120ea0f0414f8d9b1a92077406b9062822712fc06880cf0196006c00080530ed61db40718159022601942da9077214e153c7e98193005203fc169843f08da3d1c80d8d8d1aea01fc0a0826b017e412c3df83491f9510fe275843f09d116d600081590226019400d90dd0b69044e06880cf0196000413181eb210a137c08986931c6116d607184bf01a2032c029876b0eda153c7e98193005203fc14f85af08da3d1c80d8de71b1a35d403f835502823d0a2d7c4bf0002098c02980b700fe02fc3df88a70f9e154c3498de91b1e11f46bb455380a6365c6be847d1be102de25f80d10196014c03180b71bbe361c0408355017e3efc808454f81c612fc06880cb0002098c029876b0eda369c6d88f47207636a483a83c1053602046cd8d49054202fc01b84971e620252285cd8f1aee133e03f8035028241020acc7250e32006c0ac8fd300d2033c3b680cb032600a404bc26b06be412a034c76d01a21dac065819300520a7c07f8fd30002098c392871906ca01a426f809708ff06f46cb8d8f03631a4c6c34097a14e038c25f800104c6014c04b835900fe02fc3df88a70f9e06c4029865b1b2e35f423ec355201d025e21687190e42199c07184bf001a37a412e8d8e80d33f4c392871906ca10b439086670eda03443b580cb032600a414f90a701fe00ac7b8819501c613ac25f800104c6014c03284e9091e124c04c8069225601fc05f87bb116a1ec442384f509e6181c3658281012e334c361844d9b8e3de46b14099885a1c6439086671c9a37bc6ca865b04b901a685380e30002098c029806906b201fc05f87bb0f7e22d44538847106213cc2da85e51b2e02646f843599c06196c6ef4069885a1c643908667214e038c02982df00fe01a216fcddf1b0e09761aa8c1a82b3038c25f80c701a2000413180531b620b7c0ac90771f6640ec26f8065017e1eec45a8847114905660008db105be10b407184bf04c61c8438c86671b3a196c12e903b09be0564669425d8002014c83a83c11b3635241298b2c82b300046d88d9d0cb610b438c87210cce0b7c07184eb097e014c03284e91b5e2654034c0bf0f761efc45a88a7108e20c42d7401b80021de43b682e70376035400d8da3010a3dc40c9801d02b200044278d730282411402984bf09c2139c2728e191c3e385c1f3806880371dac173801b210105de3bc8777010a020c0448d49097225ac6d4401b803606ec00087190e46139c272835902ee36ac2a48fd304ba36421acc00109ce019427284bf019e032c0dd80d505ce014c3b681131b4e01fc16b8fd3032602fc6c680ff0f761efc6ba88b5114e05043d487cf024a0d641aa8de682ef000427384e509c2006c38c872302ee36a471f8fd31b1e09762b6912882ef05dc83b800109ce019425f80cf019606ec06a82e700a61db412e8fd3032600a407f82d30ca23fc4006883305ae224c7008d871ade1f441f5c55122310b4e392871906be092a12ec17720ee00042738065097e06ec06a82e70ed6367c16b825c82ef0004273806509c212fc06581bb01aa0b9c3b682d31bd202dc6d48e3f05b601fc0bb42d38002139c03284bf01960b9c3b5876d05a6064c014829f07d60b5c222c2db1bbd0fae0dd80d505ce1dac12e42d38002139c03284bf03760354173876b1b3a0b6c12ec2d30019006e0dd80d505ce00043bc876d0036368c0428f71032600740ac8001109e35cc0a0904504c6014c25f84e109ce139470c8e1f04ba385a1e8c0851ee2064c00e815987a2034a00dc1bb01aa006c18540d58002037c06b80e31b8235747bc8daa80370004273806509ca138425f80cf0196035416b807f03760b9c029876d017e1eec3df88b5114e1ea43e7815906b2006c6d585491fa6064c6c880ff07c7154488c8d7886b30004029876d1b4e3f4c0c98d8d005203fc6ba80350282019c092824d0692412a00dc00100a61db400d8da91c7e3f4c0c98d8f01fe154488c8d7682b3035403f82d70002139c03284bf00a602fc3de88b70f22139427080cb03760b9c1ac818502b238ea1acc07f0002098c029876d1b4e379c718819303c611dc07f8011006a35d20c2c00109ce019427084bf01961db400d8da91c7e37a40bbcfd30326363c07f835521e903560dd82e70002) (ReplayFast.packedGroup 6 0x1bc00d800d000202647e98f7101be06541e882ed025602e40de81b500ca05746c48d651b0e36042fd8557006a3de46c98d4720d20a9c839412b801a006c0378099010a3f4c06f876d03260f4417680ff1c46014c09585fb0a8205346ef8d851ada37a403f8141024e1f4444987c1030a02fa0a6c01b025617ec2a085f7001a01bc04c80851fa6037c3b6819307a20bb407f80150052388c3bc87750eee1dac0a686d506a6095c21f85570a1a189c344867b1ef20b14115827d14f10d4e70590931b1202047e2850d098238320a6c01b025617ec2a0800d00de02640428fd301be1db40c983d105da03fc71180530ca2053412b83531c5601fc0f187f11f8e21ac3e981851b1e0d5409641858e4a1c641b2800104c611d485c414d801a4392095c00d003601bc04c80851fa61db40c9801d005604ac6f3865f081104ae006801b00de02640428fd301be1db40c9801d07a20bb407f802b1c4604ac12b8353087e10240a68d8f030a35da21fcd8d030a35d2204c7190e46431a0a6c1e300fe014c3288fc71c56132c3f88d951af621ac1aa81410f5d04ae0068e0b1c12424c6c4812b01023f140a6854108850f46711876b0dba197c8728de702ba0b666c682d91ae90d4e6b781851b0d05366f9812b03c63f1a04cce23000236846d48da71b3a038412b80990bf615842ab8d7f1b5a06f41aa814d122d02660008da71a36367c0f182630d2a02046d0825701c2344c02987630ed61db40328daf1f923e5405f8fc70f7e1b5445386df0fda1e5c7c782a505021d1c1a98c3d0b6616b444f406f8036432c00d842d00de3f4c0ae800d01be388c2dc82ed0132382c18bcde91b1e35dc16cc257030b0d540a0891682bb000438c8723037a06d40328d810bf617dc30b856881bf037c0708fd722f502661f384c90102388c3b68085032603fc7e98053017e1eec3de87bf116a22dc45387a90f221f3c3f68097013203566c28d6d1f62446204cc76d010a064c07f8fd300a6078c00880351ae2359412b83551f1d025e7e98df31ade361c04c8dde80df006c0008da921960f9c264800d0002368416880e11b3a095c2dc82ed1b3e078c04b85fb0bee01bc2c68dac80df17dc2fe85fb0a8200040298431105a0e5c45a8dab0f523c8c037815d1b31025e0008d9d04ae16e41768d9f03c6132404082d101c2098c029876b0eda019405f8f950f76194445a86d5100a211c36f86eb060a36ac14084f508e630f200dc00d0002014c3b5876d0196033c06884bf09b6139c27280d500ca006c7e98193005203fc14f8129012e38247188d8d1aea020401a8141017e1eec3df88b5114e1ea43e780b300ce04946f38159849a0d241214097801a1db406880cb0036064c0148fd3019e025c33082d2825342b48768df2823b03540298d6f1b0e02de01a911c812f1db4068876b0196003400d819300520a7c07f8fd30002139c03284db01aa12fc0298e23016e01fc05f87bb116a1ea404b80d51bd636446bc8e0d013305040594097801a388c00084e700ca136c06a876d01a21dac065801b032600a414f8fd301fe02dc03f87250e320d940c290b880370004828400d8002098c029876b0eda006c0068da3109e343c0428193208a00ac6b98141012e01fc16c86931c32124425f84d509be035470f81bf2081025e00680ad05c237d2006c01b0ef21ddc3b58097001a41dc1718159062e044c2758089091a12448098f1c801b025c000876b0eda003404c80891e8e12446d3802b03250266006801b21ba025c000826300a61c9438c876d013202147e98f71032605641b2819501fe0b841e885fb0a82101c20486931bd238c46c78d770aae0d5401a81411c7a04a43e588b50f8e047429784491c4d10267e98dfb1b0e06f41ab44078bf6365c6be8e39037a00d40a085570aa6392c3e588b50f8e047429784491c5d0f46170876d010a064c07f8fd30002098c029806504a60d5c80d8de91b1e35dc0f1835502822f2409282810fa22be444983090fde308c361823a86af1db4042819301fe3f4c000826300a6020426686931bbe35bc6c3814106aa04943e888930f8202fc06f80d71b6e3de46a84253800201943b68085032603fc7e980531c0639342a9807f09a61f4444987c107a202fa04cc00104c6014c3b5876d1b4e36c46ce8da90226018404084cd010e41d41e082e105363e9c8428d9b1a92034c03281df04a6035c1868f950d862b5a006c01b21ba025c00080530ed61db400685fb0a8202642368089091a1244249802d00560f7c1f78f771b4a36c46ce8cd10072134421b882d105e20d445a88b710d620a43c887f10812101c826800104c618b468980530ec63ecc6cf81e31c564054008825306ae0d4c28b8fec8133025c00685fb0a8217dc216801b21ba1c6439180991fa638a204cc42d1ffe00040298db11b3a36a4089865b07ce41d421b8d9b106a077c129886b0fe208da006c71900361c84216866721ba025c00080530ed60194006846d0112124401583df1eee36c466884d10866265441888a70f7e02fc06b80d51f423522006c71900361c84216866721ba025c00082630e4a1c8c7ff800d01323f4c0ac83650ada0b8416f807f085e1a4c0588e3f087e363a217c76d010a064c07f8fd3000201946cb91311be20d547e283d181be035c22640998e321c8421686670002)) (q (ReplayFast.packedGroup 6 0x35cc0a080ff003a00a400680df208a098c04080091bc641dc6fa81290d26343c1788039003606fc70f84e72195006e029801b017d00e625f84c90cca385a00dc0530f761efc45a88a70f521f3c0338159024900260408001000a213c6d18d7302823dc40ca800d01be411470280b30f5622dc3d98009037e06cc70f8dbb0cae3de46ab84970125002600680051c0a00044278da30eda02140c98d730282037c05987a9116a1f2c3dd82cf010203fc02980bf024e12fc26585410bf6387a002c00d0002014c3b5801b01123d1c004805f20ee04a40348005016a02f40da806509be17ec2fb8a17091a05742a083df09263f4c6d08da71b62366430c84311b5620b42b5814c800b1dac7a3808908da000402987190eea1ddc3b6872300723e040028da7203603847e9819300fe00ac248848f097e135426f8493017e38cc37e83890ada1eec3708711116a32fc42385e509ed00e63b58f470112014c38c876d0e4600e405b8f710326037c01580ff0922123c25f84d509be124c2b680d5023a054405f807f00f6361c7008d511ef225c20a8c0530f761efc45a88a7108e1f3c0a68d9107c639120a6c6e109e904760298e031b2e133c6be40d5832a00041318e111b1215746b88df3214600d40a0807f050241cc58b80a51aa502de00080531b4235fc7d98db101c2134405f87bb0f7e1f0c45a88a710d6211c4188895016e285c1ef84310a8215442fd8dae807300040298fd31b423ecc6d880e109a202fc3dd87bf0f8622d4453886b0f52211c4188895016e285c01583df07de369401c9160816f00046d884d11b4203843ba877709aa137c6d586fd1b5e1b34388406989c2432a004c76b00363d1c006800100a6002405a80bd00ca137c2fd8a1702ba15041ef83ef1fa636946d08da71b3a00e412b820f00d500260068e230ed6006c7a3846d000200240028da71bce03847e982d88013003400d8e2300de1dac7a380890e4a1c643b6872300123f4c0c983650056124403484d509be36446f58e450ada0d5404cc55117ed0026711806f08da00040298db11b42367466884d101c2095c7fd8f73001208da037c76b1e8e000402984e122d6285c01583ef1eee36946d08da71b3a3ecc6cf803901c2095c03587a9116a1eec3f480bf1c56130c328817f1b55006e00082630036026483b81131fa611fc00d809920ee044c00680df1fa6000413180b9214e01bc02980b71f02363c6bb8dfb006a050403f80d5017e12fc3f984d31c7638fc79183d721310356029883c816f006c04c90770226003406f8fd30002098c05c90a700a6020405b80bf099613342608e4d050a391a05bc00104c641dc09580530f7622d43d480d50d2602dc6b740d58f7622d43d48053016e35f204cc06f0036003400087790eea1ddc86e80d51fa63dc404c81bd036a01946c48d971b1a363c6c084e30bf617dc7918f790aae073c37e8d910972351c6c986e1092e41a44e94099801a006c03790dd01aa037c7e98099062e001204cc01b21ba003403780d5010a3f4c06f876d032600a407f80990e4a1c641b2811d029a052426584cd09820bf4723414d84ca0a84040876d010a064c07f8f71032a037c7e98053017e1eec3df88b5114e1ec43d487cf0aa605340a890a91b0a35b404881411a9e019c15e902482a3020402980bf0f7e229c3f687bb116a20143d882a10002098c12b83050d8642e47ca823908e6000c0ef8355012a360c15e8d46829b014c6c48d7108fa378208ec76d010a064c07f8f71032a3f4c1ab840704a503560008db1022636846d48da71b3a020426680d5037a01947fe8d7e81ab095c07080870002098c029876b0eda02fc3dd87bf116a229c3d488050fda03546bf8355038a08d436181dd0599035612b80e1010e00043b5876d01aa00a414e829f1ace0a8406280b3060a04fc0a881570dc236646d6861b1b55035603080870002014c06a90b700ce366c018803903de00bc1f68da481ab0184029813f026a0d24816823480df006c006800104c601bc83b81131fa6037c05c847f02263f4c853842d1ffe014c06a811d0a1637ea08ec76d010a064c07f8fd3214e10b4000826300a61c643918081025602fc3df88a70f9e04742fd85f70a8215a430b818f024d04768538053010202fc3dd88b50f5200041318fd31ee2065426c854f023a0f9434983d708990356089876d010a064c07f8fd3085a3ffc000826300a6035404080bf0f7e229c3e7812b029a1a4c89891191af905360298d6f07d63802095c1b11b2d03560298dfb1b1e35dc71f807f0282154425040b99c1637cc3498e1280df10b400d800d000243740378fd3017201940ae80690a9d02e6006801b21ba01bc3b68085032603fc01487191fa6037c216872301321eb400d90dd001a01bc0428fd301be1db40c9802901fe02642168fff00a6053405f87bf114e1f3c06a801b001a43740378fd3029a1db4042819301fe037c2168fff025602e20a6c7230e3210b42b687210cce02047208d8f1c7e02c42a889728257095c21687190e42199c029842f0cb6202c1df81c48173382c8498d890aba02047e240998ed61db4068829f0b5d01be21687190e42199c7ff80010eea1ddc6d88da11b52367432d806f036a01946cc8f230dfa36ac3708d0280df196c04080011b42095c07080530696071200dc01b2196) (q (ReplayFast.packedGroup 6 0x4a622881279c3e36ec3bc87750ed6188c70d8607198904767fe842d221a0e5408e914507121144716411d9ffa10b489f914881bf02cc02e80df1e7208c413a903681bf1c64390866701661de43b5876d01be38646f18e171a1e185432d8693188a05ec0d48a6481bf0e5406f91008227143431340df8ef21dd406f85f70bf61564233862681bf0e543b5876d21fe00fc72640d5800e001405980d5016e10f405980b702c2031c05e85f103b503560028007016612fc0048fb301aa3ff426c8fcf01be38646f48e31015a390405f87bf114e1fb40a2901481bf001c7d98005016603547fe8fcf09b2178c25f800901be378c70b80630395037e08f839501be07a47f440df872a3f3c8a284bf1b8e039c05f87bd116e1f547c28181020635f206ac0bd085a135c06a8e191c7e0e5471640d58eea1de431180d51c3e451472640d58ed616dc34791491b76343c3038693198902f623384e881771a4c4b340b380021c8438c876b0eda34bc69a8d391a860e543498c371e4a3ff433386551a6d001e185800701f2000438c872309ce139405980bb1a5102ce27284e7000e03e400087190e4602f405980bb1a8102f607c80010e321c8c69c80bb816e158c05ac1610b1a076a059c4bf000e03e40028fb30b6e02d445b88670166058405b85410bd617f40ed40b782c2017441b40b58b6e139427384bf01f206ec3bc8775107202cc0b0803f1c36385c1f38479092a385422f861d03b502ce2db80010eda451c69a4007837600240598dab1b32039c003830a81670c2c0dd80050012139c0038063015a00fc6e280e70a9102b671d80e71b7d018e70d80e71b7500fe2db91488037000469580e71a75001602e80091f6600046988dfb1b3e377c02b801b1c0613340028161007e018c05f80ad1ffa3c8c2fd8df91bfa15041f3835901ba10dc6a88835008a40744358f49049a1fc43f58dca815b367c6fd8df5012f3804034c5b707d1018e6fd8e03099a377c02b87bf0f82229c449883110d2018c0348e0080c7000469881611bf6380c2668d9f0b6e018c2f685ef13da15e422a8dfe807f000469881611bf6380c2668ddf00ae0174004803f017e025c7918dfd01ba354402282752039025e0008d3102c23804031843d1195018e39087191bf2199c1ac90d0807f000469881611c0613346ef80570f7e1f044538893106221a401f84cd0b6e17bc2a088ca800b37ec00d8e03099a377c02b80011a62367c0048fb31b6e001403180bf00df039c2338dfc80c7380c2668ddf00ae1efc453883100c601a67fe85fb1bf215041f38359086d018e70184cd1bbe38042db8d1121a500166db8dfb1c0613346ef805700121c8438c8005017e039c6fe839309b2135c1ac8e010cce4342002ce03099a377c02b87bf114e20c4002803f8a960f9c1ac8432800b1f0444988690f7a22dc3ea84cd1bea16dc00285ee80370c2c6fd8d9f1bea1c9438c84e71c0216dc0ea400980120b5c16a8de2801311146fa400789ca3f3c27384bf03763ecc05f8007003600248278da28013139c0008009007e09d469a403f869242e40a285b7069637ba004c4bf09ca3f3c05f87bd116e1fd43ea87bb116a211c27380c703760b9c18d83130dbe0a8400483951c3636ec84d8e1e803712fc2728fcf017e1efc45387ed018e032c173801b1b3a21341269086803712fc2728fcf017e1efc45387ed09ce1c9438c835d003609347c78de31bd243646f7401b818e0036173908680130a0c00581e3031237a42db8dee800f1f0444988690f7a22dc3ea84bf1bea37ec6cf8dfd1c0236dc2db86070bd600162a081e480031db40028f7f000a1dac3b6801b01123e6400280010eda001c7cb8d9e800f00240008da11b3a095c3b5801b1e8e369c236800d017a02d405d800500a602b40038cd11ee638aa00dc0050ed61db400d8085032600a47ef876d003602140c9801500523f4c00480050002098c0568007007e02e40318f79122a40a413e8227067601a434982a71ab501a63b68085032603fc7b881951fa6002400680b51ade025c6c38035028240e2031c00d0002098c8058693203d006e002876d1f2e00143b68f6b02250036002801b139e003200dc00500c63ed406f400d801a02243b5876d00d2064c015849101a2006a034c00d00121dac7a380050002014c39087191b3a369c6d08257059e01bc003803f0cce134432d90e912024062006c0050eda3dfc00287250e3200340318fd301be0d84848406381c20014000905c801b001439287190eda003416583cd00c63f4c1b04063800a00046ce82cf20b90036002876b0eda0034042819300523f7c0348009000a0004131805300c61db40568007007e02e426884cd200a1b24362901b04ae2aa41408f44815b1db47b5800480d3001400d82eb00d201fc0408dfa80d300041318009000a003400d82eb05e602e40038053017e1eec45a87a9012e1a4c85f8de880371db41e48004801b002400283bd000236846d48d9d001a1334244400d84ae00046d48081000a014c3b680bf20321efc0898d9f114e0bcc3f68f2b079900267da80058002014c3b5876d001a00146d18e05109e02147e9819301be00a401580ff001238647a38491091e385c06884bf09c2135426f8493015a0a7c8978d0f1c3e01fc0df8151017d00260008005109e368c3b680850326) (ReplayFast.packedGroup 6 0x1c3908667012a36c46ce8da91b461db4002876b010e0b8414f801f07821de43928777025204b41ae84b90696047204ac001012a34d422b800504f202541c890751ba200f46f18057000e1f246878e1900fa43743b6876b010e0b8414f81dd1c2e0f9c32d80991b1604140db80110f2222dc3de882f017e3f7406e80d90cae387a04ccde3000e343c70b865b0e321c8433380011a6a001413c83911c321db43b5808705c20a7c014801f07821de4392877701520d7409681350972386c0b08497035a408c525409580fa001c3b680050ed6021c170829f003e0a6c15083c120ea06e404a80b108ae000404c8d38816303f426b80d2813300046a184cd1a5e015c04c4095837201f400390dd0eda00143b5808705c20a7c00f83c10ef21c9439087190eee3ffc33380b306ca02f42f1812d0972025468f8de91b1e39040588e3b1ab60d545fe8c1917862f5406e838f03ce146478f40958eee1de41e084b9010e0b843b5876d05360a8414f87190e42199c7e781dd04f2025408e80df0eee1de425c83551b22351c6c684970cb631da08ec3c104f204740a68c47028237aa08ec76b023a2ff20a6c65b1c6635640a0c49717b1047660c847317a9025603e8d971c8e11bc8578e39020a025205ec76d000a1dac04382e1053e007c83a83c105360a84003807d0372047407a80bd01a504767ff8fcf000234e404c812d023902ce38c80071ffe3f3c3b680050ed6021c170829f0052007c14d82a1078241d413c87790e4a1ddc094812d097202cc07a80d306ba04d409e816502c217c40d69023147a0d2c6238ded1bd636d43058a49092e0512096c0fd09b2034a094c0070eda00143b5808705c20a7c054811d8e321c8433380011a5e350c69b8f2511ad001e3b680050ed6021c170829f078200043bc87250e321ddc39181bb0972047427384e5000e36bc6d38da31b5234a46ce8dab1a9202a424b83651afe15b41aa85511799001e002811d09ca139c3bb8779078206ec25c876d0ed6021c170829f04f2000438c8723000e34d470c8e1b0722387c70b80a9092e16dc6c5856d0aa2317a08ec76d0ed6021c170829f003e3e9c36c400780fa001c0dd876b000a021c170876d05360a8414f83c120ea09e47e784711ede02cc054811d1bd2363c7188e3b1ab638fc16d8355020a04862a880dd1f89047623887190e4a0d947e7807d078206ec3b6876b010e0b8414f81dd05360a8483a811d020a43647228e371bb6358404ac3e7007a125c06e809500221e543da411d8eee1de425c91411b22351c06ac49718d502ce00080991a7102a6014801f0e4a1c64391835d026a04f40b28562813300046978d3b1a5a348c16d803d092e0374018d07f0129001639087190ed61db40028007221a06e40db88911c32378c6fa8d0f1b163ff434986671c2e048432d817d1889001e0038da308e20192003c471112100167d98005000e443404c80a9006202ca05dc0011a6a10b489a81288167000422b8d3480631c9438c83650eda0e540188de912c2363a018c7250e320d94004842d072a02cc07a8031011b0d2c06f4031872a1dac3b6893b127a2ef45e284750b6e04ac3498477020a37c472681eb03c617ec2a081e7025a1f443e78893114e1e643fc87d700220a0c0c08031011a0a840ca80a71ac502a604c80070e4a1c6400283650e421dac33380a91c32378c70b8d0f1b16196c3498f8881531c6400387210cce02648868725000a0d943b68395015237a46c78e4101620d545e140a98132001c88687250e3200141b280a901aa136405d40d58e321c8c3d640bb872a02cc3b680d501762ef206ac7190e42199c06a80df869a361206ac76b0eda0d546c68d970256195205dc7790eee1dac3b68bc508e62ee405bc461096502ce000876b0eda34bc69390171a8502a61ca87250e320d9485c85b70176393204cc007221a1c9438c800506ca00240008d311bea37ec6ef8d871c060d542668099085a02cc27185fb0a82079c22884e30bf6155c2fb80011a62016c3bc87750eee37f431380dd1aa2020c84280a9089612ca054c045010603d405580a9060e073c82a40b3a266301204cc7210e3237e433383591835001e3928719000a0d9400087790eee0b9c0dd800704c6368c6d48d291b3a35fc6d5805b01ea0d5404c84e501a6020c0598176813336746bf83550e321c8c2388da70ada02646d7400785ce00143b5800701aa018421684e50dba02dc22085fa816f06ec17387250e320d943bc8777016e03d406980830972037c70c91351c3625ac6ab40df8ed61db41ca893d12b6258c4ab914108e60d546f440d58e4a1c641b2872308e215b405b80d51c32378c70b8e1f1b1615442db834f17d90356391871908e215b40dd876d072a42e48a080d51bd238c471f83550aa22eea06ac7230e3215b43bc87770ed61db48a085b71bde38dc1aa8bc5177611cc2a38bb91c92117c25940b78e4a1c641b280010eda34bc6938d351e4a05d2003c1bb05ce1c9438c836500021de43bb876b1a6237d46fd8ddf1b0e016c07a8355000e1394069808312962514059c4b908e624fa003cd870e321c8c2388df90ada38042a885b717d900163bc8775000a001c88680b301aa03d406f8ffd023a058405b855b03b6114430e411d800a001c88680d501be3ff421680b3023a386489a8d0f0d26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf546db400789ca1992002c007000a11ea003c00500021dd43bb807d000e34d470c8de31c0a015c16780a9038601a468787c901323c8c32b86fd01d21b8405a812d0f761efc45a88a7108e1f3c05c813f02c2362c1a7906e816b343c6f187210e3206dc6c58ffd0cce385c388865b02fa202a04cc0011a6a38146f187250e32387c2db835d08ce02d2034c1c31bc638141678057000234d402d807d017a195c06a8dd1008e095403481b71b1609cc81b406989ce17dc2fe81c30cae03a426080011a6a03cc09687bb0f7e22d44538847106201a405c879709ee073c15084970131035627385fb0a8217dc2fe80e909820b3c02b807d03be093c06a81b71b163ff470b83e7072e10c206ac24f03be03a426082cf00ae1dac0968f950f76194445a86d50dba201436f82ed21e60c1205ece051bc61c9438c88911c3e16dc1ae80b5017a459c6fa40bd8e4a1c641ae85b70996378c0008d3500fa1c543ba81e3017a11943b086eb18020dcc66d40bd89b6378c12a82cf00ae1dac36f86d50ca20c0c7ca40b59c3e22440008d3501e60b3c02b807d1c3605643de87bf116e229c3ea87cf016a362c082834f030604940ca813f03a502d6079805b0ef21dd40b0813b03b602d430e40a9800e0014488409993ea355a034c4c109ce1dac36f86d50ca2197c2fd8e170a823f52003c07d000a00040dc8e23000e01a40548f23013234e46f48e0b1c8238ec02b84c701d21b8405f87bb0f7e22d445388470f9e02e409f81611b1e051483740b981e6420c0ed4099800a01a4054809907a609e43bb8f230ef21c9438c87631bc234641ae83e9069616c440983cf08e61dcc460889d10022f6425c808b05661db45e480b915f10266002800707a60262054c00522ea001405440b9a17205ec51e80a517b1025e05c881280d300140ae8005000e025c1e987751c4606e403e80010ef234cc6f08db90292384c0348e11017a03542fb85fb0b1a189c09484510e321c8c70485690cb63fbc67e81028253021c3b5876d03ba077c14e82bd1b9d040e02b8cc281ab015c26c84e31c1a382409483e70cb63fca05ec057037201f46a980d9017e1efc4538831017a03442fd854103ce36247fe8fe6817b021c3bb876b0eda1f3414d4097800a001c71181b900fa0bd404c814d017a016c04b808301d6034c26c84e31f9e436c1ca8103025a1ef445b87f501aa078c8a28df081ab0a243498186812f00140038099012e001471180d4820707a471940998ed61db405c9079189d001e00291750eee00143b58007010e0bb43b6829b053e07bc164809901da007c06984e701530f4c0a04099800a057400280070eee1dac04382ed0eda0a6c14f81ef0592007c00080a909ce034c07580988153040c00087790eea34cc6dc8e1101d616dc06984db0c4602a4706415da2da382a003c005000e45d20acc0e9098a02fa003c005000e05641e98f23028105661e9800521f1055e16180aa81ab015c0dc807d0eee1dac3b682c5023a0e540f190f901aa0f5c6a582a701b62c1414184750be5054622d84ba829b00140a0810382060fa20a0c0691c2102de3bc8777058a06ac08e8395016e0354081c5b701bf0f5c6e240d58eda2bfc1eb82a71a9502de3b68db91aa638440cc85b7148102ce0008099816634ca003c005000e0f4c6f0409787ae36d2003c00501be015c003809709ce17dc30b80d50132040c05b412d89823ea205bc045010603cc3bc8777016e02aa081c1e3072a015c711807d0e2a1c9438c87750eda0a8414187f706ba1d84453834b0fda3e3c1c28bc68133139c2fd85411c4606e403e8df31bfa03a404c40d589ce17ec2a085f70bfa178c02b8e230ef21ddc3b5876d058a12e406a8395020638346ae82a7160a2bfc2398afa8207015c0dc807d0982040c6a980e9017e079c3df8d47114e3df47fb41038982015c0dc807d01ba125c83d40d589ce17ec2a08e23037201f46f98d511bfa036c04cc4c1017e34843df8df9114e3df204bc0571c4606e404c8097072a078c0348e45098203cc03e8e1101d202fc3de88b70faa1fd414182a113ea06546bd8103030102663bc87770eda0b1425c8099072a04b406a8e0d1c8a0a9c2db8afe825b01a46b040d58eda125c57d8c27054e16dc70840999aa238046fe85b701a9001e00280df1c461de43ba80070132139c072c5f70ce617ea04cc057037201f408e839503c603943de88b70fea0a0c150809881cb04a47068dc11c8a039484a4129898202fc07480e71b7102660758779035227d2003c775000a1de439287190eee12e40d5809909ce17dc2fd86270ab20d9400340998eee0b143bc87750eda188c08e8395013216dc5208c2718662bfc04781c71a95047686d8df281bf388c0dc807d000234bc69d8d311a66015c07484c1072a078c05f87bd116e1f543fa828305420a9c1518d231a5a020c02580bd01da34940538103032a060205ec00101670f5c69540b18d26204a04ac5a50c4d001e3bc87770eda12e40d580b1072a001c05983551bd636d404a8d4e81671db46c08d91012a351a058cdfd1b6e377c6a88d87092e06641aa8a328153181c66440998eda35846e28e45012b066424b8a3e800f1dac3b68bc5177a11cc5dc4005800202546948457012a001c6d88d9d1b461c9439087190cce369c32d800506ca09746bf40058e32) (ReplayFast.packedGroup 6 0x1c9438c836515ea00246fa86931a1e06ec70d8063098202fc3df88a70f9e0d3c00d81248017001404287790ed61db400583c105c20a7c0148dc2801700147e987250e320d940058097007e09bc126804102e62bd47e98451015201a4349807c812f00147e987250e320d94005805b01ea01bc03c8fd308d205aa037c0850ef21db47c5406985be37e2024d0b9025611cc5ec83551bbe1a4c6f8403f800a3f4c392871906ca002c13a803e808300147e987250e320d9400480a90e421c940ff90b900b63f4c018817315ea02143bc8777010211d423b847300d2427c0de834d17b212e4259804500de078c7c787f110d61e74024840b005e03fc00881471ad201046d9406f87aa36d2024c7c30fa602fc09281011ad2039c6bc403f85ce00147e987250e320d9400580f5210d00f62398bd88063015402b8d84803703fc7bb400b82e62bd47e98085000234bc69c8d2b1a4e015c16d8081036a0d540058d43099a1a4c698826520ea0f041508d2d1a46036401e803108e63012005c08100ae00043b5876d05ce06ec69d801b098202fc3df88a70fda002c11d81dd03c60a7c698400b85ce08ca002c00b08f6002c00290770dda4432005c0050002012469a826d00920014005806f1c0a41dc6fa8e19000234d402f87250e321ddc3b580b706be025c6878693007e374416182a304b629da01fcd0f0eea38140008d3501e6017c38a87190ed6011c0f68079048e19c401f81671c361d843708a9b1a0d025e02f82f1015901be0008d3501e641dc02f87250e321ddc171826900de02cc1638045206e0d7c889824880930014024826d0131012604b800b000a41dc02f87250e32026405b835f0162012205bcf39046240da058c2f100be1c9438c835f015b19841244099812e00041e98d32812f06e4005800520ee3ecc02f87250e321ddc07c8099225e025c056826900de02cc15082c7008a40dc03c813f06be412c0ee906d0fee229c3e780b70162363c852805520dd02de0dc8d9700aa3ee2059c26901f2419a056c0011a7245146a14097801603e4002907700be000438a87250e321db4698826900de372c04b8045206e01e46c3813f00aa0414850906f06860d7c6b787cb00820cfc45a8b3916821f1c0bd811a812f0014005800120ee34c4037826901f20b8c3bb809681331bb40024097858e0c4a037c26900be1c9438c8047189a40dc1af403f8002119c69a400b807e002c488403f8016057400580b308ce001400580b304da00fa024c3d3012d00fe002800b0eea02cc83b806f023a0e54024803f00be1de405680790132416c27186270bed02b63bc8775018e039204cd0770eea047401f805f0ef21c64391807920b6189c2fa85690262025c05883db1b8d00fe08e803f01be3842037c005001602cc3b582f100de136c36c80ad013101263bc87770ed61db402282310092408c25d8a41148611cc51f40ad8a1a17da04cc2f109b603dc83b805f016e020c069406f800a0bc400580b320ee017c3bc87772196032c06384e7016e0114330826d048a11840f684b302ad002e002800100de34d4081806f1c32001483b8df50016343c34980011a6a36ec3bc87750eee1dac70d846908c2387431384b31c2a182c24a8c6c80df0014000806f1a72040c04c806f01aa000469c800504d2002c72090771bf606e489782e31f6602ec71d80ad098e02fc05c80bc81ab015402c90cc817b03d413482e30f7a22dc3fa81268173017c06a406f8016001405c80bd00de040c8a28fa31b8d01be83b806f1b6d02f6002800b0172040c05e4127a12e41b2081c6f9017502f600290771f66026400580b9037244bc05e83950176040c22b876b0eda3ffc05f805912be1a4c71c410381ea09a4171805f0f7a22dc3fa8313054241b406ac1dd0ce2091205ed077225e380c6fe84cd017a115c6fc40bd80b20f9c05f87bb0f7e22d44538847106202ec36f8690817703d413482e3063502e683b80011a864514698400b8132001417180010ed606ec27380070db21b7436f8651001634d470c8dbb0072386c0318e1700b20f9c219882d116a211c27c84f50c16125470e845f1c29002e00282e30ed6026427386dd0ca21b6436f8007037641dc7d981b9001637ec71d80ad1c620b5c02c84c3017e1eec3df88b5114e211c41884f9216a10d2005c1b9000a0b8c3b5809909ce1b7432886d90dbe001c0dd90771f6602d413480f501720c4c15080bb05ae0e5405e800b01aa37046de80dd07ce352c2199059105e36cc45b81e10fea41b206ac2d7054206ec00380b905c61dac36e865105ee039c06c915b01aa0f9c0f0906d0ff64224219400b872a0b5c15080b903721b7c05f87bb0f7a22d445b88470faa1fd4143906d0016000c0f0818908e600c427a80d59bae0afc6ae40bd89ce1db44648f1c817702e483b8db71bfa37e4073805907ce10cc41688b5108e13e427a860b092a37fc22f8df6817313242608e32816b0004698801b1a7634dc16b84c100b20f9c7fa4099800a41dc7d9805f00021c643b587231122026469a8e191bea36ec70f826901ea132c2db80b51a1e44bc3498979024e02ec2758e170fce20e445b87bd017e03646ab8ca7008a01e40b28e1d0ac6151465640b59c3e36ec0dd87e51c35026604c80a987aa36fa04cc00520ee42ac2db914900d101f61ea8dc680d3)) (q (ReplayFast.packedGroup 6 0x1d541af435b883a0d66290809686af107404c41138f12044a1aac07702e10d4e7aa81b2868f04ac0a081f8868b148405e434391561d621a0c59901210c9e21180a8862f088c01c431185220ea2185c56f0c390c160df814d11661d62181c5950acd0bf6437860c85eb057409b42f39eaa06fa178c40103210b9e31a8633005d0b7e2be81b3080206bc25e81c309d6184a16dc30906210a6e2e2829a85b3074406942d782320682169c29101ed0b4645c83231f1a06d2166d0470eb10b2e1488040857f0c8c0da429f83de03620cfc1c7033d0a7631681f8853714540dd4299810603b406941e3888e1e7c1f78f2e8383078c0e0806a852f176c0d742898d7a12ea143c5a5050b18943bf861e806318f401842838bbe1e0a13ec3f907ee1cb213ac689062509be194806281fb03f485d426989c60022132c6af0175098e02e80d284bb1bec37a878284b70f24129c3cb049f0cc41d4424b8db61b6431b80ba8493161c2908f688127126404942478dee1bcc3c1424582ee04da084c029021201a4117424381920f1211dc149026908e61ad871f06c508de67e81e2846b01647b942338eda3d2a118c0f903b101ee03d917e80d7014c035406780a6019a036c05300d9083e3b2869a83f31d9434e41eb8eca1a620f4c7650d2d079e3b385ba83cb1cc4323405780ae08d20f1c0590865077602c843083ab015c11b409380f6024a0e6c4ef1e05072e39a8340838b1ccc29a41bf8e6614ca0dec769073106ee3b385be83731d9c2de41b78ece3c320dac769073906ce399853083630ecc78041938e6219220c8c7310c85063e3988644831b22bc4514189915e22120c3c8af10b10616457887a825b22f40964183917a21020c0c8bd0fb905fe453881082fb22d48784177904e20920bac827102d0596413880282bb209c3f1415990ea21ca0abc87510c9054643a885a829b21d442a414990ea21120a2c8750fc1050644e888c827b2274421413b913a21f209cc8c7110d04a64498128824f22dc0934137918a1dca09ac8c30ee504b645d8772825723043b94129901a0c9a008c7990021049e3c88010824b177c0e6412180be412a08ec76720d5046e2ef8f5e821f1d340fc4105810e3d42081c089091502be04180ae8157020c055410180be090a07fc089091d03de3b586a281cf017c12340e580be091206fc087053d036e043829681b3021c14c40d5810e0a7205fc76d074902f639d853881771dac35340b9810e1a7a05bc05d026902d602e813a8167017409e40a78106029a058c05d027102b602e813681531ce432740998e7614fa04bc73b0a75024639d8536811b1cec29e407d8ed61a9203cc76b0d5101be3b586a080d31cf41a240658e7a0d1a031c73d068501263b683a680831db41d1403f810a043a01ec085031900ee042819080731cf47a04001800234d2018c63b005d00763c5878280372274400400b8b863c6a004c0610885001e28184b2800b002400291751c31001600281730e4a1c647e9835f15ea002404280010eda02040188f791ee2064c0ca8029003a002c4278d351c0a355c6b9805501e6036c01d801b20ee37d434982a71a1e0244178800700721ed4069824b1c2e229c273865110623f7470f401b800a00c47bc800b1aae3dc46b9803b02e6213c02a80091c0a000469a876d010a064c01481950102378c1a78255003600f46fa826504e6419201ec2cf01b63e3c15387b68037002c0048e0504aa00140b9884f069e000469a80311ef21c9438c8fd306be2bd400d8a9308e62a32005c0051fa600240188f7902e61c9438c835f15ea00fc005801b069a00f201fc3d31b1100c6004891100120f4c87c401b8ef21ddc0a884b8801702047b881951ef23f4c0008d331a4e40346918d2505a201540de803b001602443d988b70f7a04b405f8d3b09963c8c6a0400b80020a8415382651a6100260028fd302e600043928719001241dc00d839b04d20d7c69a8d391a4e34c400582d70d260d347bc80f9007e350a00dc00900be00147e987250e320d7c257904a8017002483b8005000234e4698800b0d26350a006c02b0855002e0008d2b036a0204171907700be3f4c042876d000e06ec05a865105a600a40c94009800a3f4c0b9808500021c5439287190eda0d940058f79032600a40208009001a006c4278d351bc6355c6b98df504de41241a28dd120ca0d3c031401b810a1db40c98029008203fc07c8f7902e62bd47e987790e321ddc391801b011a09bc832803f00623c8c23284510ace01a422d84bb0092363c6ad8dd51c7e0aac8194031811a1de43bb84b9006201246c781431aed018e19f8ada80831dac3b6904c801b001400580f902e63f4c392871906ca2bd400480411c3237d4349800d1a1d01063b68085032603fc00a801d01f23de40b98af51fa6006c03c813f011a00fc233803180621de43bb84b9009237ec7208d8f1c76356c03f81bd024a131c06e8fc2807f1db4042819301fe00740b98af51fa61de43bb82e70376034c25c84bf09ce1394032803d1bf6363c71d8d5b1c7e38c403f8120807b00f485c401ba17200043bc87771a5e34e46938d3106aa11cc3498bd91a8606ec25c400b800a00040058d351c3209d4042876b0eda006c17084af053d006e0008d3500de016c07a8079027e02046dd8173109e06cc6f18fd30062) (q (ReplayFast.packedGroup 6 0x1da43b28b548c6715f42b88b848c4b24bc1b989188c3f0ed41d58a1a8c370dcc5a74619870a2a12107c765041d185e3b28bb0898b174c26245358eda14d20fec58b03f915ae358856a80cf17140334517870e145a274c73b09d1024e06e80928683175c1a0453d8bc214f21eac5cb07a901ee06b807a8c2b0cac020448d8f0e1232307c3ef0119003e32d800e8c1b1c340dd460b8d1208a2302c4ef0c1918061d8812a8bf3082c15a45f390ba06ea159c2ff1e260aca2f7c33106b917b6104818e8bd7161c04845bf8d86132c44488970dc916f60148015045907b60f680e6885f10bc07b41d58e560d82007c00f03a901b60a5806c8b77101421945b986fa28ba2dbc5d7017916d664c840518e916ce26086e48b632c8c2028b108b5f27344e0836d13fd0b660e782d90be202b2082c1f5020916b626f85f68b1f1abc31d848500dd161636a80d10dad15ae14882c28ac339740a58e968abf15d42bc857b192115761d88321113d14e632d85388ab7177404645578b8a14540d944098812184a2a7c727011907f63aa81fc8a9b1cf4790454b8c5606422a3c521071f17741c7453d8d7a029425e41998a7a396472781991cad14f629e8e53033639a229ec19d032e3942216c20b0325095612a80c3085a151c2d4868b06de2332216c25504c216a4345853c8187030c09f81db085907062e5860e801f003c00181c08a8f16a446a442d80ba016c2ab43298f521e6c0ee42558d1609542ad842c84ab156c12a42598a2606ca12ac2550a8e018402f805d00b639ec7598ed91dfe0964275806100b623e447a854d08d61a1433f86750802240c47e88ff09de18ac4778191082e21fc478814d0b9606ca12ac54709d6018402e805b04aa1a2c47c855b0aca23d42b888f108d61a1420b890309de23ba130c74f0651095612680cd0186017c02d855b04aa39bc130854a84ab093406680c300b6096412a8e710d0a0c6a2a5c68506363b422a3c54f019a018402f805d00b6156c2b2855d1cf6399c7378e77069e151c2a589428abb153c2ad805d00c2159402f855d04b23b6476b8eab0a8e25da2aec68b1211156e06785f68aaf15442ab81530ab3051c72a455780ba154402d85539cbe050c72c455182b605540a58e928a9f153c06785930bf2017402d84631d62052c73c454f8b5223722a5c2390e9e15261b083310791151635d82230a7f0e74031432980be017419483608a7b14f41c1837b11d114f64688379119908d642b886c83ab08d40ea453b8e4e1cac0ff453985ba075229bc4a907de040a29ac0a71e4202aa299c0ed034a029a298c52707fa1cb228bc38306f62a1a285c50905b2133a27cc14110c513de45588790321131604783bb098913d639f875889d314843aa872c89af16747b444d38c5a0642267c5db0c4508ee1978062839b173411d81cc89971b0c31781e8898f1af405282c4898b068c3ef81c4801b005400644c1830a226225fc083010e1aec11182c6895f16847ab447b8bb211ea250c7470c5e227a24cc62b0e62227a1a9c40106a5125e204860e892321441ea439b8b260e6a247c5a31ead12362c7839a88eb176423a448b8a02189a23dc08901061abc23d4489829a06ca23fc0bb00f21aac36d447d8b3e02f20b7c07702dd11d635a847488f7140425c44798bae16141a244779d3a066473f41a1826e05740d044758112020c28384b8878b18b40c740678afe14540df40338066019a1cac5e30371090e22b8395048625a401180b7016603241e289a1019603240608089010e165c1cd877d0f0e1e142fb81d9049601f423a88e502f6260a23ac089010e021475c8ebb1d7a3afc75b8ec10c0a1a4c4c2446f913604aa232c12b0276064222bc969077e25520dec769075e06f2225c219058d111604180850896111474f819b1d11112e2258eb6872b0dcc4aa424392d2008c05b80b30106021422b846508de090c1ca877f035911be04180850f0206b21cac089000a3d74043846f0e7a01a43c184710e52178405d83730112021c0428941129224fc4a2894b0afa11cc7708ef3072a3b0a238c083010a176c0e781aa88df0dcc1be891a88cb008c05b845701663d744b48083010a06b43c0877f0b820e6c4a7896f0e660efc1d583250ed20224043836706de24cc482806500d208643948913017606f44cd445b810602140d34457810602140b181a685e70bcc40e445590a206ca228c72f0eb222ac226c879025a1c240c7444b9d3606747424445832e0664740444385d207d4072443f809a02aa0fec1310a4202442248568837b0a0445c8f8d037907ee0fd81fd0e5910f678285770bca10de42f886f0c1d0fde2af83f7001110d607782bb015503ce07980471e4d10b602e842c886718b40f244318f4a22c2217c0790d5e040a216c0610ac910260ac8134880f021c17580d2824f049c3d543eb8c721d4c39643e981521ae435d80ae863b041c0594315863a031418a43e58bc202940d743e387560ec45ab434d869a3aa21ebc62b031d0f562898571037d0f4638f8068879f105c04c43cd85d60f2a078c0f10a1d0f0638e8f56874f061444543a58f0a1e0a1d1c12b0f4a1ba21cec72901510e6e3a68f5687331e1c7ab4397900e21e40c8870d03650e4e111806287230cac034438f88460232107c8b90272083a1c4c21f00c50d963aa856c86c7) (ReplayFast.packedGroup 6 0x5ec36186291892199c335875318aa0db45e442bf8cfe0dfc0bd82bf102a055c14d8ca286ff3144341837f154d0aee39a86470eca0aec306817b1885040639a827908da1a4433681008d23191c66642d1813a05d466c8a6b04f211b4168464d8e9a158a168cc4f02f60afc40a815705360b42321c73504f211b433d86430c8e325c33d864308da09e439a8647199a298c23682790e6a191c32686850db11976128865c8c87327c66c82790d0a190c236883f0c9b05ec14d8f53057d19160a6887e8c6f1384176864482eb027413c846d0c6e05d45a88b69143e2dc40bd860d8c1a1bfc38081f909f206ea306c8b9068e21743064175813a18dc13c846d0e6628bc5d88b9502ea05ec5ab464581be00b43cf409d813a18fe1d886a68c7319b45334593876a28a20e2c3b5144503d63368bac813b03d404e81c505b70df465241c5813a03d416d837d0e6a09e42368d0b0eca20741a38a71101e3d54314870d0e1e04640e2409d88da027407a82db036a185c5d88bb50cda1a62083c1070079072e38781c5839607141008401015114c6782888307a914a61b98b42894f179424b449186621b2a1f4c3310ca50b6e07a827908da0b5c36782da85eb0ed451642d78d922ec215dc64714c5068e2b78562824314c43cf410b8e1a0d1a07ac09d01ea033c063848109aa042c33f87870efe0a341458f4704f202242368121097a022c051802f03460b5c39a83e90d221cd41d8864709221b3429482ba83472ec464f83b10e6a33645358ceb0ece04640e382f5034504862548120883705340e2439f8c561192090c68b08360c6c1cf410b81ea135424080c70e6e02743b68f4708da1e0c25584a70cfe09e408582d70cea04821f4c7350d45042e33a8bb10d160a3431f873705160c6c22182c9045a011c23585930eba16a408585ef0c89040639a8a5b19a60ee407ec62f068d03d604e80f50202129433f879f00320a3414580fc85771d342c9856281fb1a2c11680fd059104063bf879f07de12f47a386390f3e0ff4236828b051a0fec1f7801901160af41f487870e6e1db413c875f0eb6158c396833105761a2c080866702420b5a15dc68b176233ac1d882bb0dda04640e386a507aa1f7c0d140f5813a1cdc3b687830956128c34580f48c8b0dec1b389c882431cd41d886e081eb1e7c1fe83fb003218e41468f4701ea19ac090839f845a0b221b4c37906ce2a7a15dc379141103d63cf801907de0ff41fd8737051a0a2c3b68f4704f211b433f822d05920c6c07a846b0eba1cb4198839f06d20aea1cfc27908da2ec416bc645174e1ccc16b41218e6e1db43a586670e5a0cc409043698e6a1b841dc8a0d06d228f215dcbb115aa0da460f409d84f211b404e84fd09c20aec3bf86fd061e1a141cf867b0c9910f61bc8ac8873f0c3c30c867b05b706d45d382d78d4e191a085c76d073e0f2c3968361021614aa15dc4e1090213f406782d7057612f416d878906eb117430e42db85ae0aec25e876d074a3d1c13c846d05b60dd421e84190d9d198628a8661053510f6187876d074a1bea1bac2bb097a0c3c3b683a504f210645d881b5087a04cc34a83748cc3220c0d942db857612f414680890d350b5e3b683a5051a022423686fd0f120b6c25e80a3005e19ec16b465986fa33ba1b2ca83070a2e7a174cb95145e2e1c32c8bb685af1a2416b41338a5204cc1b242d786720a2c13c82d7017e0f2c174864d8e6a1aac37d443d8dea28ba174c1b517620ba408885290dea1be2174c1b5025e04cc21e87150dea0ba216bc08b04f205cc32682d70df519360da86a70d890b6e254864d0592013c330409d81121e7c01082db0139193e0ab8f04813b1e7c1f783fd0eda027439c80a9057a1d84251864e8ec3091c25e409d851a1e7c00c866101391c8628184bc8e330d9c5f2409d8f3e008414580890592027406946ab87621aaa21ec1b50e2210f438ac6f5144910f638886f5144628b421e8a208e232e3c5cd8baf087a2e0237dc37906fa2b4a37cca2d070a28021baca2d14020dd450c464f897a1dfc3274695876a1a5237ac3b50c8e2e2c5cb8ba50cb22df21d2c73707491bce50f8b6b16ea2d9c32cc1c70879195e00c86608c8b196432b42d787621cd43238c970de60b5c32246f38fb6217414d837d1995188e3c486228a170bac28584068c3318645d746258c4a0df4378c367129909161d8824507b91bb61bc8aae89231d943998a6302321242370c64719f233c4361820e8dbf07bc05446dd8eb21d045c346d986fa310236bc5010dab168c30e46cf87621cd435546cd8c8e32d2365c36718391aae32386aa8d930df468546c58d2a2ec2355c37d19f51aa61bc8ad48d4f0ed451746a586ce2fca168c73505a230b20dac72f0e662dd20bac137068e05d438781b516ad1a8e1d8864719c51a861be8ce88d3f2e5c5128b9b0d3b1cc431683b5068d1a6e20d802e868f1d941a34699825605042658bac8d2f071c20446958c8e2e9a348c6590d1f191c64b43a7874e063a332c3b10c8d193632682c88cc31a24116465987620ed450f465796da2dc432ac7310c8d0ba60e489a283eb07d417480de8ca70dcc5a4465196960dcc5d9464f8dfa0bb433486dc8c9315dc4eb46478eca18b41a342d18ed20b42322c37d14c1190e1be8a6883431ccc1dc8119034118e617686d88c6f)))) (q (q (ReplayFast.packedGroup 6 0x100e1be801084ff0cc401ec03d075105e622380ff01a200b4015817901b203440ca81d284eb09d434a417981fe0fbc1fe802b088e034400883b90ba6065423681d304f20df40bc8695061e0ae4054868504fd0e3632a80fd19e109fe32a843c82f311b43c2867b0ba61a62008c0110eb504a633383a88023174c0ca838d08da1e5434e81810ce20ed457685d30e66191c13f87651172217440e818500fe18b45ca8935175a145414d873f06e6227c0bc84a709a604a4106840300211a760ca846d088e03fc068802b0d3a09e40e9469d8ba61a720e9c03d03a51e5633d8ba683a7074c0244793830a0f5a3bbc7650eed1e4613c829c8777174c30b83ba8f1f082453c47018ba21d94380450d8f021df428647798eca2d945d387778ba21b523b9c37b13b91d8e0e4840888ab1ccc22a47618eaa04c42b3475d87721ccc2e986ff0d0a2cda3adc685176d17be08285ee8e2b04ec2694711809602ba386c37d16ed1c061d986d5880a1ccc09a881d0c8e05240c2849d055616ea286c50d0da91bd606386f48dff082c25346ed805a0064376431381a2031c34a867d06251196316876508c91bf620281908df3101431687650e661192379c20b0b750eee57483bb0de51bd63c280d11ec61a52379c73315d22e8c5b08405011e04d40a4849c8ddb0ff41f780a90cfa089a370c6e10dda291c2e68a508ddb173c2ea8c588dc317442e585d3149116f630f85bd16e9187e1be861e8db3080410482c3061e2b62255c367181d0d961b2837d095505760ae8177038e0ed41d4804102e60ef40cf83dd01160bdc16246ab86fa2ec2352c3310c35194e1be86528d430de4555469f870a29f234ac4d509c21bf21f5c76d06620faa32bc385151116f61b38be889570de4562430986ce300a129ca8706de2d320c0c67b013a060425582c5058e0c240d0c30f0b7a06840e9c03d04a506860208049066e1a541164181813a060428387890c4618741d0871707521a942d281d2830302740c0804907520cdc19883cb01a20c243cf8657058506063b683a5013a3d1c23681730d2a00f401583390f3e010406883bd079604cc0c082db0de62da20c0c029013a11b435481810d421a7c187822d058e022c1be87650342297a0c0c46d013a1aa401483b10d3e0bdc187822d058e022c0c0837d06f2282a354c2e9174106060e3819f03020f7234fc2c30d1216f212ec76d04b9193e10084a68303060440f425d894a097416244a78eca18b40f9c1f3031d0e863b68782838b105c29e40a3814600842ee828d038a02941d082bb08c7118c29e43a181120d1e78580bc857702241f782ba838b0a34044802101463c2c0e28423068207142ee83470cf61cec3b6801c868f0a34044802101463c2c2ee842301221cec3b6875f0f050bd63a18bf6838b0a34370834704920a3413c846d0db21aa42b781c506fa071439a876505ea0e843168ce114c232cc1d881c7094d0716067869f0d56191c14e83b5038a223c3278a20868f0a341a386e18b321aa604486a8868f0d1c2ee873b0eda1e0c3c586d9851a022401080a31e16135a354c02101463c2c7b443478bba1cec3b687830f121aa217ac2f50e6a0ec41a342f5819e0bd41a340a38bba006421280a30f3e135425e46cf81121b36307802e8d57033c37a8a268d531db42ee83a508da1aac35446c58bba006421280a30f3e13f425e46ab8eda17741d286890df51aa65cd8a2b038e092438846a5807a031c015879e8d2b005401e46918bba1094046468f9116061426940cf8e5e1cc45d2409d813a178405280cf0d1e0dfa0e5c7650e6620741a3880f1eaa18a40e5468f805200ac06f80d10f3d0bf642f82fc8c730de456c450589ea2eb21bfcf7503590a2e5d8837d05150b7e00c822c8517342c34386a8819f027407a82df06fa0dfc07a873504f211b414583b10d1e033c652428b8516141231bc37b13fd14161bf80f504f211b428286390d3218dc26581f90c5a199667886770c870de456546378e6a199467c45058e6a0ec4348418d8a2606321d0c7350d290dfe31b837d01e90afe0e783e485170a3414580a50042022428240cf8bc21db439c8783051a0a2c052802101120afc29e84d50f3e0fec1fe837f07421d6c39640218042033a31bc0f50c86327c23686368d471cdc3c387828c6f02942f086368d3721741d888b88c6f1d9c39a83b11172217431b464399ae0de43458aba85bf027407a828d04f20b7c321837d0bc21db41d2846d0d331cd43328cfa8d2b19946654643813a190c07a466782e60a6a321c37d0bc21db41d28d0a81eb09e43218bb1172a2ddc236863903f218bc07a4505857e14f426a85048c8709e42368bb1172a190c31c8b768c8707e43168ba68c7302942f0846d111e055c31bc29b02e606b230fc3731679109e1b98b4086ff06ac07d80d283eb09e45d88b770bc207d4283878906eb0dd429e41f58bc21db41d280a508da2e5428a8bb70bc22e9c5d0862d03f2222c4478f5503e90b7e3b680a505a2104c15f80cf819e1e7a168c739014a17843b0420f8bc2083a15fc5e10112104c21382bb805e062c0d6420f915622cc40381f582b20b7a080c1cf070e26ea04ec09d020205d61d8861e8203027431b81f51e8e09e423681750e6a190c168810105760afc537820f0d8618e215fc7650e6a0afc306820f068e) (ReplayFast.packedGroup 6 0x1db400882d119f50716008873501420ec40e285f30e561444236818109fa131c32a45ef8bde01022f9c0a10cf633ea27ec765117217cc66f42f184162cda174c321184907161d887350bba1d941c78cfb0c5a060440e8b370416142a0c0ccdf0b8633ba053c01101420604053415d82ba02320c0c0d908da0ec432a8279007a03641d887350eca20740c2862d05e2156a053c0a101b2004435a80a7014600f42ad815d8846060206cc0d9198e172452f40d98b86173c52c40a7802202840538cfa8143028407f83ef07f600441a0837d014203fc1f783fb002203640e2827f0c8205720e2c0a101fe0fbc1fd801104fe0df4050844701fe00ac06c81c501a21cbc0e9827908da0574353866901fa2eb20e2c67b0ce1036605080ff07de0fec015802d088e034400880d9038a09fe2ef808c838b03440e940a180220284014802d0f3e034427e827f051a07140e9427f80220df416d827f097a11b4397876515da2e545d083b3117221747828b871eba07d2050c0110bba1ad401080a10d8a0ba405282bb0e410ba6008808900421ad405086c51e1617741be82db0c32028c174864103020232174c6b5011200843628f0b05d11aa61c28a7e85d317742368ba705d2108c2f540a180220df413f80a10c351a761d98ae68d2b0ecc3b144bd972a170c5d040a18bba1ad401080890662140c175818b0d2a3c2c050842509791a562ee80890d221b32175c3a9017e0bac06c46719716170c5cb427f86fa09fc30d42e98c321aa213fc46d00220df40bc82db0c321d947a380a7174e195413c862d05d2149413f42e982f21cbc30c881d030a177423682e90ade0bc404842e982f21cbc30c881d115a13d430c8ba1175a0e1c17487531382162c2b146198c3228942e48b888c33170c2e78a228b7716ec2e185cd18d516ee63885c71991097612e81c48a6b3c5c3ac44e9841629ca01ec72b0a4a00f216dc5dd0d6a1cec3c483a085a31ad421182d0859b0cc427442c58e5e0b320d0c3bd0091060635a83ef09521e7c16282c701a20682053c5dd0d6a108c16d86ed097a1e7c06880c70302029c00a81d28a17061428581e4833f023c0cf4533964a081456345318e7e31da286c36715ed142e200808c899f133c52685cd14bd133e2ea85cf18dd128e2518b5f0baa2892251c5cd0b9e28720aec0cf0d6e1d942368b650d4e2edc5178ba71742175432a813704f21a940ae44898e6a325c0e58b1480231a1400843bb8e6e1db4198874f0e5906060c080d886eb2f742e18bde85b71acc39c84a30dee0e82008c01105b60dd21c6c36717bd0dd60088b7686270d9c5ff430b99d232e47828cd68573122443f427583860f720bcc3b50766283a080c529173d004600881790a1a00443be86b5088e13540bc86b70d6611b413a86c9175e0eec080429d8b8a17445ae428b876e082c79e41798d0a004435a86b30d6e05e413ac0110d6e1acc35a829c80231a14008410194560404267401180220b5a0c0c6350dbd05e60c08cd919ea2ec45988d0b19d631ec3b38515076e05e20d1c6fb0c3106062e285cb198905e62be813d880a115204ec76d1e410046342809d0f1200440bc87390f120e842ed85d9088e03fc068869500560ff41f781d3057202a2008c09d0346004409e82750301068e26a81a284eb1e2414585d90c460c2c06880c704e90a2e3c4846d088e03fc0688695005a036414585c50ba20df4634428b85ee1e241be87650e661db414585db099e1e0c0e1871700820ef4122428b949a28543808a608303027400881810bb2141c145862286170084044879f03c6006407685350a66029c38b83a90a1602fa145ca2f176e073c0fac3871381060609e846d051504f604e813d030217141894181813a04f43c481f50bb2141c1ba818083eb11b422380d103ea19c41d887650e660e3409a827902ae0a6c0b9825b009107d66668c6b07621be209ec789002211b45178ba7172a176c2e283a10e2e04f428381f50a7a18741d484010ade05cc330413d972a14542e2846d088e2d9426a830b0279131e0b982790751027633d809c8807145422a43b9880a0e5a0e5c3b70dfd04a638a88530365027604e846d02520c4c0e587650e660ec41be869904f222e442e8367053630940b9824e86270df466f412983961d943998aed174e2e545db83b30caa186c45c827906622174094430f876604d214ec46d05160ec41be8cfb166e1ddc63f428b95da0ecc3bc41bf8b8a172c5c440f58b8a17442e58c62813b03d40df81cb030202741be84c7061e18e20e5c5c50b9633220dfc7650e6611b41be8cfb19be31fc1d885c50caa207413c81850db216ea07ac01108da28bc5d38b95176e2e842e285150afa04f45b280f5098e0c3c32b413d880a06cc429813b027a05042dd849d053a08040458279058d068e28384468023004414541798dda0c4c3cf41338afa301a008c5d3032a05e40c080111e8e11b420181a30dda1e7c06886f506261e241dc81190ba6065466f8cef0a2a14c40e58cc104f2074c1b381331849068e20185d3032a05e40c08011077204647a3876d08da1a743ae8cfb03461cdc78841a38eca1ccc7a3846d19f6333467186f50a2a14c43cf881d196a0fec7aa874d034606fa34ec1190ba606543c4878519de337c34c853104f233041b38c25026609fa21ec0ed014d)) (q (ReplayFast.packedGroup 6 0x445b18b9f0c2e06d407a8aeb076604ac3d2867b176612762778f08893703f400e8ba116ee15f4352801d002203f40da8b770c2e03d4307813502ae16b2174c11700cd03f6008837d19be0ec400e80f50a8e126c68585150e6a03f417484a081fb151c09a81570d9205cc19883a904f231fc23980fd0939128661284a1093b19b4682449b803a329207ac0f50d89042e239849b093a180c155810b03cd16b636582cd02e610042d6823305d602a400b878101d91b2e14d8b6508e62ec20dbc515036d03b60d481ad01da02aa364c29b18fe11cc68546c58d8a17342e18c568d8b31642e38c868d6f1c1c22a43a18eca0e82359c3b107662baa31ac373070a29ea20cc7430e7e2f8a008c0a30f16106400845ad8e5218d417544d98b961714663424786f226a2008c5e10d72007400885f70b5a136425940118bc21ae439c876d0022091c25946a78a261152330c5c50cc11a662e18c8a8d23017402d816c8ce3021401282ea800f0044003441d8e861cfc60d401d883a0072335c5df024a10fc0d6466987662b7a32cc3b315c514ce2ef85328c9b26fc1b88b4c803b19fc00e464b972a17945c3460f87662bb2300c3b315d114161c389b88043160c2bb89b6803b177c04c8447011a1cac288856f003a19ec01087390eda1e2c3c185bf02e6192c0318ba1176e1804282866f0cad007633d801c8a0b185c39785051156217c09683b315d22b7c7878ae48c0317342e18b5c88b703040ed845a8673062c1754337866e0ce401745f3810a020c0d645eb86fa0d9c1bd89ca8b7f06a40d680ed03b5162668382ff165d151e3b3876519ad135e2e685c3179d0ff61b3837915390fae26a879e85fb22e442e8f0e81b314842ef85ea80430ff420e837d0bbe1db401085bb01b231ac66f81f107d632b466e84ef04ba27b42bc8cd90eca1cd459083b70ec509762ef84d681b3177c29985df01b209741db8b31166e2cd458781f109de11cc17e8b1684bb03643b387350bbe0db42a3858903e22c5c12e8cbe8b13343466084ef1eba10240e489fe8a8f31fc0f88c6086db1d9c45c885d0bbe179408e849702e60aea06cc7670e6a177c3b683eb076231fc68588b908e621747828cc10a4217aa010c02101b2028c2ef836d0f150bf62f282fd1e0914ce2b78098888f177c2cf809887fb10746758b25076e1d9466487350bbe1db41be8cef07d633b41fe85bb18e204ac23981410be50ff62ef836d01450fae35983a4871f0d9c5fc41f18a42162404840ff86fa12aa06cc5df0e721db41238f4e804316b419d802081471ce435c809c803b1ce43b686b90bc20072010c5df00420e3c07f402180420df459b4021888e3d1c05187650e6a008423683b703e203641c7866b0b7614ca1c7c5df0e721db435c84230f060db63af809883e30084051844707d60edc3b2873508da16fc09588b9028221740f88f0507f907c62ef802108da180426581f101ff03fc1fd860e83e31db435c8423071e02a40f8836d0a8e33020f8c73917ee306c290866f0ea21a440f846019846343465f83771eba27f22dfc5c307fb337c1b68c04834309e40d043eb876e3d1c3b2873508da0fac06c866b07fa14ce09588b90282217429984cb19a63c1465b453399ba3c1465f43fd8cd611b42e18cdd19a60bfc2df43eb876e177c39c87650e6a1db4236878b0f061ae407f83fb07d60ff4095814106fa34342658d04888f028c0108446844f2fe42e38bd083e307c4113438f8e4e0e3a223cb25088e14cc32c45f3899619ac673444799da0d9c32c8447182114ce34085328bdf0cc42f744fd86ce304226bc5a10131111e3a78331076e17bc17f846d077a19ac26b83dd103e222422344d785fe177c0e181af01160adc3fe8139088f132c673440385fe1ffc41081b1056e09e40458041035e09d61de827487fb177c39c878b0f061ae41be818087431d9c66c430b8e6a04ac00d82b505b7022c0d642bb838606a2051c3b101460aec6758c9f1662172c39a8cf519b2082c3b3881d030a0f5c67f867505ad0b363b3840285770df433f8d0a84bb0bfc0c3c4ef07450576198874f0bdd029e17f86e4814711b47a3837d014e03fc1fd80a319d5029e1be8ceb014e135c68540a788da336429087350b860ec405340a38146336439a83b10ece057206cc52101b1057645c885d1e0a342c06c8cba819f061c43040a78ece04d40ab8f05197500f608282388043004401080a701422ec401e80a100220df467580a30d0a1cd407f83fd08da335c3b383b11172217418582cd0d95028e2e685c318cd00f6050801108da1ad42ee82bb0cf60b6c5c78b9b019e170c1d08ae90d8a028c12e803d02b9097635a80110bba0284574873b04b90e862e18767076622e442e8f0504922e0216dc0a100220aec364403d8042022401e828d1e150b363b682cc85a317342e18c6485771cec35a85dd0575028634280a085771e141d041d38416082453a40d98b121932050c01100420284053c5d705b603fc016802b00320fec36740a181422edc05380ff07de0fec008827f01b107161bd89ea830306042e385c318dd060666385cd18d10366053844701fe00ac06880a108da03640e982790cf61a62053c0a1176e029c0e280a50d6a004436287350bba0284010876505a2140c29e840105760a341638201030210cc09d860085a3) (q (ReplayFast.packedGroup 6 0x16ec6388519117211cc42e823483e3002c7ac81f0839b002c7ac81cd17421b6412e42d180520ce212ec37b13e108d60dd84c70c8d08261d8869c83e330441b38ba0839b3d6431687650e62002c12e81cd063e0cc4104823509fa07c212ec00b164907360058f590eda17841d28737039a1d3c2958173054a1cc418781571992324c14d8765174233b410580a2839b1cc43b683a507661d94104825d046a0c3c45c815702720ba40e6817305a1073639b852b07521d2c13c81cd0dfd0ba61c78b8885a30a6c05182bb84162e82156c64f00c50a9666485c5192509766068367173908d60df85c5071d08261c68b6a83e32e245a18b7b0d3a2dac28a86ca839b10c467641c98d0a1afa0d6c20909d10686600836b13d106362e585c3191904966568c05191a0c843a4818c80931e3c576400b80220e84005804905a20494666839118e633d40d0868519f106865d38735117204e423984cb0cc904961d98b28809301243428124830f0ec430741618e62177c0f8840108c9057623986d48093002c1d08f590342012439883a102ba2c3c5988aed08e60ec40e68401080a058458a415d8b861cc41d082ff076605740c38c7a82bb170c39883b303961cc41d08b6508e607343bb840102c22dda024c73102ba2c3c5988b1700922bb20aec5c30e620bfc1d981371172059442e81ad02ba2ec465d820b023a3c541b3817304f2093c60f415d85fe170c39883b3117221742398f05039a1ddc5c38401190a09741b389e5039205720d6cb6518c2082c08e81b106ce05cc13c824f17b106860058f590b762c8411a8b9482c3177c0f840498a3217941d88f1e803b13bc204400b80221db42f083a5009233e4024801100160e841c881611eba1bdc67a8b29174e1cd400e86c30cc905861c88049002227cc1bd8ba680931db42f083a5009204963988cdd166a34242e1839103962ed2033c62d0dca0a9415683a70dfd0126398801100160e840248f5900ce2cc45908aed0c5a170c1d8812b027617b43458a7880cf3d742cb8f590e621d342f083a107660bfc03385c3025a04dc45c812b112e059442e813b024a058410582b706ce0f5c04581ad02e606dc14d85e3014633fc60f833102623d843318564814711b417f83b30e6204dc0b282b7011606c4095813b08661a4c20086ed014505863988bb1094e1b9410386c3151219dc5d6412596ee122464f4067972a32342e5823480931cc400583a10092170c1c8806713622bb41d8881d1eaa09241748b1480cf0e442f0800b0092170c39883a1076622e440e885d1eaa1c040b98249024a0a6c236806713f2072c4e040678b86019c2bf846f022e180c275840109661df41cd41258ee62dda024c73107422c844f681c900920dec5ca40498766046c64685cb025a04dc40f81650249002e0248173074200440058b29196a33341d9811d0b86055c09a87351eb22e9a005c1a11eb21cc402481730eda17841d283a106160ecc15d8cdd00160582185cb1716422bb42e1869b02390aee7ac83b30576172c2e184bd191a3364105825d056a18b4200872b0dce079215dc3b30e620e8445c885d05762e5408e8b8685771cc411a811d039632ea11ac731039633620d0c0490e6205cc3b685e1074a0e8411a839109420ec40d085c30e2906861d088b910ba0d9c0b082ff0342057612283bd06f605744e64235962e2c844d885790b8604742f281c9086d06860e489ed023a2792092c2ff07ba08d4092416199ba047465f41258d9a06c2024c04900223d643b685e1074a0e845d38cf91652333439a82ff0b860d9c60b815d077a0aec12240498e621c047ac876d0bc20e941d081a1076204941de815d017e0124395827902c2082c18585cb0b86323415ac5a10179058639883a115f22c5c59085190e92170c2ae862d166104963b685e1074a1cdc39083310e9e05741d482330a560f0c13c810504ba049418c8361035a06a42008161011609dc15a872d86f229e2390c3b107420d9c3988c0518462be42e182ff041604ac122801b03860adc04581aa83430e843078bb515da12f417f812d103e06b40d4808b03860acc0d083dc894327045c3857909411c561bd89ec89431cc4325860f138212f425047018bc216fa1d2c6b507491bfe31681ea8df702b41b0442d8df20f1215ac3b7041610b415a86f982ca2202159c3b305651bde2e585c319111bd62e585c316d11bb627584b48dcf061420146df82ae0c3a36cc417088d1b3e4da83711679033e067855489f313e40f446cd840200e2330c473080a155c330885302e605043c883a88d4f101435346cb8e92227a364c731039514ae3b682eb075200a429546a584fa0022295c02d0a5607ea34ac731094d159e20285570c8a064a271c5670ad2138c2fb430f8eca0c3a33dc373128d0e560b9839488df1ccc33d4235877a09e430a41c1846a070200ec2ff076611ba008c01d0eae0e44008401d803a19fc66f467b8afe1a52051c2ff0dce225c1d9812c803b007433f8cee803b0074051867f0cf61e2a00ec5c30742007433f8011166e329419583b30e6622e442e86c902e61a92362c2ff08dd1a9611980388c07183c16645ad90ba06e2250c1c9092d0136076804d0359126e1b38c04879b0ea41e680be88631b0c67340fd86f22b1a008c0fd00222e520dac43109e9004600e80fd0936) (ReplayFast.packedGroup 6 0x82c00585db0b1a044c6ec81a50465028e59b8ca503a204a428a80a2838b072c5d941298d66002c5c98cdb06ce300c3aa850105fe2e4c105800b0b1a07140458128838b2e4c00585db0eda08d40e781c4846b0a1431385f10efa1dec0908f3683a32cdc00585010a8e1cc400585db0766337c2e28515061e11540ab840100c608cc0b9829b08da12cc25a877d034a19ca0e4c48d00150496378892e822f045c0e481248377337c3308c7e824b151c6528309024a06dc2a38c7f0cc20b6c5974125864209d208bc125022d04e62d688b8822f045c6854129878a1be415b411780161db459b8cc1194a144c05187890d6a15345db820b0142002c3c486b50eda153404e85070bb6045c0d286230c4e17ec26f845d0965028635a85071e6e028426f81e2822f2edc652800b046637642d289ff022e35aa051cb370766151c398800b0bb6343417f8cdf0b8a0c3c0968157103e07940b981bb014608041058063176d049609281290272171464f41398b8a002c2ed876d074a328c58a82ff02721b0c33a8c9a82731e1c2ed85a30dae0fa40e885fb01a2139c18c8ee68253002c2ed876d074a336466e8b2105fe1e1c2ed85a30dae0fa40e885fb01a2139c18c8ee70d8619d46694125824a04a40058c9f046a0e9a094c00b024a04e409482358e9e14543c385db0a021b5c1f485e3079a17ec0b981a509be06e425a835310c104a600581250272145439b852b0f0e176c28086d707d217ec0d284df046a04a209cc76d0016176c1d28ca30ece10443a58b150272326a208c00b0e6e176c29581730ece1cc458a8c85061e14640ab81bb01460804105806316ed0fa63c385a309150e9e1b6800a87371e1c2d38f56824b002c092874f06db1e1c2474125824a0c4c0348b8e824b18b41d0873107360ec4092881c86130c242e285c718b50c2664585d118d10bf67d283d685b7327463c83b30279072600585db0eda0724351427599561a9c63440958a0202520f2c0bf04ea06a20dbc5150a32320a09cc6c300cd008628484fb01a500462ef80bc801704e40058021002221c40a8c37d174d04e60088021001604061b98c1680170084005801119f5008609c80210662002c07f802106620cac0058139020105262e28bf8827305241be81490272002c2488020829304e4010832b00160fa45d7413982720084198832b057504e609c81491eba0084198800b0bd6008409c81491eba0cc4195800b0c990526005814900420cc4286800b02920ec409c85df0c5a1d9401083310e561cc4105850b103a170c184414980420cc4195800b02a22e4a085c7650b8e0bf2010c10b00160084677410b86fa042a08fc4110119042e0108069174100861d38020819f146408f80ce80430b6c034836d0aee160c2be810b00422ec2085cae315c23d744d640218c5a0b6c1b685830ade109c2e1876700d21cc40db85df00423d742908091061e0ecc12484010292055c40e810b1365008631685770b861d9c39880210a66196436c8401061e20745ad814902ae042e0c2810b03c90db61b681b71eba0b6c03481f486db109c03481b70b861cc45c3818706d9109e1cd83a786fa0b6a1cdc06917290b6e09c82db1eba002c034838f8c6e2eda19cc5eb0c990b6e005833900d22edc2e1876702720b6c0b9800b176e0ec42e187670e6222e442e811d19810e36200809885b70ec42ef873107522cdc13c813702ca0b6c2fc41518b8604e40058731175e2bac5a68b8507660c3c2f2851902a23c7c28f8b630db226fa19cc00b19bd0c861d98b1e8567084c10e802e855b21742008006836f04e4397800b07420634156857d00d2061c16b812d117222ac42e84f505760c2c28a837d059a19845768bad08022d943a985e1000e2ed415981b6800f1ad428180070966178c23681e686170df45ca42bb86fa186a159c3bd0bdd0ab6386837310e22faa09cc011001633ec005813919dd08365db8367184904e60058b37001604e468541eb8eaa3d8209cc00b0272172c1c8873103962eda09cc00b194903761b9837d1689024e1d986550c5a1cc445c813903d61334096889705fe0ab415984650dd2083406e8093080a417c27942ad885a06c2154c4ab173d06de39887670b960ecc096881f05fe06dc1ee425d86fa109a0dbc5e10b961cc41d9813502ae04b444b81c3036e3c2211ac401096906de0d4860702e606da033c73100ce04b445c84a7112e04e437282a30dfd019e033889710f222241e282a90dfd082634786fe839b0df457041618eb23c5c1e2415d8b0215cc4ef409d8d6a027208dc387138501261058048819f033c0dc400b80160044671811b001633aa08dc11b04ba07340058011041205742dd816082bb082439880f502ba2c2c2d8846482bb1cc4104876501ea04ac09d8c93046a05740e58b5e846b2e243798c62823709740e6800b023603d41958731046a0ab20aec76502b9097612e81cd0016082415d8ae716320c2c5888f5d06f626ba185c62d0eca1cc42e2812b027617b43458a7485d31cc42e281ca857709742f081cd00163d7c10482a505761a5212ec1cd001608d4592876d0bc20e946768cc902360cac2f0806304020a9439887650256006c45c885d0656028c0d882790752199c649423587662c920f8c3010b660f120e6c00b1eb208240e681f106621d943988cc91962))))) (q (q (q (ReplayFast.packedGroup 6 0xccc09c402180be03340104139866a00ba09bc37d0d5104a611d8063065a00ba090c98b130217944bb409381260df431c41178bbe0d1a089c72b06b904161c780bf86fa07d2056c41d0eb102861bd8a88813b0b6c28b82468137145c1c289a68127195c5db40678bc20a22020c369151100f60ed81a6804301741e48238803f007c1fe8252803f0df431a4007800e15bc00585db01420cc433882d100421e2435a8507013a189c30e8713034206941d482eb020a0a4c00f82d906c10086003856f00160e9c00380a1007a1d540338021008221c408b40418ade002c1cc8b2e80430284033802110e21aaa010c0070ade0284033803d0eaa002c01083991a0d008600580070ade02841d0803d0eaa019c0f1830901260cc433887310bb61db417f809b13322ebc66b820b0b8a04ac00d81b1056e09e40458041077a0f0c12281c30041026e0b2800681271d54003856f00160e6464e4067814200f400380ad00ce024c438800b0ade16043aa83310eda1cc42ed818713622c840e785c50a0206ec14284650efa1dec090409390e20732033c56f0eaa0e8419887310016176c3b680bf0b0221c4033850107660df44de8b91039e026a033c37d0ade1cc42fe8195059a073c5ca85010a2a1714142830f00ce024c2f181570d26079a05fc8710e1902b6050803d000e002c0568b370eaa044a056c0ad000e02840f1803d0eaa15bc19887310016044c35981290b8a07141d087310b8a04dc0bb87550662002c2ed876d05fe14042f783bd07ba070c04dc285013608d2056c007014200f43aa856f00160e64652403d8142078c01e80bf05ad00f600380a103c600f405681cd0ae60df457140ad8e1a15cc05685c50d922e1a056c57306fa2de201ec007014200f459b856f06a900f60508007017e15bc005850103c61acc2a387310bb6337c65285c5026a04dc0ab8177007a073c14285e305d204e201ec5c5036e1acc2b7800b0bb6074417f803d03f206a201ec33105a2070c1ee80ad077a00f20fcc395050902fe003856f06aa028204dc09b0bc617c409c8173017d078e198806883a332844fd8575197904862f88401024212ca050c0070ade002c2ed80a10f121ad4283809d0c4e187438b83cd034a068625c81e309023cea050c007014206841c8800b0ade176c0fc81e483430e4405080070ca6002c0d081cf0bb6140414385e30c3e0744174c173035107463b28731030e04e418541a183420742166c58113da0ba44e041d183a2270c1b389b483a30ddc5f541b986e627320d0c7570b0216ba050c391041a001c2b7800b014205942ed871d0179059600581138ade0e62050c0a10722044c589873102c9044e00587870bb60db436b871f0bc60f340b98b1515da1d943988b210a2a171434d81b88143001c2b783c1001612341c88731022602840b2c30900161e1c2ed836d0dae1c7c2f183cd02e60e845d88313027314542e281388143044c00587870bb614041b683e90dae1c7c0e785e3079a05cc0d285fb01a2137c1e584b50082100413c82cd076e082c2198877110221740b282b105fe06840e880a0859b1cc41668b948227044c00587870bb614041b683e90dae1c7c0e783cd034a17ec06884df079612d4020840104f21b3c1058433110205940d88ca2817f02fc17583a507510c8618e8168859b171428a86df03710a7e14f8614802f02dc2b44007800e0df400b41f99eba073c0b5831d0351001e16680170722001c5d8800b0bb618b41a28099080213dc36e41e58eae0e1c2d7410b84f207e200bc0070016176c16680170e5602f200bc007001611e4003873b001607943c4809d059a0e443988339039e0c843598bb70b6e005c0b9810a8643002c16681e5000e1e24190433980161e242ed86210c4e13fc2fd42f185e22eda010c021046907961a98d0b000e0ce419883cf06a6151c1c886b3059a1cc400585db176e0bc404c8401086604ec0c2812b03ca171c586840318f90f3e00382cd0783002c1d3c5db079d0e9600f84068673001c1c882cd06a60e947ae8338874b002c2ed83a503520c740b58338874b002c0e7833886ab002c3c388be86a7002c0038787059a0c861e085b686130ec4300410b9a1614441bd89eb0216275201ec03d00810b6e28b89be859b001c2cc800a83f311b40fc42ad818a0f2a00bc00b0bb60bac00b80ec8537073c31342758e3e3d5a0f2c321163e100c66d41d18a2a144c6544007800e0794195833103a2194a119c5c50ba22f3a0e8c23303ca0cc4195800700160df4576837d03a2171412e41d18eca0742119c00703ca0cac198861e83cb0e84003806900161c340f2837d15d907961be81d10b8a2e520e8c3b3058a0e1c1c2874113822a245c385910397073c1aa411786fa2ba2051c37317d5001e00380a3022d07262028c7e83771634245411786620cac10641138e322dc2051c00b0e3e0db2003c117000e07240518113165e335c28a854706120b6a089c117000e07240dd80a3822e072465240a18b8a06e2003c1170392151c398800b0bb632940508b2f19ae0ecc2e28515025a22e4166881f10ba10042c68501014608cc0f28063000e1622051c5150b8a176c0b981b90536178c2368285034a12d2050cca50146002c35a8789013a1db42a680a102261acc2a385db0a2a171439888b9055a0b32089cb1f1726) (ReplayFast.packedGroup 6 0xe9e1be83a689cf1da462a44df847a09da26ec6b10c7a0a3c07b44958296050c72d41559d2a055473043bf877e29120f4c49503d101260248a89040e3eb226acb870ae62dda268c4d109aa272c2b989c489ab15d42c08bf489a3270c5ed857b17d11336652857f19dd132e54a8a9d0afa2a3a14dc7810efa0a6a263c59f046d1316147863d03fd130e2b7816a89831d9c3b48b5288cb1cc423244bd89de1ba21e4c595026205aa0b7c13102dd0a9e1e482a6888b1114471444988920b9206bc211043600ba019c0d7006512ee1c389b4877f0efc51e44b78b9628920e2c1c7038912d61be869e894b1a0c00f43a7870e26f2003c641000d0d6e2cc83a68677167c252411f8bba047a172c58b05c903c626a80f0854b161c1ad419f8ece1832084c3b3033d012619d8048802b005408442a385460a9204ac5d90129075638e81d488cf119c230853c865b1734202857d065912ae2e586b708d90d5e2ef859f06ad0be617c86c70dc90f0e2e683c289530bdc27586e8886f18ac21b86450df9129e16287590e1213da252c41f012d12862cd8010877317441dc42f38e660bca08ac1150609125e2028513022a1312248c65106ce0df4610420d85760832247cd051a1a1b0c685448b990a16044f24489817601bc17686da86bf177404842ef852a07fa0fbc35f06c20bbc0fb427584ea018a16ec6ad05b91206296889e886f15c421b432987660eac509406b80d6130c194425780a6095c1678f9e88ff2074384819085cf0b9c11180a88253088c09442a985fe0bec56b41298f0204a429f40ff81fe0aa223ec0bb058e138429b4477877e3c1c3d383dc88df00b406d80d505da163a236c57d0589115627786e2808f011c0b642f38ba60454179444d8abe11342c08583190111362af8caf0abe15fc641415d82ba27bc4ed857113c50576226815d13b111362be864888971c74395835e887f18ac37184c1032101662908058825310542148128846f105c11b40a98d7602a221bc513080a17440d944338d620a4405d42218442018a1a9c3530ba6173c648443189b21a64648442d8b0a1b6c27080ba884f12a421f41f783ee039216ec631015103a607c826280d7038c035400f81d20b7412b800e872b0e541bd838716c505be2ca816e882331241df8c1a880f305c1df8c4286c704e41b144038bc212ca1cac9d506fa26ca086c3b5072900ee086803a87fb2fac1df8c2e87f730c41df8bf684ab154412a855287d30df449543e786fa247a1d7c37d12410eb61d6891d075e24321f0c37d121900762e6801c879f0df449443cd86fa23aa1e5c0c103b10f0e2778612877b1ae41de43c18106021c22543bd8bba108c15543b78ece1da44ad43ad875a0edc487409b8eae026a0f3c47309f2079a1d4c083010e1df416343a58b8e25fa1d0c4771d310e667438eb503363a72127c087010a093a1cac5cf0d2d0e3e46d8371129d0dae06580c90112021c23f436984320192175c5dd0846153c17543558a6a134a1a9ca550b96297a03dd07100f508165418b97040e2b9a0e9c1d31646081456043478f2620721a2cfa503210ce61be892282430bdc09042838e760a0a123c3af048d0cb61cb834286130cb403140598bba108c048405580a6015402c8e6283571e040d542e58a421d54098856881d71d042f28f4c808b011407541138e3a044a007c4d1001d08de2ee809883bf13440ef83e1046d082e4c68913041624ca0fdc1fb01b50a4e172826284c316642db425582a6070c2a88558847313741fa800883bb0dcc1be8b3a838b173c24b41258e621144382870303e50486316813b02820c240c740f1894a03c2020c04106f20dbc5a740cd810e020c16088e6818713241f381dc80b70ce402d83450186048412a40c3925e030c1b5894c8187033402f805d0a9208e202dc8dd068a016c02f805d024a0a4c198836080b716a4130805d00b605b406188dd0af20712061c05d00b605b406188d8868b0ce44cf874f126e0d9c4a8433986fa24da19bc5cd0c0904760bd811c866b177c23e432781c6184a189c05f00ba0c3e394871b06c109861308987061e09844c388710cf50c3e1be8926824f049c035426184c21a2c47c43098dfe080413c82c285a71ac41694261870a0de41b78987124e09844a34067814a019a15ac5df056905e61d8817885d71ae419342e98e9e0e6a16dc4b70f0212d211bc65b046e14e216cc73102590b5e398844c85a3171c40e42cd865e01a215bc59b0b6d0ac61d982ff07b90abe03b81310b2a05b2155c083011212ea153c1310ec21cac1b142a591b60dec49942a3870e0df446940eb81d602aa149c0210c4903fe07f852885131d542b44111866e0442143c5df0be504462ef8f0b022200ba142c52707fd027619881ea813702741be809a844b08940d042538d422d8a123c281056109161d58adc846b1da43b28c4e83f31d9c3b48c3c83eb1054291808c83c7078c64885cd18b5078e2e585d118dd07462e58ab0839b073476d8e8f05563b220e6c1cd05460abc74641cd9d160a9c76241c58ac205540a18e6483770fec08141b7811a069e395806882ef05dc59b41a598aa0efc612418b870a0e1c4d54163870a0dcc54f4111822e062c08881a902c616fa0d0c16500d1065654f83bf155106360c682a482ef342c1408c5482cb0cb4197802e8273)) (q (ReplayFast.packedGroup 6 0x67a123c577054a1d5c34184f8844f0dcc07c801b03ca0c843b282c5070a0bd42c58359082a10a4032806902ca087c47640458eae007c022866f092214cc2b041e580360dcc07c8357028b08ec05485ec80370dcc00d813d89ae089a084c13d0589006e0f2872f0eca0dcc00d8247103a22b4084814507270dcc3ab8081026619e427a8c12828b07941b9801b048e0d7a084c72f0eca0dcc0f2801b048e04d40a287571eb60c141af8a3b180e2f4c5798bc1021205ec5fd435f8d2a0cb61008064860b0da4032832d0101091e1238f5b0519091e1da8a39146628ec15c8a34803707941b987650e5e0c14095801b070a01a40328391063e080434a8bc1152e0da457981bd07a6091a182c37303ca0eac12e82ad86d20e141c8856884bb002c2a8413382662f820f2c2ad0eca0dcc39781e50bda04d40ab80f90eae0df407f81dd01ba1194200859f04ba11cc7828359167d07960f282ad8eae03fc0ee80dd057216f20f2c75703ca007a094c3bd02510a7e26380f884af22ac456887904ad083e289820e82d31004182404b8b1614841af40458cfa007a01cc591039e176c14b81a9008a05a47c88039009602ac06282ad053d0c863ab84a485d70eac28141af8eae03fc2be85bc80c3175c2cd8287039e06bc0d48061008a0c82130ca1d0b8e288a111c57b16ce15dc5b54217844612fc2a28063081e10840b24215847211aa094c42305d6047c10b855a815304a425f822301520e4c0fa842902c901862268261042a0182182c201058d03e61b983871399016e02d80f9060908961898287082a0892163c2c700b517b61da83b1143117ae1d583b315f514ce361845485cf1c7c00b843902c901762998a3300ba28da146c3b5075628c211dc3b507662842110c4af051a14ea054c23b05ce02a43948220848b09140bc44fb8b3613f215cc57d057103ae2bb80ea89571cbc27d411f8a46047a107c5cb041d11fe2be84aa88fb11f407b42578e6211fa029c0531f3d049e029812681c3038412b446d8b9611b223bc3ab08ed079e2e381e68213173c0844129897e04a2173c4bf05cd0896112806482170c1408580668bc717245ae45bf87660eac57e4011834e004206fc30500b60c1c06f43198182032418c45b18b6216de2e985c5146d16c65ee85c914690dd651d85c917f50ace159806482930dd42e5814887770b143838743139a2fac1dd8a3c8b5f16bc162456586e615922aec2870ab9098620f84af04c116be3a08743070e2712122c00b048916b61d88b828b4f0ec45a241cb8b4a072a2c1cb990b962dba205c40b0aa515962b2857d0b06270a2c9cbe30ae62fc22c4cb430afa2cf22c0c5810b96174c52e4581991e173c529457f8afe287c2e88a1c8aff174c2ea8b588af715f42b98b7a8af32f842b98bee8aeb0ec42c9456986e62a2a28ac51517c104f638387430e7e10645ea813d182515964e3858117bd15861b9837d168d157e1b98c088abb0c4c0348559883e10340b241e583ca01dc7ae859f066a1494077455380ca08740d040178e560cbc00b455187660eac577424587620ecc122454f8a9e295c2e88a4e8a9f174c2ea8c5c8a930e1c1b989c30ba6269229cc37317a914de1b98a98842f149410b4535843e0192299c5d50b922f3a295c3ab07662c1a294cbdd0b8e2f2a293c70b0365147e1be8b3e8a2f0eac1d98b028a2b17145fd44a386fa128a286c045035d039622180e4896f12dc50f85cf16d50b8e25782b685871d9456a40e581ca0b8c16140d1818a034428744bb86fa12ea02cc58b00b1142e06381d88a130df45bf4381975a0e044fb4507835a2a02281c3b3160110962ee80bd0bba12bc212809886530ed419444ff89fe26d42bd8b6689ff15cc2c089b68917122c2b9857b13b907161da81c4896f174c25b44fd839e05c2046c5df0e5604e420f808c85e7144c17941158b0204520b5c5db039e06a47c8816a81a71b4436980d283bf3bec7758ed31d9a077c77744f7818a0762254c5df017a14941bf42c186360b02163c4a90a7903ae2e180ea81df02cc0b640d785860b1c077831a8043008406b4129804204a2173c02105cd0d8e0108362834300840d0411180420442112c0210449045e010811682cb00840b24139804204e2159c02105650a660108298842f008410b40d38042034a017c021005d12be0108f0a865b080434a42fd8c561d1417e42b98ba2101419687050e0e0ae40c8434387720d0a1ddc58105e506c600d813b0362063c13c862901ed0c1635e80a5058d04863d281210dc90b861d5839885a318ac1a242898e1213dc27a4031804200c207cc0f905c20c6a0eac7030e160c12030c06300bf1cac2db405d8ece0b4202dc0a50d7a0b22010c02106e625441dd805f00ba075403082890b4a21c402d42898d220eea030c06100ba165414440218042267a1ddc02111ba0e1c4cf4313834e09fa010c05f00ba0084345895106de2422010c1d506260eec01043a18d861b8a1ccc731073d07ee03780bb05da07ea102c74f095d07a62ef809883a71b0c0f486e2833b074c102419787420e640ce81971d0513ee398873319290bd63a082f4889b16642eb809882bb11340ae44f989f20dcc1b78ab289f32a441c28bf48103020460a8385152d02061b9836f159101fe03f80811dc113ce3b385c7073d13a621984e105a5) (q (ReplayFast.packedGroup 6 0x1d1c5eb40a98e6220740c281a508220ff420e862b0152152a01dc68b0075017e10e8064807700ec19480650402087c25581290036151c1a981a500be20740c283c51a1504a60948065043a084c0a0811f0e5201a202fcc41182a33cc192805e8253019401d821f040204a4194867909ce12ac67d86e1103a061479e83d70b6904a601d8065043e0f1c3888129011e0ca40a2867902920dcc09941498dc204220a2c03b00ca087c1e387110252023c37082010652051433c84ab103a06141eb855f0afa326a0a2c6e1024904a601d86e100ca087c1008329080e04a43b483fd18560ae461f4129880e12ac40e81850cf20f5c208408f8ed235545228c2b011e2c2208fc6af04ca04a4037411582ee3b7a02fcc41037a2c9a01dc3c700ba0194034872b0e3e0cbc02f80bd034a0454159811f0e2200ec0a4858b081a05120a4c1a90bea3afc7508e91033629c205ec5a1017a1dfc7ab41158796111202fc05d0036167c03487290e3e1c94395873d017a05143c0814903f501761c8868b06d21a240dc805d00be0dc42d8405d80be017419481150036056c2a3814e82b70dc4268414f998232941798a70822b017c0db83c700ca0174100821f043a0454255832904e6056c0e1817b087a052c2b7845d044e053c2738b3703ca04b440f82b0829f0bd422881aa822b0ca41df8407034a122c09285c90ba6323202ec05f00ca087c10e8201078e06dc2c6822500ba0454139814a8237006c2c2848f1df6053c757411589560ca41df8407034a104439f83d702760ddc2a4812b02361c2c08a42278a021abc79741b78d1606da0adc15f02b508960348243002a0b9c05841b780ca09cc1c88069065e02dc0db41d7880a13bc77441b783ae06dc0dcc1b913fd06de1e3815b070e069202fc1b70b32017a10bc62b03e506de0328273036e01a419582170ab205120dbc069065606dc2ac845f042d06de03282190656161c19780b10b3a075c0db85c103f20ca42b7846904aa089210bc3c7042d057e00a80b680bf017c034414b82be3ab40a58e7282bf053c0af8e60844b16bc4ff42178486075c46f845702b7085c0ad81471cc1085e752814b1cd50596195816508de085a0f9c73103e5079659981e513f5085e39481b502c907d606d813c83cb31f46508a6d19ee125c65e41dd99be31fc67d85671949074e139846a836b121413240798c7601e20d7c4cd13fd06ae1dd8769188506a66778cdf0bca33020cfc71f0e5617dc2b6417b859a02da0b0cf750355052607c808907de06820a2c1a7012d05060448485034104f621680f682530bb406d407d81ee01f404480308217042c1a7834b1d59042e1a68ed281ff1ae4209853e81f3013c03240618ba6171452c405d88821d4400b8068803f01dc280801e80b309842ea85e2809728bc2e98b768073281c2e48ab68037006c1b98c1e8037006c34181628037006c1b980f900960aec02e851500360aec02580f900c20dcc02e85b10b22016401c800702d5016615f805880c30dcc02580610b6e0aec07c83730036012c02e8bea80c30dcc60b82bb003603e417a80fe80bb17043b8872f0b360264200806106ea134c0c284c700b9018623c835b00c10166119852880970dcc60b82bb00961d941b9862d00b2119434a820117d6018c18f80a9083a19e40b140a98e5e12041624059803603e408582bb06e602a400d837301f2016401c823a82170aec025876506e61d5c39782f502162fbc0408be10af2144c33c8759182622ac31788a1063e01a2085c12905760d7c00d837301f202a6054810a82530aec17a804b0eca0dcc0948579058a0ecc02c8af282530dcc15d82f50096006c3b280f90e5e18b409482c5025a04ac232889702820e1409e8bcb151e19e42c981d30d122f9a09ec573080a2f32094c0ff0217016411d40ff839e176c03281a904020c74261816081530afc00385508097006c07c82bb008b069c15b401f88d61af433c82390965006e00f801b06e603e42638148803f0dcc022804b003e15f434183851529007e025801b003e01141b9817b0eca0e1416280a90e7e2a5433c8c0881530e1435c876508fe0b14200873f015219b454c40a9843e0e741c4404b8036007c022837302f604a43b281dd070a079416240458eca007c02580a906e60114397812d11560d7c1c940a9803e01643ab830480b30eac156404b853e006a022c25d0475007e190804b0eca1d5c07f801f0b7a06d43ab804b035e007c00d8373008a22ac27a819e8097006c1b9876501f21d5c0258059015203fc28f80dd8e8215dc16240a9884617740a2824500ce14f40fa83ea8097006c1b9875701fe012c2bb80a88097037400d83730eca03e40858465058a10043a0804b0a3d042e00d8373008a22ac3ac87410153092428f4045911221e42d382450c5a134c1e284010402042c2f6401b86e604f400d8373015201140eec757070a1a0c2654045803602a402281dd0eca0b141c2873f042d07961b981e4842f14d4336853683cb2a3c33c841883bb1d943ab80ff003e16f40dac46d0e7e067e33c8560808b006c1b9804502f705ec11d8317051905ee10b825c808b02a400d83730eae05ec0cf801f03ba19bc02281b50ac1067e1d8858882f70ec45a140a980360dcc0f28321015208947ad8227048e28e45e88af117f22efc239817b0502) (ReplayFast.packedGroup 6 0x19c13780a880cf0df403340f596ee135407a4067800219e43978b77172a019c5d640ff82c61d5c000820c81f318ac0c281890cba0f5a00ec72f003a0f0c38187a281eb101403f40f197422ddc15c8b6481df095c5bb840516c903b631e82ee81cf1dbc0ea40e58e6213ca071c7310689037e39882fc81b71da417040d7896a094a045c76b0d620a0c1d484bd0b9a115427782f70d820b2426e808b013e127c257840104fd035621984e90205034e358829105a6034c09e40d18e7614843aa813105ca0cec0fb84390271031e1be850480fb01f407240b18c7e02c2062c385079901661be8058818714842c5809680ff1cbc03f88ab0eb21c0c35b407f900e01fa05cc37d09fd02de03780be81630b143b286aa815f1d0439f8508815b0df42bf40ab8d0601bc054c7570125028e290858b0eaa04c4271408f852a044203dc769155100ce03d803280ff149c096407d888608fc06b406f84de01ba03cc001031501be0008162807b020c060803c80db0a3c23e406b810e020c06080c9058101a6090812a80cf1d9c02b406380c629642e38a4c80c717542e48c6880c3000407381ed0611017628e878c80af10141cf40558a32126201dc01904d100de2e18a04805718ac013c18f027622c40138758800321c400040278e7e1d041c389e080470854259401b8ece337a00bc2c70802152a008c01102a6051c74a40119d3e050c752400584fa3cfc35240018d120e44000803b000a006c008855308e21a2c1c74011800200ec0e5800500361a2c0d283c70cf216142478ea3005600444ff80b102863aba008c0050036000434581a5078e19e42c689ff02f6046a007c49502a90016034803b0cf21ca41b58553003200042ed806504320cbc0b28f7501d9000e66f85c5194900061c8803b0002000c2a980870026008c2f98781078201f400d8087078e1a2433c868b091e069408a40038d12003c001803b005a00042c7800508de19e400d83c70d16123c08a400f8002000c2c7801b0d160692002c21901bd000e01d800507da0c4c1fc800300020f1c21d868b08a6113c007801b034a123c7768ef91df601742978ea2801f0064015802d001d00163458001000a00b433c83690036069424783c701aa0452002c019005600b4000803b0c760014007c06f00f21e0435880db018a0042002c68b06d200ec1f78055000219e418980f503f20f1c00b800500d2019403b831f04e2099c0e9856f0b2a028c2fa802703523bc476a8ee51dfa39d40078ef6804f107405682c51156145c2df83b90bd5001601d80010cf2005c1f78055062603d40fc8019004e0f1c126800503a611ac031826d063e0b9c0ae80a303bd005e243863b005600b407880d10a1e07d407d8160800b01a401d83ef062616ac243802b016e067a000c3c7007600040018005006e17842f9855307da005c02b86b50a9a1bbc25940378076000400184e5006e154c04380c90be61e04344824a806f1a24000803700af10ec2c24055843e0b7201bc00107f20064015803b0006139432f800d09121e04358801181560dfa001c08907ea154a000c3c70076000c2f08001000a004435a854d0dde12e42018083081500463458010802f1abc2f082ab00ce154c31d846f036900461e38001000a00ec00185e10f16153400884b100d20cbc1bf4011807601a439587290be60ffc2a9400180061a2401d80890aa6121400d802b0b0a004433b83c7034a1e2c000854c80231784256837e80031c94000827300c5000e3458002801b031406386da80071a24001800d00d21cac38f8065065e09cc077902b0ac5003603487290e56023c33c845d0b0a0ffc1b5855280070da4344808f0cf21614001807108c209cc031872b0e520ffc1b581a080071a0c01d80a9002219e4047824d00c2100400680f908560fc41f9845907be005c1388267000615940d7400384020f1c01b8eef1de63bd47398ee31da60b3c0018541016a042c0a589cc8007030c035883500063e6c0af810b00ad00de20381a503263c5c05640178b0a00ec00883c7000a1cf41268063063e1c7c00b80b703f6057402a80b900fe02bc7778ead1de63b7477a8ecd1ce6052c26481e1006e01b407189b113a201ac09387a904f6048c0be40af8956101c0d283fd07f6104414482f50a260b42030c46b09b60182054c03b08b6154c344808f007619e42c2863b0aba16ac22e8284811f1a2c03280890aa60fbc27080a9011e074a054c03b00ca0804034831f06d214d4044855307de0c4c2b786790d120fbc27083c70db603440fc80f5014602a429585170b7e0bac0eb85ea815304240ee40a3880e06941fe80a9083a0d0c2f5408f8dd6018606886790db5017e3b38c0480770e4401d405d992232842778c5a80770da4344805d007601141e3805f011e028c00d80af0d02087c33780ff091e069403080630b0a0684710831f133625940de8912815f017401d808f0146011433c868b046a006c19484ab091e018459b86c51a19028e02f814108f601940d082130c76047a030c0611916172452a408f8d061a2c047810119f5023e02e803b008a153c33c805d00be02bc01d804506520f1c3458065040204cc0478731103a061479e81f307ae1c1438785b5058a04a40514133834a104431581f30ed20dcc5e441298a5a101409484990a7216d2094c5310b6a)))) (q (q (ReplayFast.packedGroup 6 0x9bc062401d8c8200140048013004a0004117802700520ebc00e8573055e0ce200ec3e10c82004c012822f0106021c238801d08ea0c642d281cc805311c400e824908e2007403b8679082e002a013c00100120f3c01383af0afa00240008027000a00a40bc82af079e0ebc15c83e70112020c2e5807f08020b6c27583390e8203ac03389248053002400083cf004e0ebc15c802907cd00b6098875501960324043808504b617dc2258302805317842f9402780120f3c3208005002600941178287003a009c455802d0aee00a2016c7590e8200a61248338804f00140bc8731008d008e1c6828a803307445634009801201e405f800990e202a41578008802b1b040d8400990e20024054400b8a0216942ec802308d61df414d8239012a187416d803b087900261be867900ee002c004801509aa14042d285d906fa02bc01388ab10f2201c38680191762134c20080230536012c05840198a0216942ec86af004610042a585571719005600580050e6200a401388ab01ca061c0c6812c8017131c00440078b36073c25084fb084a07a4393807302d60a5c2138007052a0992004c871001200140058071004e22ac1be8b7701de0ee4334400b812200260048045001200140068179001500362eb81cf0a1a13ea005c01d0402113402c80f6801321c400286410012182c0028757003a002c2238365026e035c20087410aee17340c384a6801300243ab80050c82003400e8679088e0cd41b281370802107c335872b0a4a12bc3a0857706aa3dd412080ed0345003633c8228801300143ab86410d1a002c1008008801700742ef8447066a0134206841f0e4e1cac29284af1eea08f40ff808f0015002632087570d1a01dc2cf800502da05c400a8009088e100407281870b763cf2004c00502f2142c0ec808b01f6003400c804f0012074a006c641045e00c401681ef001a10ba019c02b0065022e25186950d5502062ca83c9006613dc285823105320b22036c6b10bbe111c19a841f081a1c9c29284af015601b2028c6d90119011e072812d06fa1862002c871000900ce0988081008e0d8c09c8f7b03d5001600280a880570094009822c804f0df436e401792462384494891d023a2492002c0510056001433c8689000200cc3ab80af09760e9c1c080b906861d643158027072a22ac458820110f21e9400b403380ee00ac00286790d120004019809f017613f405780290eb222ac45888790f4a0df42c1808b07ae152c2e5820108020b1c5ce409f80660004002809186fa0a745bb403380ee00ac01985a509f900ce000868906fa19e40578077027e00ac002824d05421cc40148759115622c445688790f4a03c424986bd014a02ec0458397080200cc40e80910b5a083c5ce40918a7a13ac1ec86e88067357c0198d3c81172dcc5b783d702d2152a033c2c5024a0cfc073402b80560146000875700a100ae0008757020a000433c80050056019c2ec80af0b4a007c20080710eb222ac43c854b0aea129c1be804a80e30df426a406780021d5c08280010cf200143448029015e1d64455887900ce08040458077016201c4135856b012101c61008001011609dc183830d00e2093c198831101a6041c187409180e2022e1be84b680e305d401482c506fa1302033c3d70aea1604092402b800a00043ab802b00a30abc082402b800202b431f80b706fa03d2014c37d044500160158005017608da002c02b000a19e4344808d00021d5c14383a707020e54315873f018e13bc014856f0b0e1d6401388ab116208040c187a501160e84355402980a2177c0008117066608f410884c50d561b0c038843f00ce00a2038c71d0e3602440ff840104f20822028c09f043601c420f8050805300a4199823d0df502362ef8077088e167c19a841f081a1c9c39585250be6045c010823d03fe09dc110843501a900ae000802b0eae131c082402b80020074133821b000a1d5c015810505ca05bc0f58439079604e2015c001003a080433c808d01b215bc015838081b3167c046c0050002023431f80e5003a08042518f3d0802025a046c5250a460362002c5990cf21a240008757000a037415183a7070211342008461083e10340468117047a084413b84c505ee1aac36185b30a95037603b84fa800b00142cc8236800b03742eb86790002007402c82110436040431f800482031d5c0fe8104800b0804000800501ef100479e80e58ece0c2a002c5990e760d040e9871d0e461cac292800481bb116422640d9800219e400e80590402008412783b702ea07cc31583e881ab167c254405b80b60f92061c1bf0dea2daa05dc45d08c502ae35880d506fe0af405d80f709c206ea040c02d05bd019e20080d88073019c24c40378072173c01b406f8ece2afa00ec06f015600740a8406f803a0004055875704de020200ec0ff04de18fc037801d016f0df45b24067867a07ca00ec067003a128c2e685d500020e14503401d81fe09bc033837d016e00740618577170d030e1be8ba0803b019c1be80b7070a030c00e813701ba1d9c540401d86fa03943b3868914462e440e3801c81cb0b1433c80ae81872dec3a082c50ece2e2205bc0ff016e030c033837d01e1030e22480c2805f137c017406781fe019c2ea826f0b71019e07f806706fa09bc3ab80930cf209bc5d68b9501ca1004226406781fe) (ReplayFast.packedGroup 6 0x3242cb85f7049e0a9a005c0050006001c17488fb001223cc2b886850c82000c002802b000e03240608083010e0c6c06685a9039900263208003000a00ac00382e90192030439885a1040a1dfc3c283a90146093c143831b075a0edc004800d026a055c1bc80168013190401588eb019a00dc011400790e21d3c1b680070c82000c002802b0182004c7938083010a076c01e8009032e097c0cc4007800a000c475837b119d00163a7836d10e200140018006800b00142e5800b003600142e580031561002e002800b098e16ea006c3790c3100164388003000a001e07e8ba0800b1d3c00685a91eae1dfc3be86750d0a0064002801f000e0de45d64007803e000c3208021004e0204019807d00b602745b283e3000e2d5a013cbb50602000c5c385130ae21d1421b8b650052009c1f1863f08ce00b42c28bb10d8607c412f8e7c805b0cc45c382cb0622016c7bd81730c962e54067836080531d9c5ca40278c56000c3988399103a07cc44f83a3080203e4100825104be0c7c27586c300fa39b42598bb106ba0d84767807509060a4a010c379003f000c56880030c822a241d8801f156a0204019807d00b602745568aa9000f1da4003401f8a261d140378020800b19d40028379175a0064006800506f21d3c2d48f570eea19d434280030c56006c5da80d1004e0f8c31f801f056a1b645d885110c962e545b286c303cd009e3a786850b522ed47ab877f0efa1cc40148b57003e185c0138bb080530e3406d400580062a243a7800d0b523d5c3ba8675000600140688ab0800b19d40018ad10006003455a801915620ec43a785a91eae1df434280030e62242c4838ad7000a2aa400f8ad50586009e3618068800b0ec43a2862b0ed2001406d401f803e1b64036401f8e9e0cc4188803f0179006e1bc8b76803321c400f800300360064012c3790185006e006874f0d0a19d42d48f570eea007c00e800300361904114831501a2009c17d83791d9200945d04027804e0bfc7648025158d009e56185c3157900962ff86091d963cd4763401b8c8206742e1801a803f1d3c00685a91eae1df433a86850006007c4388015862a19041148049030e00541548dcc802b0b5c44b86950e6204ac0f9862b004a0de45d88015175100965668015159d0076001801c803f000c438801d8e5a2bb200ac015014d006e28381ad040e2b92006c8710017002c1c183791381002e00180a1135500261c183791345000e3458002800f1cc42e88056800b00a427780428007000408280070002000c002868b076224ca003c00705d2000c0028679000224cc12789650ed20c8c15789910c560004499864112ea1d142d2800912de144c01080df01c617041d2820b0802007c4b640098e8a000449980dd12fe238c28c85c90041001e3458003000a19e44c880011266093c4b2802d12ea26243b4832312fe1d142e1805480070014000800300120ba40064003803a0004003800900ee19e4157800b05d2169400280030036176400f8401004a341200dcd050e6231fc00d8056803b001c00482e90075002e174800500061694013800b0802006c00e4027994a34140e48045176e05c408c81cf14e1000e174800280131a24002800900021a2c006c3b1176d002634582af000e0024017867900020014018803b001a2e7c6728caf0a261d14218801b004318ac01c400d804e04fc0028021003618ac2e58401000209340028731069204ac0f987a504020b1c0238931071624b40068b85145a05fc17c810d038a13b427885e91ff1011e2e58731026a053431581f3000a0cfc1ea8cc0808718ac3a281f30086080c19e84990a360172018c00519de001400080070cf232942e5801b0e6220740c28d0505e20f5a017c68b000e000400280470cf200c42a5887f029a0abc01787710762003412c8b84808f00146778007000a19e46528047055e0014682854b073221fc385814d036615c46604047800a1362022c62b0e6206441cf887f0e16106a013c0051a190026003868b004e0014004403b800a3292014c731026a07cc1d18159067a0f6c308889f0a861022013c0050d1619e40008027005200c42a58879112e0ec41ec8b9f097a2d8a018c3b1175500be1d88b7480530ec45d940278d16001c33c800503c60084012c01b073100860028d04801b2e7c3198b74801331fc2028ca4800f0024003859b0bae0adc04c85250a46107c010802505c5001e0028009098e0ba400d859b0bae0264200800700021acc03186790039001e003800c801300a400486790b3e01dc0b68171025e13dc28580e903b203ec013840d083e00840174025847a08840124029898e1a2c0028009099e01dc2cf800102f205c40b6801b09ee142c13180fb0cf200742008027812e0fdc235401d8e6200741cf8b2a8013014436c8008804b08f429d8f9702250076398828b073e2eaa004c00500121a2c59b40098bbe00040028731003a15bc04c8401004a1a1c3598181003600241cf867917550096002868b00021acc0c0801b05b2002444b8bb3173e12745b1401d8002001400e86870302006c0048bb6803b1a2c7ae80010d6606a40c0801b05b221bc0048bb3173e0cdc5b140098bbe167c01140058c8200140048013004a009c115826f004e007404d4027803a00243ab8001054500760048013004a0014320801d0456)) (q (ReplayFast.packedGroup 4 0x59c7308035001607042aa400b875617a42f3801707ba11dc41182d502b20c9c005401f800200240078ac6803300040048a9f001e006c004834f003217d400f8ed4803b00240008371153d006e001800107220072007c3910002000c00e8005001e0f441cd400f8006003c008c391078d003e001800500421234000801b016a003c0798010804300143c385a304e9007e0008ab50002179456340158d160012009c015000b00240028001002500160028ad8803b00240ca401b801226aa00bc01701c1002e00b805280130dbc004838500150026001801d0012273433a8c1b000e2fac00f867f182e1ccc00e80030036017c2e2832d068d007e1d58f59179100761bc8003169d001e1e8800680370dbc001837900362d0200cc01b00322e5200dc00300022afc1b78c048033000c24d4017802e006449c800106de242a00cc367002f000c4a940159ebe1dfc087401380060832006c0030081002e0018c248013000c1bd8383169e000454f4007834e02f2002c0ff000721c400280930d06001c0018150800f1a0c002800319f5001633f868b0006190c5d3400390e200140018092800b21c4342800b000a001c0048641000600ac174874f00d600347ab877d004a19d400a801c801b16a4003400b800a001c0068003001623da006c2e90196) (q (ReplayFast.packedGroup 2 0x19fc33a800100f62aa45658ad10756085a003c011000e0b340594007800a001c33a8060800f00140008009003a26ac00d80190016001c0e180010012007426189aa801716a47564007800a000400d801d001226ac003800f031a0064753801f07223a54752800913562a7c5548ab515620d442b885131d5a) (ReplayFast.packedGroup 0 0x540068003000a00240038391001e004c0c680650402)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37129 : (runProg 6 (evenMask 217) (s37129,get4 s37129 0) p37129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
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
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h32 h54 h63 h64 h74 h79 h94 h96 h100 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s37129 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,Z4905,Z864,Z864⟩,⟨Z1712,(R Z5485 u109 109),Z1712,Z1712⟩,⟨Z2456,Z6484,Z2456,Z2456⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3783,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,(R Z5080 u109 109),Z1032,Z1032⟩,⟨Z1898,Z5754,Z1898,Z1898⟩,⟨(R u116 Z2707 116),(R Z6892 u74 74),(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4171,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1200 32),Z5228,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u100 Z2067 100),Z5866,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u57 Z2936 57)⟩,⟨⟨Z620,(R (R (R Z4646 u63 63) u109 109) u127 127),Z620,Z620⟩,⟨(R u28 Z1410 28),Z5386,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2258,Z6176,Z2258,Z2258⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3616,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,Z4943,Z907,Z907⟩,⟨(R u100 Z1754 100),Z5506,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2503,Z6597,Z2503,Z2503⟩⟩,⟨⟨Z291,Z3835,Z291,Z291⟩,⟨Z1076,(R Z5107 u109 109),Z1076,Z1076⟩,⟨Z1951,Z5786,Z1951,Z1951⟩,⟨Z2766,(R Z7142 u74 74),Z2766,Z2766⟩⟩,⟨⟨Z503,Z4276,Z503,Z503⟩,⟨(R u57 Z1239 57),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2112 121),Z5942,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2958 121)⟩,⟨⟨Z677,(R (R Z4732 u63 63) u127 127),Z677,Z677⟩,⟨Z1490,(R (R Z5402 u63 63) u127 127),Z1490,Z1490⟩,⟨Z2284,Z6252,Z2284,Z2284⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z958,(R Z4971 u109 109),Z958,Z958⟩,⟨(R u100 Z1799 100),Z5575,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2560,Z6672,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z318 71),Z3877,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1123 u94 94),Z5172,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1981 7),(R (R Z5816 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2825,Z7369,Z2825,Z2825⟩⟩,⟨⟨Z548,Z4332,Z548,Z548⟩,⟨Z1313,(R Z5319 u109 109),Z1313,Z1313⟩,⟨Z2189,Z6020,Z2189,Z2189⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z725 7),(R (R Z4798 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1579 u63 63),Z5425,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2348,Z6332,Z2348,Z2348⟩,Z3386⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3737,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z987 28),Z5045,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R (R Z5724 u63 63) u127 127),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 Z2646 116),Z6755,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4060,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),Z5198,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z5841,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2888,Z7674,Z2888,Z2888⟩⟩,⟨⟨Z577,Z4406,Z577,Z577⟩,⟨(R Z1391 u92 92),Z5369,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2233,Z6092,Z2233,Z2233⟩,(R Z3120 u92 92)⟩,⟨⟨(R u1 Z817 1),Z4871,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1663 1),Z5467,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2394 126),Z6408,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3547,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z879,Z4917,Z879,Z879⟩,⟨(R Z1735 u36 36),Z5489,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2465,Z6508,Z2465,Z2465⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3803,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,(R (R Z5087 u63 63) u127 127),Z1049,Z1049⟩,⟨(R Z1918 u109 109),(R Z5762 u109 109),(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨(R u116 (R u100 Z2711 100) 116),Z6937,(R u116 (R u100 Z2711 100) 116),(R u116 (R u100 Z2711 100) 116)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4186 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1212,(R (R Z5234 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2071,(R (R Z5870 u63 63) u127 127),Z2071,Z2071⟩,(R u57 Z2942 57)⟩,⟨⟨Z625,Z4668,Z625,Z625⟩,⟨(R u28 Z1414 28),(R Z5390 u109 109),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2271,Z6192,Z2271,Z2271⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z912,Z4947,Z912,Z912⟩,⟨Z1758,Z5538,Z1758,Z1758⟩,⟨Z2507,Z6612,Z2507,Z2507⟩⟩,⟨⟨Z295,Z3858,Z295,Z295⟩,⟨Z1081,(R (R Z5114 u63 63) u127 127),Z1081,Z1081⟩,⟨Z1957,(R Z5793 u109 109),Z1957,Z1957⟩,⟨Z2771,Z7223,Z2771,Z2771⟩⟩,⟨⟨Z517,Z4288,Z517,Z517⟩,⟨(R u121 Z1265 121),(R (R Z5302 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2125 121),Z5968,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4766,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R Z1498 u94 94),Z5409,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u100 Z2288 100),Z6272,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z968,Z5005,Z968,Z968⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5580 u63 63) u127 127),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6692,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z325 71),Z3918,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1128 u94 94),Z5181,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1990 7),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2837,Z7518,Z2837,Z2837⟩⟩,⟨⟨Z553,Z4344,Z553,Z553⟩,⟨Z1341,Z5323,Z1341,Z1341⟩,⟨Z2200,Z6040,Z2200,Z2200⟩,(R u57 Z3034 57)⟩,⟨⟨(R u32 Z777 32),Z4809,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R Z5430 u63 63) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R u62 Z2358 62),Z6352,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3413⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3754,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1002,Z5052,Z1002,Z1002⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5730 u109 109),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 Z2693 116),Z6764,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4126,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),Z5204,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2024,Z5848,Z2024,Z2024⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7771,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z594 u74 74),(R (R Z4420 u63 63) u127 127),(R Z594 u74 74),(R Z594 u74 74)⟩,⟨(R u28 Z1396 28),(R Z5374 u109 109),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2239,(R Z6112 u74 74),Z2239,Z2239⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u1 Z828 1),(R Z4880 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u1 Z1674 1),Z5471,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2408,Z6428,Z2408,Z2408⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3583,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z891,Z4922,Z891,Z891⟩,⟨Z1743,(R (R Z5493 u63 63) u127 127),Z1743,Z1743⟩,⟨(R Z2478 u64 64),Z6524,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨Z268,Z3821,Z268,Z268⟩,⟨Z1058,Z5093,Z1058,Z1058⟩,⟨(R Z1923 u109 109),Z5772,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2732,Z7006,Z2732,Z2732⟩⟩,⟨⟨(R Z436 u74 74),Z4240,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1224,Z5270,Z1224,Z1224⟩,⟨Z2083,Z5886,Z2083,Z2083⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z650 u109 109),Z4704,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1455,(R Z5394 u109 109),Z1455,Z1455⟩,⟨Z2275,Z6216,Z2275,Z2275⟩,Z3319⟩⟩,⟨⟨⟨Z35,Z3645,Z35,Z35⟩,⟨Z916,Z4952,Z916,Z916⟩,⟨(R Z1787 u36 36),(R (R Z5558 u63 63) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2538 121),Z6632,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3862,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1098 u54 54),(R (R Z5156 u63 63) u127 127),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1969,(R (R Z5801 u63 63) u127 127),Z1969,Z1969⟩,⟨(R u126 Z2807 126),Z7284,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z529,Z4307,Z529,Z529⟩,⟨(R u121 Z1274 121),(R (R Z5309 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2157,Z5984,Z2157,Z2157⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z707 7),(R (R Z4783 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 (R u32 Z1513 32) 62),(R (R Z5414 u63 63) u127 127),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨Z2304,Z6292,Z2304,Z2304⟩,Z3372⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3710,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u28 Z972 28),Z5014,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u100 Z1851 100),Z5584,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2613,Z6715,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z332 71),Z3986,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R (R Z5186 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),(R Z5829 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2863,Z7585,Z2863,Z2863⟩⟩,⟨⟨Z557,(R (R Z4366 u63 63) u127 127),Z557,Z557⟩,⟨(R u28 Z1350 28),Z5330,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2207,Z6056,Z2207,Z2207⟩,(R u121 Z3058 121)⟩,⟨⟨Z799,(R (R Z4825 u63 63) u127 127),Z799,Z799⟩,⟨(R u32 Z1608 32),Z5457,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u62 Z2365 62),Z6368,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3427⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3760,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u116 Z1009 116),(R (R Z5056 u63 63) u127 127),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1876,(R (R Z5737 u63 63) u127 127),Z1876,Z1876⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6836,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4150,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),Z5215,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2050,(R (R Z5856 u63 63) u127 127),Z2050,Z2050⟩,⟨Z2914,Z7779,Z2914,Z2914⟩⟩,⟨⟨(R (R Z598 u74 74) u92 92),Z4595,(R (R Z598 u74 74) u92 92),(R (R Z598 u74 74) u92 92)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5378,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2243,(R Z6128 u74 74),Z2243,Z2243⟩,(R u62 Z3193 62)⟩,⟨⟨(R u65 Z845 65),(R (R Z4888 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),Z5476,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2432,Z6448,Z2432,Z2432⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3610,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z901,Z4937,Z901,Z901⟩,⟨(R u100 Z1750 100),Z5499,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2489,Z6580,Z2489,Z2489⟩⟩,⟨⟨Z287,Z3828,Z287,Z287⟩,⟨Z1072,Z5097,Z1072,Z1072⟩,⟨Z1937,Z5781,Z1937,Z1937⟩,⟨(R Z2741 u54 54),(R Z7054 u74 74),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z459,Z4254,Z459,Z459⟩,⟨(R Z1232 u96 96),(R Z5285 u109 109),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 Z2095 57),Z5910,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2954 121)⟩,⟨⟨Z654,Z4714,Z654,Z654⟩,⟨Z1469,Z5398,Z1469,Z1469⟩,⟨(R u100 Z2279 100),Z6236,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z942,Z4959,Z942,Z942⟩,⟨(R u100 Z1793 100),(R Z5563 u109 109),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 Z2547 121),Z6652,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3873,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1103,(R Z5167 u109 109),Z1103,Z1103⟩,⟨Z1974,Z5812,Z1974,Z1974⟩,⟨(R u126 Z2815 126),Z7334,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z543,(R (R Z4311 u63 63) u127 127),Z543,Z543⟩,⟨(R u121 Z1280 121),Z5313,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2185 u74 74),Z6008,(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z719 7),Z4792,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1519 62),Z5420,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2313,Z6308,Z2313,Z2313⟩,Z3380⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3719,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z978 28),(R Z5034 u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5710,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨Z2631,(R Z6733 u74 74),Z2631,Z2631⟩⟩,⟨⟨(R u7 Z336 7),Z4014,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R (R Z5192 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2012 71),(R (R (R Z5834 u63 63) u109 109) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2875 u127 127),Z7627,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4390 u109 109),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1384,Z5363,Z1384,Z1384⟩,⟨Z2222,Z6076,Z2222,Z2222⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z4861,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u32 (R u28 Z1617 28) 32),(R (R Z5463 u63 63) u127 127),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R u126 Z2388 126),Z6386,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3446⟩⟩,⟨⟨⟨Z188,Z3776,Z188,Z188⟩,⟨Z1023,(R (R Z5072 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1893,Z5748,Z1893,Z1893⟩,⟨(R u116 (R u100 Z2702 100) 116),Z6875,(R u116 (R u100 Z2702 100) 116),(R u116 (R u100 Z2702 100) 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4162,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u32 Z1191 32),(R (R Z5221 u63 63) u127 127),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2055 u36 36),(R (R Z5861 u63 63) u127 127),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u116 Z2923 116),Z7790,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z606,(R Z4633 u109 109),Z606,Z606⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5382 u109 109),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2249,(R Z6152 u74 74),Z2249,Z2249⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z853 65),(R (R Z4900 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),(R Z5481 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6468,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3534,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z873,Z4907,Z873,Z873⟩,⟨Z1720,(R Z5486 u109 109),Z1720,Z1720⟩,⟨Z2459,Z6492,Z2459,Z2459⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3784,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1044,Z5081,Z1044,Z1044⟩,⟨Z1900,Z5759,Z1900,Z1900⟩,⟨(R u116 (R u100 Z2708 100) 116),Z6918,(R u116 (R u100 Z2708 100) 116),(R u116 (R u100 Z2708 100) 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4178,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1202 32),Z5229,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u100 Z2068 100),(R (R Z5867 u63 63) u127 127),(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u57 Z2938 57)⟩,⟨⟨Z621,(R (R (R Z4648 u63 63) u109 109) u127 127),Z621,Z621⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5387,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2261,Z6180,Z2261,Z2261⟩,(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z908,(R Z4944 u109 109),Z908,Z908⟩,⟨Z1755,(R (R Z5507 u63 63) u127 127),Z1755,Z1755⟩,⟨Z2504,Z6600,Z2504,Z2504⟩⟩,⟨⟨Z292,Z3837,Z292,Z292⟩,⟨Z1077,Z5110,Z1077,Z1077⟩,⟨Z1952,(R (R Z5787 u63 63) u127 127),Z1952,Z1952⟩,⟨Z2767,(R Z7144 u74 74),Z2767,Z2767⟩⟩,⟨⟨Z506,Z4280,Z506,Z506⟩,⟨(R u57 Z1242 57),Z5292,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),Z5956,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2959 121)⟩,⟨⟨Z678,Z4735,Z678,Z678⟩,⟨(R Z1495 u94 94),Z5404,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u100 Z2285 100),Z6260,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z964,Z4975,Z964,Z964⟩,⟨Z1817,(R (R Z5576 u63 63) u127 127),Z1817,Z1817⟩,⟨(R (R Z2581 u52 52) u54 54),Z6676,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z319 71),Z3878,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1124 u94 94),Z5175,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1984 7),(R Z5818 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2826,Z7384,Z2826,Z2826⟩⟩,⟨⟨(R u28 Z549 28),Z4334,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5320,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2190,Z6028,Z2190,Z2190⟩,(R u57 Z3022 57)⟩,⟨⟨Z758,Z4803,Z758,Z758⟩,⟨Z1590,Z5426,Z1590,Z1590⟩,⟨(R u62 Z2351 62),Z6336,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3388⟩⟩,⟨⟨⟨Z141,Z3738,Z141,Z141⟩,⟨Z997,(R (R Z5046 u63 63) u127 127),Z997,Z997⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5725 u109 109),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 Z2649 116),Z6757,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4116,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),Z5199,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),(R (R Z5842 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7701,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z579,Z4408,Z579,Z579⟩,⟨(R Z1392 u92 92),Z5371,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2236,Z6100,Z2236,Z2236⟩,Z3124⟩,⟨⟨(R u1 Z823 1),Z4874,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),Z5468,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2401,Z6416,Z2401,Z2401⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z4919,Z882,Z882⟩,⟨(R u100 Z1739 100),Z5490,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2472,Z6512,Z2472,Z2472⟩⟩,⟨⟨Z247,Z3805,Z247,Z247⟩,⟨Z1051,Z5088,Z1051,Z1051⟩,⟨(R Z1919 u109 109),(R Z5766 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u116 (R u100 Z2712 100) 116),Z6955,(R u116 (R u100 Z2712 100) 116),(R u116 (R u100 Z2712 100) 116)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4187 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1215,Z5261,Z1215,Z1215⟩,⟨Z2072,(R (R Z5871 u63 63) u127 127),Z2072,Z2072⟩,(R u57 Z2943 57)⟩,⟨⟨Z631,(R (R Z4670 u63 63) u127 127),Z631,Z631⟩,⟨(R u28 Z1418 28),(R Z5391 u109 109),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2272,Z6200,Z2272,Z2272⟩,(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z913,Z4948,Z913,Z913⟩,⟨Z1763,(R (R Z5541 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u57 Z2509 57),Z6616,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z296,Z3859,Z296,Z296⟩,⟨Z1082,Z5146,Z1082,Z1082⟩,⟨Z1959,(R Z5794 u109 109),Z1959,Z1959⟩,⟨(R u126 Z2800 126),Z7224,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z518,Z4296,Z518,Z518⟩,⟨(R u121 Z1268 121),Z5305,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2131 u109 109),Z5972,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z702 u94 94),(R (R Z4767 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5410,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2291,Z6276,Z2291,Z2291⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3696,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z969,Z5007,Z969,Z969⟩,⟨(R u100 Z1848 100),Z5581,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u116 Z2599 116),Z6700,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3976,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,(R (R Z5182 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u7 Z1992 7),(R Z5826 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2848,Z7519,Z2848,Z2848⟩⟩,⟨⟨(R u28 Z554 28),Z4356,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1346 28),Z5324,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2202,Z6044,Z2202,Z2202⟩,(R u121 Z3046 121)⟩,⟨⟨Z780,Z4811,Z780,Z780⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z5454,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u62 Z2360 62),Z6356,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3422⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3756,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u116 Z1003 116),(R (R Z5053 u63 63) u127 127),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R u100 Z1866 100),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u116 Z2694 116),Z6784,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4128,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),Z5206,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,(R (R Z5849 u63 63) u127 127),Z2030,Z2030⟩,⟨(R u116 Z2910 116),Z7772,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R (R Z595 u74 74) u92 92),(R Z4524 u109 109),(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,⟨(R u28 Z1397 28),Z5375,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2240,(R Z6114 u74 74),Z2240,Z2240⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u1 Z830 1),(R Z4881 u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u1 Z1675 1),(R (R Z5472 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2423,Z6432,Z2423,Z2423⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z892,Z4923,Z892,Z892⟩,⟨Z1744,Z5494,Z1744,Z1744⟩,⟨(R Z2480 u64 64),Z6532,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨Z269,Z3823,Z269,Z269⟩,⟨Z1060,(R Z5094 u109 109),Z1060,Z1060⟩,⟨Z1924,(R (R Z5773 u63 63) u127 127),Z1924,Z1924⟩,⟨Z2735,(R Z7038 u74 74),Z2735,Z2735⟩⟩,⟨⟨Z452,Z4248,Z452,Z452⟩,⟨(R Z1229 u96 96),Z5273,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2086 57),Z5890,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2949 121)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4706 u63 63) u127 127),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1459,(R Z5395 u109 109),Z1459,Z1459⟩,⟨(R u100 Z2276 100),Z6220,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,Z4955,Z926,Z926⟩,⟨(R Z1788 u36 36),(R Z5559 u109 109),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2541 121),Z6636,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z303 7),Z3863,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1100 u54 54),Z5163,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1971,Z5805,Z1971,Z1971⟩,⟨(R u126 Z2809 126),Z7287,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z535,Z4308,Z535,Z535⟩,⟨(R u121 Z1276 121),Z5310,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2159,Z5988,Z2159,Z2159⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z710 7),Z4788,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5415,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2306,Z6296,Z2306,Z2306⟩,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3712,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,Z5016,Z973,Z973⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R Z5585 u63 63) u127 127),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2625,Z6716,Z2625,Z2625⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3988,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1139 7),Z5188,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2864,Z7601,Z2864,Z2864⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4367 u63 63) u127 127),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1352,(R Z5332 u109 109),Z1352,Z1352⟩,⟨Z2208,Z6060,Z2208,Z2208⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z4856,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5458,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u62 Z2367 62),Z6376,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3428⟩⟩,⟨⟨⟨Z184,Z3762,Z184,Z184⟩,⟨(R u116 Z1012 116),(R Z5065 u109 109),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1879,(R (R Z5742 u63 63) u127 127),Z1879,Z1879⟩,⟨(R u116 Z2699 116),Z6852,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4152,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1175 71),Z5216,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2052 u36 36),Z5858,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u116 Z2916 116),Z7783,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z599,Z4603,Z599,Z599⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5379,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2245,(R Z6136 u74 74),Z2245,Z2245⟩,(R (R u62 (R Z3194 u54 54) 62) u64 64)⟩,⟨⟨(R u65 Z847 65),(R (R Z4893 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),Z5477,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6452,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z902,Z4938,Z902,Z902⟩,⟨(R u100 Z1751 100),(R (R Z5502 u63 63) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2498,Z6584,Z2498,Z2498⟩⟩,⟨⟨Z288,Z3829,Z288,Z288⟩,⟨Z1073,Z5099,Z1073,Z1073⟩,⟨(R Z1945 u54 54),(R (R Z5782 u63 63) u127 127),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R Z2743 u54 54),(R Z7059 u74 74),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z461,Z4256,Z461,Z461⟩,⟨(R Z1233 u96 96),(R Z5287 u109 109),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u57 Z2097 57),Z5918,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z2955 121)⟩,⟨⟨Z657,Z4716,Z657,Z657⟩,⟨Z1470,Z5399,Z1470,Z1470⟩,⟨Z2281,Z6240,Z2281,Z2281⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,Z4960,Z943,Z943⟩,⟨(R u100 Z1794 100),(R Z5564 u109 109),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2550 121),Z6656,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3874,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,(R Z5168 u109 109),Z1105,Z1105⟩,⟨Z1975,(R (R Z5813 u63 63) u127 127),Z1975,Z1975⟩,⟨(R u126 Z2816 126),Z7364,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z544 u79 79),Z4313,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1288,Z5316,Z1288,Z1288⟩,⟨(R Z2186 u74 74),Z6012,(R Z2186 u74 74),(R Z2186 u74 74)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z720 7),Z4795,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1520 62),Z5422,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2316,Z6316,Z2316,Z2316⟩,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3722,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z981 28),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u100 Z1857 100),Z5715,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2632,(R Z6739 u74 74),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z337 7),Z4044,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),Z5193,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),(R Z5835 u109 109),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2876 u127 127),Z7639,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4392 u109 109),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1388 u92 92),Z5364,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2224,Z6080,Z2224,Z2224⟩,(R u116 Z3102 116)⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4866,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5464,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u126 Z2390 126),Z6392,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3451⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3778,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1025,Z5073,Z1025,Z1025⟩,⟨Z1894,(R (R Z5749 u63 63) u127 127),Z1894,Z1894⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6878,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u71 Z369 71),Z4164,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u32 Z1193 32),Z5224,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2058,(R (R Z5862 u63 63) u127 127),Z2058,Z2058⟩,⟨Z2924,Z7793,Z2924,Z2924⟩⟩,⟨⟨Z609,(R Z4636 u109 109),Z609,Z609⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5383,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2252,(R Z6160 u74 74),Z2252,Z2252⟩,(R u126 Z3200 126)⟩,⟨⟨(R u65 Z854 65),Z4901,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R Z5482 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6472,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3545,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z875,(R Z4913 u109 109),Z875,Z875⟩,⟨Z1729,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1729,Z1729⟩,⟨Z2461,Z6500,Z2461,Z2461⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3787,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,Z5084,Z1046,Z1046⟩,⟨Z1903,(R (R Z5760 u63 63) u127 127),Z1903,Z1903⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6923,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4184,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1205,Z5231,Z1205,Z1205⟩,⟨(R u100 Z2069 100),(R (R Z5868 u63 63) u127 127),(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u57 Z2939 57)⟩,⟨⟨Z623,Z4660,Z623,Z623⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5388,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2269,Z6184,Z2269,Z2269⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z910,Z4945,Z910,Z910⟩,⟨Z1756,(R (R Z5508 u63 63) u127 127),Z1756,Z1756⟩,⟨Z2505,Z6604,Z2505,Z2505⟩⟩,⟨⟨Z293,Z3839,Z293,Z293⟩,⟨Z1078,Z5111,Z1078,Z1078⟩,⟨Z1954,(R (R Z5788 u63 63) u127 127),Z1954,Z1954⟩,⟨Z2769,Z7193,Z2769,Z2769⟩⟩,⟨⟨Z514,(R Z4284 u109 109),Z514,Z514⟩,⟨(R u57 Z1248 57),(R (R Z5297 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),(R Z5960 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2960 121)⟩,⟨⟨Z680,Z4736,Z680,Z680⟩,⟨(R Z1496 u94 94),Z5406,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u100 Z2286 100),Z6264,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z966,(R (R Z4978 u63 63) u127 127),Z966,Z966⟩,⟨(R u100 Z1845 100),Z5577,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6680,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z321 71),Z3879,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1126 u94 94),Z5176,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1986 7),(R Z5819 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2828,Z7508,Z2828,Z2828⟩⟩,⟨⟨Z551,(R Z4340 u109 109),Z551,Z551⟩,⟨(R (R (R Z1337 u74 74) u92 92) u94 94),Z5321,(R (R (R Z1337 u74 74) u92 92) u94 94),(R (R (R Z1337 u74 74) u92 92) u94 94)⟩,⟨Z2194,(R Z6032 u74 74),Z2194,Z2194⟩,(R u57 Z3032 57)⟩,⟨⟨Z771,Z4804,Z771,Z771⟩,⟨(R (R Z1600 u79 79) u96 96),Z5427,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u62 Z2354 62),Z6340,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3390⟩⟩,⟨⟨⟨Z158,Z3739,Z158,Z158⟩,⟨Z999,Z5047,Z999,Z999⟩,⟨(R u100 Z1862 100),(R Z5726 u109 109),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2658,Z6760,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4120 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),(R Z5200 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),Z5845,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7702,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z581,Z4416,Z581,Z581⟩,⟨Z1393,(R (R Z5372 u63 63) u127 127),Z1393,Z1393⟩,⟨Z2237,(R Z6104 u74 74),Z2237,Z2237⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u1 Z825 1),(R (R Z4875 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1668 1),Z5469,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2402,Z6420,Z2402,Z2402⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3559,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z883,(R (R Z4920 u63 63) u127 127),Z883,Z883⟩,⟨(R u100 Z1740 100),Z5491,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2475 u64 64),Z6516,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨Z259,Z3806,Z259,Z259⟩,⟨Z1054,Z5091,Z1054,Z1054⟩,⟨(R Z1921 u109 109),(R (R (R Z5767 u63 63) u109 109) u127 127),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u116 Z2714 116),Z6978,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4192,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1220,Z5266,Z1220,Z1220⟩,⟨(R u100 Z2073 100),(R (R Z5872 u63 63) u127 127),(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4688,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1447,(R Z5392 u109 109),Z1447,Z1447⟩,⟨(R u100 Z2273 100),Z6208,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z914,Z4950,Z914,Z914⟩,⟨Z1765,Z5547,Z1765,Z1765⟩,⟨(R u57 Z2512 57),Z6620,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z297,Z3860,Z297,Z297⟩,⟨Z1087,(R (R Z5147 u63 63) u127 127),Z1087,Z1087⟩,⟨Z1960,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1960,Z1960⟩,⟨(R u126 Z2803 126),Z7261,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z519,Z4305,Z519,Z519⟩,⟨(R u121 Z1270 121),(R (R Z5306 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2138,Z5976,Z2138,Z2138⟩,(R u121 Z2964 121)⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4768,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u62 Z1507 62),(R (R Z5411 u63 63) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2297,Z6280,Z2297,Z2297⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z970,Z5010,Z970,Z970⟩,⟨(R u100 Z1849 100),Z5582,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u116 Z2602 116),Z6708,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3978,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z5183,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2849 u63 63),Z7535,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z555,Z4362,Z555,Z555⟩,⟨(R u28 Z1347 28),Z5325,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2204,Z6048,Z2204,Z2204⟩,(R u121 Z3047 121)⟩,⟨⟨Z795,(R (R Z4812 u63 63) u127 127),Z795,Z795⟩,⟨(R (R Z1605 u79 79) u127 127),Z5455,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u62 Z2362 62),Z6359,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3424⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3758,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u116 Z1006 116),Z5054,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1871,Z5734,Z1871,Z1871⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6814,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4132,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R (R Z5207 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2038,(R (R Z5851 u63 63) u127 127),Z2038,Z2038⟩,⟨(R u116 Z2911 116),Z7775,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R (R Z596 u74 74) u92 92),Z4548,(R (R Z596 u74 74) u92 92),(R (R Z596 u74 74) u92 92)⟩,⟨(R u28 Z1398 28),Z5376,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2241,(R Z6120 u74 74),Z2241,Z2241⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4882 u63 63) u109 109) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R Z5473 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2425 u63 63),Z6436,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z4935,Z895,Z895⟩,⟨Z1746,Z5497,Z1746,Z1746⟩,⟨Z2485,Z6572,Z2485,Z2485⟩⟩,⟨⟨Z270,Z3824,Z270,Z270⟩,⟨Z1067,Z5095,Z1067,Z1067⟩,⟨Z1925,Z5777,Z1925,Z1925⟩,⟨Z2738,(R Z7044 u74 74),Z2738,Z2738⟩⟩,⟨⟨Z453,(R (R Z4250 u63 63) u127 127),Z453,Z453⟩,⟨(R Z1230 u96 96),(R (R Z5276 u63 63) u127 127),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u57 Z2089 57),Z5902,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2950 121)⟩,⟨⟨Z652,(R (R Z4707 u63 63) u127 127),Z652,Z652⟩,⟨Z1461,(R (R (R Z5396 u63 63) u109 109) u127 127),Z1461,Z1461⟩,⟨(R u100 Z2277 100),Z6224,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z938,Z4956,Z938,Z938⟩,⟨(R Z1790 u36 36),(R Z5561 u109 109),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2542 121),Z6640,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3866,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1101 u54 54),(R (R Z5164 u63 63) u127 127),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1972,(R (R Z5806 u63 63) u127 127),Z1972,Z1972⟩,⟨(R u126 Z2812 126),Z7293,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4309 u63 63) u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u121 Z1277 121),(R (R Z5311 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2161,Z5996,Z2161,Z2161⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 Z713 7),Z4789,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R (R Z5416 u63 63) u127 127),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2308,Z6300,Z2308,Z2308⟩,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3713,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z975 28),Z5019,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u100 Z1853 100),(R (R Z5586 u63 63) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2626,(R Z6731 u74 74),Z2626,Z2626⟩⟩,⟨⟨Z334,Z3990,Z334,Z334⟩,⟨(R u7 Z1141 7),(R (R Z5189 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),(R Z5832 u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2872 u127 127),Z7602,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4368 u63 63) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1358,Z5336,Z1358,Z1358⟩,⟨Z2212,Z6067,Z2212,Z2212⟩,(R u121 Z3060 121)⟩,⟨⟨(R Z806 u79 79),Z4857,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5459,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u62 Z2368 62),Z6380,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3443⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3763,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u116 Z1015 116),Z5066,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1885,Z5745,Z1885,Z1885⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6853,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4154,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1177,Z5218,Z1177,Z1177⟩,⟨(R Z2053 u36 36),(R (R Z5859 u63 63) u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2920,Z7787,Z2920,Z2920⟩⟩,⟨⟨Z602,Z4616,Z602,Z602⟩,⟨(R u28 Z1403 28),Z5380,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2246,(R Z6144 u74 74),Z2246,Z2246⟩,(R u126 Z3195 126)⟩,⟨⟨(R u65 Z849 65),Z4895,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),Z5479,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6460,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z904,Z4941,Z904,Z904⟩,⟨(R u100 Z1752 100),Z5504,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2501,Z6588,Z2501,Z2501⟩⟩,⟨⟨Z289,Z3830,Z289,Z289⟩,⟨Z1074,Z5100,Z1074,Z1074⟩,⟨(R Z1949 u54 54),Z5784,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R Z2744 u54 54),(R Z7068 u74 74),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z462,Z4260,Z462,Z462⟩,⟨(R Z1234 u96 96),(R Z5288 u109 109),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 Z2099 57),Z5926,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2956 121)⟩,⟨⟨Z663,(R (R Z4720 u63 63) u127 127),Z663,Z663⟩,⟨Z1472,Z5400,Z1472,Z1472⟩,⟨(R u100 Z2282 100),Z6244,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3666,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z945,(R (R Z4965 u63 63) u127 127),Z945,Z945⟩,⟨(R u100 Z1796 100),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u121 Z2551 121),Z6660,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3875,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1108,(R Z5169 u109 109),Z1108,Z1108⟩,⟨Z1976,Z5814,Z1976,Z1976⟩,⟨(R u126 Z2818 126),Z7366,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z545 u79 79),Z4316,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u28 Z1290 28),Z5317,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2187 u74 74),Z6015,(R Z2187 u74 74),(R Z2187 u74 74)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z722 7),Z4796,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,(R Z5423 u109 109),Z1553,Z1553⟩,⟨Z2318,Z6324,Z2318,Z2318⟩,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3733,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,Z5037,Z982,Z982⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z5716 u63 63) u127 127),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R Z2635 u52 52),(R Z6744 u74 74),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4046 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),Z5194,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2877 u127 127),Z7656,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z564,Z4402,Z564,Z564⟩,⟨(R Z1389 u92 92),(R Z5365 u109 109),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2226,Z6084,Z2226,Z2226⟩,(R u116 Z3105 116)⟩,⟨⟨Z811,(R (R Z4867 u63 63) u127 127),Z811,Z811⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5465 u109 109),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u126 Z2391 126),Z6400,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3452⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3780,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1028,Z5077,Z1028,Z1028⟩,⟨Z1895,Z5750,Z1895,Z1895⟩,⟨(R u116 Z2705 116),Z6880,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4166,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1195,Z5225,Z1195,Z1195⟩,⟨Z2059,Z5863,Z2059,Z2059⟩,⟨Z2928,Z7795,Z2928,Z2928⟩⟩,⟨⟨Z615,(R Z4640 u109 109),Z615,Z615⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5384,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2254,(R Z6168 u74 74),Z2254,Z2254⟩,(R u126 Z3201 126)⟩,⟨⟨(R u65 Z856 65),(R (R Z4902 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),(R Z5483 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2454,Z6476,Z2454,Z2454⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3546,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z877,Z4914,Z877,Z877⟩,⟨(R Z1734 u36 36),Z5488,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2463,Z6504,Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3801,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1047,Z5086,Z1047,Z1047⟩,⟨Z1909,(R Z5761 u109 109),Z1909,Z1909⟩,⟨(R u116 Z2710 116),Z6932,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4185 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1209,Z5232,Z1209,Z1209⟩,⟨Z2070,Z5869,Z2070,Z2070⟩,(R u57 Z2940 57)⟩,⟨⟨Z624,Z4666,Z624,Z624⟩,⟨(R u32 (R u28 Z1413 28) 32),(R (R Z5389 u63 63) u127 127),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u100 Z2270 100),Z6188,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z911,Z4946,Z911,Z911⟩,⟨Z1757,(R Z5534 u109 109),Z1757,Z1757⟩,⟨Z2506,Z6608,Z2506,Z2506⟩⟩,⟨⟨Z294,Z3854,Z294,Z294⟩,⟨Z1079,Z5112,Z1079,Z1079⟩,⟨Z1955,(R Z5792 u109 109),Z1955,Z1955⟩,⟨Z2770,Z7218,Z2770,Z2770⟩⟩,⟨⟨Z515,Z4286,Z515,Z515⟩,⟨Z1256,Z5301,Z1256,Z1256⟩,⟨(R u121 Z2123 121),Z5964,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4752,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R Z1497 u94 94),(R (R Z5407 u63 63) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2287,Z6268,Z2287,Z2287⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z967,Z5002,Z967,Z967⟩,⟨(R u100 Z1846 100),Z5578,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2585 u54 54),Z6688,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 Z322 71),Z3881,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1127 u94 94),(R (R Z5177 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1987 7),(R Z5821 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2832,Z7517,Z2832,Z2832⟩⟩,⟨⟨(R u28 Z552 28),Z4342,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R (R Z1340 u74 74) u92 92) u94 94),Z5322,(R (R (R Z1340 u74 74) u92 92) u94 94),(R (R (R Z1340 u74 74) u92 92) u94 94)⟩,⟨Z2198,Z6036,Z2198,Z2198⟩,(R u57 Z3033 57)⟩,⟨⟨(R u32 Z774 32),Z4806,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z5429,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R u62 Z2356 62),Z6348,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3412⟩⟩,⟨⟨⟨Z162,Z3752,Z162,Z162⟩,⟨(R u116 Z1000 116),(R (R Z5050 u63 63) u127 127),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5728 u109 109),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2665,Z6761,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z343 7),Z4124,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),Z5201,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),(R (R Z5846 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7729,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z590,(R (R Z4418 u63 63) u127 127),Z590,Z590⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5373,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2238,(R Z6108 u74 74),Z2238,Z2238⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u1 Z827 1),(R Z4879 u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1672 1),Z5470,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2406,Z6424,Z2406,Z2406⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3566,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z885,Z4921,Z885,Z885⟩,⟨(R u100 Z1741 100),Z5492,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2477 u64 64),Z6520,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z267,Z3808,Z267,Z267⟩,⟨Z1056,Z5092,Z1056,Z1056⟩,⟨(R Z1922 u109 109),Z5769,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2731,Z6988,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z431 65),Z4200,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1221,(R (R Z5267 u63 63) u127 127),Z1221,Z1221⟩,⟨Z2080,Z5878,Z2080,Z2080⟩,(R u57 Z2946 57)⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z4693,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨Z1450,(R Z5393 u109 109),Z1450,Z1450⟩,⟨Z2274,Z6212,Z2274,Z2274⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z915,(R (R Z4951 u63 63) u127 127),Z915,Z915⟩,⟨Z1779,(R (R Z5550 u63 63) u127 127),Z1779,Z1779⟩,⟨(R u57 Z2518 57),Z6628,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z298,Z3861,Z298,Z298⟩,⟨Z1088,Z5153,Z1088,Z1088⟩,⟨Z1963,Z5800,Z1963,Z1963⟩,⟨(R u126 Z2806 126),Z7264,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z522,Z4306,Z522,Z522⟩,⟨(R u121 Z1271 121),Z5308,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2151,Z5980,Z2151,Z2151⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4777,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R u62 Z1509 62),Z5413,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2299,Z6284,Z2299,Z2299⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z971,(R (R Z5011 u63 63) u127 127),Z971,Z971⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z5583 u63 63) u127 127),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2611,(R Z6713 u74 74),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z329 71),Z3980,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z5184,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),(R Z5828 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2850 u63 63),Z7584,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u28 Z556 28),Z4364,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1349 28),(R (R Z5326 u63 63) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2206,Z6052,Z2206,Z2206⟩,(R u121 Z3048 121)⟩,⟨⟨Z797,(R Z4818 u109 109),Z797,Z797⟩,⟨(R u32 (R u28 Z1607 28) 32),(R Z5456 u109 109),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R u62 Z2364 62),Z6360,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3425⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3759,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1008,(R (R Z5055 u63 63) u127 127),Z1008,Z1008⟩,⟨Z1873,Z5736,Z1873,Z1873⟩,⟨(R u116 Z2696 116),Z6815,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4146,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),Z5208,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2044,(R (R Z5852 u63 63) u127 127),Z2044,Z2044⟩,⟨Z2912,Z7778,Z2912,Z2912⟩⟩,⟨⟨(R Z597 u92 92),Z4584,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5377,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2242,(R Z6124 u74 74),Z2242,Z2242⟩,(R u62 Z3182 62)⟩,⟨⟨(R u65 Z843 65),Z4887,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),Z5475,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2427 u63 63),Z6440,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z899,(R (R Z4936 u63 63) u127 127),Z899,Z899⟩,⟨(R u100 Z1749 100),(R (R Z5498 u63 63) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2487,Z6576,Z2487,Z2487⟩⟩,⟨⟨Z271,Z3827,Z271,Z271⟩,⟨Z1070,Z5096,Z1070,Z1070⟩,⟨Z1928,(R (R Z5778 u63 63) u127 127),Z1928,Z1928⟩,⟨(R Z2740 u54 54),(R Z7049 u74 74),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z456,(R (R Z4252 u63 63) u127 127),Z456,Z456⟩,⟨Z1231,(R (R Z5284 u63 63) u127 127),Z1231,Z1231⟩,⟨(R u57 Z2093 57),Z5906,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z2953 121)⟩,⟨⟨Z653,Z4709,Z653,Z653⟩,⟨Z1464,Z5397,Z1464,Z1464⟩,⟨Z2278,Z6232,Z2278,Z2278⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z940,(R Z4958 u109 109),Z940,Z940⟩,⟨Z1791,(R Z5562 u109 109),Z1791,Z1791⟩,⟨(R u121 Z2544 121),Z6644,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3868,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1102 u54 54),(R Z5165 u109 109),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1973,(R (R Z5810 u63 63) u127 127),Z1973,Z1973⟩,⟨(R u126 Z2813 126),Z7298,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4310 u63 63) u127 127),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u121 Z1279 121),(R (R Z5312 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2183,Z6004,Z2183,Z2183⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z716 7),Z4790,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1518 62),(R (R Z5417 u63 63) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2310,Z6304,Z2310,Z2310⟩,Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3716,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,(R (R Z5020 u63 63) u127 127),Z976,Z976⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5709 u109 109),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2630,(R Z6732 u74 74),Z2630,Z2630⟩⟩,⟨⟨(R u7 Z335 7),Z3996,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R (R Z5191 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),(R Z5833 u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2873 u127 127),Z7615,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z561,Z4380,Z561,Z561⟩,⟨Z1359,(R (R Z5339 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2220,Z6068,Z2220,Z2220⟩,Z3071⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z4859,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R u32 Z1614 32),Z5462,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u126 Z2386 126),Z6384,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3445⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3775,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1017 u92 92),Z5069,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1888,(R (R Z5746 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u116 Z2701 116),Z6866,(R u116 Z2701 116),(R u116 Z2701 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4156,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,Z5220,Z1182,Z1182⟩,⟨Z2054,Z5860,Z2054,Z2054⟩,⟨(R u116 Z2921 116),Z7788,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z603,(R (R Z4618 u63 63) u127 127),Z603,Z603⟩,⟨(R u28 Z1404 28),(R (R Z5381 u63 63) u127 127),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2248,(R Z6148 u74 74),Z2248,Z2248⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z851 65),(R (R Z4897 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R (R Z5480 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6464,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,Z4942,Z905,Z905⟩,⟨(R u100 Z1753 100),(R (R Z5505 u63 63) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2502,Z6592,Z2502,Z2502⟩⟩,⟨⟨Z290,Z3833,Z290,Z290⟩,⟨Z1075,(R (R Z5101 u63 63) u127 127),Z1075,Z1075⟩,⟨(R Z1950 u54 54),(R (R Z5785 u63 63) u127 127),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2749,(R Z7073 u74 74),Z2749,Z2749⟩⟩,⟨⟨Z493,Z4272,Z493,Z493⟩,⟨Z1235,(R Z5290 u109 109),Z1235,Z1235⟩,⟨(R u57 Z2102 57),Z5930,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2957 121)⟩,⟨⟨Z676,(R (R Z4730 u63 63) u127 127),Z676,Z676⟩,⟨Z1484,Z5401,Z1484,Z1484⟩,⟨(R u100 Z2283 100),Z6248,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z954,Z4968,Z954,Z954⟩,⟨(R u100 Z1797 100),(R (R Z5571 u63 63) u127 127),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2556,Z6664,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z317 7),Z3876,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,(R (R (R Z5171 u63 63) u109 109) u127 127),Z1114,Z1114⟩,⟨Z1977,(R (R Z5815 u63 63) u127 127),Z1977,Z1977⟩,⟨Z2821,Z7367,Z2821,Z2821⟩⟩,⟨⟨Z546,Z4328,Z546,Z546⟩,⟨(R u28 Z1302 28),Z5318,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2188 u74 74),Z6016,(R Z2188 u74 74),(R Z2188 u74 74)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z723 7),Z4797,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u32 Z1554 32),Z5424,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2320,Z6328,Z2320,Z2320⟩,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3735,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z984 28),Z5040,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u100 Z1859 100),(R Z5717 u109 109),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u116 Z2645 116),Z6749,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4048 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),Z5197,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2878,Z7659,Z2878,Z2878⟩⟩,⟨⟨(R u28 Z566 28),Z4405,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1390 u92 92),Z5366,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2230,Z6087,Z2230,Z2230⟩,(R u116 Z3114 116)⟩,⟨⟨(R u1 Z814 1),Z4869,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,Z5466,Z1659,Z1659⟩,⟨(R u126 Z2393 126),Z6404,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3454⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3782,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1030,Z5079,Z1030,Z1030⟩,⟨Z1897,(R (R Z5752 u63 63) u127 127),Z1897,Z1897⟩,⟨(R u116 (R u100 Z2706 100) 116),(R Z6887 u74 74),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨Z387,Z4170,Z387,Z387⟩,⟨(R u32 Z1197 32),(R Z5227 u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2064,(R (R Z5865 u63 63) u127 127),Z2064,Z2064⟩,⟨(R u57 Z2935 57),Z7827,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z618,(R Z4644 u109 109),Z618,Z618⟩,⟨(R u28 Z1409 28),Z5385,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2255,Z6172,Z2255,Z2255⟩,(R u126 Z3202 126)⟩,⟨⟨Z859,(R (R Z4903 u63 63) u127 127),Z859,Z859⟩,⟨Z1706,(R Z5484 u109 109),Z1706,Z1706⟩,⟨Z2455,Z6480,Z2455,Z2455⟩,Z3530⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37129 ok37129)
